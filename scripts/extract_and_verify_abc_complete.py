#!/usr/bin/env python3
"""
Deterministic Minimal-Cone Extractor, Multi-Checker Verifier, PBOM v1.1.0 Sealer,
and 8-Pillar Line-Anchored Ground-Truth Ledger Generator for `Theorems.Abc`
(from read-only `external/abc-lean`, commit `6b1a33c`, Apache-2.0, Lean v4.36.0).

CPU-only (0 MiB GPU VRAM). NEVER mutates `external/abc-lean` or any sibling
extracted cone. Writes exclusively under the configured output directory (`abc_complete_cone/`).
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
from collections import defaultdict, deque
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
BASE_DIR = OUT_DIR.parent
WORKSPACE_DIR = BASE_DIR.parent
ABC_LEAN = BASE_DIR / "external/abc-lean"
CONE_DIR = OUT_DIR / "cone_theorems_abc"
EXPORTS_DIR = OUT_DIR / "exports"
PBOM_GEN = Path(os.environ.get("PBOM_GEN", str(BASE_DIR / "pbom_gen.py")))
TOOLCHAIN_DIR = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0"

CACHE_CANDIDATES = [
    BASE_DIR / "extracted_cones/witt_vanishing_core/.lake/packages",
    BASE_DIR / "extracted_cones/witt_vanishing_atlas/.lake/packages",
]

EXPECTED_UPSTREAM_COMMIT = "6b1a33c1a32933e35fb9584b09ac00f74f4eea16"
TARGET_ROOT_MODULE = "Theorems.Abc"
CERT_DECLS = [
    "Theorems.abc",
    "Theorems.abc_explicit",
    "Theorems.abc_finite",
    "Theorems.abc_int",
]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
LEX_TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"|«[^»]*»|(?<![A-Za-z0-9_\'])\'(?:\\.|[^\'\\\n])\'|/-|-/|--[^\n]*'
)
AXIOM_HEADER_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
RSS_KB_RE = re.compile(r"Maximum resident set size \(kbytes\):\s*(\d+)")

# Curated ground-truth anchor specification covering all 8 pillars + Step 7 RH bridge.
ANCHOR_SPECS: list[dict] = [
    # Pillar 1: Seed
    {
        "pillar": "Pillar 1: Seed (Planar Tensor Networks & Cantor Diagonalization)",
        "file": "New/Seed/Tensor/Functional.lean",
        "kind": "structure",
        "name": "Functional",
        "qualified_name": "Tensor.Functional",
        "role": "Multiplicative, asymptotic-restriction monotone tensor functional over O_K.",
    },
    {
        "pillar": "Pillar 1: Seed (Planar Tensor Networks & Cantor Diagonalization)",
        "file": "New/Seed/Tensor/Functional.lean",
        "kind": "def",
        "name": "HasNonTreeFunctional",
        "qualified_name": "Tensor.HasNonTreeFunctional",
        "role": "Four-point condition violation: d 0 2 + d 1 3 > max(d 0 1 + d 2 3, d 0 3 + d 1 2).",
    },
    {
        "pillar": "Pillar 1: Seed (Planar Tensor Networks & Cantor Diagonalization)",
        "file": "New/Seed/Tensor/Duality.lean",
        "kind": "theorem",
        "name": "rel_of_forall_lt",
        "qualified_name": "Tensor.rel_of_forall_lt",
        "role": "Asymptotic-spectrum duality turning functional bounds into asymptotic restriction.",
    },
    {
        "pillar": "Pillar 1: Seed (Planar Tensor Networks & Cantor Diagonalization)",
        "file": "New/Seed/Main.lean",
        "kind": "theorem",
        "name": "reducesVertices_of_not_hasNonTreeFunctional",
        "qualified_name": "PlaneNet.reducesVertices_of_not_hasNonTreeFunctional",
        "role": "Iterated vertex reduction (budget / g^l, edge bit-size * 16^l) from tree-metric assumption.",
    },
    {
        "pillar": "Pillar 1: Seed (Planar Tensor Networks & Cantor Diagonalization)",
        "file": "New/Seed/Main.lean",
        "kind": "theorem",
        "name": "hasNonTreeFunctional",
        "qualified_name": "PlaneNet.hasNonTreeFunctional",
        "role": "Main theorem of Step 1: existence of a non-tree tensor functional via Cantor diagonalization.",
    },
    # Pillar 2: Geodesic Functional & Tensor Liouville
    {
        "pillar": "Pillar 2: Geodesic Functional & Tensor Liouville Inequality",
        "file": "New/Model/Geodesic/Basic.lean",
        "kind": "structure",
        "name": "GeodesicFunctional",
        "qualified_name": "Tensor.GeodesicFunctional",
        "role": "Tensor functional on R^2 whose wire metric equals a norm nu(q - p).",
    },
    {
        "pillar": "Pillar 2: Geodesic Functional & Tensor Liouville Inequality",
        "file": "New/Model/Geodesic/Basic.lean",
        "kind": "class",
        "name": "IsHomogeneous",
        "qualified_name": "Tensor.GeodesicFunctional.IsHomogeneous",
        "role": "Dilation homogeneity: scaling the plane by t > 0 raises values to power t.",
    },
    {
        "pillar": "Pillar 2: Geodesic Functional & Tensor Liouville Inequality",
        "file": "New/Model/Geodesic/Basic.lean",
        "kind": "class",
        "name": "IsCurved",
        "qualified_name": "Tensor.GeodesicFunctional.IsCurved",
        "role": "Quadratic curvature nu(x, 1) = 1 + x^2 + o(x^2) producing Gaussian exponent.",
    },
    {
        "pillar": "Pillar 2: Geodesic Functional & Tensor Liouville Inequality",
        "file": "New/Model/Geodesic/Main.lean",
        "kind": "def",
        "name": "GeodesicFunctional.ObeysLiouville",
        "qualified_name": "Tensor.GeodesicFunctional.ObeysLiouville",
        "role": "Adelic log-bound inequality log(F T) <= sum w_i u_i + lambda * h.",
    },
    {
        "pillar": "Pillar 2: Geodesic Functional & Tensor Liouville Inequality",
        "file": "New/Model/Geodesic/Main.lean",
        "kind": "theorem",
        "name": "Functional.IsMinimal.obeysLiouville",
        "qualified_name": "Tensor.Functional.IsMinimal.obeysLiouville",
        "role": "Minimal geodesic functionals satisfy the tensor Liouville inequality via tensor power trick.",
    },
    {
        "pillar": "Pillar 2: Geodesic Functional & Tensor Liouville Inequality",
        "file": "New/Model/Geodesic/Main.lean",
        "kind": "theorem",
        "name": "exists_obeysLiouville",
        "qualified_name": "Tensor.exists_obeysLiouville",
        "role": "Main theorem of Step 2: curved, homogeneous geodesic functional obeying Liouville.",
    },
    # Pillar 3: Gaussian Model & Local Log Volumes
    {
        "pillar": "Pillar 3: Gaussian Model & Local Log Volumes",
        "file": "New/Model/Gaussian/Model/Basic.lean",
        "kind": "structure",
        "name": "GaussianModel",
        "qualified_name": "GaussianModel",
        "role": "Dimension-1 rank module with equivariant additive filtrations F(x) imitating isonormal Gaussians.",
    },
    {
        "pillar": "Pillar 3: Gaussian Model & Local Log Volumes",
        "file": "New/Model/Gaussian/LogVolume/Basic.lean",
        "kind": "structure",
        "name": "GaussianLogVolume",
        "qualified_name": "Gaussian.GaussianLogVolume",
        "role": "Homogeneous convex log volume J with upper and lower Gaussian tail bounds.",
    },
    {
        "pillar": "Pillar 3: Gaussian Model & Local Log Volumes",
        "file": "New/Model/Gaussian/ProductFormula/Defs.lean",
        "kind": "structure",
        "name": "LocalLogVolumeFamily",
        "qualified_name": "Gaussian.LocalLogVolumeFamily",
        "role": "Global J coupled with local convex log volumes Delta_p satisfying Hadamard loss bound.",
    },
    {
        "pillar": "Pillar 3: Gaussian Model & Local Log Volumes",
        "file": "New/Model/Gaussian/Main.lean",
        "kind": "theorem",
        "name": "LocalLogVolumeFamily.nonempty",
        "qualified_name": "Gaussian.LocalLogVolumeFamily.nonempty",
        "role": "Main theorem of Step 3: existence of global J and local Delta_p over every number field.",
    },
    # Pillar 4: "The Definition" — Adelic Models
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Defs.lean",
        "kind": "structure",
        "name": "AdelicModel",
        "qualified_name": "AdelicModel",
        "role": "GaussianModel with dense steps, thin tails (2^17), global lattices, and invariant height eta.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Lattices/Hadamard.lean",
        "kind": "theorem",
        "name": "hadamardBound",
        "qualified_name": "Gaussian.LocalLogVolumeFamily.hadamardBound",
        "role": "Consistency bound: zero cannot be built from zero at negative price.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Degree/Existence.lean",
        "kind": "theorem",
        "name": "exists_invariant_height",
        "qualified_name": "GlobalLattices.exists_invariant_height",
        "role": "Hahn-Banach + finite-group averaging construction of LocalPerm-invariant height eta.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Degree/SlopeInequality.lean",
        "kind": "def",
        "name": "boxDeg",
        "qualified_name": "AdelicModel.boxDeg",
        "role": "Arakelov-type degree supremum over box presentations derived from eta.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Degree/SlopeInequality.lean",
        "kind": "theorem",
        "name": "bddAbove_boxDeg",
        "qualified_name": "AdelicModel.bddAbove_boxDeg",
        "role": "Upper bound on boxDeg ensuring nonnegativity of limit filtration heights.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Degree/SlopeInequality.lean",
        "kind": "def",
        "name": "height",
        "qualified_name": "AdelicModel.height",
        "role": "Filtration height defined as -Lovasz integral of boxDeg 0.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Degree/SlopeInequality.lean",
        "kind": "theorem",
        "name": "slope_inequality",
        "qualified_name": "AdelicModel.slope_inequality",
        "role": "Supermodular Arakelov slope inequality for definable subspaces.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Pencil/Capacity.lean",
        "kind": "theorem",
        "name": "capacity_bound",
        "qualified_name": "AdelicModel.capacity_bound",
        "role": "Bost-style pencil capacity bound on P^1 for Taylor-interpolated filtrations.",
    },
    {
        "pillar": "Pillar 4: Adelic Models ('The Definition' Foundation)",
        "file": "New/Model/Adelic/Main.lean",
        "kind": "theorem",
        "name": "AdelicModel.nonempty",
        "qualified_name": "AdelicModel.nonempty",
        "role": "Main theorem of Step 4: every number field K possesses an AdelicModel.",
    },
    # Pillar 5: Mod-p Digits & Spectral Measures
    {
        "pillar": "Pillar 5: Mod-p Digits & Spectral Measures",
        "file": "New/ModP/Family/Lattice.lean",
        "kind": "class",
        "name": "IsSelfAbsorbing",
        "qualified_name": "ModP.CenteredFamily.IsSelfAbsorbing",
        "role": "Self-absorbing centered families over Z/p^n acting as subgroup indicators.",
    },
    {
        "pillar": "Pillar 5: Mod-p Digits & Spectral Measures",
        "file": "New/ModP/SpectralMeasure/Defs.lean",
        "kind": "structure",
        "name": "SpectralMeasure",
        "qualified_name": "ModP.SpectralMeasure",
        "role": "Indicator lattice homomorphism splitting Z/p^n characters over (1/h, p/h] with measure dmu/mu.",
    },
    {
        "pillar": "Pillar 5: Mod-p Digits & Spectral Measures",
        "file": "New/ModP/SpectralMeasure/Main.lean",
        "kind": "theorem",
        "name": "exists_spectralMeasure",
        "qualified_name": "ModP.exists_spectralMeasure",
        "role": "Main theorem of Step 5: existence of spectral measures over F_p-bar via HN saturation.",
    },
    {
        "pillar": "Pillar 5: Mod-p Digits & Spectral Measures",
        "file": "New/ModP/SpectralMeasure/Laws.lean",
        "kind": "theorem",
        "name": "inner_filtration",
        "qualified_name": "ModP.SpectralMeasure.inner_filtration",
        "role": "Isometric inner product <zeta(a), zeta(b)> = sum_i int a_i b_i dmu/mu.",
    },
    {
        "pillar": "Pillar 5: Mod-p Digits & Spectral Measures",
        "file": "New/ModP/SpectralMeasure/OsculatingCurve.lean",
        "kind": "theorem",
        "name": "exists_isTeichmullerAction_unit",
        "qualified_name": "ModP.SpectralMeasure.exists_isTeichmullerAction_unit",
        "role": "Witt vector W(F_p-bar) / Teichmuller action on band-weighted digit filtrations.",
    },
    {
        "pillar": "Pillar 5: Mod-p Digits & Spectral Measures",
        "file": "New/ModP/SpectralMeasure/OsculatingCurve.lean",
        "kind": "theorem",
        "name": "le_inner_taylorFlag_fibre_hnFiltration",
        "qualified_name": "ModP.SpectralMeasure.le_inner_taylorFlag_fibre_hnFiltration",
        "role": "Lower bound pairing Taylor digit flags with Harder-Narasimhan fibres on P^1.",
    },
    # Pillar 6: Full-Norm Lift & Fraction Height Bound
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/Lift/FiltrationCone/Defs.lean",
        "kind": "structure",
        "name": "FiltrationCone",
        "qualified_name": "FiltrationCone",
        "role": "CAT(0) cone of limit filtrations over F with isometric reduction mod large primes P -> infty.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/Lift/DigitPoint/DigitFiltration.lean",
        "kind": "structure",
        "name": "HasFullNorm",
        "qualified_name": "FiltrationCone.HasFullNorm",
        "role": "Full L^2 norm condition ||tau a V|| = ||a|| enabling characteristic-zero lifting.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/Lift/FullNorm/Main.lean",
        "kind": "theorem",
        "name": "HasFullNorm.reduce_digitPoint",
        "qualified_name": "FiltrationCone.HasFullNorm.reduce_digitPoint",
        "role": "Main theorem of Step 6(a): full-norm limit digit filtrations lift to characteristic zero.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/Lift/FullNorm/Interpolation.lean",
        "kind": "theorem",
        "name": "fibre_hnFiltration_eq_coneAdd",
        "qualified_name": "FiltrationCone.fibre_hnFiltration_eq_coneAdd",
        "role": "HN fibre at unmarked integer s equals u + m * zeta(s) for interlaced weights.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/Lift/Height/Lipschitz.lean",
        "kind": "theorem",
        "name": "lipschitzHeight_nonneg",
        "qualified_name": "FiltrationCone.lipschitzHeight_nonneg",
        "role": "Nonnegativity of Lipschitz envelope height H_Lambda >= 0.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/Lift/Height/Lipschitz.lean",
        "kind": "theorem",
        "name": "lipschitzHeight_fibre_hnFiltration_le",
        "qualified_name": "FiltrationCone.lipschitzHeight_fibre_hnFiltration_le",
        "role": "Pencil law bounding height of HN fibres on P^1 by placed parabolic heights + capacity.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/Lift/Height/Lipschitz.lean",
        "kind": "theorem",
        "name": "lipschitzHeight_inf_add_sup_le",
        "qualified_name": "FiltrationCone.lipschitzHeight_inf_add_sup_le",
        "role": "Submodularity of Lipschitz height with local pairing terms.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/WittVanishing/FractionHeight/Basic.lean",
        "kind": "theorem",
        "name": "isInterlacedWithSmallGaps_low",
        "qualified_name": "FractionHeight.isInterlacedWithSmallGaps_low",
        "role": "Slowly falling digit counts satisfy interlacing with gaps <= mu.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/WittVanishing/FractionHeight/Basic.lean",
        "kind": "theorem",
        "name": "isDegreeBalancedBy_of_eq_smul_low",
        "qualified_name": "FractionHeight.isDegreeBalancedBy_of_eq_smul_low",
        "role": "Degree-weighted infinity profiles saturate interlaced digit weights.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/WittVanishing/FractionHeight/Main.lean",
        "kind": "theorem",
        "name": "SmallInterpolants.ht_sub_pair_le",
        "qualified_name": "FractionHeight.SmallInterpolants.ht_sub_pair_le",
        "role": "Main theorem of Step 6(b): fraction height bound via mixed-radix interpolant Psi.",
    },
    {
        "pillar": "Pillar 6: Full-Norm Lift & Fraction Height Bound",
        "file": "New/WittVanishing/FiltrationLiouville/Fractions.lean",
        "kind": "theorem",
        "name": "residualHeight_linePoint_le",
        "qualified_name": "WittVanishing.FiltrationLiouville.residualHeight_linePoint_le",
        "role": "Residual height of fraction y = N / t_0^i concentrates at primes dividing t_0.",
    },
    # Pillar 7: Witt Vanishing Theorem
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Atlas/Basic.lean",
        "kind": "structure",
        "name": "ChartFamily",
        "qualified_name": "WittVanishing.ChartFamily",
        "role": "Polynomial chart family with coordinates, weight bound, and multipliers.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Atlas/Basic.lean",
        "kind": "structure",
        "name": "Atlas",
        "qualified_name": "WittVanishing.Atlas",
        "role": "Atlas over O_F bundling inverted denominators and chart families.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Atlas/Basic.lean",
        "kind": "def",
        "name": "ClearsPoles",
        "qualified_name": "WittVanishing.ChartFamily.ClearsPoles",
        "role": "Pole-clearing condition on valuations for bounded-degree Witt polynomials.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Atlas/Basic.lean",
        "kind": "structure",
        "name": "VanishingChain",
        "qualified_name": "WittVanishing.Atlas.VanishingChain",
        "role": "Characteristic-p Witt point with valuation chain T_0, T_1, ... and evaluation pi.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Atlas/Basic.lean",
        "kind": "structure",
        "name": "HasLargeMultipliers",
        "qualified_name": "WittVanishing.Atlas.HasLargeMultipliers",
        "role": "Place-averaged multiplier surplus >= gamma + g at point x over F.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Range.lean",
        "kind": "structure",
        "name": "InVanishingRange",
        "qualified_name": "WittVanishing.InVanishingRange",
        "role": "Explicit height threshold range H >= Y^(2^35 N) (1 + log d)^(2^21 n), N = (s+3)^2 a n.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/JetDuality/Main.lean",
        "kind": "theorem",
        "name": "exists_jetDuality",
        "qualified_name": "WittVanishing.JetDuality.exists_jetDuality",
        "role": "Part C: filtration annihilating G and nearly containing Dirac mass forces G(z) = 0.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/FiltrationLiouville/Main.lean",
        "kind": "theorem",
        "name": "liouville_inequality_filtration",
        "qualified_name": "WittVanishing.FiltrationLiouville.liouville_inequality_filtration",
        "role": "Part D: Liouville inequality for filtrations from submodularity + fraction heights.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Main.lean",
        "kind": "theorem",
        "name": "Atlas.exists_vanishingChain",
        "qualified_name": "WittVanishing.Atlas.exists_vanishingChain",
        "role": "Main theorem of Step 8 (Witt Vanishing): large multipliers imply vanishing chains at arbitrarily large p.",
    },
    {
        "pillar": "Pillar 7: Witt Vanishing Theorem ('The Definition' Core)",
        "file": "New/WittVanishing/Main.lean",
        "kind": "theorem",
        "name": "Atlas.affineAbsLogHeight_lt",
        "qualified_name": "WittVanishing.Atlas.affineAbsLogHeight_lt",
        "role": "Height-bounding corollary: pole-free functions on T_s satisfy affineAbsLogHeight < H / Y^2.",
    },
    # Pillar 8: Slope-One Assembly & Explicit abc
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/AuxiliaryPolynomial.lean",
        "kind": "theorem",
        "name": "exists_isAuxiliary_two_pow",
        "qualified_name": "Abc.exists_isAuxiliary_two_pow",
        "role": "Coefficient count producing auxiliary Witt-jet polynomial for m = 2^l, D = 512(l+3), M = D + 2900.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/WittVanishingOnLine.lean",
        "kind": "structure",
        "name": "FormBounds",
        "qualified_name": "Abc.FormBounds",
        "role": "Parameters (m, D, j, r, e) for jet polynomial imitating differential form dx^D x^j.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/WittVanishingOnLine.lean",
        "kind": "def",
        "name": "threshold",
        "qualified_name": "Abc.FormBounds.threshold",
        "role": "Explicit height threshold propagated from InVanishingRange.degree_le with s = 2, n = m + 1.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/WittVanishingOnLine.lean",
        "kind": "theorem",
        "name": "mul_absLogHeight₁_lt_mul_logRadical_add",
        "qualified_name": "Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add",
        "role": "Common Witt-vanishing-on-P^1 inequality (D - j) h < D (rad + delta + 96 h / r).",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/SlopeOne.lean",
        "kind": "abbrev",
        "name": "formBounds",
        "qualified_name": "Abc.SlopeOne.formBounds",
        "role": "Slope-one parameter instantiation: m = 2^l, D = r = 512(l+3), j = 2900, e = 1.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/SlopeOne.lean",
        "kind": "theorem",
        "name": "exists_imitatesDifferential",
        "qualified_name": "Abc.SlopeOne.exists_imitatesDifferential",
        "role": "Every prime p > r admits Witt-jet P != 0 imitating dx^D x^2900 across all charts.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/SlopeOne.lean",
        "kind": "theorem",
        "name": "mul_absLogHeight₁_sub_logRadical_lt",
        "qualified_name": "Abc.SlopeOne.mul_absLogHeight₁_sub_logRadical_lt",
        "role": "Core height-vs-radical bound: 512(l+3)(h - rad) < 2997 h <= 3000 h for l >= 9.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/SlopeOne.lean",
        "kind": "theorem",
        "name": "abc_inequality_slope_one",
        "qualified_name": "Abc.abc_inequality_slope_one",
        "role": "Uniform number-field abc with slope 1 + 1/(t+1), discr 2^(18t+40), constant 2^2^(12t+89).",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/Rational.lean",
        "kind": "theorem",
        "name": "absLogHeight₁_le_logRadical_rat",
        "qualified_name": "Abc.absLogHeight₁_le_logRadical_rat",
        "role": "Specialization to Q (finrank = 1, rootDiscr = 1) collapsing discriminant & degree factors.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "New/Vojta/Abc/Rational.lean",
        "kind": "theorem",
        "name": "le_exp_mul_radical_rpow",
        "qualified_name": "Abc.le_exp_mul_radical_rpow",
        "role": "Multiplicative integer form c <= exp(2^2^(12n+89)) * rad(abc)^(1 + 1/(n+1)).",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "Theorems/Abc.lean",
        "kind": "theorem",
        "name": "abc",
        "qualified_name": "Theorems.abc",
        "role": "Classical Masser-Oesterle abc conjecture stated in pure Mathlib definitions.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "Theorems/Abc.lean",
        "kind": "theorem",
        "name": "abc_explicit",
        "qualified_name": "Theorems.abc_explicit",
        "role": "Explicit abc inequality with K = exp(2^2^(12n+89)) and epsilon = 1/(n+1).",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "Theorems/Abc.lean",
        "kind": "theorem",
        "name": "abc_finite",
        "qualified_name": "Theorems.abc_finite",
        "role": "Finiteness formulation of abc for coprime positive triples.",
    },
    {
        "pillar": "Pillar 8: Slope-One Assembly & Explicit abc",
        "file": "Theorems/Abc.lean",
        "kind": "theorem",
        "name": "abc_int",
        "qualified_name": "Theorems.abc_int",
        "role": "Signed integer formulation of abc for nonzero coprime a, b, c in Z.",
    },
    # Step 7 Bridge: Unified Zeta / New-RH Branch
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "New/Zeta/CastelnuovoSeveri.lean",
        "kind": "theorem",
        "name": "exists_castelnuovoSeveri",
        "qualified_name": "ExplicitFormula.exists_castelnuovoSeveri",
        "role": "Main theorem of Step 7: prime analogue of D.D <= 2 d_1 d_2 directly consuming AdelicModel & Lift.",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "New/Zeta/RiemannHypothesis/ErrorTerms.lean",
        "kind": "theorem",
        "name": "exists_hasLadderBound",
        "qualified_name": "ExplicitFormula.exists_hasLadderBound",
        "role": "Packages Castelnuovo-Severi bound into smoothed prime-power ladder bound.",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "New/Zeta/RiemannHypothesis/ErrorTerms.lean",
        "kind": "theorem",
        "name": "HasLadderBound.hasOneSidedPrimeBound",
        "qualified_name": "ExplicitFormula.HasLadderBound.hasOneSidedPrimeBound",
        "role": "Derives one-sided smoothed Frobenius prime-power error bound e_sigma(u) <= C u.",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "New/Zeta/RiemannHypothesis/Main.lean",
        "kind": "theorem",
        "name": "NumberField.riemannHypothesis",
        "qualified_name": "NumberField.riemannHypothesis",
        "role": "Dedekind zeta RH via Bombieri one-sided bound + Landau lemma + Mertens.",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "Theorems/Bridge/CyclotomicZeta.lean",
        "kind": "theorem",
        "name": "re_eq_half_of_LFunction_eq_zero",
        "qualified_name": "Theorems.Bridge.re_eq_half_of_LFunction_eq_zero",
        "role": "Factors Dirichlet L-functions out of cyclotomic Dedekind zeta functions.",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "Theorems/Riemann.lean",
        "kind": "theorem",
        "name": "riemannHypothesis",
        "qualified_name": "Theorems.riemannHypothesis",
        "role": "Mathlib's _root_.RiemannHypothesis proved from Step 7 (distinct from Nov 2026 grh-lean).",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "Theorems/Riemann.lean",
        "kind": "theorem",
        "name": "generalizedRiemannHypothesis",
        "qualified_name": "Theorems.generalizedRiemannHypothesis",
        "role": "GRH for all Mathlib DirichletCharacter.LFunction.",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "Theorems/Riemann.lean",
        "kind": "theorem",
        "name": "extendedRiemannHypothesis",
        "qualified_name": "Theorems.extendedRiemannHypothesis",
        "role": "ERH for analytic continuations of NumberField.dedekindZeta.",
    },
    {
        "pillar": "Step 7 Bridge: Castelnuovo-Severi for Primes -> Theorems.Riemann",
        "file": "Theorems/Riemann.lean",
        "kind": "theorem",
        "name": "extendedRiemannHypothesis_entire",
        "qualified_name": "Theorems.extendedRiemannHypothesis_entire",
        "role": "Entire continuation (s-1) zeta_K(s) with all Re(s) > 0 zeros on Re(s) = 1/2.",
    },
]


def utc_now() -> str:
    return datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def check_upstream_git() -> dict:
    head = subprocess.check_output(
        ["git", "-C", str(ABC_LEAN), "rev-parse", "HEAD"], text=True
    ).strip()
    status = subprocess.check_output(
        ["git", "-C", str(ABC_LEAN), "status", "--porcelain=v1"], text=True
    ).strip()
    if head != EXPECTED_UPSTREAM_COMMIT:
        raise RuntimeError(f"Upstream HEAD mismatch: got {head}, expected {EXPECTED_UPSTREAM_COMMIT}")
    if status != "":
        raise RuntimeError(f"Upstream external/abc-lean is dirty:\n{status}")
    return {
        "repo_path": str(ABC_LEAN),
        "git_head": head,
        "git_status_porcelain": status,
        "zero_byte_mutation_verified": True,
        "checked_utc": utc_now(),
    }


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    pos = 0
    depth = 0
    for m in LEX_TOKEN_RE.finditer(text):
        start, end = m.span()
        tok = m.group(0)
        if depth == 0:
            if start > pos:
                out.append(text[pos:start])
            if tok == "/-":
                depth = 1
            elif tok.startswith("--"):
                pass
            elif tok == "-/":
                out.append(tok)
            elif tok.startswith('"'):
                nl = tok.count("\n")
                out.append('"' + ("\n" * nl if nl else " ") + '"')
            elif tok.startswith("«"):
                nl = tok.count("\n")
                out.append("«" + ("\n" * nl if nl else " ") + "»")
            else:
                out.append("' '")
        else:
            if start > pos:
                nl = text.count("\n", pos, start)
                if nl:
                    out.append("\n" * nl)
            if tok == "/-":
                depth += 1
            elif tok == "-/":
                depth -= 1
            else:
                nl = tok.count("\n")
                if nl:
                    out.append("\n" * nl)
        pos = end
    if depth == 0 and pos < len(text):
        out.append(text[pos:])
    return "".join(out)


def index_src(
    src_root: Path,
) -> tuple[dict[str, list[str]], dict[str, Path], dict[str, int], dict[str, int], dict[str, int]]:
    imports: dict[str, list[str]] = {}
    files: dict[str, Path] = {}
    nonempty_locs: dict[str, int] = {}
    noncomment_locs: dict[str, int] = {}
    raw_lines: dict[str, int] = {}
    for dp, dns, fns in os.walk(src_root):
        dns.sort()
        for fn in sorted(fns):
            if not fn.endswith(".lean"):
                continue
            fp = Path(dp) / fn
            rel = fp.relative_to(src_root).with_suffix("").as_posix().replace("/", ".")
            txt = fp.read_text(encoding="utf-8", errors="ignore")
            clean = strip_lean_comments(txt)
            imports[rel] = IMPORT_RE.findall(clean)
            files[rel] = fp
            lines = txt.splitlines()
            raw_lines[rel] = len(lines)
            nonempty_locs[rel] = sum(1 for ln in lines if ln.strip())
            noncomment_locs[rel] = sum(
                1 for ln in lines if ln.strip() and not ln.strip().startswith("--")
            )
    return imports, files, nonempty_locs, noncomment_locs, raw_lines


def extract_cone(imports: dict[str, list[str]], roots: list[str]) -> tuple[list[str], int]:
    vis: set[str] = set()
    depth_map: dict[str, int] = {}
    q: deque[tuple[str, int]] = deque((r, 0) for r in roots)
    while q:
        m, d = q.popleft()
        if m not in imports or m in vis:
            continue
        vis.add(m)
        depth_map[m] = d
        for dep in imports[m]:
            if dep in imports and dep not in vis:
                q.append((dep, d + 1))
    max_depth = max(depth_map.values()) if depth_map else 0
    return sorted(vis), max_depth


def namespace_breakdown(
    mods: list[str], locs: dict[str, int], noncomment_locs: dict[str, int]
) -> dict:
    top_counts: dict[str, dict[str, int]] = defaultdict(
        lambda: {"files": 0, "nonempty_loc": 0, "nonempty_noncomment_loc": 0}
    )
    new_sub: dict[str, dict[str, int]] = defaultdict(
        lambda: {"files": 0, "nonempty_loc": 0, "nonempty_noncomment_loc": 0}
    )
    for m in mods:
        parts = m.split(".")
        top = parts[0]
        top_counts[top]["files"] += 1
        top_counts[top]["nonempty_loc"] += locs[m]
        top_counts[top]["nonempty_noncomment_loc"] += noncomment_locs[m]
        if top == "New" and len(parts) >= 2:
            sub = f"New.{parts[1]}"
            new_sub[sub]["files"] += 1
            new_sub[sub]["nonempty_loc"] += locs[m]
            new_sub[sub]["nonempty_noncomment_loc"] += noncomment_locs[m]
    return {
        "by_top_namespace": dict(sorted(top_counts.items())),
        "by_new_pillar_namespace": dict(sorted(new_sub.items())),
    }


def extract_declaration_anchor(src_root: Path, spec: dict, abc_set: set[str], riemann_set: set[str]) -> dict:
    fp = src_root / spec["file"]
    if not fp.is_file():
        raise FileNotFoundError(f"Missing anchor source file: {fp}")
    lines = fp.read_text(encoding="utf-8").splitlines()
    kind = spec["kind"]
    name = spec["name"]
    pat = re.compile(rf"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)?{re.escape(kind)}\s+{re.escape(name)}(?=\s|\(|\[|\{{|:|$)")
    start_line = None
    for idx, ln in enumerate(lines, 1):
        if pat.match(ln):
            start_line = idx
            break
    if start_line is None:
        raise RuntimeError(f"Could not find `{kind} {name}` in {spec['file']}")

    # Capture verbatim signature up to `:=` or `where` (or up to 14 lines max)
    sig_lines: list[str] = []
    end_sig_line = start_line
    for idx in range(start_line, min(len(lines), start_line + 14) + 1):
        ln = lines[idx - 1]
        sig_lines.append(ln)
        end_sig_line = idx
        if ":=" in ln or re.search(r"\bwhere\s*$", ln):
            break
    mod_name = Path(spec["file"]).with_suffix("").as_posix().replace("/", ".")
    return {
        "pillar": spec["pillar"],
        "file": f"src/{spec['file']}",
        "module": mod_name,
        "line": start_line,
        "signature_end_line": end_sig_line,
        "anchor": f"src/{spec['file']}:{start_line}",
        "kind": kind,
        "declaration": name,
        "qualified_name": spec["qualified_name"],
        "role": spec["role"],
        "lean_signature": "\n".join(sig_lines),
        "in_theorems_abc_cone": mod_name in abc_set,
        "in_theorems_riemann_cone": mod_name in riemann_set,
        "file_sha256": sha256_file(fp),
    }


def build_explicit_constants_ledger() -> dict:
    return {
        "pillar_4_adelic_tail_bound": {
            "anchor": "src/New/Model/Adelic/Defs.lean:60",
            "formula": "dist (filtration x) ((filtration x).truncate r)^2 <= exp(2^17 * ||filtration x||^2 + 5 - r)",
            "constants": {"exponent_coeff": 131072, "additive_shift": 5},
        },
        "pillar_7_witt_vanishing_range": {
            "anchor": "src/New/WittVanishing/Range.lean:101",
            "formula": "H >= Y^(2^35 * (s+3)^2 * a * n) * (1 + log [F:Q])^(2^21 * n), 256 * n <= Y, s < a <= Y",
            "constants": {
                "depth_multiplier": 256,
                "degree_power_base_exp": 35,
                "log_finrank_power_base_exp": 21,
                "interpolant_power_base_exp": 13,
            },
        },
        "pillar_8_form_bounds_slope_one": {
            "anchor": "src/New/Vojta/Abc/SlopeOne.lean:49",
            "formula": "m = 2^l, D = 512*(l+3), j = 2900, r = 512*(l+3), e = 1",
            "constants": {
                "D_coeff": 512,
                "l_shift": 3,
                "j_degree": 2900,
                "e_modulus_power": 1,
                "form_bound_factor": 64,
                "min_l": 9,
                "rounding_error_coeff": 96,
                "exact_combined_error": 2997,
                "rounded_error_bound": 3000,
            },
        },
        "pillar_8_abc_number_field_slope_one": {
            "anchor": "src/New/Vojta/Abc/SlopeOne.lean:174",
            "formula": "h(x) <= (1 + 1/(t+1)) * logRadical(x) + 2^(18*t + 40) * log(rootDiscr F) + 2^2^(12*t + 89) * (1 + log [F:Q])^2^(6*t + 31)",
            "constants": {
                "epsilon": "1 / (t + 1)",
                "discr_exponent": "18*t + 40",
                "double_exp_linear_coeff": 12,
                "double_exp_offset": 89,
                "degree_double_exp_linear_coeff": 6,
                "degree_double_exp_offset": 31,
            },
        },
        "pillar_8_abc_explicit_rational": {
            "anchor": "src/Theorems/Abc.lean:31",
            "formula": "c <= exp(2^2^(12*n + 89)) * rad(a*b*c)^(1 + 1/(n+1))",
            "constants": {
                "K_formula": "exp(2^(2^(12*n + 89)))",
                "epsilon_formula": "1 / (n + 1)",
                "n_0_log_K_exponent": 89,
                "pure_mathlib_statement_definitions": True,
                "src_definitions_in_statement_types": 0,
            },
        },
    }


def phase_extract() -> dict:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    upstream_pre = check_upstream_git()
    (OUT_DIR / "UPSTREAM_PROVENANCE.json").write_text(
        json.dumps({"pre_extract": upstream_pre}, indent=2) + "\n", encoding="utf-8"
    )

    src_root = ABC_LEAN / "src"
    imports, files, locs, noncomment_locs, raw_lines = index_src(src_root)
    full_file_count = len(imports)
    full_nonempty_loc = sum(locs.values())
    full_noncomment_loc = sum(noncomment_locs.values())

    abc_mods, abc_depth = extract_cone(imports, [TARGET_ROOT_MODULE])
    riemann_mods, riemann_depth = extract_cone(imports, ["Theorems.Riemann"])
    cs_mods, cs_depth = extract_cone(imports, ["New.Zeta.CastelnuovoSeveri"])
    rh_main_mods, rh_main_depth = extract_cone(imports, ["New.Zeta.RiemannHypothesis.Main"])
    witt_mods, witt_depth = extract_cone(imports, ["New.WittVanishing.Main"])
    lift_mods, lift_depth = extract_cone(imports, ["New.Lift.FullNorm.Main"])
    adelic_mods, adelic_depth = extract_cone(imports, ["New.Model.Adelic.Main"])

    abc_set = set(abc_mods)
    riemann_set = set(riemann_mods)
    shared_mods = sorted(abc_set & riemann_set)
    abc_only_mods = sorted(abc_set - riemann_set)
    riemann_only_mods = sorted(riemann_set - abc_set)
    cs_to_rh_delta = sorted(set(rh_main_mods) - set(cs_mods))
    rh_main_to_theorems_delta = sorted(riemann_set - set(rh_main_mods))
    defs_in_abc = sorted(m for m in abc_mods if m.startswith("Definitions."))

    # Populate cone_theorems_abc without destroying existing .lake cache
    if CONE_DIR.exists():
        for item in CONE_DIR.iterdir():
            if item.name == ".lake":
                continue
            if item.is_dir():
                shutil.rmtree(item)
            else:
                item.unlink()
    CONE_DIR.mkdir(parents=True, exist_ok=True)
    dst_src = CONE_DIR / "src"
    dst_src.mkdir(parents=True, exist_ok=True)

    for m in abc_mods:
        src_fp = files[m]
        rel = src_fp.relative_to(src_root)
        dst_fp = dst_src / rel
        dst_fp.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_fp, dst_fp)

    # Copy upstream license, notice, attribution, toolchain, and lake-manifest verbatim
    for fname in ("lean-toolchain", "lake-manifest.json", "LICENSE", "NOTICE", "ATTRIBUTION.md"):
        shutil.copy2(ABC_LEAN / fname, CONE_DIR / fname)

    manifest_data = json.loads((ABC_LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_rev = "v4.36.0"
    for pkg in manifest_data.get("packages", []):
        if pkg.get("name") == "mathlib":
            mathlib_rev = pkg.get("rev", mathlib_rev)
            break

    top_namespaces = sorted({m.split(".")[0] for m in abc_mods})
    libs_toml = [
        f'[[lean_lib]]\nname = "{ns}"\nsrcDir = "src"\nglobs = ["{ns}.+"]\n'
        for ns in top_namespaces
    ]
    libs_toml.append('[[lean_lib]]\nname = "AuditCheck"\n')

    lakefile_toml = (
        'name = "cone_theorems_abc"\n'
        'defaultTargets = ["Theorems", "AuditCheck"]\n'
        "allowNonModules = true\n\n"
        "[leanOptions]\n"
        "autoImplicit = false\n"
        "maxSynthPendingDepth = 3\n"
        "weak.linter.concreteInstances = false\n\n"
        "[[require]]\n"
        'name = "mathlib"\n'
        'git = "https://github.com/leanprover-community/mathlib4"\n'
        f'rev = "{mathlib_rev}"\n\n'
        + "\n".join(libs_toml)
    )
    (CONE_DIR / "lakefile.toml").write_text(lakefile_toml, encoding="utf-8")

    audit_lines = [
        f"import {TARGET_ROOT_MODULE}",
        "",
        "/-! Standalone `#print axioms` certification for the extracted minimal cone of `Theorems.Abc`. -/",
    ] + [f"#print axioms {d}" for d in CERT_DECLS]
    (CONE_DIR / "AuditCheck.lean").write_text("\n".join(audit_lines) + "\n", encoding="utf-8")

    # Reuse pinned Mathlib v4.36.0 .lake/packages cache by clean copy (never mutate source!)
    cache_used = None
    dst_pkgs = CONE_DIR / ".lake/packages"
    if not dst_pkgs.exists():
        for cand in CACHE_CANDIDATES:
            if (cand / "mathlib").is_dir():
                (CONE_DIR / ".lake").mkdir(parents=True, exist_ok=True)
                print(f"[cache] Copying pinned Mathlib v4.36.0 packages from {cand} ...", flush=True)
                t0 = time.perf_counter()
                shutil.copytree(cand, dst_pkgs, symlinks=True)
                dt = round(time.perf_counter() - t0, 2)
                cache_used = {"source": str(cand), "mode": "copytree_ro_source", "copy_elapsed_s": dt}
                print(f"[cache] Copied .lake/packages in {dt}s", flush=True)
                break
    else:
        cache_used = {"source": str(dst_pkgs), "mode": "already_present", "copy_elapsed_s": 0.0}

    abc_nonempty_loc = sum(locs[m] for m in abc_mods)
    abc_noncomment_loc = sum(noncomment_locs[m] for m in abc_mods)
    abc_raw_lines = sum(raw_lines[m] for m in abc_mods)
    cone_manifest = {
        "package": "cone_theorems_abc",
        "generated_utc": utc_now(),
        "upstream_repo": "lsernau/abc-lean",
        "upstream_commit": EXPECTED_UPSTREAM_COMMIT,
        "upstream_license": "Apache-2.0",
        "lean_toolchain": (CONE_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "mathlib_rev": mathlib_rev,
        "root_modules": [TARGET_ROOT_MODULE],
        "certified_declarations": CERT_DECLS,
        "full_abc_lean_files": full_file_count,
        "full_abc_lean_nonempty_loc": full_nonempty_loc,
        "full_abc_lean_nonempty_noncomment_loc": full_noncomment_loc,
        "cone_files": len(abc_mods),
        "cone_nonempty_loc": abc_nonempty_loc,
        "cone_nonempty_noncomment_loc": abc_noncomment_loc,
        "cone_total_lines": abc_raw_lines,
        "loc_metric_notes": {
            "nonempty_loc": "PBOM v1.1.0 canonical count: all non-blank lines (ln.strip() != '').",
            "nonempty_noncomment_loc": "DAG scanner count: non-blank lines not starting with '--'.",
            "total_lines": "Total physical lines including blank lines.",
        },
        "pruned_files_vs_abc_lean": full_file_count - len(abc_mods),
        "pruned_pct_vs_abc_lean": round(100.0 * (full_file_count - len(abc_mods)) / full_file_count, 2),
        "share_of_abc_lean_loc_pct": round(100.0 * abc_nonempty_loc / full_nonempty_loc, 2),
        "share_of_abc_lean_noncomment_loc_pct": round(
            100.0 * abc_noncomment_loc / full_noncomment_loc, 2
        ),
        "max_dag_depth": abc_depth,
        "top_namespaces": top_namespaces,
        "namespace_breakdown": namespace_breakdown(abc_mods, locs, noncomment_locs),
        "statement_audit": {
            "theorems_abc_statement_uses_only_mathlib": True,
            "src_definitions_referenced_in_statement_types": 0,
            "src_definitions_files_in_internal_proof_closure": defs_in_abc,
            "mathlib_statement_symbols": [
                "UniqueFactorizationMonoid.radical",
                "Nat.Coprime",
                "IsCoprime",
                "Real.exp",
                "Real.rpow",
                "Set.Finite",
            ],
        },
        "mathlib_cache": cache_used,
    }
    (CONE_DIR / "CONE_MANIFEST.json").write_text(
        json.dumps(cone_manifest, indent=2) + "\n", encoding="utf-8"
    )

    # Read-only Step 7 Riemann delta map
    riemann_delta = {
        "generated_utc": utc_now(),
        "upstream_commit": EXPECTED_UPSTREAM_COMMIT,
        "cones": {
            "Theorems.Abc": {
                "files": len(abc_mods),
                "nonempty_loc": abc_nonempty_loc,
                "nonempty_noncomment_loc": abc_noncomment_loc,
                "max_dag_depth": abc_depth,
                "breakdown": namespace_breakdown(abc_mods, locs, noncomment_locs),
            },
            "Theorems.Riemann": {
                "files": len(riemann_mods),
                "nonempty_loc": sum(locs[m] for m in riemann_mods),
                "nonempty_noncomment_loc": sum(noncomment_locs[m] for m in riemann_mods),
                "max_dag_depth": riemann_depth,
                "breakdown": namespace_breakdown(riemann_mods, locs, noncomment_locs),
            },
            "New.Zeta.CastelnuovoSeveri": {
                "files": len(cs_mods),
                "nonempty_loc": sum(locs[m] for m in cs_mods),
                "nonempty_noncomment_loc": sum(noncomment_locs[m] for m in cs_mods),
                "max_dag_depth": cs_depth,
            },
            "New.Zeta.RiemannHypothesis.Main": {
                "files": len(rh_main_mods),
                "nonempty_loc": sum(locs[m] for m in rh_main_mods),
                "nonempty_noncomment_loc": sum(noncomment_locs[m] for m in rh_main_mods),
                "max_dag_depth": rh_main_depth,
            },
            "New.WittVanishing.Main": {
                "files": len(witt_mods),
                "nonempty_loc": sum(locs[m] for m in witt_mods),
                "nonempty_noncomment_loc": sum(noncomment_locs[m] for m in witt_mods),
                "max_dag_depth": witt_depth,
            },
            "New.Lift.FullNorm.Main": {
                "files": len(lift_mods),
                "nonempty_loc": sum(locs[m] for m in lift_mods),
                "nonempty_noncomment_loc": sum(noncomment_locs[m] for m in lift_mods),
                "max_dag_depth": lift_depth,
            },
            "New.Model.Adelic.Main": {
                "files": len(adelic_mods),
                "nonempty_loc": sum(locs[m] for m in adelic_mods),
                "nonempty_noncomment_loc": sum(noncomment_locs[m] for m in adelic_mods),
                "max_dag_depth": adelic_depth,
            },
        },
        "abc_vs_riemann_comparison": {
            "shared_core_files": len(shared_mods),
            "shared_core_nonempty_loc": sum(locs[m] for m in shared_mods),
            "shared_core_nonempty_noncomment_loc": sum(noncomment_locs[m] for m in shared_mods),
            "shared_core_breakdown": namespace_breakdown(shared_mods, locs, noncomment_locs),
            "abc_only_files": len(abc_only_mods),
            "abc_only_nonempty_loc": sum(locs[m] for m in abc_only_mods),
            "abc_only_nonempty_noncomment_loc": sum(noncomment_locs[m] for m in abc_only_mods),
            "abc_only_breakdown": namespace_breakdown(abc_only_mods, locs, noncomment_locs),
            "riemann_only_files": len(riemann_only_mods),
            "riemann_only_nonempty_loc": sum(locs[m] for m in riemann_only_mods),
            "riemann_only_nonempty_noncomment_loc": sum(noncomment_locs[m] for m in riemann_only_mods),
            "riemann_only_breakdown": namespace_breakdown(riemann_only_mods, locs, noncomment_locs),
            "riemann_only_modules": riemann_only_mods,
            "step7_cs_to_rh_main_delta_files": len(cs_to_rh_delta),
            "step7_cs_to_rh_main_delta_loc": sum(locs[m] for m in cs_to_rh_delta),
            "step7_cs_to_rh_main_delta_noncomment_loc": sum(
                noncomment_locs[m] for m in cs_to_rh_delta
            ),
            "step7_cs_to_rh_main_delta_modules": cs_to_rh_delta,
            "step7_rh_main_to_theorems_riemann_delta_files": len(rh_main_to_theorems_delta),
            "step7_rh_main_to_theorems_riemann_delta_loc": sum(
                locs[m] for m in rh_main_to_theorems_delta
            ),
            "step7_rh_main_to_theorems_riemann_delta_noncomment_loc": sum(
                noncomment_locs[m] for m in rh_main_to_theorems_delta
            ),
            "step7_rh_main_to_theorems_riemann_delta_modules": rh_main_to_theorems_delta,
            "shared_pct_of_riemann_files": round(100.0 * len(shared_mods) / len(riemann_mods), 2),
            "shared_pct_of_abc_files": round(100.0 * len(shared_mods) / len(abc_mods), 2),
        },
    }
    (OUT_DIR / "riemann_step7_delta.json").write_text(
        json.dumps(riemann_delta, indent=2) + "\n", encoding="utf-8"
    )

    # Generate 8-Pillar + Step 7 Anchor Ledger programmatically from external/abc-lean/src
    anchors = [
        extract_declaration_anchor(src_root, spec, abc_set, riemann_set)
        for spec in ANCHOR_SPECS
    ]
    ledger = {
        "ledger_version": "1.0.0",
        "generated_utc": utc_now(),
        "upstream_repo": "lsernau/abc-lean",
        "upstream_commit": EXPECTED_UPSTREAM_COMMIT,
        "upstream_license": "Apache-2.0",
        "lean_toolchain": (CONE_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "cone_summary": {
            "theorems_abc_files": len(abc_mods),
            "theorems_abc_nonempty_loc_pbom": abc_nonempty_loc,
            "theorems_abc_nonempty_noncomment_loc": abc_noncomment_loc,
            "theorems_abc_total_lines": abc_raw_lines,
            "theorems_abc_max_dag_depth": abc_depth,
            "theorems_riemann_files": len(riemann_mods),
            "theorems_riemann_nonempty_loc_pbom": sum(locs[m] for m in riemann_mods),
            "theorems_riemann_nonempty_noncomment_loc": sum(noncomment_locs[m] for m in riemann_mods),
            "shared_pillars_1_to_6_files": len(shared_mods),
            "shared_pillars_1_to_6_nonempty_loc_pbom": sum(locs[m] for m in shared_mods),
            "shared_pillars_1_to_6_nonempty_noncomment_loc": sum(noncomment_locs[m] for m in shared_mods),
            "full_abc_lean_files": full_file_count,
            "full_abc_lean_nonempty_loc_pbom": full_nonempty_loc,
            "full_abc_lean_nonempty_noncomment_loc": full_noncomment_loc,
        },
        "explicit_constants": build_explicit_constants_ledger(),
        "anchor_count": len(anchors),
        "anchors": anchors,
    }
    (OUT_DIR / "ABC_8PILLAR_ANCHOR_LEDGER.json").write_text(
        json.dumps(ledger, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )

    print(
        f"[extract] DONE: Theorems.Abc cone = {len(abc_mods)} files / "
        f"{abc_nonempty_loc:,} PBOM nonempty LOC ({abc_noncomment_loc:,} non-`--` LOC, "
        f"{abc_raw_lines:,} total lines, depth={abc_depth}); "
        f"shared with Theorems.Riemann = {len(shared_mods)} files; "
        f"verified {len(anchors)} line anchors.",
        flush=True,
    )
    return {"cone_manifest": cone_manifest, "riemann_delta": riemann_delta, "anchor_count": len(anchors)}


def run_timed_cmd(cmd: list[str], cwd: Path, env: dict[str, str], timeout_s: int = 3600) -> dict:
    wrapped = ["/usr/bin/time", "-v"] + cmd
    t0 = time.perf_counter()
    p = subprocess.run(
        wrapped,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    dt = round(time.perf_counter() - t0, 2)
    rss_kb = None
    m = RSS_KB_RE.search(p.stderr)
    if m:
        rss_kb = int(m.group(1))
    # Strip `/usr/bin/time -v` footer from stderr tail for readability
    stderr_lines = [ln for ln in p.stderr.splitlines() if not ln.startswith("\t")]
    return {
        "cmd": " ".join(cmd),
        "rc": p.returncode,
        "status": "PASS" if p.returncode == 0 else "FAIL",
        "elapsed_s": dt,
        "peak_rss_kb": rss_kb,
        "peak_rss_mib": round(rss_kb / 1024.0, 2) if rss_kb is not None else None,
        "stdout": p.stdout.strip(),
        "stdout_tail": "\n".join(p.stdout.strip().splitlines()[-12:]),
        "stderr_tail": "\n".join(stderr_lines[-12:]),
    }


def make_lean_env(threads: int | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{TOOLCHAIN_DIR}/bin:{Path.home()}/.elan/bin:{env.get('PATH', '')}"
    env["CUDA_VISIBLE_DEVICES"] = ""
    if threads is not None:
        env["LEAN_NUM_THREADS"] = str(threads)
    return env


def phase_build(threads: int = 10) -> dict:
    if not (CONE_DIR / "lakefile.toml").is_file():
        raise RuntimeError("cone_theorems_abc not extracted yet; run --phase extract first")
    env = make_lean_env(threads=threads)
    cmd = [
        "systemd-inhibit",
        "--what=idle:sleep:handle-lid-switch",
        "--why=ABC-Cone-Build",
        "lake",
        "build",
        "Theorems.Abc",
        "AuditCheck",
    ]
    print(f"[build] Running with LEAN_NUM_THREADS={threads}: {' '.join(cmd)}", flush=True)
    res = run_timed_cmd(cmd, CONE_DIR, env, timeout_s=7200)
    (OUT_DIR / "lake_build.log").write_text(
        f"=== STDOUT ===\n{res['stdout']}\n\n=== STDERR ===\n{res['stderr_tail']}\n",
        encoding="utf-8",
    )
    metrics = {
        "generated_utc": utc_now(),
        "lean_num_threads": threads,
        "cmd": res["cmd"],
        "rc": res["rc"],
        "status": res["status"],
        "elapsed_s": res["elapsed_s"],
        "peak_rss_kb": res["peak_rss_kb"],
        "peak_rss_mib": res["peak_rss_mib"],
        "stdout_tail": res["stdout_tail"],
        "stderr_tail": res["stderr_tail"],
    }
    (OUT_DIR / "BUILD_METRICS.json").write_text(
        json.dumps(metrics, indent=2) + "\n", encoding="utf-8"
    )
    print(
        f"[build] {res['status']} in {res['elapsed_s']}s (peak RSS: {res['peak_rss_mib']} MiB)",
        flush=True,
    )
    if res["rc"] != 0:
        raise RuntimeError(f"lake build failed (rc={res['rc']}):\n{res['stderr_tail']}")
    return metrics


def parse_print_axioms(stdout_text: str) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for ln in stdout_text.splitlines():
        m = AXIOM_HEADER_RE.match(ln.strip())
        if m:
            decl = m.group(1).strip()
            raw_list = m.group(2).strip()
            axioms = [a.strip() for a in raw_list.split(",") if a.strip()] if raw_list else []
            found[decl] = axioms
    return found


def phase_verify(jobs: int = 8) -> dict:
    EXPORTS_DIR.mkdir(parents=True, exist_ok=True)
    env = make_lean_env(threads=min(jobs, 10))

    # 1. Live `#print axioms` check via Lean 4 kernel
    print("[verify 1/7] Running live `#print axioms` on Theorems.Abc ...", flush=True)
    res_lean = run_timed_cmd(["lake", "env", "lean", "AuditCheck.lean"], CONE_DIR, env, timeout_s=300)
    axioms_map = parse_print_axioms(res_lean["stdout"])
    all_observed_axioms: set[str] = set()
    missing_decls = [d for d in CERT_DECLS if d not in axioms_map]
    for d in CERT_DECLS:
        all_observed_axioms.update(axioms_map.get(d, []))
    forbidden_hit = sorted(all_observed_axioms & FORBIDDEN_AXIOMS)
    nonstandard_hit = sorted(all_observed_axioms - STANDARD_AXIOMS)
    axioms_ok = (
        res_lean["rc"] == 0
        and not missing_decls
        and not forbidden_hit
        and not nonstandard_hit
    )
    print(
        f"  [lean4] {res_lean['status']} ({res_lean['elapsed_s']}s) | axioms={sorted(all_observed_axioms)} | ok={axioms_ok}",
        flush=True,
    )
    if not axioms_ok:
        raise RuntimeError(
            f"Axiom audit failed: rc={res_lean['rc']}, missing={missing_decls}, "
            f"forbidden={forbidden_hit}, nonstandard={nonstandard_hit}"
        )

    # 2. Export target declarations via leanexport -> .ndjson
    export_path = EXPORTS_DIR / "abc_complete.ndjson"
    print(f"[verify 2/7] Exporting {CERT_DECLS} via leanexport ...", flush=True)
    t0 = time.perf_counter()
    p = subprocess.run(
        ["lake", "env", "leanexport", "AuditCheck", "--"] + CERT_DECLS,
        cwd=str(CONE_DIR),
        env=env,
        capture_output=True,
        timeout=600,
        check=False,
    )
    exp_dt = round(time.perf_counter() - t0, 2)
    if p.returncode != 0 or len(p.stdout) == 0:
        raise RuntimeError(
            f"leanexport failed (rc={p.returncode}): {p.stderr.decode('utf-8', errors='replace')[-500:]}"
        )
    export_path.write_bytes(p.stdout)
    exp_sha = hashlib.sha256(p.stdout).hexdigest()
    exp_lines = p.stdout.count(b"\n")
    print(
        f"  [leanexport] {len(p.stdout)/1e6:.2f} MB ({exp_lines:,} lines, {exp_dt}s, sha256={exp_sha[:16]}...)",
        flush=True,
    )

    # Count declaration entries in the NDJSON export (items with top-level decl keys)
    decl_kinds = (
        b'{"axiom":',
        b'{"def":',
        b'{"thm":',
        b'{"opaque":',
        b'{"quot":',
        b'{"inductive":',
        b'{"ctor":',
        b'{"recursor":',
    )
    export_decl_count = sum(
        1 for ln in p.stdout.splitlines() if any(ln.startswith(k) for k in decl_kinds)
    )

    # 3. Independent external checkers on exact same SHA-256 export
    nanoda_cfg = EXPORTS_DIR / "nanoda_abc_complete.json"
    nanoda_cfg.write_text(
        json.dumps(
            {
                "export_file_path": str(export_path),
                "permitted_axioms": sorted(STANDARD_AXIOMS),
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    checker_specs = [
        (
            "leanchecker_default",
            TOOLCHAIN_DIR / "bin/leanchecker",
            [str(TOOLCHAIN_DIR / "bin/leanchecker"), "--from-export", str(export_path)],
            "lean4-cpp-export",
        ),
        (
            "leanchecker_paranoid",
            TOOLCHAIN_DIR / "bin/leanchecker-paranoid",
            [str(TOOLCHAIN_DIR / "bin/leanchecker-paranoid"), "--from-export", str(export_path)],
            "lean4-cpp-paranoid",
        ),
        (
            "nanoda_rust",
            TOOLCHAIN_DIR / "bin/nanoda_bin",
            [str(TOOLCHAIN_DIR / "bin/nanoda_bin"), str(nanoda_cfg)],
            "rust-nanoda",
        ),
        (
            "con_leche_verified",
            TOOLCHAIN_DIR / "bin/con-leche",
            [str(TOOLCHAIN_DIR / "bin/con-leche"), "--verified", f"--jobs={jobs}", str(export_path)],
            "formally-verified-con-leche",
        ),
        (
            "con_ron_verified",
            TOOLCHAIN_DIR / "bin/con-ron",
            [str(TOOLCHAIN_DIR / "bin/con-ron"), "--verified", f"--jobs={jobs}", str(export_path)],
            "formally-verified-con-ron",
        ),
    ]

    checkers_results: dict[str, dict] = {
        "lean4": {
            "checker_family": "lean4-cpp",
            "binary": str(TOOLCHAIN_DIR / "bin/lean"),
            "binary_sha256": sha256_file(TOOLCHAIN_DIR / "bin/lean"),
            "status": "PASS" if axioms_ok else "FAIL",
            "elapsed_s": res_lean["elapsed_s"],
            "peak_rss_mib": res_lean["peak_rss_mib"],
            "axioms_by_declaration": axioms_map,
            "observed_axioms": sorted(all_observed_axioms),
            "standard_axioms_only": axioms_ok,
        }
    }

    for idx, (cname, bin_path, cmd, family) in enumerate(checker_specs, start=3):
        print(f"[verify {idx}/7] Running {cname} ...", flush=True)
        r = run_timed_cmd(cmd, CONE_DIR, env, timeout_s=1800)
        checkers_results[cname] = {
            "checker_family": family,
            "binary": str(bin_path),
            "binary_sha256": sha256_file(bin_path),
            "cmd": r["cmd"],
            "rc": r["rc"],
            "status": r["status"],
            "elapsed_s": r["elapsed_s"],
            "peak_rss_kb": r["peak_rss_kb"],
            "peak_rss_mib": r["peak_rss_mib"],
            "stdout_tail": r["stdout_tail"],
            "stderr_tail": r["stderr_tail"],
        }
        print(
            f"  [{cname:20s}] {r['status']} ({r['elapsed_s']}s, peak RSS: {r['peak_rss_mib']} MiB)",
            flush=True,
        )
        if r["rc"] != 0:
            print(f"    stderr: {r['stderr_tail'][:300]}", flush=True)

    # 4. PBOM v1.1.0 Seal
    print("[verify 7/7] Sealing with PBOM v1.1.0 (`pbom_gen.py --ci-check --in-toto`) ...", flush=True)
    build_metrics = {}
    bm_path = OUT_DIR / "BUILD_METRICS.json"
    if bm_path.is_file():
        build_metrics = json.loads(bm_path.read_text(encoding="utf-8"))
    build_elapsed = build_metrics.get("elapsed_s")

    pbom_out = CONE_DIR / "pbom.json"
    pbom_cmd = [
        sys.executable,
        str(PBOM_GEN),
        str(CONE_DIR),
        "--name",
        "cone_theorems_abc",
        "--version",
        "1.1.0",
        "--roots",
        TARGET_ROOT_MODULE,
        "--decls",
        *CERT_DECLS,
        "--upstream-spdx",
        "Apache-2.0",
        "--upstream-copyright",
        "Anthropic, PBC; Alpöge et al.; Luke Sernau",
        "--checker-status",
        "PASS" if axioms_ok else "FAIL",
        "--checker-family",
        "lean4-cpp",
        "--checker-sha256",
        sha256_file(TOOLCHAIN_DIR / "bin/lean"),
        "--axioms",
        *sorted(all_observed_axioms),
        "--in-toto",
        "--ci-check",
        "--out",
        str(pbom_out),
    ]
    if build_elapsed is not None:
        pbom_cmd.extend(["--elapsed", str(build_elapsed)])

    pbom_run = run_timed_cmd(pbom_cmd, OUT_DIR, env, timeout_s=300)
    if pbom_run["rc"] != 0:
        raise RuntimeError(f"PBOM v1.1.0 seal failed (rc={pbom_run['rc']}):\n{pbom_run['stderr_tail']}")

    pbom_doc = json.loads(pbom_out.read_text(encoding="utf-8"))
    cone_loc = pbom_doc["artifact"]["nonempty_loc"]
    pbom_loc_per_s = round(cone_loc / max(pbom_run["elapsed_s"], 0.001), 1)
    anticheat_dict = pbom_doc["verification"]["static_anticheat"]
    bypass_hits = sum(v for k, v in anticheat_dict.items() if k != "clean" and isinstance(v, int))
    bypass_vectors = sum(1 for k in anticheat_dict if k != "clean")

    # Post-check upstream zero-byte mutation
    upstream_post = check_upstream_git()
    prov_path = OUT_DIR / "UPSTREAM_PROVENANCE.json"
    prov_doc = json.loads(prov_path.read_text(encoding="utf-8")) if prov_path.is_file() else {}
    prov_doc["post_verify"] = upstream_post
    prov_path.write_text(json.dumps(prov_doc, indent=2) + "\n", encoding="utf-8")

    all_passed = all(c["status"] == "PASS" for c in checkers_results.values())
    passed_count = sum(1 for c in checkers_results.values() if c["status"] == "PASS")
    total_checkers = len(checkers_results)

    cert = {
        "certificate_type": "ABC_COMPLETE_MINIMAL_CONE_MULTI_CHECKER_AND_PBOM_V1_1_0",
        "generated_utc": utc_now(),
        "host": {
            "os": platform.platform(),
            "arch": platform.machine(),
            "cpu_count": os.cpu_count(),
            "gpu_vram_used_mib": 0,
        },
        "upstream": {
            "repo": "lsernau/abc-lean",
            "commit": EXPECTED_UPSTREAM_COMMIT,
            "license": "Apache-2.0",
            "pre_extract": prov_doc.get("pre_extract"),
            "post_verify": upstream_post,
        },
        "cone": {
            "package_dir": str(CONE_DIR),
            "root_module": TARGET_ROOT_MODULE,
            "certified_declarations": CERT_DECLS,
            "lean_toolchain": pbom_doc["toolchain"]["version"],
            "source_file_count": pbom_doc["artifact"]["source_file_count"],
            "nonempty_loc": cone_loc,
            "max_dag_depth": pbom_doc["artifact"]["max_dag_depth"],
            "tree_sha256": pbom_doc["artifact"]["tree_sha256"],
        },
        "build": build_metrics,
        "export": {
            "path": str(export_path),
            "bytes": len(p.stdout),
            "lines": exp_lines,
            "declarations_exported": export_decl_count,
            "sha256": exp_sha,
            "elapsed_s": exp_dt,
        },
        "multi_checker": {
            "checkers_passed": f"{passed_count}/{total_checkers}",
            "all_passed": all_passed,
            "axioms_observed": sorted(all_observed_axioms),
            "standard_axioms_only": axioms_ok,
            "checkers": checkers_results,
        },
        "pbom_v1_1_0": {
            "pbom_path": str(pbom_out),
            "pbom_sha256": sha256_file(pbom_out),
            "spec_version": pbom_doc["pbom_spec_version"],
            "in_toto_predicate_type": pbom_doc["in_toto_predicate_type"],
            "tree_sha256": pbom_doc["artifact"]["tree_sha256"],
            "anticheat_bypass_hits": f"{bypass_hits}/{bypass_vectors}",
            "anticheat_clean": anticheat_dict["clean"],
            "vacuity_status": pbom_doc["verification"]["semantic_non_vacuity"]["statement_audit_status"],
            "elapsed_s": pbom_run["elapsed_s"],
            "throughput_loc_per_s": pbom_loc_per_s,
            "peak_rss_mib": pbom_run["peak_rss_mib"],
        },
    }

    cert_path = OUT_DIR / "ABC_COMPLETE_VERIFICATION_CERT.json"
    cert_path.write_text(json.dumps(cert, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Generate SHA256SUMS.txt (relative to OUT_DIR so `cd abc_complete_cone && sha256sum -c SHA256SUMS.txt` works!)
    sum_files: list[Path] = []
    for top_name in (
        "extract_and_verify_abc_complete.py",
        "UPSTREAM_PROVENANCE.json",
        "riemann_step7_delta.json",
        "ABC_8PILLAR_ANCHOR_LEDGER.json",
        "BUILD_METRICS.json",
        "ABC_COMPLETE_VERIFICATION_CERT.json",
        "cone_theorems_abc/lakefile.toml",
        "cone_theorems_abc/lean-toolchain",
        "cone_theorems_abc/lake-manifest.json",
        "cone_theorems_abc/LICENSE",
        "cone_theorems_abc/NOTICE",
        "cone_theorems_abc/ATTRIBUTION.md",
        "cone_theorems_abc/AuditCheck.lean",
        "cone_theorems_abc/CONE_MANIFEST.json",
        "cone_theorems_abc/pbom.json",
    ):
        cand = OUT_DIR / top_name
        if cand.is_file():
            sum_files.append(cand)
    sum_files.extend(sorted((CONE_DIR / "src").rglob("*.lean")))

    sum_lines = [
        f"{sha256_file(fp)}  {fp.relative_to(OUT_DIR).as_posix()}"
        for fp in sum_files
    ]
    sums_path = OUT_DIR / "SHA256SUMS.txt"
    sums_path.write_text("\n".join(sum_lines) + "\n", encoding="utf-8")

    # Verify SHA256SUMS.txt immediately
    chk = subprocess.run(
        ["sha256sum", "-c", "--quiet", "SHA256SUMS.txt"],
        cwd=str(OUT_DIR),
        capture_output=True,
        text=True,
        check=False,
    )
    if chk.returncode != 0:
        raise RuntimeError(f"sha256sum -c failed:\n{chk.stderr}")

    print(
        f"[verify] COMPLETE: {passed_count}/{total_checkers} checkers PASS | "
        f"PBOM v1.1.0 tree_sha256={pbom_doc['artifact']['tree_sha256'][:16]}... "
        f"({bypass_hits}/{bypass_vectors} bypass hits, {pbom_loc_per_s:,.1f} LOC/s, "
        f"{pbom_run['peak_rss_mib']} MiB RSS) | SHA256SUMS ({len(sum_lines)} entries) OK",
        flush=True,
    )
    return cert


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Extract, build, multi-checker verify, and PBOM-seal the minimal Theorems.Abc cone."
    )
    ap.add_argument(
        "--phase",
        choices=["extract", "build", "verify", "all"],
        default="all",
        help="Pipeline phase to run.",
    )
    ap.add_argument(
        "--threads",
        type=int,
        default=10,
        help="LEAN_NUM_THREADS cap for lake build (default: 10 of 24 cores).",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=8,
        help="Worker threads for parallel external checkers (con-leche, con-ron).",
    )
    args = ap.parse_args()

    if args.phase in ("extract", "all"):
        phase_extract()
    if args.phase in ("build", "all"):
        phase_build(threads=args.threads)
    if args.phase in ("verify", "all"):
        phase_verify(jobs=args.jobs)


if __name__ == "__main__":
    main()
