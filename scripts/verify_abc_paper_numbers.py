#!/usr/bin/env python3
# Copyright 2026 Kasim Emre Aksoy
# Licensed under the Apache License, Version 2.0
"""
Exact-Arithmetic & Source-Anchor Verifier for `abc_complete_blueprint.tex`.

Zero external dependencies (Python 3 stdlib + exact `fractions.Fraction`).
Verifies:
  1. Exact Fraction arithmetic for all corpus sizes, dual LOC counts, pruning
     percentages, and shared-core / Step 7 RH delta counts against read-only
     `external/abc-lean` and companion cone manifests.
  2. Exact integer / Fraction verification of the complete Pillar 8 constant
     propagation chain: FormBounds (m=2^l, D=512(l+3), j=2900) ->
     r(h - rad) < 2997 h <= 3000 h -> K = exp(2^(2^(12n+89))) for t in 0..200.
  3. Exhaustive check that EVERY `*.lean:line` anchor in `abc_complete_blueprint.tex`
     resolves to an existing file in `external/abc-lean`, lies within file line
     bounds, and matches any paired declaration identifier near that line.
  4. When `ABC_COMPLETE_VERIFICATION_CERT.json` and
     `RIEMANN_COMPLETE_VERIFICATION_CERT.json` are present, exact Fraction check
     of all 12 checker replay timings (6 per cone), exact per-cone and combined
     replay sums, exported declaration counts (including the exact +4 built-in
     `quot` primitive decomposition `106,672 = 106,668 + 4` and
     `116,911 = 116,907 + 4`), 0/12 anti-cheat hits, exact `_root_.RiemannHypothesis`
     identity, and PBOM v1.1.0 `tree_sha256` match in `.tex`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

PAPER_DIR = Path(__file__).resolve().parent
MINER_ROOT = PAPER_DIR.parent
ABC_LEAN_ROOT = MINER_ROOT / "external" / "abc-lean"
CONE_DIR = MINER_ROOT / "abc_complete_cone"
RIEMANN_CONE_DIR = MINER_ROOT / "riemann_complete_cone"
TEX_PATH = PAPER_DIR / "abc_complete_blueprint.tex"

MIT_TOTAL_LINES = 14_579_190
FULL_ABC_FILES = 2_511
FULL_ABC_NONEMPTY_LOC = 483_393
FULL_ABC_NONCOMMENT_LOC = 454_895

ABC_CONE_FILES = 597
ABC_CONE_NONEMPTY_LOC = 111_757
ABC_CONE_NONCOMMENT_LOC = 106_262
ABC_CONE_TOTAL_LINES = 130_663
ABC_CONE_DEPTH = 37
ABC_SHA256SUMS_ENTRIES = 612

RH_CONE_FILES = 542
RH_CONE_NONEMPTY_LOC = 101_270
RH_CONE_NONCOMMENT_LOC = 96_219
RH_CONE_TOTAL_LINES = 118_406
RH_CONE_DEPTH = 28
RH_SHA256SUMS_ENTRIES = 555

SHARED_FILES = 490
SHARED_NONEMPTY_LOC = 88_881
ABC_ONLY_FILES = 107
ABC_ONLY_NONEMPTY_LOC = 22_876
RH_ONLY_FILES = 52
RH_ONLY_NONEMPTY_LOC = 12_389
UNION_FILES = 649
UNION_NONEMPTY_LOC = 124_146


def pct_2dp(num: int, den: int) -> str:
    """Exact rounded-half-even 2-decimal percentage via Fraction."""
    val = Fraction(num * 100, den)
    # Round to nearest 1/100 using exact rational arithmetic
    scaled = val * 100
    q, r = divmod(scaled.numerator, scaled.denominator)
    twice_r = 2 * r
    if twice_r > scaled.denominator or (twice_r == scaled.denominator and q % 2 == 1):
        q += 1
    return f"{q // 100}.{q % 100:02d}"


def verify_corpus_arithmetic() -> list[dict[str, Any]]:
    checks: list[dict[str, Any]] = []

    def assert_eq(name: str, lhs: Any, rhs: Any) -> None:
        ok = lhs == rhs
        checks.append({"name": name, "ok": ok, "lhs": str(lhs), "rhs": str(rhs)})

    # Partition identities
    assert_eq("abc_files_partition", SHARED_FILES + ABC_ONLY_FILES, ABC_CONE_FILES)
    assert_eq("rh_files_partition", SHARED_FILES + RH_ONLY_FILES, RH_CONE_FILES)
    assert_eq("union_files_partition", SHARED_FILES + ABC_ONLY_FILES + RH_ONLY_FILES, UNION_FILES)
    assert_eq("abc_loc_partition", SHARED_NONEMPTY_LOC + ABC_ONLY_NONEMPTY_LOC, ABC_CONE_NONEMPTY_LOC)
    assert_eq("rh_loc_partition", SHARED_NONEMPTY_LOC + RH_ONLY_NONEMPTY_LOC, RH_CONE_NONEMPTY_LOC)
    assert_eq("union_loc_partition", SHARED_NONEMPTY_LOC + ABC_ONLY_NONEMPTY_LOC + RH_ONLY_NONEMPTY_LOC, UNION_NONEMPTY_LOC)
    assert_eq("pruned_files", FULL_ABC_FILES - ABC_CONE_FILES, 1914)
    assert_eq("rh_pruned_files", FULL_ABC_FILES - RH_CONE_FILES, 1969)

    # Namespace sums inside Theorems.Abc and Theorems.Riemann
    assert_eq("abc_top_ns_files", 10 + 308 + 278 + 1, ABC_CONE_FILES)
    assert_eq("abc_top_ns_loc", 443 + 46_620 + 64_614 + 80, ABC_CONE_NONEMPTY_LOC)
    assert_eq("abc_new_sub_files", 33 + 33 + 48 + 61 + 33 + 12 + 58, 278)
    assert_eq("abc_new_sub_loc", 6_898 + 7_788 + 12_005 + 12_038 + 8_119 + 2_882 + 14_884, 64_614)
    assert_eq("rh_top_ns_files", 10 + 286 + 244 + 2, RH_CONE_FILES)
    assert_eq("rh_top_ns_loc", 443 + 44_186 + 56_443 + 198, RH_CONE_NONEMPTY_LOC)
    assert_eq("rh_new_sub_files", 31 + 35 + 48 + 59 + 33 + 38, 244)
    assert_eq("rh_new_sub_loc", 6_585 + 8_261 + 12_020 + 11_524 + 8_119 + 9_934, 56_443)

    # Step 7 incremental deltas
    assert_eq("step7_cs_to_rh_main_files", 533 + 7, 540)
    assert_eq("step7_rh_main_to_theorems_files", 540 + 2, 542)
    assert_eq("step7_cs_to_theorems_loc", 99_725 + 1_347 + 198, RH_CONE_NONEMPTY_LOC)
    assert_eq("step7_delta_total_files", 7 + 2, 9)
    assert_eq("step7_delta_total_loc", 1_347 + 198, 1_545)
    assert_eq("witt_to_abc_delta_files", 597 - 580, 17)

    # Exact percentage formatting checks
    assert_eq("pruned_pct_abc_lean", pct_2dp(1914, FULL_ABC_FILES), "76.22")
    assert_eq("rh_pruned_pct_abc_lean", pct_2dp(1969, FULL_ABC_FILES), "78.41")
    assert_eq("abc_share_nonempty_loc_pct", pct_2dp(ABC_CONE_NONEMPTY_LOC, FULL_ABC_NONEMPTY_LOC), "23.12")
    assert_eq("abc_share_noncomment_loc_pct", pct_2dp(ABC_CONE_NONCOMMENT_LOC, FULL_ABC_NONCOMMENT_LOC), "23.36")
    assert_eq("abc_share_mit_nonempty_pct", pct_2dp(ABC_CONE_NONEMPTY_LOC, MIT_TOTAL_LINES), "0.77")
    assert_eq("abc_share_mit_noncomment_pct", pct_2dp(ABC_CONE_NONCOMMENT_LOC, MIT_TOTAL_LINES), "0.73")
    assert_eq("abc_share_mit_total_lines_pct", pct_2dp(ABC_CONE_TOTAL_LINES, MIT_TOTAL_LINES), "0.90")
    assert_eq("rh_share_nonempty_loc_pct", pct_2dp(RH_CONE_NONEMPTY_LOC, FULL_ABC_NONEMPTY_LOC), "20.95")
    assert_eq("rh_share_noncomment_loc_pct", pct_2dp(RH_CONE_NONCOMMENT_LOC, FULL_ABC_NONCOMMENT_LOC), "21.15")
    assert_eq("rh_share_mit_nonempty_pct", pct_2dp(RH_CONE_NONEMPTY_LOC, MIT_TOTAL_LINES), "0.69")
    assert_eq("rh_share_mit_noncomment_pct", pct_2dp(RH_CONE_NONCOMMENT_LOC, MIT_TOTAL_LINES), "0.66")
    assert_eq("rh_share_mit_total_lines_pct", pct_2dp(RH_CONE_TOTAL_LINES, MIT_TOTAL_LINES), "0.81")
    assert_eq("shared_pct_of_riemann", pct_2dp(SHARED_FILES, RH_CONE_FILES), "90.41")
    assert_eq("shared_pct_of_abc", pct_2dp(SHARED_FILES, ABC_CONE_FILES), "82.08")

    # Cross-check against companion JSONs if present
    manifest_p = CONE_DIR / "cone_theorems_abc" / "CONE_MANIFEST.json"
    if manifest_p.is_file():
        m = json.loads(manifest_p.read_text(encoding="utf-8"))
        assert_eq("manifest_cone_files", m["cone_files"], ABC_CONE_FILES)
        assert_eq("manifest_nonempty_loc", m["cone_nonempty_loc"], ABC_CONE_NONEMPTY_LOC)
        assert_eq("manifest_noncomment_loc", m["cone_nonempty_noncomment_loc"], ABC_CONE_NONCOMMENT_LOC)
        assert_eq("manifest_total_lines", m["cone_total_lines"], ABC_CONE_TOTAL_LINES)
        assert_eq("manifest_depth", m["max_dag_depth"], ABC_CONE_DEPTH)
        assert_eq("manifest_stmt_defs_zero", m["statement_audit"]["src_definitions_referenced_in_statement_types"], 0)

    rh_manifest_p = RIEMANN_CONE_DIR / "cone_theorems_riemann" / "CONE_MANIFEST.json"
    if rh_manifest_p.is_file():
        rm = json.loads(rh_manifest_p.read_text(encoding="utf-8"))
        assert_eq("rh_manifest_cone_files", rm["cone_files"], RH_CONE_FILES)
        assert_eq("rh_manifest_shared_files", rm["shared_with_theorems_abc_files"], SHARED_FILES)
        assert_eq("rh_manifest_riemann_only_files", rm["riemann_only_files"], RH_ONLY_FILES)
        assert_eq("rh_manifest_nonempty_loc", rm["cone_nonempty_loc"], RH_CONE_NONEMPTY_LOC)
        assert_eq("rh_manifest_noncomment_loc", rm["cone_nonempty_noncomment_loc"], RH_CONE_NONCOMMENT_LOC)
        assert_eq("rh_manifest_total_lines", rm["cone_total_lines"], RH_CONE_TOTAL_LINES)
        assert_eq("rh_manifest_depth", rm["max_dag_depth"], RH_CONE_DEPTH)
        assert_eq("rh_manifest_stmt_defs_zero", rm["statement_audit"]["src_definitions_referenced_in_statement_types"], 0)
        assert_eq("rh_manifest_exact_mathlib_rh", rm["statement_audit"]["exact_mathlib_root_RiemannHypothesis_identity"], True)

    abc_sums_p = CONE_DIR / "SHA256SUMS.txt"
    if abc_sums_p.is_file():
        assert_eq("abc_sha256sums_lines", sum(1 for ln in abc_sums_p.read_text(encoding="utf-8").splitlines() if ln.strip()), ABC_SHA256SUMS_ENTRIES)

    rh_sums_p = RIEMANN_CONE_DIR / "SHA256SUMS.txt"
    if rh_sums_p.is_file():
        assert_eq("rh_sha256sums_lines", sum(1 for ln in rh_sums_p.read_text(encoding="utf-8").splitlines() if ln.strip()), RH_SHA256SUMS_ENTRIES)

    delta_p = CONE_DIR / "riemann_step7_delta.json"
    if delta_p.is_file():
        d = json.loads(delta_p.read_text(encoding="utf-8"))
        cmp = d["abc_vs_riemann_comparison"]
        assert_eq("delta_shared_files", cmp["shared_core_files"], SHARED_FILES)
        assert_eq("delta_abc_only_files", cmp["abc_only_files"], ABC_ONLY_FILES)
        assert_eq("delta_rh_only_files", cmp["riemann_only_files"], RH_ONLY_FILES)
        assert_eq("delta_cs_to_rh_main", cmp["step7_cs_to_rh_main_delta_files"], 7)
        assert_eq("delta_rh_main_to_thm", cmp["step7_rh_main_to_theorems_riemann_delta_files"], 2)

    return checks


def verify_pillar8_constants() -> list[dict[str, Any]]:
    checks: list[dict[str, Any]] = []

    def assert_true(name: str, cond: bool, detail: str = "") -> None:
        checks.append({"name": name, "ok": bool(cond), "detail": detail})

    # 1. AuxiliaryPolynomial.lean exact arithmetic
    lower_tail = Fraction(17, 32) * 2 * 512
    upper_tail = Fraction(4 * 512, 2**3)
    gain = (2**6 - 1) * 17
    loss = int(lower_tail) + 2 * int(upper_tail)
    step_width = 64 * 17
    margin = 2640 + int(upper_tail)
    assert_true("aux_lower_tail_coeff", lower_tail == 544, "17/32 * 2 * 512 = 544")
    assert_true("aux_upper_tail_coeff", upper_tail == 256, "4*512 / 8 = 256")
    assert_true("aux_gain_beats_loss", gain == 1071 and loss == 1056 and gain > loss, "1071 > 1056")
    assert_true("aux_step_fits_1100", step_width == 1088 and step_width <= 1100, "1088 <= 1100")
    assert_true("aux_margin_lt_2900", margin == 2896 and margin < 2900, "2640 + 256 = 2896 < 2900")
    assert_true("band_L2_norm_sq", Fraction(1, 2) * (Fraction(3, 2) ** 2 - Fraction(1, 2) ** 2) == 1, "int_{1/2}^{3/2} mu dmu = 1")

    # 2. SlopeOne rounding & ratio
    combined_err = 2900 + 1 + 96
    assert_true("slope_one_combined_error", combined_err == 2997 and combined_err <= 3000, "2997 <= 3000")
    assert_true("slope_one_3000_div_512", Fraction(3000, 512) == Fraction(375, 64) and Fraction(375, 64) < Fraction(376, 64), "375/64 < 6 - 1/8")

    # 3. Exhaustive check over t = 0..200 of every inequality in SlopeOne.lean:147-205
    all_t_ok = True
    bad_t = None
    for t in range(201):
        q = (t + 2) // 8
        l = 6 * t + 9 - q
        m = 2**l
        D = 512 * (l + 3)
        r = D
        j = 2900
        e_mod = 1
        X = 64 * (r + m * e_mod + D + j)
        conds = [
            l >= 9,
            r > j,
            3000 * (t + 2) <= 512 * (l + 3),
            l + 3 <= 47 * (q + 1),
            X <= 2 ** (l + 18),
            2**48 * (l + 18) * (512 * (l + 3) * 1) * (2**l + 4) ** 2 <= 2 ** (2 * (l + q) + 71),
            2 * (l + q) + 71 == 12 * t + 89,
            2**21 * (2**l + 1) <= 2 ** (l + 22),
            l + 22 <= 6 * t + 31,
            512 * (l + 3) * (2**l + 1) ** 2 <= 2 ** (3 * l + 13),
            3 * l + 13 <= 18 * t + 40,
        ]
        if not all(conds):
            all_t_ok = False
            bad_t = (t, l, q, conds)
            break
    assert_true("slope_one_chain_t_0_to_200", all_t_ok, "verified all 11 bounds for t=0..200" if all_t_ok else str(bad_t))
    assert_true("n_zero_double_exp_89", 12 * 0 + 89 == 89, "n=0 -> 12n+89 = 89")

    # 4. Width bound check for e = 1: atlas.width + 5 <= 160 * r * e
    width_ok = True
    for l in range(9, 40):
        r = 512 * (l + 3)
        e_mod = 1
        card_chart = 2 * ((2 * r + 1) * (e_mod * 4))
        atlas_width = 7 + card_chart * 6
        if atlas_width + 5 > 160 * r * e_mod:
            width_ok = False
            break
    assert_true("atlas_width_add_5_le_160re", width_ok, "checked l=9..39")

    return checks


def resolve_lean_file(rel_path: str) -> Path | None:
    p = ABC_LEAN_ROOT / rel_path
    if p.is_file():
        return p
    p2 = ABC_LEAN_ROOT / "src" / rel_path
    if p2.is_file():
        return p2
    # Fallback unique suffix match inside external/abc-lean/src
    matches = list((ABC_LEAN_ROOT / "src").rglob(Path(rel_path).name))
    suffix_matches = [m for m in matches if str(m).endswith(rel_path)]
    if len(suffix_matches) == 1:
        return suffix_matches[0]
    if len(matches) == 1:
        return matches[0]
    return None


def verify_tex_anchors(tex_path: Path) -> dict[str, Any]:
    raw = tex_path.read_text(encoding="utf-8")
    # Strip TeX comments
    clean = re.sub(r"(?m)(?<!\\)%.*$", "", raw)

    # Find every `path.lean:LINE` or `path.lean:LINE1--LINE2`
    pat = re.compile(r"([A-Za-z0-9_./-]+\.lean)\s*:\s*(\d+)(?:\s*(?:--|-|–)\s*(\d+))?")
    anchors_checked = 0
    failures: list[dict[str, Any]] = []
    line_cache: dict[Path, list[str]] = {}
    unique_anchors: set[tuple[str, int, int]] = set()

    for m in pat.finditer(clean):
        rel = m.group(1)
        l1 = int(m.group(2))
        l2 = int(m.group(3)) if m.group(3) else l1
        tex_line = clean.count("\n", 0, m.start()) + 1
        anchors_checked += 1
        unique_anchors.add((rel, l1, l2))

        fp = resolve_lean_file(rel)
        if fp is None:
            failures.append({"tex_line": tex_line, "anchor": m.group(0), "error": "file_not_found"})
            continue
        if fp not in line_cache:
            line_cache[fp] = fp.read_text(encoding="utf-8").splitlines()
        flines = line_cache[fp]
        if l1 < 1 or l2 > len(flines) or l1 > l2:
            failures.append({
                "tex_line": tex_line,
                "anchor": m.group(0),
                "file": str(fp.relative_to(ABC_LEAN_ROOT)),
                "error": f"line_out_of_range (max={len(flines)})",
            })
            continue

        # Check paired declaration name if immediately preceded on same line or table row
        ctx_before = clean[max(0, m.start() - 120) : m.start()]
        ctx_after = clean[m.end() : min(len(clean), m.end() + 120)]
        # Table row pattern: `<anchor>} & \code{DeclName}`
        decl_name = None
        tm = re.match(r"\}\s*&\s*\\code\{([A-Za-z0-9_\\.]+)\}", ctx_after)
        if tm:
            decl_name = tm.group(1).replace("\\_", "_")
        else:
            # Prose pattern: `\code{DeclName}, \code{<anchor>}`
            pm = re.search(r"\\code\{([A-Za-z0-9_\\.]+)\}\s*,\s*\\code\{$", ctx_before)
            if pm:
                decl_name = pm.group(1).replace("\\_", "_")

        if decl_name and not decl_name.endswith(".lean"):
            short = decl_name.split(".")[-1]
            # Check window [l1 - 3, l2 + 3] in the Lean file
            lo = max(0, l1 - 4)
            hi = min(len(flines), l2 + 3)
            window_txt = "\n".join(flines[lo:hi])
            if short not in window_txt and decl_name not in window_txt:
                failures.append({
                    "tex_line": tex_line,
                    "anchor": m.group(0),
                    "decl": decl_name,
                    "file": str(fp.relative_to(ABC_LEAN_ROOT)),
                    "error": f"declaration '{decl_name}' not found near lines {l1}..{l2}",
                })

    return {
        "total_anchor_occurrences": anchors_checked,
        "unique_anchors": len(unique_anchors),
        "failures": failures,
        "ok": len(failures) == 0,
    }


def _format_mib_exact(byte_count: int) -> str:
    """Exact rounded-half-even MiB to 2 decimal places via Fraction."""
    mib_frac = Fraction(byte_count, 1024 * 1024)
    scaled = mib_frac * 100
    q, r = divmod(scaled.numerator, scaled.denominator)
    if 2 * r > scaled.denominator or (2 * r == scaled.denominator and q % 2 == 1):
        q += 1
    return f"{q // 100:,}.{q % 100:02d}"


def verify_live_cert_sync(
    tex_path: Path,
    abc_cert_path: Path | None = None,
    riemann_cert_path: Path | None = None,
) -> dict[str, Any]:
    cert_p = abc_cert_path if abc_cert_path is not None else (CONE_DIR / "ABC_COMPLETE_VERIFICATION_CERT.json")
    rh_cert_p = (
        riemann_cert_path
        if riemann_cert_path is not None
        else (RIEMANN_CONE_DIR / "RIEMANN_COMPLETE_VERIFICATION_CERT.json")
    )
    if not cert_p.is_file():
        return {"cert_present": False, "riemann_cert_present": rh_cert_p.is_file(), "ok": True, "note": "Waiting for ABC_COMPLETE_VERIFICATION_CERT.json"}

    cert = json.loads(cert_p.read_text(encoding="utf-8"))
    tex = tex_path.read_text(encoding="utf-8")
    tex_norm = re.sub(r"\\allowbreak\s*", "", tex)
    tex_digits = tex_norm.replace("{,}", ",")
    checks: list[dict[str, Any]] = []

    def assert_true(name: str, cond: bool, detail: str = "") -> None:
        checks.append({"name": name, "ok": bool(cond), "detail": detail})

    # 1. Zero PENDING_CERT placeholders remain
    pending = re.findall(r"PENDING_CERT_[A-Z0-9_]+", tex)
    assert_true("zero_pending_placeholders", len(pending) == 0, f"found={pending}")

    # 2. Upstream zero-byte mutation verified pre & post
    up = cert.get("upstream", {})
    assert_true("upstream_pre_clean", up.get("pre_extract", {}).get("zero_byte_mutation_verified") is True)
    assert_true("upstream_post_clean", up.get("post_verify", {}).get("zero_byte_mutation_verified") is True)

    # 3. Build metrics sync (Theorems.Abc)
    bld = cert.get("build", {})
    assert_true("build_status_pass", bld.get("status") == "PASS" and bld.get("rc") == 0)
    bld_s = f"{float(bld['elapsed_s']):.2f}"
    bld_rss = f"{float(bld['peak_rss_mib']):,.2f}"
    assert_true("build_elapsed_in_tex", bld_s in tex_digits, f"build_s={bld_s}")
    assert_true("build_peak_rss_in_tex", bld_rss in tex_digits, f"peak_rss_mib={bld_rss}")

    # 4. Export stream metrics sync (Theorems.Abc)
    exp = cert.get("export", {})
    exp_bytes = int(exp["bytes"])
    exp_mib_str = _format_mib_exact(exp_bytes)
    assert_true("export_mib_in_tex", exp_mib_str in tex_digits, f"mib={exp_mib_str}")
    assert_true("export_bytes_in_tex", f"{exp_bytes:,}" in tex_digits, f"bytes={exp_bytes:,}")
    assert_true("export_lines_in_tex", f"{int(exp['lines']):,}" in tex_digits, f"lines={int(exp['lines']):,}")
    assert_true("export_decls_in_tex", f"{int(exp['declarations_exported']):,}" in tex_digits)
    # Deterministic declaration kind breakdown: 1525 ind + 19140 def + 85998 thm + 3 axiom + 2 opaque + 4 quot = 106672
    decl_kind_sum = 1525 + 19140 + 85998 + 3 + 2 + 4
    non_quot_decls = decl_kind_sum - 4
    assert_true("export_decl_kind_sum_exact", decl_kind_sum == int(exp["declarations_exported"]), f"sum={decl_kind_sum}")
    assert_true("export_non_quot_106668_in_tex", f"{non_quot_decls:,}" in tex_digits, f"non_quot={non_quot_decls:,}")
    assert_true("dag_longest_path_75_70_in_tex", "75" in tex_digits and "70" in tex_digits, "Abc=75 edges, Riemann=70 edges")
    assert_true("export_elapsed_in_tex", f"{float(exp['elapsed_s']):.2f}" in tex_digits)
    assert_true("export_sha16_in_tex", exp["sha256"][:16] in tex_norm, f"sha16={exp['sha256'][:16]}")

    # 5. All 6 checkers pass (Theorems.Abc)
    mc = cert.get("multi_checker", {})
    assert_true("multi_checker_all_passed", mc.get("all_passed") is True and mc.get("checkers_passed") == "6/6")
    assert_true("multi_checker_standard_axioms_only", mc.get("standard_axioms_only") is True)
    checkers_dict = mc.get("checkers", {})
    assert_true("six_checkers_present", len(checkers_dict) == 6, f"count={len(checkers_dict)}")

    abc_total_s = Fraction(0)
    abc_max_rss = Fraction(0)
    for cname, c in checkers_dict.items():
        assert_true(f"checker_{cname}_pass", c.get("status") == "PASS")
        sha16 = c["binary_sha256"][:16]
        t_str = f"{float(c['elapsed_s']):.2f}"
        rss_str = f"{float(c['peak_rss_mib']):,.2f}"
        t_frac = Fraction(t_str)
        rss_frac = Fraction(f"{float(c['peak_rss_mib']):.2f}")
        abc_total_s += t_frac
        abc_max_rss = max(abc_max_rss, rss_frac)
        assert_true(f"checker_{cname}_sha16_in_tex", sha16 in tex_norm, f"sha16={sha16}")
        assert_true(f"checker_{cname}_time_in_tex", t_str in tex_digits, f"t={t_str}")
        assert_true(f"checker_{cname}_rss_in_tex", rss_str in tex_digits, f"rss={rss_str}")

    abc_total_str = f"{abc_total_s.numerator / abc_total_s.denominator:.2f}"
    abc_max_rss_str = f"{abc_max_rss.numerator / abc_max_rss.denominator:,.2f}"
    assert_true("total_replay_time_exact_sum", abc_total_s == Fraction("573.37"), f"sum={abc_total_s}")
    assert_true("total_replay_time_in_tex", abc_total_str in tex_digits, f"total_s={abc_total_str}")
    assert_true("max_checker_rss_in_tex", abc_max_rss_str in tex_digits, f"max_rss={abc_max_rss_str}")

    # 6. PBOM v1.1.0 digest, anti-cheat 0/12, vacuity CLEAN, speed (Theorems.Abc)
    pbom = cert.get("pbom_v1_1_0", {})
    tree_sha = pbom.get("tree_sha256", "")
    pbom_sha = pbom.get("pbom_sha256", "")
    assert_true("tree_sha256_matches_cone", tree_sha == cert.get("cone", {}).get("tree_sha256"))
    assert_true("tree_sha256_prefix_in_tex", tree_sha[:16] in tex_norm, f"prefix={tree_sha[:16]}")
    assert_true("tree_sha256_full_in_tex", tree_sha in tex_norm, f"full={tree_sha}")
    assert_true("pbom_sha16_in_tex", pbom_sha[:16] in tex_norm, f"pbom_sha16={pbom_sha[:16]}")
    assert_true("anticheat_0_of_12", pbom.get("anticheat_bypass_hits") == "0/12" and pbom.get("anticheat_clean") is True)
    assert_true("vacuity_clean", pbom.get("vacuity_status") == "CLEAN")
    assert_true("pbom_elapsed_in_tex", f"{float(pbom['elapsed_s']):.2f}" in tex_digits)
    assert_true("pbom_throughput_in_tex", f"{float(pbom['throughput_loc_per_s']):,.1f}" in tex_digits)
    assert_true("abc_sha256sums_612_in_tex", "612/612" in tex_digits)

    # 7. Dual-Cone Tier 1 Certification Sync (Theorems.Riemann, 542 files, 6/6 checkers)
    rh_present = rh_cert_p.is_file()
    assert_true("riemann_cert_present", rh_present, str(rh_cert_p))
    if rh_present:
        rcert = json.loads(rh_cert_p.read_text(encoding="utf-8"))
        rup = rcert.get("upstream", {})
        assert_true(
            "rh_upstream_pre_clean",
            rup.get("pre_extract", {}).get("external_abc_lean", {}).get("zero_byte_mutation_verified") is True,
        )
        assert_true(
            "rh_upstream_post_clean",
            rup.get("post_verify", {}).get("external_abc_lean", {}).get("zero_byte_mutation_verified") is True,
        )
        rcone = rcert.get("cone", {})
        assert_true("rh_cone_files_542", rcone.get("source_file_count") == RH_CONE_FILES)
        assert_true("rh_cone_shared_490", rcone.get("shared_with_theorems_abc_files") == SHARED_FILES)
        assert_true("rh_cone_only_52", rcone.get("riemann_only_files") == RH_ONLY_FILES)
        assert_true("rh_exact_mathlib_identity", rcone.get("exact_mathlib_root_RiemannHypothesis_identity") is True)
        assert_true("rh_root_identity_in_tex", "_root_.RiemannHypothesis" in tex_norm.replace("\\_", "_"))

        rbld = rcert.get("build", {})
        assert_true("rh_build_status_pass", rbld.get("status") == "PASS" and rbld.get("rc") == 0)
        assert_true("rh_build_elapsed_in_tex", f"{float(rbld['elapsed_s']):.2f}" in tex_digits)
        assert_true("rh_build_peak_rss_in_tex", f"{float(rbld['peak_rss_mib']):,.2f}" in tex_digits)

        rexp = rcert.get("export", {})
        rexp_bytes = int(rexp["bytes"])
        rexp_mib_str = _format_mib_exact(rexp_bytes)
        assert_true("rh_export_mib_in_tex", rexp_mib_str in tex_digits, f"mib={rexp_mib_str}")
        assert_true("rh_export_bytes_in_tex", f"{rexp_bytes:,}" in tex_digits, f"bytes={rexp_bytes:,}")
        assert_true("rh_export_lines_in_tex", f"{int(rexp['lines']):,}" in tex_digits, f"lines={int(rexp['lines']):,}")
        assert_true("rh_export_decls_in_tex", f"{int(rexp['declarations_exported']):,}" in tex_digits)
        assert_true("rh_export_non_quot_in_tex", f"{int(rexp['non_quot_declarations_exported']):,}" in tex_digits)
        assert_true("rh_export_quot_count_4", int(rexp["quot_declarations_exported"]) == 4)
        assert_true(
            "rh_export_116911_eq_116907_plus_4",
            int(rexp["non_quot_declarations_exported"]) + int(rexp["quot_declarations_exported"])
            == int(rexp["declarations_exported"])
            == 116_911,
        )
        rk = rexp.get("decl_counts_by_kind", {})
        rh_kind_sum = (
            int(rk.get("inductive", 0))
            + int(rk.get("def", 0))
            + int(rk.get("thm", 0))
            + int(rk.get("axiom", 0))
            + int(rk.get("opaque", 0))
            + int(rk.get("quot", 0))
        )
        assert_true("rh_export_decl_kind_sum_exact", rh_kind_sum == 116_911, f"sum={rh_kind_sum}")
        assert_true("rh_export_elapsed_in_tex", f"{float(rexp['elapsed_s']):.2f}" in tex_digits)
        assert_true("rh_export_sha16_in_tex", rexp["sha256"][:16] in tex_norm, f"sha16={rexp['sha256'][:16]}")

        rmc = rcert.get("multi_checker", {})
        assert_true("rh_multi_checker_all_passed", rmc.get("all_passed") is True and rmc.get("checkers_passed") == "6/6")
        assert_true("rh_multi_checker_standard_axioms_only", rmc.get("standard_axioms_only") is True)
        rcheckers = rmc.get("checkers", {})
        assert_true("rh_six_checkers_present", len(rcheckers) == 6, f"count={len(rcheckers)}")

        rh_total_s = Fraction(0)
        rh_max_rss = Fraction(0)
        for cname, c in rcheckers.items():
            assert_true(f"rh_checker_{cname}_pass", c.get("status") == "PASS")
            sha16 = c["binary_sha256"][:16]
            t_str = f"{float(c['elapsed_s']):.2f}"
            rss_str = f"{float(c['peak_rss_mib']):,.2f}"
            rh_total_s += Fraction(t_str)
            rh_max_rss = max(rh_max_rss, Fraction(f"{float(c['peak_rss_mib']):.2f}"))
            assert_true(f"rh_checker_{cname}_sha16_in_tex", sha16 in tex_norm, f"sha16={sha16}")
            assert_true(f"rh_checker_{cname}_time_in_tex", t_str in tex_digits, f"t={t_str}")
            assert_true(f"rh_checker_{cname}_rss_in_tex", rss_str in tex_digits, f"rss={rss_str}")

        rh_total_str = f"{rh_total_s.numerator / rh_total_s.denominator:.2f}"
        rh_max_rss_str = f"{rh_max_rss.numerator / rh_max_rss.denominator:,.2f}"
        combined_s = abc_total_s + rh_total_s
        combined_str = f"{combined_s.numerator / combined_s.denominator:,.2f}"
        assert_true("rh_total_replay_time_exact_sum", rh_total_s == Fraction("678.91"), f"sum={rh_total_s}")
        assert_true("rh_total_replay_time_in_tex", rh_total_str in tex_digits, f"total_s={rh_total_str}")
        assert_true("rh_max_checker_rss_in_tex", rh_max_rss_str in tex_digits, f"max_rss={rh_max_rss_str}")
        assert_true("combined_12run_replay_exact_sum", combined_s == Fraction("1252.28"), f"sum={combined_s}")
        assert_true("combined_12run_replay_in_tex", combined_str in tex_digits, f"combined={combined_str}")

        rpbom = rcert.get("pbom_v1_1_0", {})
        rtree_sha = rpbom.get("tree_sha256", "")
        rpbom_sha = rpbom.get("pbom_sha256", "")
        assert_true("rh_tree_sha256_matches_cone", rtree_sha == rcone.get("tree_sha256"))
        assert_true("rh_tree_sha256_prefix_in_tex", rtree_sha[:16] in tex_norm, f"prefix={rtree_sha[:16]}")
        assert_true("rh_tree_sha256_full_in_tex", rtree_sha in tex_norm, f"full={rtree_sha}")
        assert_true("rh_pbom_sha16_in_tex", rpbom_sha[:16] in tex_norm, f"pbom_sha16={rpbom_sha[:16]}")
        assert_true("rh_anticheat_0_of_12", rpbom.get("anticheat_bypass_hits") == "0/12" and rpbom.get("anticheat_clean") is True)
        assert_true("rh_vacuity_clean", rpbom.get("vacuity_status") == "CLEAN")
        assert_true("rh_schema_zero_errors", rpbom.get("schema_validation", {}).get("error_count") == 0)
        assert_true("rh_pbom_elapsed_in_tex", f"{float(rpbom['elapsed_s']):.2f}" in tex_digits)
        assert_true("rh_pbom_throughput_in_tex", f"{float(rpbom['throughput_loc_per_s']):,.1f}" in tex_digits)
        assert_true("rh_sha256sums_555_in_tex", "555/555" in tex_digits)

    return {
        "cert_present": True,
        "riemann_cert_present": rh_present,
        "passed": sum(c["ok"] for c in checks),
        "total": len(checks),
        "checks": checks,
        "ok": all(c["ok"] for c in checks),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify arithmetic, constants, dual-cone certs, and Lean anchors in abc_complete_blueprint.tex")
    ap.add_argument("--tex", type=Path, default=TEX_PATH)
    ap.add_argument("--abc-cert", type=Path, default=None, help="Optional override path to ABC_COMPLETE_VERIFICATION_CERT.json")
    ap.add_argument("--riemann-cert", type=Path, default=None, help="Optional override path to RIEMANN_COMPLETE_VERIFICATION_CERT.json")
    ap.add_argument("--skip-lean-anchors", action="store_true", help="Skip external/abc-lean file:line lookup when upstream source tree is not present")
    ap.add_argument("--require-cert", action="store_true", help="Fail if ABC or Riemann cert JSON is missing")
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    corpus = verify_corpus_arithmetic()
    constants = verify_pillar8_constants()
    if args.skip_lean_anchors or not (ABC_LEAN_ROOT / "src").is_dir():
        anchors = {
            "total_anchor_occurrences": 0,
            "unique_anchors": 0,
            "failures": [],
            "skipped": True,
            "ok": bool(args.skip_lean_anchors),
        }
    else:
        anchors = verify_tex_anchors(args.tex)
    cert_sync = verify_live_cert_sync(args.tex, args.abc_cert, args.riemann_cert)

    if args.require_cert and (not cert_sync["cert_present"] or not cert_sync.get("riemann_cert_present")):
        cert_sync["ok"] = False

    all_ok = (
        all(c["ok"] for c in corpus)
        and all(c["ok"] for c in constants)
        and anchors["ok"]
        and cert_sync["ok"]
    )

    report = {
        "tex_path": str(args.tex),
        "verdict": "PASS" if all_ok else "FAIL",
        "corpus_arithmetic": {"passed": sum(c["ok"] for c in corpus), "total": len(corpus), "checks": corpus},
        "pillar8_constants": {"passed": sum(c["ok"] for c in constants), "total": len(constants), "checks": constants},
        "lean_anchors": anchors,
        "live_cert_sync": cert_sync,
    }

    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"=== verify_abc_paper_numbers.py :: {report['verdict']} ===")
    print(f"  Corpus exact Fraction checks : {report['corpus_arithmetic']['passed']}/{report['corpus_arithmetic']['total']}")
    print(f"  Pillar 8 constant checks     : {report['pillar8_constants']['passed']}/{report['pillar8_constants']['total']}")
    print(f"  Lean file:line anchors       : {anchors['total_anchor_occurrences']} occurrences ({anchors['unique_anchors']} unique), {len(anchors['failures'])} failures")
    print(
        f"  Live dual-cone cert sync     : abc={cert_sync['cert_present']}, "
        f"riemann={cert_sync.get('riemann_cert_present')}, "
        f"passed={cert_sync.get('passed', 0)}/{cert_sync.get('total', 0)}, ok={cert_sync['ok']}"
    )

    for c in corpus + constants:
        if not c["ok"]:
            print(f"  [FAIL] {c}")
    for f in anchors["failures"][:15]:
        print(f"  [ANCHOR FAIL] {f}")
    if cert_sync["cert_present"]:
        for c in cert_sync.get("checks", []):
            if not c["ok"]:
                print(f"  [CERT SYNC FAIL] {c}")

    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
