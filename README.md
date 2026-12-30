# Eight-Pillar Line-Anchored Architectural Blueprint & Dual-Cone Six-Checker Certification of `Theorems.Abc` and `Theorems.Riemann` in Lean 4

[![DOI (Concept — Latest)](https://zenodo.org/badge/DOI/10.5281/zenodo.25786622.svg)](https://doi.org/10.5281/zenodo.25786622)
[![Zenodo v1.0.0](https://img.shields.io/badge/Zenodo%20v1.0.0-10.5281%2Fzenodo.25786623-blue.svg)](https://doi.org/10.5281/zenodo.25786623)
[![PBOM Standard (Concept DOI)](https://img.shields.io/badge/PBOM%20Standard-10.5281%2Fzenodo.25561538-teal.svg)](https://doi.org/10.5281/zenodo.25561538)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![Checkers: 12/12 PASS](https://img.shields.io/badge/Kernel%20Checkers-12%2F12%20PASS%20(6%2F6%20each)-brightgreen.svg)](./manifests/ABC_COMPLETE_VERIFICATION_CERT.json)
[![License: CC-BY-4.0 / Apache-2.0](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20Apache--2.0-green.svg)](./LICENSE)

Self-contained, line-anchored architectural exposition (`paper/abc_complete_blueprint.pdf`, 29 pages), machine-verifiable **PBOM v1.1.0** manifests, dual **6/6-checker** (3-family, 12 total kernel replays) certification ledgers, and exact-arithmetic verification tooling for the two Tier 1 minimal transitive import cones extracted from [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, `Apache-2.0`, Lean `v4.36.0`, Mathlib `fc4f59e577fe`):

- **`Theorems.Abc` (`cone_theorems_abc`, 597 files)** — full eight-pillar path from planar tensor networks and Cantor diagonalization (`New.Seed`) through curved geodesic functionals, Gaussian models, adelic models ("The Definition"), mod-$p$ spectral measures, full-norm lifting, fraction heights, and Witt vanishing to `Theorems.abc_explicit` with $K = \exp(2^{2^{12n+89}})$.
- **`Theorems.Riemann` (`cone_theorems_riemann`, 542 files)** — shares an exact **490-file core** (`90.41%` of `Theorems.Riemann`, `82.08%` of `Theorems.Abc`) and branches via only **52 additional files** (Step 7: `New.Zeta.CastelnuovoSeveri` + 9 closing files) to prove Mathlib's verbatim `_root_.RiemannHypothesis` alongside `generalizedRiemannHypothesis`, `extendedRiemannHypothesis`, `extendedRiemannHypothesis_entire`, and `exists_continuation_dedekindZeta`.

> **Strict Three-Layer Attribution:** All mathematical theorems and formal Lean 4 proofs are credited strictly to their original authors and formalizers — **Alpöge et al. with Claude** (original proof discovery and MIT release), **Luke Sernau with Claude** (`lsernau/abc-lean`, Anthropic, PBC), and **Andrew V. Sutherland** (MIT eight-checker audit and readable edition). This repository contains zero redistributed upstream `.lean` source files; it provides pure manifests, certification records, verification scripts, CI checks, and architectural exposition.

- **Author:** Kasım Emre Aksoy (Independent Researcher, Istanbul, Türkiye · ORCID [`0009-0009-9200-5274`](https://orcid.org/0009-0009-9200-5274))
- **Tooling Disclosure:** Deterministic Python DAG extraction/audit scripts, exact `fractions.Fraction` verifiers, and Google Gemini (December 2026) under direct human supervision assisted in preparing the audit and exposition.

---

## Dual-Cone Tier 1 Certification Summary

| Metric | `Theorems.Abc` (`cone_theorems_abc`) | `Theorems.Riemann` (`cone_theorems_riemann`) |
| :--- | :---: | :---: |
| **Verification Tier** | **Tier 1 (Local Build + 6/6 Checkers)** | **Tier 1 (Local Build + 6/6 Checkers)** |
| **Cone Files (vs. 2,511)** | **597** (`-76.22%`, 490 shared + 107 Abc-only) | **542** (`-78.41%`, 490 shared + 52 RH-only) |
| **Canonical Non-Empty LOC** | `111,757` (`23.12%` of `abc-lean`, `0.77%` of MIT) | `101,270` (`20.95%` of `abc-lean`, `0.69%` of MIT) |
| **Non-Comment LOC / Physical Lines** | `106,262` / `130,663` (`0.73%` / `0.90%` of MIT) | `96,219` / `118,406` (`0.66%` / `0.81%` of MIT) |
| **PBOM BFS Depth / DAG Longest Path** | `37` / `75` edges (`76` modules) | `28` / `70` edges (`71` modules) |
| **Local `lake build` (`v4.36.0`)** | `395.42 s` (`19,446` jobs, `7,556.03 MiB` RSS) | `312.42 s` (`19,336` jobs, `7,552.22 MiB` RSS, `0` warnings) |
| **NDJSON Export Stream** | `1,094.15 MiB` (`1,147,301,473 B`, `21,096,505` lines, `34.75 s`, SHA-256 `2bcf4e45a2914e57`) | `1,197.92 MiB` (`1,256,113,999 B`, `23,040,813` lines, `39.37 s`, SHA-256 `bc09d2390c4854ef`) |
| **Exported Records = Non-Quot + 4 `quot`** | `106,672 = 106,668 + 4` | `116,911 = 116,907 + 4` |
| **6-Checker Replay Total (3 Families)** | **6/6 PASS** (`573.37 s`, max RSS `7,095.51 MiB`) | **6/6 PASS** (`678.91 s`, max RSS `7,075.82 MiB`) |
| **Axioms Observed** | `{propext, Classical.choice, Quot.sound}` | `{propext, Classical.choice, Quot.sound}` |
| **Statement Audit (`src/Definitions` types)** | **0** (100% pure Mathlib) | **0** (exact `_root_.RiemannHypothesis` definitional identity) |
| **PBOM v1.1.0 Static Anti-Cheat & Vacuity** | **0/12** hits (`CLEAN`, `0.60 s`, `186,261.7 LOC/s`) | **0/12** hits (`CLEAN`, Draft 2020-12 `0` errs, `0.60 s`, `168,783.3 LOC/s`) |
| **PBOM v1.1.0 `tree_sha256`** | `3bbe9addee3458b24eba477465259ebf4f39d6471ffe3173fa829d31acb9dbda` | `9d022b6619a58a4fe33e3b8cadb7b3a97f37bffd8ef674aef8c6bea4f1c5a989` |
| **Manifest `pbom_sha256` (prefix)** | `9c8be0b3965f8f6f` | `39f254bdbb236c2f` |
| **Package `SHA256SUMS.txt` Entries** | `612/612 OK` | `555/555 OK` |

### Six Independent Checkers Across Three Kernel Families (12/12 PASS, `1,252.28 s` Combined)

| Independent Checker | Binary SHA-256 (prefix) | `Theorems.Abc` Time / RSS | `Theorems.Riemann` Time / RSS | Verdict |
| :--- | :---: | :---: | :---: | :---: |
| `lean4` (`#print axioms`) | `db7f559d05795e7a` | `2.02 s` / `7,095.51 MiB` | `2.16 s` / `7,075.82 MiB` | PASS (3 std. axioms) |
| `leanchecker --from-export` | `2b2ff08805ace61c` | `170.19 s` / `1,748.05 MiB` | `198.45 s` / `1,870.04 MiB` | PASS |
| `leanchecker-paranoid` | `cd9a6ddb5fbf8f64` | `201.91 s` / `2,001.21 MiB` | `236.04 s` / `2,153.85 MiB` | PASS |
| `nanoda_bin` (Rust) | `8241c5e6baa29490` | `103.07 s` / `1,199.71 MiB` | `128.49 s` / `1,292.73 MiB` | PASS |
| `con-leche --verified --jobs=8`<sup>*</sup> | `a6380d68b4fb3641` | `35.33 s` / `1,815.02 MiB` | `40.15 s` / `2,004.38 MiB` | PASS<sup>*</sup> |
| `con-ron --verified --jobs=8`<sup>*</sup> | `4e5616d94374cae3` | `60.85 s` / `3,125.25 MiB` | `73.62 s` / `3,466.69 MiB` | PASS<sup>*</sup> |

<sup>*</sup> **Built-in `quot` reconciliation:** `lean4export` writes four built-in quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) as stream records, whereas `con-leche` and `con-ron` treat them as kernel built-ins and report only non-quotient declarations: `106,672 = 106,668 + 4` (`abc_complete.ndjson`) and `116,911 = 116,907 + 4` (`riemann_complete.ndjson`). Both also model `Lean.Syntax` in-process (30 generated records outside the file-record count).

---

## Repository Layout

```text
.
├── paper/
│   ├── abc_complete_blueprint.pdf              # 29-page compiled monograph (Tectonic, 0 Overfull hbox)
│   └── abc_complete_blueprint.tex              # LaTeX source (42 live-verified references)
├── manifests/
│   ├── pbom_theorems_abc.json                  # Sealed PBOM v1.1.0 manifest (597 files)
│   ├── pbom_theorems_riemann.json              # Sealed PBOM v1.1.0 manifest (542 files)
│   ├── ABC_COMPLETE_VERIFICATION_CERT.json     # 6/6 checker cert for Theorems.Abc (paths sanitized)
│   ├── RIEMANN_COMPLETE_VERIFICATION_CERT.json # 6/6 checker cert for Theorems.Riemann (paths sanitized)
│   └── ABC_8PILLAR_ANCHOR_LEDGER.json          # 74 machine-verified file:line anchors (8 pillars + Step 7)
├── scripts/
│   ├── extract_and_verify_abc_complete.py      # Deterministic cone slicer + 6-checker verifier (Abc)
│   ├── extract_and_verify_riemann_complete.py  # Deterministic cone slicer + 6-checker verifier (Riemann)
│   └── verify_abc_paper_numbers.py             # Exact Fraction arithmetic, constant & cert-sync verifier
├── .github/workflows/pbom-verify.yml           # Bool-safe CI auditing both PBOMs, certs & SHA256SUMS
├── LICENSE                                     # Apache-2.0
├── NOTICE                                      # Preserved upstream Apache-2.0 §4 notice
├── ATTRIBUTION.md                              # Preserved upstream Mathlib4 attribution ledger
└── SHA256SUMS.txt                              # SHA-256 digests of all repository files
```

---

## Local Verification (Zero Dependencies — Python 3 Stdlib)

```bash
# 1. Verify file integrity
sha256sum -c SHA256SUMS.txt

# 2. Verify all 58 corpus Fraction identities, 11 Pillar-8 constant bounds, and 117 dual-cone cert checks
python3 scripts/verify_abc_paper_numbers.py \
  --tex paper/abc_complete_blueprint.tex \
  --abc-cert manifests/ABC_COMPLETE_VERIFICATION_CERT.json \
  --riemann-cert manifests/RIEMANN_COMPLETE_VERIFICATION_CERT.json \
  --skip-lean-anchors \
  --require-cert
```

To also verify all 221 `*.lean:line` source anchor occurrences and reproduce the full dual-cone builds and 12 kernel replays locally, clone [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` into `external/abc-lean`, install `leanprover/lean4:v4.36.0`, and run `scripts/extract_and_verify_abc_complete.py` and `scripts/extract_and_verify_riemann_complete.py`.

---

## Citation

To always resolve to the latest version of this monograph and artifact bundle, please cite the **Zenodo Concept DOI** (`10.5281/zenodo.25786622`); for exact archival reproducibility of release `v1.0.0`, reference version DOI `10.5281/zenodo.25786623` (see [`CITATION.cff`](./CITATION.cff)):

```bibtex
@misc{aksoy2026abcriemannblueprint,
  author       = {Aksoy, Kas{\i}m Emre},
  title        = {An Eight-Pillar Line-Anchored Architectural Exposition of the Machine-Checked abc Conjecture Proof, ``The Definition,'' and Its Unified Riemann Hypothesis Bridge in Lean 4},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25786622},
  url          = {https://doi.org/10.5281/zenodo.25786622},
  note         = {Concept DOI (always resolves to latest release); Version 1.0.0 DOI: 10.5281/zenodo.25786623}
}
```

---

## Licensing

- **Exposition (`paper/abc_complete_blueprint.{pdf,tex}`, `README.md`):** `CC-BY-4.0`.
- **Original Extraction, Verification Scripts & Manifests (`scripts/`, `manifests/`, `.github/`):** `Apache-2.0` (`LICENSE`).
- **Upstream Attribution:** `NOTICE` and `ATTRIBUTION.md` are preserved verbatim from `lsernau/abc-lean` (Copyright 2026 Anthropic, PBC; Apache-2.0). No upstream `.lean` files are redistributed in this showcase repository.
