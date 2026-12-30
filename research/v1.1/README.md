# OEIS A391205 — research update v1.1

30 December 2026. Research directed by artifint-eu, with assistance from Codex and Muse. The general conjecture remains open.

This update supplements the [v1.0 release](https://github.com/artifint-eu/A391205-RefinedReduction/releases/tag/v1.0). Its Lean equivalences and pinned build environment are unchanged. The research archives contain analytical reductions and exact finite computations in Python. This package also includes the independent audit reports with their check code and logs (`audits/`), and the Lean formalization of Upper1-v2 (`Upper1-v2-Lean/`).

Let Hit(n) mean that some power n^k, 1 ≤ k ≤ 14, contains a decimal digit 7. Write n = u·10^N + r, with 1 ≤ u ≤ 9, N ≥ 1 and 0 < r < 10^N. Put T = 10^floor(N/2).

| Stage | Result or scope | Verification status as of 30 December |
|---|---|---|
| Upper1-v2 | Hit(10^N+r) when 20r² ≤ 27T² | Independent audit passed (`audits/Upper1-v2-IndependentAudit.md`). Lean proof in `Upper1-v2-Lean/` using `native_decide` for 27 finite certificates, with checker correctness proved; no `sorry`. |
| ThreeWindows-v3 | For r < 10T, any normalized missing hit lies in the narrow exceptional band described in the report. | Independent audit passed (`audits/ThreeWindows-v3-IndependentAudit.md`). |
| FourthWindow-v4 | Additional necessary constraints in that band, including H ≥ 65 and normalized length ≥ 180. | Independent audit passed (`audits/FourthWindow-v4-IndependentAudit.md`). |
| HalfGap-v5 | Hit(n) for 0 < r < 10T. | Independent audit passed (`audits/HalfGap-v5-IndependentAudit.md`). Lean formalization in progress. |
| HalfGap-v6 | Proposed strengthening to 0 < r < 100T. | Computer-supported research result, local checks and reproduction passed. Independent audit and Lean proof pending. |

The new Lean proof is not part of the v1.0 kernel-only build. In particular, `native_decide` relies on trusted native computation (27 `*_native.native_decide` axioms, disclosed in `Upper1-v2-Lean/Upper1-v2-Verification.log`), and kernel-only verification of the larger Upper1-v2 certificates remains open.

All original research snapshots are preserved verbatim, including earlier status statements. Use the table above for the updated status. HalfGap-v6 is included for independent review and should not be treated as an independently audited or machine-formalized theorem. No novelty or priority claim is made. The unfinished lower-edge extra6 enumeration is excluded from this release.

## Reproduction

Verify the files with `sha256sum -c SHA256SUMS`. Extract each ZIP into its own directory and follow its README. Upper1-v2 uses `python3 audit.py`, `python3 finite.py`, and `python3 blocks.py`. ThreeWindows-v3 and HalfGap-v5/v6 provide `python3 reproduce.py`. The archives include the original logs and nested dependencies. In HalfGap-v6, `python3 reproduce.py --quick` only checks the quick subset. Full reproduction may use seven processes and includes 177 small-length cases whose final checks covered 4,454,730 leaves. The independent audit checks in `audits/` are separate implementations written from the specifications, with their logs. The Lean sources in `Upper1-v2-Lean/` build with Lean 4.33.1 and the pinned Mathlib of the v1.0 repository; see its README.

The new results concern a specific region of positive integers. They do not prove the conjecture for arbitrary integers. The next steps are independent audit of v6, Lean formalization of v5, and investigation of a uniform elimination method for the periodic prefix families.


## Repository layout note

In this GitHub commit the original ZIP snapshots are unpacked under `archives/` so every script and log is browsable as text; file contents are unchanged. Nested snapshot ZIPs inside archives are omitted here because the same snapshots appear unpacked at the top level. The original `A391205-Research-v1.1.tar.gz` with the ZIP snapshots verbatim is attached to the v1.1 release. `SHA256SUMS` in this directory covers the unpacked tree.
