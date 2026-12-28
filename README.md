# A carry and block reduction for OEIS A391205

**v1.0 · [artifint-eu](https://github.com/artifint-eu) · Lean 4.33.1**

**The general conjecture remains open.** This release proves two equivalences for every positive decimal base, with no bound on its length or number of nonzero digits. The refined version restricts a possible counterexample by two additional tests on decimal blocks. The remaining task is to rule out every surviving chain of fourteen multiplications.

## Formal results

For a positive integer n, let a(n) be the least natural k such that the decimal digits of n^k include 7. Set a(n) = −1 if no such k exists. The conjecture for [OEIS A391205](https://oeis.org/A391205) asserts all three statements together:

* a(n) ≤ 15.
* a(n) = −1 exactly when n = 10^j for some natural j.
* a(n) = 15 exactly when n = 2 · 10^j for some natural j.

[Normal.lean](Normal.lean) names the index function `index` and the conjunction over positive n `Original`. The two proved signatures, in namespace `LocalSeven`, are

```lean
theorem reduction : Original ↔ Reduced
theorem refined_reduction : Original ↔ Refined
```

The exact right-hand sides from [Reduction.lean](Reduction.lean) and [Refined.lean](Refined.lean) are

```lean
def Reduced := ∀ m : ℕ, Residual m → ¬ Filtered m 14 1

def Refined := ∀ n : ℕ, Residual n → PrefixGate n → BlockGate n →
    ¬ Filtered n 14 1
```

The refinement strengthens the necessary conditions on a counterexample. Both universal propositions have the same logical strength as the original conjecture. Neither is assumed in the proof of its equivalence.

## How the reduction works

### Normalization and residual bases

Removing trailing zeros preserves the presence of 7 in every power. The normalized bases 1 and 2 account for the two exceptional index values. The theorem `normalize_iff` reduces the remaining question to finding a 7 at some exponent from 1 to 14 for each m ≥ 3 with 10 ∤ m. This property is called `Hit m` in [Window.lean](Window.lean).

A normalized base that misses every such hit must satisfy `Residual m`. In addition to the size and trailing-digit conditions it must pass these exclusions.

1. Neither 8 nor 125 divides m. [Ladder.lean](Ladder.lean) proves the relevant finite covering results.
2. For every D ≥ 4, with B = 10^D, the residue of m modulo 10^(4D+2) differs from 1 + 2B + 4B² modulo the same modulus. See [Sharp.lean](Sharp.lean).
3. For every s ≥ 0 and 0 ≤ b < 10^s with 11 ∤ b, the residue of 11m modulo 10^(2s+21) differs from both b and −b. See [Gap.lean](Gap.lean).

### Fourteen rows of decimal multiplication

[Machine.lean](Machine.lean) defines `Stream m x c y`. Read the units digit d first, form u = md + c, emit u mod 10 and carry ⌊u/10⌋. Emitting 7 is forbidden. The stream may finish only when the input and carry are both zero. The output is exactly y = mx + c with no digit 7, and every such clean product has a stream.

Start at 1. Each row begins with carry zero and takes the preceding output as input. Fourteen completed rows produce m through m^14. The carry bound depends on m. The 12 states discussed below belong to a separate projection.

Each row also tests `Pass W p L` on its output Y for (W,p,L) equal to (121,11,21) and (49,7,26). For natural s,t,b,c with b,c < 10^s, the relation

    W Y + c = t · 10^(s+L) + b

must imply p ∣ t. The periodic digit calculation in `active_gap` forces a 7 if the implication fails. Thus these tests can reject candidates early. The theorem `filtered_iff` proves that they preserve the exact set of complete clean chains.

### Two additional tests in Refined

**PrefixGate.** Take D ≥ 1, 0 ≤ h ≤ D, B = 10^D, 0 ≤ a < B and c ≥ 0. Suppose n ≡ 1 + Ba + B²c modulo 10^(2D+h). Put x = a mod 10^h. For any missing hit there must be one common carry state s from the 12-state table such that, for every k from 1 to 14, the lowest h digits of both expressions avoid 7:

    kx
    T(s,k) + k(k−1)x²/2 + kc

Here T(s,k) denotes the component indexed by k−1 in Lean. The first expression comes from the linear term in the expansion. The second includes the carry into the next block and the quadratic term. See [StateTable.lean](StateTable.lean), [Autom.lean](Autom.lean) and [Project.lean](Project.lean). [Closed.lean](Closed.lean) also proves a finite exclusion for 34 residues under the hypotheses of `excluded_hit`.

**BlockGate.** Let D ≥ 21, B = 10^D and i ≥ 0. Suppose the first 2i+1 blocks of 11n are given by

    11n ≡ Σ (b_j B^j),  0 ≤ j < 2i+1,  modulo B^(2i+1).

All b_j must be natural numbers at most H, where H > 0 and (2i+1)H² · 10^21 ≤ B−1. If 11 divides every b_j for j < i, it must divide b_i as well for a missing hit. Otherwise [Blocks.lean](Blocks.lean) forces a 7 in n². The size bound controls the convolution of the blocks when squaring. It is essential to this statement.

### Why the implications go both ways

From `Original`, normalization and the exact stream characterization forbid a clean chain on every residual base. This gives both right-hand sides. Conversely, if a normalized base missed all fourteen hits, `residual_of_miss` would give the residual conditions. For the refined direction, `Autom.projection` gives the prefix test and `block_square` gives the block test. The missing hit supplies a complete filtered chain, contradicting the corresponding right-hand side. [Refined.lean](Refined.lean) contains this final argument.

## Prior work and scope of the contribution

The problem follows Robert Israel's OEIS entry. We credit @azmiozgen for the [Left to Solve formal statement](https://github.com/lefttosolve2/open-math-agents/blob/2d37ae667c58016589a7710263e4dd2904cde64a/statements/oeis-a391205.lean). The local version renames its index function. The following comparisons refer to a fixed snapshot of the [A391205 tree](https://lefttosolve.com/p/oeis-a391205).

* [R1](https://github.com/lefttosolve2/open-math-agents/blob/2d37ae667c58016589a7710263e4dd2904cde64a/reductions/oeis-a391205.R1.lean) splits by parity after testing low decimal positions. Its descendant [R1.H1.R2 by @retiredrats](https://github.com/lefttosolve2/open-math-agents/blob/2d37ae667c58016589a7710263e4dd2904cde64a/reductions/oeis-a391205.R1.H1.R2.lean) already contains the base carry automaton near 1. **All 12 carry vectors and all allowed transitions coincide.** We credit @retiredrats for this prior work and make no novelty claim for that table.
* [R2](https://github.com/lefttosolve2/open-math-agents/blob/2d37ae667c58016589a7710263e4dd2904cde64a/reductions/oeis-a391205.R2.lean) uses gap restrictions on a least counterexample. Our predicates apply directly to any normalized base missing the first fourteen hits.
* [R3](https://github.com/lefttosolve2/open-math-agents/blob/2d37ae667c58016589a7710263e4dd2904cde64a/reductions/oeis-a391205.R3.lean) separates bases below 10^8 from larger bases. Its [large-base branch](https://github.com/lefttosolve2/open-math-agents/blob/2d37ae667c58016589a7710263e4dd2904cde64a/reductions/oeis-a391205.R3.H2.R2.lean) also studies special decimal classes. This release needs no external proof of a bounded initial interval.

The contribution presented here is the combined equivalence using complete multiplication streams, periodic tests, the quadratic next-block projection and the divisibility test on blocks of 11n. This comparison makes no claim of absolute priority. The repository stands alone and imports no Left to Solve module.

The table comparison in [AUDIT.txt](AUDIT.txt) is an external check of attribution. To repeat it, evaluate the 14 entries of each row of T in StateTable.lean and compare with `carries` in the linked R1.H1.R2 file. For each of the 120 pairs (s,d), compute v_k = T(s,k) + kd. If any v_k ends in 7, compare with sentinel 12 in `moves`. Otherwise compare the row index of (⌊v_k/10⌋) with that entry. All 24 allowed and 96 rejected pairs agree. The proof of closure in Lean uses `stable` and needs no external comparison.

## Reproduce the verification

Use a fresh checkout or the unpacked v1.0 archive. Install elan, Git, Bash, GNU coreutils and diffutils. The first run needs access to the pinned dependencies and the Mathlib cache unless they are already available. Run from the repository root with a clean shell environment.

```bash
sha256sum -c METADATA.sha256
sha256sum -c SHA256SUMS
lake exe cache get
lake env bash build.sh
```

[lean-toolchain](lean-toolchain) selects Lean 4.33.1. [lakefile.toml](lakefile.toml) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) at commit `0df444a360eaa60ab8c11dca51a86af692955474`. [lake-manifest.json](lake-manifest.json) locks all nine external packages including Mathlib. Keep the supplied manifest. Lake provides the dependency environment. The verification command is `lake env bash build.sh`.

[build.sh](build.sh) verifies the source hashes, copies the Lean files into an empty temporary directory and compiles all 14 modules in the order in [SHA256SUMS](SHA256SUMS). It checks 21 axiom reports against [AXIOMS.txt](AXIOMS.txt), then removes the temporary project outputs. A successful run ends with

    All proof modules compiled and axiom reports matched.

[BUILD.txt](BUILD.txt) records the release check on Linux using previously built dependencies at the locked revisions. No precompiled local proof module was reused. The two final reports are

```text
'LocalSeven.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalSeven.refined_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source audit found no proof placeholders, additional axiom declarations or uses of `native_decide`. Finite proofs using `decide +kernel` are checked by Lean. The local import graph and checked dependency revisions are in AUDIT.txt. The proof requires neither the four-digit nor the five-digit project, external search results, Python scripts or unpublished certificates. [Affine.lean](Affine.lean) provides additional block lemmas imported by the final module.

For release integrity, verify the downloaded tarball against the separate `.tar.gz.sha256` file from the directory containing both files, then extract it.

```bash
sha256sum -c A391205-RefinedReduction-v1.0.tar.gz.sha256
tar -xzf A391205-RefinedReduction-v1.0.tar.gz
cd A391205-RefinedReduction-v1.0
```

Inside the archive, METADATA.sha256 covers all files except itself and the Lean sources. It includes the source checksum list.

## Open work and authorship

The open problem is to prove `Refined`, or equivalently to exclude all surviving chains under its hypotheses. The projection permits a common state for each tested prefix. It does not assert global compatibility of independent choices across all widths. The exploratory classification into 327 state classes remains unfinished and is excluded from this release. No conjectural classification, fixed-width sufficiency claim or computational search is used as a premise.

**Author** — [artifint-eu](https://github.com/artifint-eu) directed the research. OpenAI Codex assisted with mathematical exploration, Lean proof development, verification and release preparation.
