/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.MECWordRAM

/-!
# Coverage-parameterized minimum error correction

The statement records the exact coverage recurrence and a uniform RAM complexity bound.
-/

@[expose] public section

namespace WantedExt.Biology.CoverageMECWanted

open Cslib.Bioinformatics.Haplotyping.CoverageMEC Cslib.Computability.Machines.MECWordRAM

/-- **Exact MEC assembly parameterized by spanning coverage.** At a site `i` with `i.val = 0`,
`mecPrefix M i P = columnCost M i P` for every `P ⊆ coveringRows M i`; at consecutive sites `i`,
`j`, `mecPrefix M j P = columnCost M j P + marginal M i j (P ∩ coveringRows M i)`. Some RAM
program and constant `C > 0` satisfy, for every fragment matrix with supplied sorted coverage lists
(`IndexedCoverage`): the run halts within `C * (n + 1) * 2^t * (t + 1)` steps, and within
`4 * C * n * 2^t * t` steps when `n` and `t` are positive, where `t` is the coverage; memory word
`0` holds the cost of the returned grouping and haplotypes, which is at most the cost of every
grouping and pair of haplotypes; the returned grouping and haplotypes cost
`prefixCost M i g h₀ h₁ = mecPrefix M i (restriction g (coveringRows M i))` on every prefix; and
the returned cost equals the least `mecPrefix` at the last site.

The cost model is a word RAM with random-access tables and input; registers and memory
values are reduced modulo `2 ^ wordBits m n t C` at every write. Thus the word width is
`O(t + log(m + 1) + log(n + 1))`, with the same uniform constant `C`. Sorted
coverage lists and the observations at their indexed slots are supplied (`IndexedCoverage`);
constructing these lists by scanning a dense matrix is a separate preprocessing cost.
The bound `C * (n + 1) * 2^t * (t + 1)` holds on every input, `n = 0` or `coverage M = 0`
included. No complementary-haplotype or nonempty-row hypothesis is imposed. Empty groups and
majority ties are allowed.
Source: F. Deng, W. Cui and L. Wang, "A highly accurate heuristic algorithm for the haplotype
assembly problem", BMC Genomics 14(Suppl 2) (2013), S2, Preliminaries (fragment matrix, covering,
coverage, MEC) and Methods, "A dynamic programming algorithm", equations (3) and (4) and
Theorem 1, https://doi.org/10.1186/1471-2164-14-s2-s2. The source states its bound as
`O(n × 2^t × t)` time with no machine model or input representation; it does not prove the
word-RAM form, the supplied coverage lists, the first-site case or that the recovered solution
realizes an optimal prefix at every site, as stated here. -/
theorem_wanted coverage_mec :
    (∀ (m n : ℕ) (M : FragmentMatrix m n) (i : Fin n), i.val = 0 →
      ∀ P ⊆ coveringRows M i, mecPrefix M i P = columnCost M i P) ∧
    (∀ (m n : ℕ) (M : FragmentMatrix m n) (i j : Fin n), j.val = i.val + 1 →
      ∀ P ⊆ coveringRows M j,
        mecPrefix M j P = columnCost M j P +
          marginal M i j (P ∩ coveringRows M i)) ∧
    ∃ (program : List Instruction) (C : ℕ), 0 < C ∧
      ∀ (m n : ℕ) (M : FragmentMatrix m n) (rows : Fin n → List (Fin m)),
        IndexedCoverage M rows →
        ∃ steps : ℕ,
          let s := run (2 ^ wordBits m n (coverage M) C) program (inputValue M rows) steps
          let g := outputGroup m s
          let h₀ := outputHaplotype m n false s
          let h₁ := outputHaplotype m n true s
          s.halted = true ∧
          steps ≤ C * (n + 1) * 2 ^ coverage M * (coverage M + 1) ∧
          (0 < n → 0 < coverage M → steps ≤ 4 * C * n * 2 ^ coverage M * coverage M) ∧
          s.memory 0 = assemblyCost M g h₀ h₁ ∧
          (∀ (g' : Fin m → Bool) (h₀' h₁' : Fin n → Bool),
            s.memory 0 ≤ assemblyCost M g' h₀' h₁') ∧
          (∀ i : Fin n, prefixCost M i g h₀ h₁ =
            mecPrefix M i (restriction g (coveringRows M i))) ∧
          (∀ i : Fin n, i.val + 1 = n →
            s.memory 0 = sInf {c | ∃ P : Finset (Fin m),
              P ⊆ coveringRows M i ∧ mecPrefix M i P = c})

end WantedExt.Biology.CoverageMECWanted
