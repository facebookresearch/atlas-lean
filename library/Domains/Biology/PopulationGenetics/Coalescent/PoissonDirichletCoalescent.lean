/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The Poisson–Dirichlet(α, 0)-coalescent

For `0 < α < 1`, the **Poisson–Dirichlet(α, 0)-coalescent** (Schweinsberg 2003, Theorem 4(d);
Eldon 2026, Definition 2.6) is the discrete-time Ξ-coalescent with Ξ-measure `(x, x) F_α(dx)`
and no atom at zero, where `F_α` is the Poisson–Dirichlet(α, 0) law of a ranked mass partition
`x = (x_1, x_2, …)` with `∑ x_j = 1` and `(x, x) = ∑ x_j ^ 2`. In each step a mass partition `x`
is drawn from `F_α`, each block of the current partition picks the part `j` with probability
`x_j`, independently, and the blocks that pick the same part merge. From `b` blocks, a given
collision that merges `r` groups of `k_1, …, k_r ≥ 2` blocks and leaves the other
`s = b - k_1 - ⋯ - k_r` blocks untouched has probability (Eldon 2026, Eq. (12))

`p_{b; k_1, …, k_r; s} = α ^ (r + s - 1) (r + s - 1)! / (b - 1)! · ∏_i (k_i - 1 - α)_{k_i - 1}`,

where `(y)_m = y (y - 1) ⋯ (y - m + 1)` is the falling factorial (`descPochhammer`), so that
`(k - 1 - α)_{k - 1} = (1 - α) (2 - α) ⋯ (k - 1 - α)` and `p_{2; 2; 0} = 1 - α`. It is Pitman's
exchangeable partition probability function of PD(α, 0) at the block sizes `k_1, …, k_r` and `s`
ones (Pitman 1995, Proposition 9; Schweinsberg 2003, Eq. (73), and Eq. (78) for `s = 0`; Eldon
2026, § 5.1): the probability that the `b` blocks fall into the parts as the collision
prescribes.

On the partitions of a sample of `n` genes (`PartitionCoalescent.SamplePartition n`), a collision
takes `π` to a coarsening `π'`: each block `B` of `π'` is the union of the `mergedCount π B`
blocks of `π` that it contains, `b = #π.parts` and `r + s = #π'.parts`. An untouched block has
`mergedCount π B = 1` and factor `(-α)_0 = 1`, so `transitionMatrix α n π π'` is
`α ^ (#π'.parts - 1) (#π'.parts - 1)! / (#π.parts - 1)!` times the product over all the blocks
`B` of `π'` of `(mergedCount π B - 1 - α)_{mergedCount π B - 1}`. At `π' = π`, where nothing
merges, the formula gives `α ^ (b - 1)` (`transitionMatrix_self`), the probability that the `b`
blocks pick `b` distinct parts. The entries are nonnegative for `0 ≤ α ≤ 1`
(`transitionMatrix_nonneg`), and `0` from `π` to a partition that does not coarsen it.

Schweinsberg (2003) identifies `p_{b; k_1, …, k_r; s}` with this function (Eqs. (73) and (78)
and the first equality of Eq. (79)), and finds `p_{2; 2; 0} = 1 - α` (p. 137). His Eqs. (13) and
(79) print the factor `(k_i - α)_{k_i} = (1 - α) ⋯ (k_i - α)` in place of
`(k_i - 1 - α)_{k_i - 1}`, a misprint (Eldon 2026, Remark 2.7, records the form of Eq. (13)): it
would give `p_{2; 2; 0} = (2 - α) (1 - α)`, which exceeds `1` for small `α`. The factor here is
that of Schweinsberg's Eqs. (73) and (78) and of Eldon's Eq. (12).

## Main definitions

* `mergedCount π B`: the number of blocks of `π` contained in `B`.
* `transitionMatrix α n`: the one-step transition matrix of the Poisson–Dirichlet(α, 0)-coalescent
  of a sample of `n` genes.

## Main results

* `transitionMatrix_self`: from `b` blocks nothing merges with probability `α ^ (b - 1)`.
* `transitionMatrix_nonneg`: the entries are nonnegative for `0 ≤ α ≤ 1`.

## References

* J. Schweinsberg, "Coalescent processes obtained from supercritical Galton–Watson processes",
  Stochastic Process. Appl. 106 (2003), 107–139, Theorem 4(d) and Eqs. (73), (78) and (79).
* J. Pitman, "Exchangeable and partially exchangeable random partitions", Probab. Theory
  Related Fields 102 (1995), 145–158, Proposition 9.
* B. Eldon, "Gene genealogies in haploid populations evolving according to sweepstakes
  reproduction", Bull. Math. Biol. 88 (2026), article 166; Definition 2.6, Eq. (12), Remark 2.7
  and § 5.1 in the preprint arXiv:2601.09537v2.
-/

@[expose] public section

open Finset

namespace Domains.Biology.PopulationGenetics.Coalescent.PoissonDirichletCoalescent

open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent

variable {n : ℕ}

/-- The number of blocks of the partition `π` contained in the set `B`. When `π` refines `π'`
and `B` is a block of `π'`, it is the number of blocks of `π` that merge into `B`; it is `1`
when `B` is a block of `π` (`mergedCount_of_mem`). -/
def mergedCount (π : SamplePartition n) (B : Finset (Fin n)) : ℕ :=
  #{A ∈ π.parts | A ⊆ B}

-- That each row sums to `1` is not proved in Lean here: the tests check the rows of two and of
-- three singletons.
open scoped Classical in
/-- **The transition matrix of the Poisson–Dirichlet(α, 0)-coalescent** (Schweinsberg 2003,
Theorem 4(d) and Eqs. (73) and (78); Eldon 2026, Definition 2.6 and Eq. (12)) on the partitions
of a sample of `n` genes. From a partition `π` with `b = #π.parts` blocks to a coarsening `π'`,
whose blocks `B` each merge the `k_B = mergedCount π B` blocks of `π` they contain, the
probability is Pitman's PD(α, 0) partition probability

`α ^ (#π'.parts - 1) (#π'.parts - 1)! / (b - 1)! · ∏_{B ∈ π'} (k_B - 1 - α)_{k_B - 1}`,

with `(y)_m = y (y - 1) ⋯ (y - m + 1)` the falling factorial (`descPochhammer`). For a collision
merging `r` groups of `k_1, …, k_r ≥ 2` blocks and leaving `s` blocks untouched, `r + s` is
`#π'.parts` and the untouched blocks have factor `1`, so this is Eldon's
`p_{b; k_1, …, k_r; s} = α ^ (r + s - 1) (r + s - 1)! / (b - 1)! · ∏_i (k_i - 1 - α)_{k_i - 1}`;
at `π' = π` it is `α ^ (b - 1)`, the probability that nothing merges (`transitionMatrix_self`).
The entry is `0` when `π'` does not coarsen `π`. For `0 < α < 1` the entries are nonnegative
(`transitionMatrix_nonneg`), and each row sums to `1` by the normalisation of Pitman's partition
probability function (Pitman 1995, Proposition 9) over the coarsenings of `π`, which correspond
to the partitions of its `b` blocks. The formula is evaluated for every real `α` (with
`0 - 1 = 0` in `ℕ` for the empty sample); it is the PD(α, 0)-coalescent for `0 < α < 1`. -/
noncomputable def transitionMatrix (α : ℝ) (n : ℕ) :
    Matrix (SamplePartition n) (SamplePartition n) ℝ :=
  Matrix.of fun π π' =>
    if π ≤ π' then
      α ^ (#π'.parts - 1) * ((#π'.parts - 1).factorial : ℝ) / ((#π.parts - 1).factorial : ℝ) *
        ∏ B ∈ π'.parts,
          (descPochhammer ℝ (mergedCount π B - 1)).eval ((mergedCount π B : ℝ) - 1 - α)
    else 0

-- A partition that does not coarsen `π` is not reached from `π`.
theorem transitionMatrix_of_not_le (α : ℝ) {π π' : SamplePartition n} (h : ¬π ≤ π') :
    transitionMatrix α n π π' = 0 := by
  classical
  simp only [transitionMatrix, Matrix.of_apply, h, ite_false]

-- A block of `π` contains exactly one block of `π`, itself.
theorem mergedCount_of_mem {π : SamplePartition n} {B : Finset (Fin n)} (hB : B ∈ π.parts) :
    mergedCount π B = 1 := by
  rw [mergedCount, card_eq_one]
  refine ⟨B, ?_⟩
  ext A
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hA, hAB⟩
    exact π.disjoint.eq_of_le hA hB (π.ne_bot hA) hAB
  · rintro rfl
    exact ⟨hB, subset_refl _⟩

-- No merger: from a partition with `b` blocks, nothing merges with probability `α ^ (b - 1)`,
-- the probability that the `b` blocks pick `b` distinct parts of the Poisson–Dirichlet(α, 0) mass
-- partition.
theorem transitionMatrix_self (α : ℝ) (π : SamplePartition n) :
    transitionMatrix α n π π = α ^ (#π.parts - 1) := by
  classical
  have hprod : ∏ B ∈ π.parts,
      (descPochhammer ℝ (mergedCount π B - 1)).eval ((mergedCount π B : ℝ) - 1 - α) = 1 :=
    prod_eq_one fun B hB => by
      rw [mergedCount_of_mem hB, Nat.sub_self, descPochhammer_zero, Polynomial.eval_one]
  simp only [transitionMatrix, Matrix.of_apply, le_refl, ite_true, hprod, mul_one]
  rw [mul_div_assoc, div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), mul_one]

-- Nonnegative entries: for `0 ≤ α ≤ 1` every entry is nonnegative, as each factor
-- `(k - 1 - α)_{k - 1} = (1 - α) (2 - α) ⋯ (k - 1 - α)` is.
theorem transitionMatrix_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (π π' : SamplePartition n) :
    0 ≤ transitionMatrix α n π π' := by
  classical
  simp only [transitionMatrix, Matrix.of_apply]
  split_ifs
  · refine mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg h0 _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (prod_nonneg fun B _ => ?_)
    rw [descPochhammer_eval_eq_prod_range]
    refine prod_nonneg fun j hj => ?_
    have hj' : j + 1 ≤ mergedCount π B - 1 := mem_range.1 hj
    have hk : ((j : ℕ) : ℝ) + 1 ≤ (mergedCount π B : ℝ) - 1 := by
      have : j + 2 ≤ mergedCount π B := by omega
      have : ((j + 2 : ℕ) : ℝ) ≤ (mergedCount π B : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    linarith
  · exact le_rfl

end Domains.Biology.PopulationGenetics.Coalescent.PoissonDirichletCoalescent
