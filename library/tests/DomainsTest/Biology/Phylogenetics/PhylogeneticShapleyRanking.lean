/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PhylogeneticShapleyRanking

/-! # Tests for rankings from versions of the phylogenetic Shapley value

Instantiates `shapley_ranking_eq_modified_of_ultrametric` on a two-taxon ultrametric tree
(`T`), checking both directions of the ranking agreement and deriving equality of the two
original values iff equality of the two modified values (`value_eq_iff`); and on an
asymmetric three-taxon ultrametric tree (`T3`), where taxa `0` and `2` have different
computed values (`T3_shapley0`, `T3_shapley2`), so the preserved ranking is strict
(`original3_strict`, `modified3_strict` via `modified3_lt_of_lt`).
-/

namespace DomainsTest.Biology.PhylogeneticShapleyRanking

open WantedExt.Biology.PhylogeneticShapleyRankingWanted
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution (RTree)
open MathlibExt.GameTheory.ShapleyValue (shapleyFormula shapleyFormula_apply shapleyWeight)

/-- A two-taxon ultrametric tree: both leaves at distance `1` from the root. -/
def T : RTree (Fin 2) := .node 1 (.leaf 0) 1 (.leaf 1)

/-- `T` is well formed: its leaves are exactly the two taxa. -/
theorem T_wellFormed : WellFormed (Fin 2) T := by
  constructor
  · simp only [T, leaves]
    decide
  · simp only [T, numLeaves, Fintype.card_fin]

/-- `T` has nonnegative branch lengths. -/
theorem T_lengthsNonneg : LengthsNonneg (Fin 2) T := by
  simp only [T, LengthsNonneg]
  exact ⟨zero_le_one, zero_le_one, trivial, trivial⟩

/-- `T` is ultrametric with common root-to-leaf distance `1`. -/
theorem T_ultrametric : IsUltrametric (Fin 2) T := by
  refine ⟨1, fun x hx => ?_⟩
  simp only [T, leaves, Finset.mem_union, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [T, rootDist, leaves]

/-- On `T`, the original and modified Shapley values rank the two taxa equally. -/
theorem ranking_agrees :
    shapleyFormula (pdGame (Fin 2) T) 0 ≤ shapleyFormula (pdGame (Fin 2) T) 1 ↔
      modifiedShapleyValue (Fin 2) T 0 ≤ modifiedShapleyValue (Fin 2) T 1 :=
  shapley_ranking_eq_modified_of_ultrametric (Fin 2) T T_wellFormed T_lengthsNonneg
    T_ultrametric 0 1

/-- Modified ranking implies original ranking on `T`. -/
theorem ranking_of_modified (h : modifiedShapleyValue (Fin 2) T 0 ≤
    modifiedShapleyValue (Fin 2) T 1) :
    shapleyFormula (pdGame (Fin 2) T) 0 ≤ shapleyFormula (pdGame (Fin 2) T) 1 :=
  ranking_agrees.mpr h

/-- Original ranking implies modified ranking on `T`. -/
theorem modified_of_ranking (h : shapleyFormula (pdGame (Fin 2) T) 0 ≤
    shapleyFormula (pdGame (Fin 2) T) 1) :
    modifiedShapleyValue (Fin 2) T 0 ≤ modifiedShapleyValue (Fin 2) T 1 :=
  ranking_agrees.mp h

/-- On `T`, the two original values are equal iff the two modified values are. -/
theorem value_eq_iff :
    shapleyFormula (pdGame (Fin 2) T) 0 = shapleyFormula (pdGame (Fin 2) T) 1 ↔
      modifiedShapleyValue (Fin 2) T 0 = modifiedShapleyValue (Fin 2) T 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, ranking_agrees,
    shapley_ranking_eq_modified_of_ultrametric (Fin 2) T T_wellFormed T_lengthsNonneg
      T_ultrametric 1 0]

/-- An asymmetric three-taxon ultrametric tree: taxa `0` and `1` share an inner node below
an edge of length `1`, taxon `2` sits alone below an edge of length `2`, so every leaf is
at distance `2` from the root. -/
def T3 : RTree (Fin 3) := .node 1 (.node 1 (.leaf 0) 1 (.leaf 1)) 2 (.leaf 2)

/-- `T3` is well formed: its leaves are exactly the three taxa. -/
theorem T3_wellFormed : WellFormed (Fin 3) T3 := by
  constructor
  · simp only [T3, leaves]
    decide
  · simp only [T3, numLeaves, Fintype.card_fin]

/-- `T3` has nonnegative branch lengths. -/
theorem T3_lengthsNonneg : LengthsNonneg (Fin 3) T3 := by
  simp only [T3, LengthsNonneg]
  exact ⟨zero_le_one, by norm_num, ⟨zero_le_one, zero_le_one, trivial, trivial⟩, trivial⟩

/-- `T3` is ultrametric with common root-to-leaf distance `2`. -/
theorem T3_ultrametric : IsUltrametric (Fin 3) T3 := by
  refine ⟨2, fun x hx => ?_⟩
  simp only [T3, leaves, Finset.mem_union, Finset.mem_singleton] at hx
  rcases hx with (rfl | rfl) | rfl <;> simp [T3, rootDist, leaves] <;> norm_num

/-- On `T3`, the ranking of taxa `0` and `2` agrees between the original and modified
Shapley values. -/
theorem ranking3_agrees :
    shapleyFormula (pdGame (Fin 3) T3) 0 ≤ shapleyFormula (pdGame (Fin 3) T3) 2 ↔
      modifiedShapleyValue (Fin 3) T3 0 ≤ modifiedShapleyValue (Fin 3) T3 2 :=
  shapley_ranking_eq_modified_of_ultrametric (Fin 3) T3 T3_wellFormed T3_lengthsNonneg
    T3_ultrametric 0 2

/-- The reverse instance on `T3`, for the strict transfer lemmas below. -/
theorem ranking3_agrees21 :
    shapleyFormula (pdGame (Fin 3) T3) 2 ≤ shapleyFormula (pdGame (Fin 3) T3) 0 ↔
      modifiedShapleyValue (Fin 3) T3 2 ≤ modifiedShapleyValue (Fin 3) T3 0 :=
  shapley_ranking_eq_modified_of_ultrametric (Fin 3) T3 T3_wellFormed T3_lengthsNonneg
    T3_ultrametric 2 0

/-- On `T3`, a strict original ranking of taxa `0` and `2` gives a strict modified
ranking. -/
theorem modified3_lt_of_lt (h : shapleyFormula (pdGame (Fin 3) T3) 0 <
    shapleyFormula (pdGame (Fin 3) T3) 2) :
    modifiedShapleyValue (Fin 3) T3 0 < modifiedShapleyValue (Fin 3) T3 2 := by
  have hle : modifiedShapleyValue (Fin 3) T3 0 ≤ modifiedShapleyValue (Fin 3) T3 2 :=
    ranking3_agrees.mp (le_of_lt h)
  have hne : modifiedShapleyValue (Fin 3) T3 0 ≠ modifiedShapleyValue (Fin 3) T3 2 := by
    intro heq
    have h2 : shapleyFormula (pdGame (Fin 3) T3) 2 ≤ shapleyFormula (pdGame (Fin 3) T3) 0 :=
      ranking3_agrees21.mpr heq.symm.le
    exact absurd (le_antisymm (le_of_lt h) h2) (ne_of_lt h)
  exact lt_of_le_of_ne hle hne

/-- On `T3`, a strict modified ranking of taxa `0` and `2` gives a strict original
ranking. -/
theorem ranking3_lt_of_lt (h : modifiedShapleyValue (Fin 3) T3 0 <
    modifiedShapleyValue (Fin 3) T3 2) :
    shapleyFormula (pdGame (Fin 3) T3) 0 < shapleyFormula (pdGame (Fin 3) T3) 2 := by
  have hle : shapleyFormula (pdGame (Fin 3) T3) 0 ≤ shapleyFormula (pdGame (Fin 3) T3) 2 :=
    ranking3_agrees.mpr (le_of_lt h)
  have hne : shapleyFormula (pdGame (Fin 3) T3) 0 ≠ shapleyFormula (pdGame (Fin 3) T3) 2 := by
    intro heq
    have h2 : modifiedShapleyValue (Fin 3) T3 2 ≤ modifiedShapleyValue (Fin 3) T3 0 :=
      ranking3_agrees21.mp heq.symm.le
    exact absurd (le_antisymm (le_of_lt h) h2) (ne_of_lt h)
  exact lt_of_le_of_ne hle hne

/-- The worth of a finite coalition in `pdGame (Fin 3) T3` is its rooted phylogenetic
diversity. -/
private theorem T3_charFun (S : Finset (Fin 3)) :
    (pdGame (Fin 3) T3).charFun ↑S = rootedPD (Fin 3) T3 S := by
  have h : (Set.toFinite (↑S : Set (Fin 3))).toFinset = S :=
    Finset.coe_injective (Set.Finite.coe_toFinset _)
  exact congrArg (rootedPD (Fin 3) T3) h

/-- Rooted phylogenetic diversities of the coalitions of `T3`. -/
private theorem T3_pd_empty : rootedPD (Fin 3) T3 ∅ = 0 := by
  simp only [T3, rootedPD, leaves]
  norm_num
private theorem T3_pd0 : rootedPD (Fin 3) T3 {0} = 2 := by
  simp only [T3, rootedPD, leaves]
  norm_num
private theorem T3_pd1 : rootedPD (Fin 3) T3 {1} = 2 := by
  simp only [T3, rootedPD, leaves]
  norm_num
private theorem T3_pd2 : rootedPD (Fin 3) T3 {2} = 2 := by
  simp only [T3, rootedPD, leaves]
  norm_num
private theorem T3_pd01 : rootedPD (Fin 3) T3 {0, 1} = 3 := by
  simp only [T3, rootedPD, leaves]
  norm_num
private theorem T3_pd02 : rootedPD (Fin 3) T3 {0, 2} = 4 := by
  simp only [T3, rootedPD, leaves]
  norm_num
private theorem T3_pd12 : rootedPD (Fin 3) T3 {1, 2} = 4 := by
  simp only [T3, rootedPD, leaves]
  norm_num
private theorem T3_pd012 : rootedPD (Fin 3) T3 {0, 1, 2} = 5 := by
  simp only [T3, rootedPD, leaves]
  norm_num

/-- Shapley weights for three taxa. -/
private theorem T3_w1 : shapleyWeight 3 1 = 1 / 3 := by
  have f3 : Nat.factorial 3 = 6 := rfl
  unfold shapleyWeight; rw [f3]; norm_num
private theorem T3_w2 : shapleyWeight 3 2 = 1 / 6 := by
  have f3 : Nat.factorial 3 = 6 := rfl
  unfold shapleyWeight; rw [f3]; norm_num
private theorem T3_w3 : shapleyWeight 3 3 = 1 / 3 := by
  have f3 : Nat.factorial 3 = 6 := rfl
  unfold shapleyWeight; rw [f3]; norm_num

/-- The coalitions of `T3` containing taxon `0`, as an explicit sum. -/
private theorem T3_sum0 : ∀ f : Finset (Fin 3) → ℝ,
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => (0 : Fin 3) ∈ S), f S
    = f {0} + (f {0, 1} + (f {0, 2} + f {0, 1, 2})) := by
  intro f
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hfil : Finset.filter (fun S : Finset (Fin 3) => (0 : Fin 3) ∈ S)
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
      = {{0}, {0, 1}, {0, 2}, {0, 1, 2}} := by decide
  rw [huniv, hfil, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- The coalitions of `T3` containing taxon `2`, as an explicit sum. -/
private theorem T3_sum2 : ∀ f : Finset (Fin 3) → ℝ,
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S), f S
    = f {2} + (f {0, 2} + (f {1, 2} + f {0, 1, 2})) := by
  intro f
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hfil : Finset.filter (fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S)
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
      = {{2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [huniv, hfil, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- On `T3`, the original Shapley value of taxon `0` is `3 / 2`. -/
theorem T3_shapley0 : shapleyFormula (pdGame (Fin 3) T3) 0 = 3 / 2 := by
  have e00 : (({0} : Finset (Fin 3)).erase 0) = ∅ := by decide
  have e01 : (({0, 1} : Finset (Fin 3)).erase 0) = {1} := by decide
  have e02 : (({0, 2} : Finset (Fin 3)).erase 0) = {2} := by decide
  have e012 : (({0, 1, 2} : Finset (Fin 3)).erase 0) = {1, 2} := by decide
  have k0 : (({0} : Finset (Fin 3)).card = 1) := by decide
  have k01 : (({0, 1} : Finset (Fin 3)).card = 2) := by decide
  have k02 : (({0, 2} : Finset (Fin 3)).card = 2) := by decide
  have k012 : (({0, 1, 2} : Finset (Fin 3)).card = 3) := by decide
  rw [shapleyFormula_apply, T3_sum0]
  simp only [T3_charFun, e00, e01, e02, e012, k0, k01, k02, k012, Fintype.card_fin,
    T3_w1, T3_w2, T3_w3, T3_pd_empty, T3_pd0, T3_pd1, T3_pd2, T3_pd01, T3_pd02, T3_pd12,
    T3_pd012]
  norm_num

/-- On `T3`, the original Shapley value of taxon `2` is `2`. -/
theorem T3_shapley2 : shapleyFormula (pdGame (Fin 3) T3) 2 = 2 := by
  have e22 : (({2} : Finset (Fin 3)).erase 2) = ∅ := by decide
  have e02 : (({0, 2} : Finset (Fin 3)).erase 2) = {0} := by decide
  have e12 : (({1, 2} : Finset (Fin 3)).erase 2) = {1} := by decide
  have e012 : (({0, 1, 2} : Finset (Fin 3)).erase 2) = {0, 1} := by decide
  have k2 : (({2} : Finset (Fin 3)).card = 1) := by decide
  have k02 : (({0, 2} : Finset (Fin 3)).card = 2) := by decide
  have k12 : (({1, 2} : Finset (Fin 3)).card = 2) := by decide
  have k012 : (({0, 1, 2} : Finset (Fin 3)).card = 3) := by decide
  rw [shapleyFormula_apply, T3_sum2]
  simp only [T3_charFun, e22, e02, e12, e012, k2, k02, k12, k012, Fintype.card_fin,
    T3_w1, T3_w2, T3_w3, T3_pd_empty, T3_pd0, T3_pd1, T3_pd2, T3_pd01, T3_pd02, T3_pd12,
    T3_pd012]
  norm_num

/-- On `T3`, taxon `0` ranks strictly below taxon `2` under the original Shapley value. -/
theorem original3_strict : shapleyFormula (pdGame (Fin 3) T3) 0 <
    shapleyFormula (pdGame (Fin 3) T3) 2 := by
  rw [T3_shapley0, T3_shapley2, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc (3 : ℝ) < 3 + 1 := lt_add_one _
  _ = 2 * 2 := by norm_num

/-- On `T3`, taxon `0` ranks strictly below taxon `2` under the modified Shapley value,
derived from the strict original ranking. -/
theorem modified3_strict : modifiedShapleyValue (Fin 3) T3 0 <
    modifiedShapleyValue (Fin 3) T3 2 :=
  modified3_lt_of_lt original3_strict

end DomainsTest.Biology.PhylogeneticShapleyRanking
