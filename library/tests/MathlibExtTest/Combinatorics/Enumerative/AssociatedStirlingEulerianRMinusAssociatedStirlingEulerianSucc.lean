/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc

/-! # Tests for the recurrence for permutations with cycle lengths at most `r` -/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc

/-- Cycle-length characterization of `IsRMinusAssociatedCyclePerm`, in a form `decide`
can evaluate: `cycleType` does not reduce in the kernel, so values are computed
through `SameCycle` classes. Adapted from the proof module's private `isRMinus_iff`. -/
private theorem isRMinus_iff_computable {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm r n σ ↔
      ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ≤ r := by
  have key : ∀ i, σ i ≠ i →
      Finset.univ.filter (σ.SameCycle i) = (σ.cycleOf i).supportFinset := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.Perm.mem_supportFinset_cycleOf_iff]
    exact ⟨fun h => ⟨h, Equiv.Perm.mem_supportFinset_iff.mpr hi⟩, fun h => h.1⟩
  have fixed : ∀ i, σ i = i → Finset.univ.filter (σ.SameCycle i) = {i} := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact (h.eq_of_left hi).symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl σ j
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : σ i = i
    · rw [fixed i hi, Finset.card_singleton]
      exact h1 i hi
    · rw [key i hi]
      apply h2
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf i, Finset.mem_val.mpr
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_supportFinset_iff.mpr hi)),
        rfl⟩
  · intro h
    constructor
    · intro i hi
      have hle := h i
      rw [fixed i hi, Finset.card_singleton] at hle
      exact hle
    · intro k hk
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_val.mp hc
      obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hca : c = σ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc'
      have hσa : σ a ≠ a :=
        Equiv.Perm.mem_supportFinset_iff.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' ha)
      simp only [Function.comp_apply]
      rw [hca, ← key a hσa]
      exact h a

/-- Computable form of `rMinusAssociatedStirlingEulerian`. -/
private theorem rMinus_eq_computable_card (r n m : ℕ) :
    rMinusAssociatedStirlingEulerian r n m =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ≤ r)).filter
        (fun σ => excedanceCount n σ = m)).card := by
  unfold rMinusAssociatedStirlingEulerian
  congr 1
  congr 1
  exact Finset.filter_congr (fun σ _ => isRMinus_iff_computable σ)

-- Circular factors in the `r = 3`, `n = 2`, `m = 1` instance below: the `j = 1`
-- summand uses `C_{2,0}` and `C_{2,1}`, the `j = 2` summand `C_{3,0}` and `C_{3,1}`.
example : circularEulerian 2 0 = 0 := by decide

example : circularEulerian 2 1 = 1 := by decide

example : circularEulerian 3 0 = 0 := by decide

example : circularEulerian 3 1 = 1 := by decide

-- `r = 3`, `n = 2`, `m = 1`: every permutation of `3` has cycle lengths at most
-- `3`, so the left side is the Eulerian number `A(3, 1) = 4`.
example : rMinusAssociatedStirlingEulerian 3 (2 + 1) 1 = 4 := by
  rw [rMinus_eq_computable_card]
  decide

-- The right-hand side of the same instance: the `j = 1` summand is `2`, the
-- `j = 2` summand is `1` and the fixed-point term is `1`.
example : (∑ j ∈ Finset.Icc 1 (3 - 1), (2 : ℕ).choose j *
    ∑ i ∈ Finset.range (1 + 1),
      circularEulerian (j + 1) i * rMinusAssociatedStirlingEulerian 3 (2 - j) (1 - i) +
    rMinusAssociatedStirlingEulerian 3 2 1) = 4 := by
  simp only [rMinus_eq_computable_card]
  decide

-- `r = 2`, `n = 2`, `m = 1`: the permutations of `3` with cycle lengths at most
-- `2` and one excedance are the three transpositions.
example : rMinusAssociatedStirlingEulerian 2 (2 + 1) 1 = 3 := by
  rw [rMinus_eq_computable_card]
  decide

-- The right-hand side of the same instance: the single `j = 1` summand is `2`
-- and the fixed-point term is `1`.
example : (∑ j ∈ Finset.Icc 1 (2 - 1), (2 : ℕ).choose j *
    ∑ i ∈ Finset.range (1 + 1),
      circularEulerian (j + 1) i * rMinusAssociatedStirlingEulerian 2 (2 - j) (1 - i) +
    rMinusAssociatedStirlingEulerian 2 2 1) = 3 := by
  simp only [rMinus_eq_computable_card]
  decide

-- `r = 4`, `n = 1`, `m = 1`: here `r - 1 = 3 > n`, so the `j = 2, 3` summands
-- vanish because `choose 1 2 = choose 1 3 = 0`, with `1 - j` truncated to `0`.
example : (1 : ℕ).choose 2 = 0 := by decide

example : (1 : ℕ).choose 3 = 0 := by decide

example : (1 : ℕ).choose 2 *
    ∑ i ∈ Finset.range (1 + 1),
      circularEulerian (2 + 1) i * rMinusAssociatedStirlingEulerian 4 (1 - 2) (1 - i) = 0 := by
  simp only [rMinus_eq_computable_card]
  decide

example : (1 : ℕ).choose 3 *
    ∑ i ∈ Finset.range (1 + 1),
      circularEulerian (3 + 1) i * rMinusAssociatedStirlingEulerian 4 (1 - 3) (1 - i) = 0 := by
  simp only [rMinus_eq_computable_card]
  decide

-- Both sides of the `r = 4`, `n = 1`, `m = 1` instance equal `1`.
example : rMinusAssociatedStirlingEulerian 4 (1 + 1) 1 = 1 := by
  rw [rMinus_eq_computable_card]
  decide

example : (∑ j ∈ Finset.Icc 1 (4 - 1), (1 : ℕ).choose j *
    ∑ i ∈ Finset.range (1 + 1),
      circularEulerian (j + 1) i * rMinusAssociatedStirlingEulerian 4 (1 - j) (1 - i) +
    rMinusAssociatedStirlingEulerian 4 1 1) = 1 := by
  simp only [rMinus_eq_computable_card]
  decide

-- Two separated points and one unmarked point: only the identity and the two
-- transpositions involving the unmarked point contribute, with weights 1, 2, 2.
example : (∑ σ ∈ Finset.univ.filter (fun σ => IsRMinusAssociatedCyclePerm 2 3 σ ∧
    FirstPointsInDistinctCycles 2 3 σ), (2 : ℕ) ^ excedanceCount 3 σ) = 5 := by
  rw [rMinusFirstPoints_weight_succ (2 : ℕ) 2 1 1]
  simp only [isRMinus_iff_computable]
  decide

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
