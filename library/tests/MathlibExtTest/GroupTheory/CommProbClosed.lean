/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CommProbClosed
public import Mathlib

/-! # Tests for the closedness of the set of commuting probabilities -/

@[expose] public section

open Filter Topology MathlibExt.GroupTheory.CommProbClosedWanted.GroupTheory

namespace MathlibExtTest.GroupTheory.CommProbClosed

/-- A limit of commuting probabilities of groups is the commuting probability of a group. -/
theorem exists_commProb_eq_of_tendsto (G : ℕ → Type) [∀ n, Group (G n)] {ℓ : ℝ}
    (h : Tendsto (fun n => (commProb (G n) : ℝ)) atTop (𝓝 ℓ)) :
    ∃ (H : Type) (_ : Group H), (commProb H : ℝ) = ℓ :=
  commProb_closed.mem_of_tendsto h (Eventually.of_forall fun n => ⟨G n, inferInstance, rfl⟩)

/-- The dihedral groups of order `2 * (2 * n + 1)` have commuting probabilities
`1 / 4 + 3 / (4 * (2 * n + 1))`, which are all larger than `1 / 4` and tend to `1 / 4`; so `1 / 4`
is the commuting probability of a group, and this group is finite. -/
example : ∃ (H : Type) (_ : Group H), Finite H ∧ (commProb H : ℝ) = 1 / 4 := by
  have hval : ∀ n : ℕ, (commProb (DihedralGroup (2 * n + 1)) : ℝ) =
      1 / 4 + 3 / 4 / ((2 * n + 1 : ℕ) : ℝ) := by
    intro n
    rw [DihedralGroup.commProb_odd (odd_two_mul_add_one n)]
    have : (0 : ℝ) < (2 * n + 1 : ℕ) := by positivity
    push_cast
    field_simp
  have hlim : Tendsto (fun n : ℕ => (commProb (DihedralGroup (2 * n + 1)) : ℝ)) atTop
      (𝓝 (1 / 4)) := by
    simp_rw [hval]
    have h0 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (3 / 4 : ℝ)).comp
        (tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩)
    simpa using tendsto_const_nhds.add h0
  obtain ⟨H, hH, hHval⟩ := exists_commProb_eq_of_tendsto _ hlim
  refine ⟨H, hH, ?_, hHval⟩
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  rw [commProb_eq_zero_of_infinite] at hHval
  norm_num at hHval

/-- The groups `DihedralGroup.Product (DihedralGroup.reciprocalFactors (n + 1))` have
commuting probabilities `1 / (n + 1)`, which tend to `0`; so `0` is the commuting probability
of a group, and this group is infinite, since finite groups have positive commuting
probability. -/
example : ∃ (H : Type) (_ : Group H), (commProb H : ℝ) = 0 ∧ Infinite H := by
  have hlim : Tendsto (fun n : ℕ =>
      (commProb (DihedralGroup.Product (DihedralGroup.reciprocalFactors (n + 1))) : ℝ)) atTop
      (𝓝 0) := by
    simp_rw [DihedralGroup.commProb_reciprocal]
    push_cast
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨H, hH, hHval⟩ := exists_commProb_eq_of_tendsto _ hlim
  refine ⟨H, hH, hHval, ?_⟩
  rw [← not_finite_iff_infinite]
  intro hfin
  have := commProb_pos H
  rw [Rat.cast_eq_zero.1 hHval] at this
  exact lt_irrefl 0 this

end MathlibExtTest.GroupTheory.CommProbClosed
