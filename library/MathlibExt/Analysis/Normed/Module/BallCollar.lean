/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UnitInterval

/-!
# A closed ball with a collar attached along its boundary sphere

For a real normed space `V`, `Metric.ballCollar V` is the closed unit ball with a collar
`sphere 0 1 × [0, 1]` attached along its boundary sphere, modelled as the subspace of
`closedBall 0 1 × [0, 1]` of points at height zero or on the unit sphere. The radial expansion
`(x, t) ↦ (1 + t) • x` is a continuous bijection onto the closed ball of radius two, and a
homeomorphism when `V` is finite-dimensional (`Metric.ballCollarHomeomorph`). It sends the
outer face at height one onto the sphere of radius two.

Budney and Gabai attach such a collar to the boundary of an ordered simplex in Definition 12.11.
The results here are derived here; that definition is not used.

## References

* R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021),
  Definition 12.11, https://arxiv.org/abs/1912.09029v3
-/

@[expose] public noncomputable section

open Metric Set
open scoped unitInterval

namespace Metric

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The closed unit ball with the collar `sphere 0 1 × [0, 1]` attached along its boundary
sphere: the points of `closedBall 0 1 × [0, 1]` at height zero or on the unit sphere. -/
def ballCollar : Set (closedBall (0 : V) 1 × I) :=
  {z | z.2 = 0 ∨ ‖(z.1 : V)‖ = 1}

variable {V}

/-- The radial expansion `(x, t) ↦ (1 + t) • x` of the collared unit ball onto the closed ball
of radius two. -/
def ballCollarExpand (z : ballCollar V) : closedBall (0 : V) 2 :=
  ⟨(1 + (z.1.2 : ℝ)) • (z.1.1 : V), by
    obtain ⟨ht₀, ht₁⟩ := z.1.2.2
    have hx : ‖(z.1.1 : V)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.1.1.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 1 + z.1.2)]⟩

@[simp]
lemma coe_ballCollarExpand (z : ballCollar V) :
    (ballCollarExpand z : V) = (1 + (z.1.2 : ℝ)) • (z.1.1 : V) :=
  rfl

lemma continuous_ballCollarExpand : Continuous (ballCollarExpand (V := V)) := by
  apply Continuous.subtype_mk
  fun_prop

/-- The height of a point of the collar is recovered from the norm of its expansion. -/
lemma max_zero_norm_ballCollarExpand_sub_one (z : ballCollar V) :
    max 0 (‖(ballCollarExpand z : V)‖ - 1) = z.1.2 := by
  obtain ⟨ht₀, ht₁⟩ := z.1.2.2
  rw [coe_ballCollarExpand, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rcases z.2 with h | h
  · have hx : ‖(z.1.1 : V)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.1.1.2
    rw [h]
    simpa using hx
  · rw [h, mul_one, add_sub_cancel_left, max_eq_right ht₀]

lemma injective_ballCollarExpand : Function.Injective (ballCollarExpand (V := V)) := by
  intro z w h
  have ht : (z.1.2 : ℝ) = w.1.2 := by
    rw [← max_zero_norm_ballCollarExpand_sub_one z, ← max_zero_norm_ballCollarExpand_sub_one w, h]
  have hx := congrArg Subtype.val h
  simp only [coe_ballCollarExpand, ← ht] at hx
  have hne : 1 + (z.1.2 : ℝ) ≠ 0 := by linarith [z.1.2.2.1]
  exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective V hne hx)) (Subtype.ext ht))

lemma surjective_ballCollarExpand : Function.Surjective (ballCollarExpand (V := V)) := by
  intro w
  have hw : ‖(w : V)‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  by_cases h : ‖(w : V)‖ ≤ 1
  · exact ⟨⟨(⟨w, mem_closedBall_zero_iff.mpr h⟩, 0), Or.inl rfl⟩, Subtype.ext (by simp)⟩
  · have hpos : 0 < ‖(w : V)‖ := by linarith
    have hu : ‖‖(w : V)‖⁻¹ • (w : V)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    refine ⟨⟨(⟨_, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨‖(w : V)‖ - 1, by constructor <;> linarith⟩),
      Or.inr hu⟩, Subtype.ext ?_⟩
    simp [smul_smul, hpos.ne']

variable [FiniteDimensional ℝ V]

instance : CompactSpace (ballCollar V) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : CompactSpace (closedBall (0 : V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_iff_compactSpace.mp
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact

variable (V) in
/-- The collared unit ball of a finite-dimensional real normed space is homeomorphic to the
closed ball of radius two, by the radial expansion `(x, t) ↦ (1 + t) • x`. -/
def ballCollarHomeomorph : ballCollar V ≃ₜ closedBall (0 : V) 2 :=
  Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective _ ⟨injective_ballCollarExpand, surjective_ballCollarExpand⟩)
    continuous_ballCollarExpand

@[simp]
lemma coe_ballCollarHomeomorph_apply (z : ballCollar V) :
    (ballCollarHomeomorph V z : V) = (1 + (z.1.2 : ℝ)) • (z.1.1 : V) :=
  rfl

/-- The homeomorphism `ballCollarHomeomorph` sends exactly the outer face at height one onto the
sphere of radius two. -/
lemma norm_ballCollarHomeomorph_eq_two_iff (z : ballCollar V) :
    ‖(ballCollarHomeomorph V z : V)‖ = 2 ↔ z.1.2 = 1 := by
  have h := max_zero_norm_ballCollarExpand_sub_one z
  have hw : ‖(ballCollarExpand z : V)‖ ≤ 2 := mem_closedBall_zero_iff.mp (ballCollarExpand z).2
  change ‖(ballCollarExpand z : V)‖ = 2 ↔ _
  rw [← Subtype.coe_inj, Set.Icc.coe_one, ← h]
  constructor
  · intro he
    rw [he]
    norm_num
  · intro he
    have : ‖(ballCollarExpand z : V)‖ - 1 = 1 := by
      rcases le_total 0 (‖(ballCollarExpand z : V)‖ - 1) with h' | h'
      · rwa [max_eq_right h'] at he
      · rw [max_eq_left h'] at he
        norm_num at he
    linarith

end Metric
