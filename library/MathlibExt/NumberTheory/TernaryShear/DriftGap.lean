/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.ClosedGap
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic.Linarith

/-!
# A gap along a continuous pencil

If adding a continuous multiple of the last coordinate square to `J`,
starting at zero, maintains a positive gap in a fixed invertible frame, the
multiple must vanish everywhere. Otherwise a sign change on a real ray
gives one on an integral column.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology Polynomial

namespace MathlibExt.NumberTheory.TernaryShear

private theorem round_ray (v : Vec) :
    ∃ n : ℝ → IVec, Tendsto (fun r => r⁻¹ • embed (n r)) atTop (𝓝 v) := by
  refine ⟨fun r i => ⌊r * v i⌋, tendsto_pi_nhds.mpr fun i => ?_⟩
  have hl : Tendsto (fun r : ℝ => v i - r⁻¹) atTop (𝓝 (v i)) := by
    simpa using (tendsto_const_nhds (x := v i)).sub tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with r hr
    change v i - r⁻¹ ≤ r⁻¹ * (⌊r * v i⌋ : ℝ)
    rw [le_inv_mul_iff₀ hr, mul_sub, mul_inv_cancel₀ hr.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with r hr
    change r⁻¹ * (⌊r * v i⌋ : ℝ) ≤ v i
    rw [inv_mul_le_iff₀ hr]
    exact Int.floor_le _

private theorem sign_on_columns {ε : ℝ} (he : 0 < ε) {y : Mat}
    {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (hg : ∀ s, Gap ε (pull (J + E (f s)) y)) (s : ℝ) (n : IVec) :
    0 ≤ value (form y) (embed n) * value (pull (J + E (f s)) y) (embed n) := by
  by_cases hn : n = 0
  · simp [hn, value, MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence.quadForm]
  let v := y *ᵥ embed n
  let a := fun t => value J v + f t * v 2 ^ 2
  have ha : Continuous a := continuous_const.add (hf.mul continuous_const)
  have h (t) : value (pull (J + E (f t)) y) (embed n) = a t := by
    rw [value_pull, value_add, value_E]
  rw [h, form, value_pull, show value J (y *ᵥ embed n) = a 0 by simp [a, v, h0]]
  by_contra! hneg
  have hm : 0 ∈ uIcc (a 0) (a s) := by
    rw [mem_uIcc]
    rcases mul_neg_iff.mp hneg with ⟨hp, hm⟩ | ⟨hm, hp⟩
    · exact Or.inr ⟨hm.le, hp.le⟩
    · exact Or.inl ⟨hm.le, hp.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc ha.continuousOn hm
  have hbound := hg t n hn
  rw [h, ht, abs_zero] at hbound
  exact he.not_ge hbound

/-- In a fixed invertible frame, if `J + E (f s)` has a common positive gap
on nonzero integral columns for all real `s`, and `f` is continuous with
`f 0 = 0`, then `f` vanishes everywhere. -/
theorem pencil_zero {ε : ℝ} (he : 0 < ε) {y : Mat} (hy : IsUnit y.det)
    {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (hg : ∀ s, Gap ε (pull (J + E (f s)) y)) (s : ℝ) : f s = 0 := by
  let x : Vec := ![-f s / 4, 0, 1]
  let D := pull (J + E (f s)) y
  let b := fun v => value (form y) v * value D v
  have hb : Continuous b := (continuous_value continuous_const continuous_id).mul
    (continuous_value continuous_const continuous_id)
  obtain ⟨n, hn⟩ := round_ray (y⁻¹ *ᵥ x)
  have h : 0 ≤ b (y⁻¹ *ᵥ x) := by
    apply ge_of_tendsto ((hb.tendsto _).comp hn)
    refine .of_forall fun r => ?_
    change 0 ≤ value (form y) _ * value D _
    rw [value_smul, value_smul, mul_mul_mul_comm]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (sign_on_columns he hf h0 hg s (n r))
  dsimp only [b, D, form] at h
  rw [value_pull, value_pull, mulVec_mulVec, mul_nonsing_inv y hy, one_mulVec,
    value_add, value_E, value_J] at h
  simp [x] at h
  nlinarith [sq_nonneg (f s)]

/-- For a positive-degree real polynomial `p` vanishing at zero, the forms
`J + E (p.eval s)` cannot have a uniform positive gap for all real `s`
in a fixed invertible frame, by
`Polynomial.abs_tendsto_atTop`. -/
theorem no_polynomial_gap {ε : ℝ} (he : 0 < ε) {y : Mat} (hy : IsUnit y.det)
    {p : ℝ[X]} (hp : 0 < p.degree) (h0 : p.eval 0 = 0) :
    ¬ ∀ s, Gap ε (pull (J + E (p.eval s)) y) := by
  intro hg
  obtain ⟨s, hs⟩ := ((abs_tendsto_atTop hp).eventually (eventually_gt_atTop 0)).exists
  exact (abs_pos.mp hs) (pencil_zero he hy p.continuous h0 hg s)

end MathlibExt.NumberTheory.TernaryShear
