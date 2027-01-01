/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Compression of a homeomorphism of bounded displacement

For `r > 0`, the radial coordinate is unchanged up to radius `r` and becomes
`2 * r * t / (r + t)` beyond it. After conjugation the displacement is
bounded by a constant times the distance to the boundary of the ball.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Filter _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

private def weight (r : ℝ) (x : E) := max (2 * r) (r + ‖x‖)

omit [NormedSpace ℝ E] in
private lemma weight_pos (hr : 0 < r) (x : E) : 0 < weight r x :=
  lt_of_lt_of_le (by linarith : 0 < 2 * r) (le_max_left _ _)

/-- The radial map with scale factor `2r / max (2r) (r + ‖x‖)`. -/
def compress (r : ℝ) (x : E) := (2 * r / weight r x) • x

private def expand (r : ℝ) (x : E) := max 1 (r / (2 * r - ‖x‖)) • x

theorem compress_eq (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) : compress r x = x := by
  rw [compress, weight, max_eq_left (by linarith), div_self (by linarith), one_smul]

private lemma norm_compress (hr : 0 < r) (x : E) :
    ‖compress r x‖ = 2 * r / weight r x * ‖x‖ := by
  have := weight_pos hr x
  rw [compress, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem compress_lt (hr : 0 < r) (x : E) : ‖compress r x‖ < 2 * r := by
  rw [norm_compress hr, div_mul_eq_mul_div, div_lt_iff₀ (weight_pos hr x)]
  exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (by linarith : ‖x‖ < r + ‖x‖)
    (le_max_right _ _)) (by positivity)

private lemma expand_compress (hr : 0 < r) (x : E) : expand r (compress r x) = x := by
  rcases le_total ‖x‖ r with hx | hx
  · rw [compress_eq hr hx, expand, max_eq_left ((div_le_iff₀ (by linarith)).mpr (by linarith)),
      one_smul]
  have hd : 0 < 2 * r - ‖compress r x‖ := sub_pos.mpr (compress_lt hr x)
  have hw : weight r x = r + ‖x‖ := max_eq_right (by linarith)
  have h : r / (2 * r - ‖compress r x‖) = (r + ‖x‖) / (2 * r) := by
    rw [div_eq_iff hd.ne', norm_compress hr, hw]
    field_simp
    ring
  rw [expand, h, max_eq_right ((le_div_iff₀ (by positivity)).mpr (by linarith)),
    compress, hw, smul_smul, show (r + ‖x‖) / (2 * r) * (2 * r / (r + ‖x‖)) = 1 by field_simp,
    one_smul]

theorem compress_injective (hr : 0 < r) : Function.Injective (compress (E := E) r) :=
  (show Function.LeftInverse (expand r) (compress r) from expand_compress hr).injective

private lemma compress_expand (hr : 0 < r) {x : E} (h : ‖x‖ < 2 * r) :
    compress r (expand r x) = x := by
  have hd := sub_pos.mpr h
  rcases le_total ‖x‖ r with hx | hx
  · rw [expand, max_eq_left ((div_le_iff₀ hd).mpr (by linarith)), one_smul, compress_eq hr hx]
  let s := r / (2 * r - ‖x‖)
  have hs : 1 ≤ s := (le_div_iff₀ hd).mpr (by linarith)
  have he : expand r x = s • x := by rw [expand, max_eq_right hs]
  have hw : weight r (s • x) = 2 * r * s := by
    rw [weight, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < s)]
    have hm := (div_eq_iff hd.ne').mp (show r / (2 * r - ‖x‖) = s from rfl)
    rw [max_eq_right (by nlinarith)]
    linarith
  rw [he, compress, hw, smul_smul, show 2 * r / (2 * r * s) * s = 1 by
    have : 0 < s := by linarith
    field_simp, one_smul]


private lemma scale_compress (hr : 0 < r) (x : E) :
    weight r x • compress r x = (2 * r) • x := by
  rw [compress, smul_smul, mul_div_cancel₀ _ (weight_pos hr x).ne']

private lemma edge (hr : 0 < r) {x y : E} {D : ℝ} (hd : dist x y ≤ D) :
    dist (compress r x) (compress r y) ≤ 2 * D / r * (2 * r - ‖compress r x‖) := by
  have hw := weight_pos hr x
  have hD := dist_nonneg.trans hd
  rw [dist_eq_norm] at hd ⊢
  have h₀ : |weight r y - weight r x| ≤ D := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa using hD
    · rw [add_sub_add_left_eq_sub, abs_sub_comm]
      exact (abs_norm_sub_norm_le x y).trans hd
  have h₁ : 2 * r * r ≤ weight r x * (2 * r - ‖compress r x‖) := by
    rw [norm_compress hr, mul_sub, ← mul_assoc (weight r x) (2 * r / weight r x),
      mul_div_cancel₀ _ hw.ne']
    have : r + ‖x‖ ≤ weight r x := le_max_right _ _
    nlinarith
  apply le_of_mul_le_mul_left _ hw
  have he : weight r x • (compress r x - compress r y) =
      (2 * r) • (x - y) + (weight r y - weight r x) • compress r y := by
    rw [smul_sub, smul_sub, sub_smul, scale_compress hr, scale_compress hr]
    abel
  calc
    _ = ‖weight r x • (compress r x - compress r y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    _ ≤ 2 * r * D + D * (2 * r) := by
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
        (mul_le_mul h₀ (compress_lt hr y).le (norm_nonneg _) hD)
    _ = 2 * D / r * (2 * r * r) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_left_comm (weight r x)]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)

private def inside (r : ℝ) (f : E ≃ₜ E) (x : E) :=
  if ‖x‖ < 2 * r then compress r (f (expand r x)) else x

private lemma inside_compress (hr : 0 < r) (f : E ≃ₜ E) (x : E) :
    inside r f (compress r x) = compress r (f x) := by
  rw [inside, ite_eq_left (compress_lt hr x), expand_compress hr]

private lemma inside_left (hr : 0 < r) (f : E ≃ₜ E) :
    Function.LeftInverse (inside r f.symm) (inside r f) := by
  intro x
  by_cases h : ‖x‖ < 2 * r
  · rw [← compress_expand hr h, inside_compress hr, inside_compress hr, f.symm_apply_apply]
  simp only [inside, ite_eq_right h]

private lemma continuous_inside (hr : 0 < r) (f : E ≃ₜ E) {D : ℝ} (hd : ∀ x, dist (f x) x ≤ D) :
    Continuous (inside r f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ‖x‖ < 2 * r
  · have hc : Continuous (compress (E := E) r) := by
      unfold compress weight
      have h (y : E) : max (2 * r) (r + ‖y‖) ≠ 0 := (weight_pos hr y).ne'
      fun_prop
    have he : ContinuousAt (expand r) x := by
      unfold expand
      have : 2 * r - ‖x‖ ≠ 0 := (sub_pos.mpr hx).ne'
      fun_prop
    apply (hc.continuousAt.comp (f.continuous.continuousAt.comp he)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact ite_eq_left hy
  let b (y : E) := 2 * D / r * max 0 (2 * r - ‖y‖) + dist y x
  have hb : Continuous b := by unfold b; fun_prop
  have hz : b x = 0 := by simp [b, max_eq_left (sub_nonpos.mpr (le_of_not_gt hx))]
  rw [ContinuousAt, show inside r f x = x from ite_eq_right hx, tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto b (𝓝 x) (𝓝 0) from hz ▸ hb.continuousAt) (fun _ => dist_nonneg)
  intro y
  apply (dist_triangle (inside r f y) y x).trans
  unfold b
  apply add_le_add_left
  by_cases hy : ‖y‖ < 2 * r
  · rw [max_eq_right (sub_pos.mpr hy).le]
    have h := edge hr ((dist_comm _ _).le.trans (hd (expand r y)))
    rw [dist_comm, compress_expand hr hy] at h
    rwa [inside, ite_eq_left hy]
  simp [inside, hy, max_eq_left (sub_nonpos.mpr (le_of_not_gt hy))]

theorem mem_compress_range (hr : 0 < r) {x : E} (hx : ‖x‖ < 2 * r) :
    x ∈ Set.range (compress r) := ⟨_, compress_expand hr hx⟩

/-- For `r > 0`, conjugate a homeomorphism of a real normed space with displacement
bounded by `D` into the open ball of radius `2r` at zero, fixing its complement pointwise. -/
theorem compression (hr : 0 < r) (f : E ≃ₜ E) {D : ℝ} (hd : ∀ x, dist (f x) x ≤ D) :
    ∃ g : E ≃ₜ E, (∀ x, g (compress r x) = compress r (f x)) ∧
      ∀ x, 2 * r ≤ ‖x‖ → g x = x := by
  have hi (x : E) : dist (f.symm x) x ≤ D := by
    simpa [dist_comm] using hd (f.symm x)
  exact ⟨⟨⟨_, _, inside_left hr f, inside_left hr f.symm⟩, continuous_inside hr f hd,
    continuous_inside hr f.symm hi⟩, inside_compress hr f, fun _ h => ite_eq_right (not_lt.mpr h)⟩

end MathlibExt.Topology.Manifold.SphereSimplicity
