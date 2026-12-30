/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauHeight
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauLeft
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauUpperEdge

/-!
# A Landau formula from the right edge

For a Selberg derivative omitting the chosen value on the two exterior regions, it remains to
compute a vertical integral on one far right line. All errors, including a possibly singular
upper cutoff, are controlled by the moving disk estimates.
-/

open Filter Asymptotics Complex RectilinearRectangle

namespace MetaMathlibExt.Landau

private lemma bounded_error {g : ℝ → ℂ} (K : ℝ) (h : ∀ᶠ t in atTop, ‖g t‖ ≤ K) :
    g =O[atTop] Real.log := by
  refine isBigO_iff.mpr ⟨|K|, ?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht hl
  exact ht.trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
    (hl.trans (le_abs_self _))))

private lemma shifted_error {g : ℝ → ℂ} {V : ℝ → ℝ} (hv : ∀ t, V t ∈ Set.Ioo t (t + 1))
    (K : ℝ) (h : ∀ᶠ t in atTop, ‖g t‖ ≤ K * Real.log (V t)) : g =O[atTop] Real.log := by
  refine isBigO_iff.mpr ⟨|K| * 2, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with t ht h₂
  have hV := hv t
  have h₁ : 1 ≤ V t := by linarith [hV.1]
  have hlog := Real.log_le_log (zero_lt_one.trans_le h₁) (by nlinarith [hV.2] : V t ≤ t ^ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [mul_assoc, Real.norm_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ t))]
  exact ht.trans (mul_le_mul (le_abs_self _) hlog (Real.log_nonneg h₁) (abs_nonneg _))

private lemma assemble {Z V H J R : ℝ → ℂ} (c D : ℂ) (U : ℝ)
    (hZ : (fun t ↦ Z t - V t) =O[atTop] Real.log)
    (hH : H =O[atTop] Real.log) (hJ : J =O[atTop] Real.log)
    (hR : (fun t : ℝ ↦ R t - t * c) =O[atTop] Real.log)
    (he : ∀ᶠ t in atTop, D - H t + I * R t - I * J t = (2 * Real.pi : ℂ) * I * (V t - Z U)) :
    (fun t : ℝ ↦ Z t - (↑(t / (2 * Real.pi)) : ℂ) * c) =O[atTop] Real.log := by
  let p := (2 * Real.pi : ℂ) * I
  have hD : (fun _ : ℝ ↦ D + p * Z U) =O[atTop] Real.log :=
    bounded_error ‖D + p * Z U‖ (Eventually.of_forall fun _ ↦ le_rfl)
  have h₀ := ((hZ.const_mul_left p).add (hD.sub hH)).add ((hR.sub hJ).const_mul_left I)
  refine (h₀.const_mul_left p⁻¹).congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with t ht
  change p⁻¹ * (p * (Z t - V t) + (D + p * Z U - H t) + I * (R t - t * c - J t)) = _
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel_left₀ hp]
  have hcancel : p * ((↑(t / (2 * Real.pi)) : ℂ) * c) = I * (t * c) := by
    unfold p
    push_cast
    have hpi := ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
  rw [mul_sub p (Z t) ((↑(t / (2 * Real.pi)) : ℂ) * c), hcancel]
  unfold p
  linear_combination ht

/-- Let `f` have finitely many zeros on compact sets, be analytic above height `τ`, and have
all zeros there strictly in `(E₂,E₁)`. Suppose the moving disk bounds hold with `C > 0` about
`B+it`, where `E₁+1 ≤ B`. If the vertical height integral of `x^z f'/f` on `re z=B` differs
from the interval length times `c` by a bounded amount on every upward segment, then for
`x > 1` the weighted zero sum up to `t` equals `tc/(2π)` with error `O(log t)`. -/
public theorem weightedZeroSum_of_right_integral {f : ℂ → ℂ} {B E₂ E₁ τ T C x : ℝ} {c : ℂ}
    (hfin : ∀ S : Set ℂ, IsCompact S → {z ∈ S | f z = 0}.Finite) (hx : 1 < x)
    (hf : ∀ z : ℂ, τ < z.im → AnalyticAt ℂ f z)
    (hloc : ∀ z : ℂ, τ < z.im → f z = 0 → E₂ < z.re ∧ z.re < E₁)
    (hb : E₁ + 1 ≤ B) (hC : 0 < C) (h : HasLandauDiskBounds f B E₂ E₁ T C)
    (hr : ∃ M : ℝ, ∀ a b : ℝ, a ≤ b →
      ‖(∫ t in a..b, (x : ℂ) ^ ((B : ℂ) + t * I) * logDeriv f (B + t * I)) -
        (↑(b - a) : ℂ) * c‖ ≤ M) :
    (fun t : ℝ ↦ weightedZeroSum f E₂ E₁ x t - (↑(t / (2 * Real.pi)) : ℂ) * c)
      =O[atTop] Real.log := by
  let A := min E₂ B - 1
  have ha : A + 1 ≤ E₂ := by simp [A]
  have hab : A ≤ B := by unfold A; linarith [min_le_right E₂ B]
  let d := B - A + 1
  have hd : 1 ≤ d := by unfold d; linarith
  obtain ⟨U, hu, hU⟩ := exists_height hfin A B (max (max T τ) (max (100 * d) (Real.exp 1)))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hu.1
  obtain ⟨hT, hτ⟩ := max_lt_iff.mp h₁
  obtain ⟨hdU, heU⟩ := max_lt_iff.mp h₂
  have hu₀ := (Real.exp_pos 1).trans heU
  have hreg (z : ℂ) (hz : U ≤ z.im) := hf z (hτ.trans_le hz)
  have hstrip (z : ℂ) (hz : U ≤ z.im) := hloc z (hτ.trans_le hz)
  have hleft (z : ℂ) (hz : z.re ≤ A) (hz' : U ≤ z.im) : AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    ⟨hreg z hz', fun he ↦ by linarith [(hstrip z hz' he).1]⟩
  obtain ⟨L, hL⟩ := h.exists_norm_left_integral_le hC hx ha hab (le_refl d)
    hdU.le hT.le heU.le hleft
  obtain ⟨P, hP⟩ := h.exists_norm_top_integral_le hx ha hb hab (le_refl d)
  obtain ⟨M, hM⟩ := hr
  choose V hv hV using exists_height hfin A B
  let F (z : ℂ) := (x : ℂ) ^ z * logDeriv f z
  let H (t : ℝ) := ∫ y in A..B, F (y + t * I)
  let J (a t : ℝ) := ∫ y in U..V t, F (a + y * I)
  let Z := weightedZeroSum f E₂ E₁ x
  refine assemble (Z := Z) (V := fun t ↦ Z (V t)) (H := fun t ↦ H (V t)) (J := J A)
    (R := J B) c (H U) U ?_ ?_ ?_ ?_ ?_
  · apply shifted_error hv (C * d * x ^ B)
    filter_upwards [eventually_ge_atTop U] with t ht
    obtain ⟨hl, hr⟩ := hv t
    have hUV := ht.trans hl.le
    rw [norm_sub_rev]
    exact (norm_weightedZeroSum_sub_le hfin h hx (by linarith) hd
      (by unfold d at *; linarith) (hu₀.trans_le ht) hl.le hr.le (hT.le.trans hUV)
        (hdU.le.trans hUV)).trans (by apply le_of_eq; ring)
  · apply shifted_error hv P
    filter_upwards [eventually_ge_atTop U] with t ht
    have hUV := ht.trans (hv t).1.le
    exact hP _ (hT.le.trans hUV) (hdU.le.trans hUV) fun z h₁ h₂ e ↦
      ⟨hreg z (by rw [e]; exact hUV), hV t z h₁ h₂ e⟩
  · apply shifted_error hv L
    filter_upwards [eventually_ge_atTop U] with t ht
    exact hL (V t) (ht.trans (hv t).1.le)
  · apply bounded_error (M + (1 + U) * ‖c‖)
    filter_upwards [eventually_ge_atTop U] with t ht
    have he : J B t - t * c = (J B t - (↑(V t - U) : ℂ) * c) + ↑(V t - U - t) * c := by
      push_cast; ring
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add (hM U (V t) (ht.trans (hv t).1.le))
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hv t).1],
      by linarith [(hv t).2]⟩) (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop U] with t ht
    simpa only [boundaryIntegral, ofBounds_first_re, ofBounds_second_re, ofBounds_first_im,
      ofBounds_second_im, smul_eq_mul, H, Z, J, F] using boundaryIntegral_eq_sub hfin hx
        (by linarith : A < E₂) (by linarith : E₁ < B) hab hu₀ (ht.trans (hv t).1.le)
        hreg hstrip hU (hV t)

end MetaMathlibExt.Landau
