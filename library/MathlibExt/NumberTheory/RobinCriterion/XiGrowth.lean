/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.RiemannXi
public import MathlibExt.NumberTheory.RobinCriterion.RealAxis
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Growth of the centered xi function on large circles

For all sufficiently large radii `R` and every `z` with `‖z‖ = R`, the norm of centered xi is
at most `exp (4 R log R)` times its central norm. Use reflection to stay to the right of the
center. The polar factor cancels against the zeta bound, and shifting gamma to a fixed
interval bounds the remaining growth.
-/

namespace MetaMathlibExt.Robin

/-- The entire xi function in the coordinate centered at `1/2`. -/
@[expose] public noncomputable def centeredXi (z : ℂ) := RiemannXi.riemannXi (1 / 2 + z)

/-- The centered xi function is differentiable on the whole complex plane by
`RiemannXi.differentiable_riemannXi` and translation. -/
public theorem differentiable_centeredXi : Differentiable ℂ centeredXi :=
  RiemannXi.differentiable_riemannXi.comp (differentiable_id.const_add _)

/-- Reflection of xi about `1/2` by `RiemannXi.riemannXi_one_sub` makes the
centered xi function even. -/
public theorem centeredXi_even (z : ℂ) : centeredXi (-z) = centeredXi z := by
  unfold centeredXi
  rw [show 1 / 2 + -z = 1 - (1 / 2 + z) by ring, RiemannXi.riemannXi_one_sub]

/-- On the open right half-plane away from one, xi factors as the product of
`s(s-1)/2`, the real-place gamma factor, and zeta. This expands the completed
zeta factor in `RiemannXi.riemannXi_eq_mul_completedRiemannZeta`. -/
public theorem xi_factor {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    RiemannXi.riemannXi s = s * (s - 1) / 2 * (s.Gammaℝ * riemannZeta s) := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [RiemannXi.riemannXi_eq_mul_completedRiemannZeta h0 h1, riemannZeta_def_of_ne_zero h0,
    mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)]

/-- The xi function does not vanish at the center of the critical strip. -/
public theorem centeredXi_zero_ne : centeredXi 0 ≠ 0 := by
  have h : riemannZeta (1 / 2) ≠ 0 := by
    simpa using zeta_ne_zero_real (x := 1 / 2) (by norm_num) (by norm_num)
  have hp : 0 < (1 / 2 : ℂ).re := by norm_num
  rw [centeredXi, add_zero, xi_factor hp (by norm_num)]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hp) h)

private theorem gamma_estimate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : ℝ, 1 / 4 ≤ x → x ≤ R →
      Real.Gamma x ≤ C * R ^ (Nat.ceil R) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun _ hx => lt_of_lt_of_le
      (by norm_num : (0 : ℝ) < 1 / 4) hx.1))
  let C := max 1 K
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun R hR => ?_⟩
  have aux (m : ℕ) (x : ℝ) (hx : 1 / 4 ≤ x) (hxR : x ≤ R) (hm : x ≤ m) :
      Real.Gamma x ≤ C * R ^ m := by
    induction m generalizing x with
    | zero => simp at hm; linarith
    | succ m ih =>
      rcases le_or_gt x 2 with h | h
      · exact (Real.le_norm_self _).trans ((hK x ⟨hx, h⟩).trans ((le_max_right 1 K).trans
          (le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hR))))
      · have ht := ih (x - 1) (by linarith) (by linarith) (by push_cast at hm; linarith)
        calc
          Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
            simpa using Real.Gamma_add_one (s := x - 1) (by linarith)
          _ ≤ R * (C * R ^ m) :=
            mul_le_mul (by linarith) ht (Real.Gamma_pos_of_pos (by linarith)).le (by linarith)
          _ = _ := by ring
  exact fun x hx hxR => aux _ x hx hxR (hxR.trans (Nat.le_ceil R))

private theorem polar_bound {R : ℝ} (hR : 2 ≤ R) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (hn : ‖s‖ ≤ 2 * R) (h1 : s ≠ 1) : ‖s - 1‖ * ‖riemannZeta s‖ ≤ 16 * R ^ 2 := by
  have hs0 : 0 < s.re := by linarith
  have hne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h1)
  have hsub : ‖s - 1‖ ≤ 3 * R := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have ht : ‖s‖ / s.re ≤ 4 * R := (div_le_iff₀ hs0).mpr (by nlinarith)
  calc
    _ ≤ ‖s - 1‖ * (1 / ‖s - 1‖ + 1 + ‖s‖ / s.re) :=
      mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_re_pos hs0 h1) (norm_nonneg _)
    _ = 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by field_simp; ring
    _ ≤ 1 + 3 * R * (1 + 4 * R) := by gcongr
    _ ≤ 16 * R ^ 2 := by nlinarith

private theorem xi_bound {C R : ℝ} (hC : 1 ≤ C)
    (hg : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ R → Real.Gamma x ≤ C * R ^ (Nat.ceil R))
    (hR : 2 ≤ R) (z : ℂ) (hz : ‖z‖ = R) (hre : 0 ≤ z.re) :
    ‖centeredXi z‖ ≤ 16 * C * R ^ (Nat.ceil R + 3) := by
  let s := 1 / 2 + z
  have hp : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hs : 1 / 2 ≤ s.re := by simp [s, hre]
  have hn : ‖s‖ ≤ 2 * R := (norm_add_le _ _).trans (by rw [hp, hz]; linarith)
  have h1 : s ≠ 1 := by
    intro he
    have hz' : z = 1 / 2 := by unfold s at he; linear_combination he
    rw [hz', hp] at hz
    linarith
  have hsr : 1 / 4 ≤ (s / 2).re := by simp; linarith
  have ht : (s / 2).re ≤ R := by simp; linarith [Complex.re_le_norm s]
  have hg' : ‖s.Gammaℝ‖ ≤ C * R ^ (Nat.ceil R) := by
    rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Real.pi_gt_three]) (by simp; linarith))).trans
    exact (norm_Gamma_le_Gamma_re (by linarith)).trans (hg _ hsr ht)
  change ‖RiemannXi.riemannXi s‖ ≤ _
  rw [xi_factor (by linarith) h1, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_two]
  calc
    _ = ‖s‖ / 2 * ‖s.Gammaℝ‖ * (‖s - 1‖ * ‖riemannZeta s‖) := by ring
    _ ≤ R * (C * R ^ Nat.ceil R) * (16 * R ^ 2) := by
      have hp' := polar_bound hR hs hn h1
      have : ‖s‖ / 2 ≤ R := by linarith
      gcongr
    _ = _ := by rw [pow_add]; ring

/-- On every sufficiently large circle centered at zero, the norm of the centered xi
function is at most its central norm times `exp (4 * R * log R)`, for radius `R`. -/
public theorem centeredXi_growth :
    ∀ᶠ R : ℝ in Filter.atTop, ∀ z : ℂ, ‖z‖ = R →
      ‖centeredXi z‖ ≤ Real.exp (4 * R * Real.log R) * ‖centeredXi 0‖ := by
  obtain ⟨C, hC, hg⟩ := gamma_estimate
  have hn := norm_pos_iff.mpr centeredXi_zero_ne
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ),
    Filter.eventually_ge_atTop (16 * C / ‖centeredXi 0‖)] with R hR h
  intro z hz
  have hp : 0 < R := by linarith
  have hu : ‖centeredXi z‖ ≤ 16 * C * R ^ (Nat.ceil R + 3) := by
    have hb := xi_bound hC (hg R (by linarith)) (by linarith)
    rcases le_total 0 z.re with h | h
    · exact hb z hz h
    · rw [← centeredXi_even z]
      exact hb (-z) (by rwa [norm_neg]) (by simpa)
  have hpow : R ^ (Nat.ceil R + 3 + 1) ≤ Real.exp (4 * R * Real.log R) := by
    calc
      _ = Real.exp (↑(Nat.ceil R + 3 + 1) * Real.log R) := by
        rw [Real.exp_nat_mul, Real.exp_log hp]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
        push_cast
        linarith [Nat.ceil_lt_add_one hp.le]
  apply hu.trans
  calc
    _ ≤ R * ‖centeredXi 0‖ * R ^ (Nat.ceil R + 3) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp h) (by positivity)
    _ = R ^ (Nat.ceil R + 3 + 1) * ‖centeredXi 0‖ := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow hn.le

end MetaMathlibExt.Robin
