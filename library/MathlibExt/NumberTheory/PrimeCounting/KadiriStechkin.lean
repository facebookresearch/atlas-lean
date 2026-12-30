/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.RiemannXiLogDerivative
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# A differenced logarithmic derivative for the Riemann xi function
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

open Complex Filter Topology RiemannXi
open scoped ComplexConjugate

/-- Real parts of reciprocal distances to the points of real part `β` and `1 - β` at a fixed
ordinate, added at horizontal coordinate `σ` and relative height `y`. -/
noncomputable def K (σ β y : ℝ) : ℝ :=
  (σ - β) / ((σ - β) ^ 2 + y ^ 2) + (σ - 1 + β) / ((σ - 1 + β) ^ 2 + y ^ 2)

private theorem K_eq {σ β : ℝ} (hσ : 1 < σ) (hβ : 0 < β) (hβ' : β < 1) (y : ℝ) :
    K σ β y = 2 * (σ - 0.5) * ((σ - 0.5) ^ 2 - (β - 0.5) ^ 2 + y ^ 2) /
      (((σ - 0.5) ^ 2 - (β - 0.5) ^ 2 + y ^ 2) ^ 2 + 4 * (β - 0.5) ^ 2 * y ^ 2) := by
  have ha : 0 < σ - β := by linarith
  have hb : 0 < σ - 1 + β := by linarith
  have h : ((σ - 0.5) ^ 2 - (β - 0.5) ^ 2 + y ^ 2) ^ 2 + 4 * (β - 0.5) ^ 2 * y ^ 2 =
      ((σ - β) ^ 2 + y ^ 2) * ((σ - 1 + β) ^ 2 + y ^ 2) := by ring
  rw [K, h, div_add_div _ _ (by positivity) (by positivity)]
  congr 1
  ring

private theorem K_ge {σ β : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 1.2) (hβ : 0 < β) (hβ' : β < 1)
    (y : ℝ) : 0.446 * K 1.62 β y ≤ K σ β y := by
  rw [K_eq (by norm_num : (1 : ℝ) < 1.62) hβ hβ', K_eq hσ hβ hβ']
  let B := (β - 0.5) ^ 2
  let A := (σ - 0.5) ^ 2 - B + y ^ 2
  let C := (1.62 - 0.5) ^ 2 - B + y ^ 2
  let E := 4 * B * y ^ 2
  have hB : B ≤ 0.25 := by dsimp [B]; nlinarith
  have hE : 0 ≤ E := by dsimp [E, B]; positivity
  have hA : y ^ 2 < A := by dsimp [A]; nlinarith
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg y]
  have hAC : A ≤ C := by dsimp [A, C]; nlinarith
  have hA0 : 0 < A := (sq_nonneg y).trans_lt hA
  have hC0 : 0 < C := by linarith
  have hE' : E ≤ A * C := by
    dsimp [E]
    nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg y), mul_le_mul_of_nonneg_left hC hA0.le]
  have hcross : C * (A ^ 2 + E) ≤ A * (C ^ 2 + E) := by
    linarith [mul_nonneg (sub_nonneg.mpr hAC) (sub_nonneg.mpr hE')]
  change 0.446 * (2 * (1.62 - 0.5) * C / (C ^ 2 + E)) ≤ 2 * (σ - 0.5) * A / (A ^ 2 + E)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (0.446 * 2 * (1.62 - 0.5)) * (C * (A ^ 2 + E)) := by ring
    _ ≤ (2 * (σ - 0.5)) * (A * (C ^ 2 + E)) :=
      mul_le_mul (by linarith) hcross (by positivity) (by linarith)
    _ = _ := by ring

private theorem K_at_zero {σ β : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 1.2) (hβ : 0 < β) (hβ' : β < 1) :
    1 / (σ - β) - 0.17 ≤ K σ β 0 - 0.446 * K 1.62 β 0 := by
  have ha : 0 < σ - β := by linarith
  have hb : 0 < σ - 1 + β := by linarith
  have hc : 0 < 1.62 - β := by linarith
  have hd : 0 < 1.62 - 1 + β := by linarith
  have hK (x : ℝ) (hx : 0 < x) : x / (x ^ 2 + 0 ^ 2) = 1 / x := by
    rw [zero_pow two_ne_zero, add_zero]
    field_simp
  rw [K, K, hK _ ha, hK _ hb, hK _ hc, hK _ hd]
  have h1 : 0.83 ≤ 1 / (σ - 1 + β) := by rw [le_div_iff₀ hb]; linarith
  have h2 : 0.446 * (1 / (1.62 - β) + 1 / (1.62 - 1 + β)) ≤ 1 := by
    rw [div_add_div _ _ hc.ne' hd.ne', ← mul_div_assoc, div_le_iff₀ (mul_pos hc hd)]
    nlinarith
  linarith

private theorem xi_conj_of_pos {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannXi (conj s) = conj (riemannXi s) := by
  have hne : s ≠ 0 := by rintro rfl; simp at hs
  have h (w : ℂ) (hw : 0 < w.re) (hw₀ : w ≠ 0) (hw₁ : w ≠ 1) :
      riemannXi w = w * (w - 1) / 2 * (Gammaℝ w * riemannZeta w) := by
    rw [riemannXi_eq_mul_completedRiemannZeta hw₀ hw₁, riemannZeta_def_of_ne_zero hw₀,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hw)]
  have hc : conj s ≠ 1 := fun he => h1 (by simpa using congrArg (starRingEnd ℂ) he)
  rw [h _ (by simpa using hs) (by simpa) hc, h s hs hne h1, Gammaℝ_conj,
    riemannZeta_conj, map_mul, map_mul, map_div₀, map_mul, map_sub, map_one, map_ofNat]

private theorem xi_logDeriv_flip {s : ℂ} (hs : 1 < s.re) :
    (deriv riemannXi (1 - conj s) / riemannXi (1 - conj s)).re =
      -(deriv riemannXi s / riemannXi s).re := by
  have h : riemannXi =ᶠ[𝓝 (conj s)] conj ∘ riemannXi ∘ conj := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (show 1 < (conj s).re by
      simpa using hs))] with z hz
    change 1 < z.re at hz
    simp only [Function.comp_apply, xi_conj_of_pos (s := z) (by linarith)
      (by rintro rfl; simp at hz), starRingEnd_self_apply]
  rw [xi_logDeriv_reflect, ((differentiable_riemannXi s).hasDerivAt.conj_conj.congr_of_eventuallyEq
    h).deriv, xi_conj_of_pos (by linarith) (by rintro rfl; simp at hs), ← map_div₀, neg_re, conj_re]

private theorem kernel_pair (s ρ : ℂ) :
    (1 / (s - ρ)).re - (1 / (1 - conj s - ρ)).re = K s.re ρ.re (s.im - ρ.im) := by
  simp only [one_div, inv_re, normSq_apply, sub_re, sub_im, conj_re, conj_im, one_re,
    one_im, zero_sub, neg_neg, K]
  rw [show 1 - s.re - ρ.re = -(s.re - 1 + ρ.re) by ring]
  ring

private theorem weighted_pair_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (w : ι → ℂ)
    (hw : ∀ i ∈ S, 1 < (w i).re)
    (hpos : ∀ z : ℂ, riemannXi z = 0 →
      0 ≤ ∑ i ∈ S, a i * K (w i).re z.re ((w i).im - z.im))
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, riemannXi z = 0) :
    (∑ z ∈ Z, ∑ i ∈ S, a i * K (w i).re z.re ((w i).im - z.im)) ≤
      2 * ∑ i ∈ S, a i * (deriv riemannXi (w i) / riemannXi (w i)).re := by
  let T := S ×ˢ (Finset.univ : Finset Bool)
  let b := fun j : ι × Bool => if j.2 then a j.1 else -a j.1
  let v := fun j : ι × Bool => if j.2 then w j.1 else 1 - conj (w j.1)
  have hb0 : ∑ j ∈ T, b j = 0 := by simp [T, Finset.sum_product, b]
  have hv : ∀ j ∈ T, (v j).re ≤ 0 ∨ 1 ≤ (v j).re := by
    rintro ⟨i, t⟩ hj
    have hi := hw i (Finset.mem_product.mp hj).1
    cases t <;> simp [v, hi.le]
  have hK (z : ℂ) : (∑ j ∈ T, b j * (1 / (v j - z)).re) =
      ∑ i ∈ S, a i * K (w i).re z.re ((w i).im - z.im) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, b, v, ite_true, Bool.false_eq_true, ite_false, ← kernel_pair]
    ring
  have hd : (∑ j ∈ T, b j * (deriv riemannXi (v j) / riemannXi (v j)).re) =
      2 * ∑ i ∈ S, a i * (deriv riemannXi (w i) / riemannXi (w i)).re := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Fintype.sum_bool, b, v, ite_true, Bool.false_eq_true, ite_false,
      xi_logDeriv_flip (hw i hi)]
    ring
  have h := weighted_xi_lower_bound_of_zeros T b v hb0 hv
    (fun z hz0 => (hpos z hz0).trans_eq (hK z).symm) Z hZ
  simpa only [hK, hd] using h

/-- If a weighted sum of the paired kernels `K` at sample points to the right of the strip
is nonnegative at every zero of `ξ`, its value at any zeta zero right of the critical line is
bounded by the same weighted sum of `Re (ξ'/ξ)`. -/
theorem weighted_pair_at_zero {ι : Type*} (S : Finset ι) (a : ι → ℝ) (w : ι → ℂ)
    (hw : ∀ i ∈ S, 1 < (w i).re)
    (hpos : ∀ z : ℂ, riemannXi z = 0 →
      0 ≤ ∑ i ∈ S, a i * K (w i).re z.re ((w i).im - z.im))
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hb : 1 / 2 < ρ.re) :
    (∑ i ∈ S, a i * K (w i).re ρ.re ((w i).im - ρ.im)) ≤
      ∑ i ∈ S, a i * (deriv riemannXi (w i) / riemannXi (w i)).re := by
  classical
  have hb' : ρ.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ
  have h₀ : 0 < ρ.re := by linarith
  have h₁ : ρ ≠ 1 := by rintro rfl; simp at hb'
  have hz : riemannXi ρ = 0 := by rw [xi_eq_product h₀ h₁, hρ, mul_zero]
  have hz' : riemannXi (1 - conj ρ) = 0 := by
    rw [riemannXi_one_sub, xi_conj_of_pos h₀ h₁, hz, map_zero]
  have hne : ρ ≠ 1 - conj ρ := by
    intro h
    have he := congrArg Complex.re h
    rw [sub_re, one_re, conj_re] at he
    linarith
  have h := weighted_pair_sum S a w hw hpos {ρ, 1 - conj ρ} (by simp [hz, hz'])
  have he (x y : ℝ) : K x (1 - ρ.re) y = K x ρ.re y := by unfold K; ring
  rw [Finset.sum_pair hne] at h
  simp only [sub_re, one_re, conj_re, sub_im, one_im, conj_im, zero_sub, neg_neg, he] at h
  linarith

private theorem stechkin_pos {s u : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 1.2)
    (hu : u.re = 1.62) (ht : u.im = s.im) (z : ℂ) (hz : riemannXi z = 0) :
    0 ≤ ∑ i : Bool, (if i then (1 : ℝ) else -0.446) *
      K (if i then s else u).re z.re ((if i then s else u).im - z.im) := by
  obtain ⟨h₀, h₁⟩ := riemannXi_mem_strip hz
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, hu, ht, one_mul]
  linarith [K_ge hs hs' h₀ h₁ (s.im - z.im)]

/-- For `1 < Re s ≤ 1.2`, differencing the real part of `ξ'/ξ` against `0.446` times its value
at the same ordinate and real part `1.62` gives a nonnegative quantity. -/
theorem stechkin_nonneg {s u : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 1.2)
    (hu : u.re = 1.62) (ht : u.im = s.im) :
    0 ≤ (deriv riemannXi s / riemannXi s).re - 0.446 * (deriv riemannXi u / riemannXi u).re := by
  have h := weighted_pair_sum Finset.univ _ _ (by intro i _; cases i <;> simp; all_goals linarith)
    (stechkin_pos hs hs' hu ht) ∅ (by simp)
  simp only [Finset.sum_empty, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    one_mul] at h
  linarith

/-- At the ordinate of a zero to the right of the critical line, differencing the real part of
`ξ'/ξ` against `0.446` times its value at real part `1.62` retains the reciprocal of the horizontal
distance to the zero, less `0.17`, for `1 < Re s ≤ 1.2`. -/
theorem stechkin_at_zero {s u ρ : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 1.2)
    (hu : u.re = 1.62) (ht : u.im = s.im) (hρ : riemannZeta ρ = 0)
    (hb : 1 / 2 < ρ.re) (him : s.im = ρ.im) :
    1 / (s.re - ρ.re) - 0.17 ≤
      (deriv riemannXi s / riemannXi s).re - 0.446 * (deriv riemannXi u / riemannXi u).re := by
  have h := weighted_pair_at_zero Finset.univ _ _
    (by intro i _; cases i <;> simp; all_goals linarith) (stechkin_pos hs hs' hu ht) hρ hb
  have hb' : ρ.re < 1 := lt_of_not_ge fun he => riemannZeta_ne_zero_of_one_le_re he hρ
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, hu, ht, him,
    sub_self, one_mul] at h
  linarith [K_at_zero hs hs' (by linarith : 0 < ρ.re) hb']

/-- The real part of `ξ'/ξ` is nonnegative for `Re s > 1`. -/
theorem xi_nonneg {s : ℂ} (hs : 1 < s.re) : 0 ≤ (deriv riemannXi s / riemannXi s).re := by
  have h := weighted_pair_sum (Finset.univ : Finset Unit) (fun _ => 1) (fun _ => s)
    (fun _ _ => hs) (by
      intro z hz
      obtain ⟨h₀, h₁⟩ := riemannXi_mem_strip hz
      simp only [Fintype.sum_unique, one_mul, K]
      have h₁' : 0 < s.re - z.re := by linarith
      have h₂' : 0 < s.re - 1 + z.re := by linarith
      positivity) ∅ (by simp)
  simp at h
  linarith

end MetaMathlibExt.KadiriZeroFreeRegionRefined
