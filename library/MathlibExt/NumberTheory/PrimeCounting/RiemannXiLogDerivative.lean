/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.RiemannXi
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic derivative estimates for the Riemann xi function
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

open Complex Metric Set Filter Topology RiemannXi
open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted

private theorem logDeriv_variation {R M : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hM : 0 < M)
    (hf : Differentiable ℂ f) (hne : ∀ z ∈ closedBall 0 (R / 3), f z ≠ 0)
    (hB : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖)
    (z : ℂ) (hz : ‖z‖ ≤ R / 6) :
    ‖deriv f z / f z - deriv f 0 / f 0‖ ≤ 864 * M / R ^ 2 * ‖z‖ := by
  let D := fun w => deriv f w / f w
  have h₆ : 0 < R / 6 := by positivity
  have hb (w : ℂ) (hw : w ∈ closedBall 0 (R / 6)) : ‖D w‖ ≤ 72 * M / R :=
    norm_deriv_div_le hR hM hf.differentiableOn hne hB hw
  have hD : DifferentiableOn ℂ D (closedBall 0 (R / 6)) :=
    hf.deriv.differentiableOn.div hf.differentiableOn fun w hw =>
      hne w (closedBall_subset_closedBall (by linarith) hw)
  have hds := (differentiableOn_dslope (closedBall_mem_nhds (0 : ℂ) h₆)).mpr hD
  have hbd : ∀ w ∈ sphere (0 : ℂ) (R / 6), ‖dslope D 0 w‖ ≤ 864 * M / R ^ 2 := by
    intro w hw
    have hnorm : ‖w‖ = R / 6 := by simpa [mem_sphere] using hw
    apply le_of_mul_le_mul_left _ h₆
    calc
      R / 6 * ‖dslope D 0 w‖ = ‖D w - D 0‖ := by
        rw [← sub_smul_dslope D 0 w, norm_smul, sub_zero, hnorm]
      _ ≤ 72 * M / R + 72 * M / R := (norm_sub_le _ _).trans
        (add_le_add (hb w (sphere_subset_closedBall hw)) (hb 0 (mem_closedBall_self h₆.le)))
      _ = R / 6 * (864 * M / R ^ 2) := by field_simp; ring
  have hbound := norm_le_of_forall_mem_sphere h₆ hds hbd z (by simpa [mem_closedBall] using hz)
  change ‖D z - D 0‖ ≤ _
  rw [← sub_smul_dslope D 0 z, norm_smul, sub_zero, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg z)

private theorem dslope_of_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ : ℂ} (hρ : f ρ = 0) :
    Differentiable ℂ (dslope f ρ) ∧ (∀ z, f z = (z - ρ) * dslope f ρ z) := by
  constructor
  · rw [← differentiableOn_univ]
    exact (differentiableOn_dslope (univ_mem (f := 𝓝 ρ))).mpr hf.differentiableOn
  · intro z
    simpa only [hρ, sub_zero, smul_eq_mul] using (sub_smul_dslope f ρ z).symm

section Weighted

variable {ι : Type*} (S : Finset ι) (a : ι → ℝ) (w : ι → ℂ)

private theorem weighted_add_of_zero {f g : ℂ → ℂ} {ρ : ℂ}
    (hg : Differentiable ℂ g) (he : ∀ z, f z = (z - ρ) * g z)
    (hw : ∀ i ∈ S, f (w i) ≠ 0) :
    (∑ i ∈ S, a i * (deriv f (w i) / f (w i)).re) =
      (∑ i ∈ S, a i * (1 / (w i - ρ)).re) +
        ∑ i ∈ S, a i * (deriv g (w i) / g (w i)).re := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hw i hi
  rw [he, mul_ne_zero_iff, sub_ne_zero] at h
  rw [deriv_div_eq he (hg _) h.1 h.2, add_re, mul_add]

private theorem weighted_bound {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (ha : ∑ i ∈ S, a i = 0) (hwR : ∀ i ∈ S, ‖w i‖ ≤ R / 6)
    (n : ℕ) (f : ℂ → ℂ) (A : ℝ) (hA : A < 2 ^ n) (hAM : A ≤ Real.exp M)
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hw : ∀ i ∈ S, f (w i) ≠ 0)
    (hB : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ A * ‖f 0‖)
    (hpos : ∀ ρ, f ρ = 0 → 0 ≤ ∑ i ∈ S, a i * (1 / (w i - ρ)).re) :
    -(864 * M / R ^ 2) * (∑ i ∈ S, |a i| * ‖w i‖) ≤
      ∑ i ∈ S, a i * (deriv f (w i) / f (w i)).re := by
  induction n generalizing f A with
  | zero =>
    have h := norm_le_of_forall_mem_sphere hR hf.differentiableOn hB 0
      (mem_closedBall_self hR.le)
    rw [pow_zero] at hA
    exact False.elim ((mul_lt_mul_of_pos_right hA (norm_pos_iff.mpr h0)).not_ge
      (by simpa using h))
  | succ n ih =>
    by_cases hne : ∀ z ∈ closedBall 0 (R / 3), f z ≠ 0
    · have hB' (z) (hz : z ∈ sphere (0 : ℂ) R) :=
        (hB z hz).trans (mul_le_mul_of_nonneg_right hAM (norm_nonneg _))
      have hc : (∑ i ∈ S, a i * (deriv f 0 / f 0).re) = 0 := by
        rw [← Finset.sum_mul, ha, zero_mul]
      rw [← sub_zero (∑ i ∈ S, a i * (deriv f (w i) / f (w i)).re), ← hc,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have he := logDeriv_variation hR hM hf hne hB' (w i) (hwR i hi)
      have he' := (abs_re_le_norm _).trans he
      rw [sub_re] at he'
      rw [← mul_sub]
      refine le_trans ?_ (neg_abs_le _)
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left he' (abs_nonneg (a i))]
    · push Not at hne
      obtain ⟨ρ, hρ, hz⟩ := hne
      obtain ⟨hg, he⟩ := dslope_of_zero hf hz
      have hgz (z : ℂ) (hz' : dslope f ρ z = 0) : f z = 0 := by rw [he, hz', mul_zero]
      have hA0 : 0 ≤ A := by
        have h := norm_le_of_forall_mem_sphere hR hf.differentiableOn hB 0
          (mem_closedBall_self hR.le)
        exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (norm_pos_iff.mpr h0)
      rw [weighted_add_of_zero S a w hg he hw]
      refine le_add_of_nonneg_of_le (hpos _ hz) (ih (dslope f ρ) (A / 2) ?_ (by linarith)
        hg (fun h => h0 (hgz _ h)) (fun i hi h => hw i hi (hgz _ h))
        (norm_dslope_le_half hR hρ he hB hA0) (fun z hz' => hpos z (hgz z hz')))
      rw [pow_succ] at hA
      linarith

private theorem weighted_lower_bound (ha : ∑ i ∈ S, a i = 0) (Z : Finset ℂ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hw : ∀ i ∈ S, f (w i) ≠ 0)
    (hB : ∀ᶠ n : ℕ in atTop, ∀ z ∈ sphere (0 : ℂ) (n : ℝ),
      ‖f z‖ ≤ Real.exp (10 * n * Real.log n) * ‖f 0‖)
    (hpos : ∀ ρ, f ρ = 0 → 0 ≤ ∑ i ∈ S, a i * (1 / (w i - ρ)).re)
    (hZ : ∀ ρ ∈ Z, f ρ = 0) :
    (∑ ρ ∈ Z, ∑ i ∈ S, a i * (1 / (w i - ρ)).re) ≤
      ∑ i ∈ S, a i * (deriv f (w i) / f (w i)).re := by
  classical
  induction Z using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    have hlim : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hlim' := (hlim.const_mul (-8640)).mul_const (∑ i ∈ S, |a i| * ‖w i‖)
    rw [mul_zero, zero_mul] at hlim'
    apply le_of_tendsto hlim'
    have hw' : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ‖w i‖ ≤ (n : ℝ) / 6 := by
      refine (eventually_all_finset S).mpr fun i _ => ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6 * ‖w i‖))]
        with n hn using by linarith
    filter_upwards [hw', hB, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1 : ℝ))] with n hnw hnB hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hM : 0 < 10 * (n : ℝ) * Real.log n := mul_pos (by positivity) (Real.log_pos hn)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Real.exp (10 * n * Real.log n))
      (by norm_num : (1 : ℝ) < 2)
    rw [show -8640 * (Real.log n / n) = -(864 * (10 * n * Real.log n) / (n : ℝ) ^ 2) by
      field_simp; ring]
    exact weighted_bound S a w hn0 hM ha hnw k f _ hk le_rfl hf h0 hw hnB hpos
  | @insert ρ Z hρ ih =>
    obtain ⟨hg, he⟩ := dslope_of_zero hf (hZ ρ (Finset.mem_insert_self ..))
    have hgz (z : ℂ) (hz : dslope f ρ z = 0) : f z = 0 := by rw [he, hz, mul_zero]
    rw [Finset.sum_insert hρ, weighted_add_of_zero S a w hg he hw]
    apply add_le_add le_rfl
    refine ih _ hg (fun h => h0 (hgz _ h)) (fun i hi h => hw i hi (hgz _ h)) ?_
      (fun z hz => hpos z (hgz z hz)) ?_
    · filter_upwards [hB, tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (3 * ‖ρ‖))] with n hn hnρ
      have hR : (0 : ℝ) < n := by linarith [norm_nonneg ρ]
      have hρR : ρ ∈ closedBall (0 : ℂ) ((n : ℝ) / 3) := by
        rw [mem_closedBall, dist_zero_right]; linarith
      intro z hz
      exact (norm_dslope_le_half hR hρR he hn (Real.exp_pos _).le z hz).trans
        (mul_le_mul_of_nonneg_right (half_le_self (Real.exp_pos _).le) (norm_nonneg _))
    · intro z hz
      have hv := hZ z (Finset.mem_insert_of_mem hz)
      rw [he] at hv
      exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr (by rintro rfl; contradiction))

end Weighted

private theorem norm_xi_le_of_re {n : ℕ} (hn : 4 ≤ (n : ℝ))
    (hnΓ : Real.Gamma (1 / 4) ≤ (n : ℝ)) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (hsn : ‖s‖ ≤ n + 1) (hsn' : ‖s - 1‖ ≤ n + 1) (hs1 : 1 ≤ ‖s - 1‖) :
    ‖riemannXi s‖ ≤ Real.exp (10 * n * Real.log n) * ‖riemannXi 0‖ := by
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < s.re := by linarith
  have hne : s ≠ 1 := by rintro rfl; norm_num at hs1
  have hne0 : s ≠ 0 := by rintro rfl; simp at hs0
  have hζ : ‖riemannZeta s‖ ≤ (n : ℝ) ^ 2 := by
    refine (norm_riemannZeta_le_of_re_pos hs0 hne).trans ?_
    have hdiv : ‖s‖ / s.re ≤ 2 * (n + 1) := by
      rw [div_le_iff₀ hs0]
      nlinarith
    have h1 : 1 / ‖s - 1‖ ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have hΓ : ‖Gamma (s / 2)‖ ≤ (n : ℝ) ^ n := by
    have hq : 1 / 4 ≤ (s / 2).re := by rw [div_ofNat_re]; linarith
    have hr : (s / 2).re ≤ (n : ℝ) + 1 := by rw [div_ofNat_re]; linarith [re_le_norm s]
    refine (norm_Gamma_le_Gamma_re (by linarith)).trans ?_
    refine (Real.convexOn_Gamma.le_on_segment (x := 1 / 4) (y := (n : ℝ) + 1)
      (by norm_num) (by simp only [mem_Ioi]; positivity) ?_).trans (max_le ?_ ?_)
    · rw [segment_eq_Icc (by linarith)]
      exact ⟨hq, hr⟩
    · have hn' : (1 : ℕ) ≤ n := by exact_mod_cast hn1
      exact hnΓ.trans (by simpa using pow_le_pow_right₀ hn1 hn')
    · rw [Real.Gamma_nat_eq_factorial]
      exact_mod_cast Nat.factorial_le_pow n
  have hπ : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hξ : riemannXi s = s * (s - 1) / 2 *
      (((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) * riemannZeta s) := by
    rw [riemannXi_eq_mul_completedRiemannZeta hne0 hne, riemannZeta_def_of_ne_zero hne0,
      ← Gammaℝ_def, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs0)]
  have he : Real.exp (10 * n * Real.log n) = (n : ℝ) ^ (10 * n) := by
    rw [show (10 : ℝ) * n = ((10 * n : ℕ) : ℝ) by norm_cast, Real.exp_nat_mul,
      Real.exp_log hn0]
  rw [hξ, he, show riemannXi 0 = 1 / 2 by simp [riemannXi]]
  simp only [norm_mul, norm_div, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ ((n : ℝ) ^ 2 * (n : ℝ) ^ 2 / 2) * (1 * (n : ℝ) ^ n * (n : ℝ) ^ 2) := by
      have hl : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      gcongr <;> linarith
    _ = (n : ℝ) ^ (n + 6) * (1 / 2) := by rw [pow_add]; ring
    _ ≤ _ := by
      have hn' : (1 : ℕ) ≤ n := by exact_mod_cast hn1
      gcongr
      omega

private theorem norm_xi_sphere : ∀ᶠ n : ℕ in atTop, ∀ z ∈ sphere (0 : ℂ) (n : ℝ),
    ‖riemannXi z‖ ≤ Real.exp (10 * n * Real.log n) * ‖riemannXi 0‖ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.Gamma (1 / 4)))]
    with n hn hΓ
  intro z hz
  have hzn : ‖z‖ = n := by simpa [mem_sphere] using hz
  have hzn' : ‖z - 1‖ ≤ (n : ℝ) + 1 := by simpa [hzn] using norm_sub_le z 1
  rcases le_or_gt (1 / 2) z.re with h | h
  · exact norm_xi_le_of_re hn hΓ h (by linarith) hzn'
      (by linarith [norm_sub_norm_le z 1, norm_one (α := ℂ)])
  · rw [← riemannXi_one_sub z]
    have he : ‖1 - z - 1‖ = (n : ℝ) := by rw [sub_right_comm, sub_self, zero_sub, norm_neg, hzn]
    exact norm_xi_le_of_re hn hΓ (by rw [sub_re, one_re]; linarith)
      (by rwa [norm_sub_rev]) (by linarith) (by linarith)

/-- With real coefficients summing to zero, a nonnegative reciprocal kernel on the zeros of
`ξ` gives a lower bound for the corresponding sum of real logarithmic derivatives at points
outside the open critical strip. Each zero in `Z` contributes once. -/
theorem weighted_xi_lower_bound_of_zeros {ι : Type*} (S : Finset ι) (a : ι → ℝ) (w : ι → ℂ)
    (ha : ∑ i ∈ S, a i = 0) (hw : ∀ i ∈ S, (w i).re ≤ 0 ∨ 1 ≤ (w i).re)
    (hpos : ∀ ρ, riemannXi ρ = 0 → 0 ≤ ∑ i ∈ S, a i * (1 / (w i - ρ)).re)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, riemannXi ρ = 0) :
    (∑ ρ ∈ Z, ∑ i ∈ S, a i * (1 / (w i - ρ)).re) ≤
      ∑ i ∈ S, a i * (deriv riemannXi (w i) / riemannXi (w i)).re := by
  refine weighted_lower_bound S a w ha Z riemannXi differentiable_riemannXi
    (by norm_num [riemannXi]) ?_ norm_xi_sphere hpos hZ
  intro i hi hz
  obtain ⟨h₁, h₂⟩ := riemannXi_mem_strip hz
  exact (hw i hi).elim h₁.not_ge h₂.not_ge

/-- For every complex number `s`, `ξ'(1 - s) / ξ(1 - s) = -(ξ'(s) / ξ(s))`, where division by zero
gives zero. -/
theorem xi_logDeriv_reflect (s : ℂ) :
    deriv riemannXi (1 - s) / riemannXi (1 - s) = -(deriv riemannXi s / riemannXi s) := by
  have hd := (differentiable_riemannXi (1 - s)).hasDerivAt.comp s
    ((hasDerivAt_id' s).const_sub 1)
  have he : riemannXi ∘ (fun z : ℂ => 1 - z) = riemannXi := funext riemannXi_one_sub
  rw [he] at hd
  rw [riemannXi_one_sub, hd.deriv]
  ring

/-- For `Re s > 0` and `s ≠ 1`, `ξ(s) = (s - 1) π ^ (-s / 2) Γ(s / 2 + 1) ζ(s)`. -/
theorem xi_eq_product {s : ℂ} (hs : 0 < s.re) (hs' : s ≠ 1) :
    riemannXi s = (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2 + 1) * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs', hΛ, Gammaℝ_def,
    Gamma_add_one _ (div_ne_zero hs0 two_ne_zero)]
  ring

/-- For `Re s > 1`, `ξ'(s) / ξ(s)` equals
`1 / (s - 1) - (log π) / 2 + (Γ'(s / 2 + 1) / Γ(s / 2 + 1)) / 2 + ζ'(s) / ζ(s)`. -/
theorem xi_logDeriv_eq {s : ℂ} (hs : 1 < s.re) :
    deriv riemannXi s / riemannXi s = 1 / (s - 1) - log (Real.pi : ℂ) / 2 +
      (deriv Gamma (s / 2 + 1) / Gamma (s / 2 + 1)) / 2 + deriv riemannZeta s / riemannZeta s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have hG : 0 < (s / 2 + 1).re := by rw [add_re, one_re, div_ofNat_re]; linarith
  have hg := differentiableAt_Gamma (s / 2 + 1) (by
    intro m hm
    rw [hm, neg_re, natCast_re] at hG
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp := ((hasDerivAt_id' s).neg.div_const 2).const_cpow (Or.inl hπ)
  have hd := ((((hasDerivAt_id' s).sub_const 1).mul hp).mul
    (hg.hasDerivAt.comp s (((hasDerivAt_id' s).div_const 2).add_const 1))).mul
      (differentiableAt_riemannZeta h1).hasDerivAt
  have he : riemannXi =ᶠ[𝓝 s] fun z =>
      (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2 + 1) * riemannZeta z := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact xi_eq_product (by change 1 < z.re at hz; linarith)
      (by rintro rfl; exact (lt_irrefl (1 : ℝ)) hz)
  have hne := sub_ne_zero.mpr h1
  have hgn := Gamma_ne_zero_of_re_pos hG
  have hpn := cpow_ne_zero_iff.mpr (Or.inl hπ : (Real.pi : ℂ) ≠ 0 ∨ -s / 2 = 0)
  have hzn := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [(hd.congr_of_eventuallyEq he).deriv, he.eq_of_nhds]
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
  generalize Gamma (s / 2 + 1) = G at hgn ⊢
  generalize (Real.pi : ℂ) ^ (-s / 2) = P at hpn ⊢
  field_simp
  ring

end MetaMathlibExt.KadiriZeroFreeRegionRefined
