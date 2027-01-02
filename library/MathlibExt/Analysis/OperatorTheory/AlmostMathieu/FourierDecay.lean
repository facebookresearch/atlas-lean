/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.FourierDuality
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.ExtensionBounds
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.UniformBounds

/-!
# Decay of the Fourier coefficients of the Green function

For coupling `0 < λ < 1` and energies in the upper half-plane, the Lyapunov exponent at the
inverse coupling is at least `log (1 / λ)`. For irrational frequency the Fourier coefficients
in the phase of the Green function decay exponentially, away from the real axis almost at the
rate `log (1 / λ)`, and at the rate `3 / 4 * log (1 / λ)` up to an interval across which the
Weyl function extends in the sense of `KotExt`.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

section Lyap

variable {v : ℝ → ℝ} {B : ℝ}

private theorem lyap_le_log (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ}
    (hz : 0 < z.im) : lyap v α z ≤ Real.log (‖z‖ + B + 1 / z.im) := by
  have hc : Continuous fun x ↦ Real.log ‖weylM v α x z‖ :=
    (continuous_weylM_left hv hB α hz).norm.log fun x ↦
      (norm_pos_iff.mpr (weylM_ne_zero hB α x hz)).ne'
  have h1 : ∀ x, -Real.log (‖z‖ + B + 1 / z.im) ≤ Real.log ‖weylM v α x z‖ := by
    intro x
    have h2 := congrArg norm (weylM_mul_eq hB α x hz)
    rw [norm_mul, norm_neg, norm_one] at h2
    have hM : 0 < ‖weylM v α x z‖ := norm_pos_iff.mpr (weylM_ne_zero hB α x hz)
    have h3 : ‖z - v (x + α) + weylM v α (x + α) z‖ ≤ ‖z‖ + B + 1 / z.im := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
        (norm_weylM_le hB α _ hz))
      rw [Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact hB _
    have h4 : 0 < ‖z - v (x + α) + weylM v α (x + α) z‖ := by
      rcases (norm_nonneg (z - v (x + α) + weylM v α (x + α) z)).eq_or_lt with h5 | h5
      · rw [← h5, mul_zero] at h2; norm_num at h2
      · exact h5
    have h5 : ‖weylM v α x z‖ = ‖z - v (x + α) + weylM v α (x + α) z‖⁻¹ := by
      field_simp; exact h2
    rw [h5, Real.log_inv]
    exact neg_le_neg (Real.log_le_log h4 h3)
  have h2 : ∫ _x in (0 : ℝ)..1, -Real.log (‖z‖ + B + 1 / z.im) ≤
      ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α x z‖ :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hc.intervalIntegrable _ _) fun x _ ↦ h1 x
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h2
  rw [lyap]
  linarith

private theorem log_le_lyap (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ}
    (hz : 0 < z.im) (hzB : 0 < ‖z‖ - B - 1 / z.im) :
    Real.log (‖z‖ - B - 1 / z.im) ≤ lyap v α z := by
  have hc : Continuous fun x ↦ Real.log ‖weylM v α x z‖ :=
    (continuous_weylM_left hv hB α hz).norm.log fun x ↦
      (norm_pos_iff.mpr (weylM_ne_zero hB α x hz)).ne'
  have h1 : ∀ x, Real.log ‖weylM v α x z‖ ≤ -Real.log (‖z‖ - B - 1 / z.im) := by
    intro x
    have h2 := congrArg norm (weylM_mul_eq hB α x hz)
    rw [norm_mul, norm_neg, norm_one] at h2
    have h3 : ‖z‖ - B - 1 / z.im ≤ ‖z - v (x + α) + weylM v α (x + α) z‖ := by
      have h4 : ‖z‖ ≤ ‖z - v (x + α) + weylM v α (x + α) z‖ + ‖(v (x + α) : ℂ)‖ +
          ‖weylM v α (x + α) z‖ := by
        calc ‖z‖ = ‖(z - v (x + α) + weylM v α (x + α) z) + v (x + α) - weylM v α (x + α) z‖ := by
              ring_nf
          _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      linarith [hB (x + α), norm_weylM_le hB α (x + α) hz]
    have h4 := hzB.trans_le h3
    have h5 : ‖weylM v α x z‖ = ‖z - v (x + α) + weylM v α (x + α) z‖⁻¹ := by
      field_simp; exact h2
    rw [h5, Real.log_inv]
    exact neg_le_neg (Real.log_le_log hzB h3)
  have h2 : ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α x z‖ ≤
      ∫ _x in (0 : ℝ)..1, -Real.log (‖z‖ - B - 1 / z.im) :=
    intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun x _ ↦ h1 x
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h2
  rw [lyap]
  linarith

end Lyap

/-- **Lyapunov exponent at large coupling.** Let `λ > 0` and `Im z > 0`. For every frequency the
Lyapunov exponent of the almost Mathieu operator with coupling `1 / λ` at the energy `z / λ` is at
least `log (1 / λ)`. -/
theorem log_le_lyap_dual {lam : ℝ} (h0 : 0 < lam) (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Real.log (1 / lam) ≤ lyap (amoV (1 / lam)) α (z / lam) := by
  have hv := continuous_amoV
  have hp := fun l ↦ (amoV_add_one l : Function.Periodic (amoV l) 1)
  have hB := abs_amoV_le
  set Δ : ℂ → ℂ := fun z ↦ logMean (amoV lam) α z - logMean (amoV (1 / lam)) α (z / lam) with hΔ
  have hd : ∀ w : ℂ, 0 < w.im → HasDerivAt Δ 0 w := by
    intro w hw
    have h1 := hasDerivAt_logMean (hv lam) (hp lam) (hB lam) α hw
    have h2 := (hasDerivAt_logMean (hv (1 / lam)) (hp _) (hB _) α (im_div_pos h0 hw)).comp w
      ((hasDerivAt_id w).div_const (lam : ℂ))
    have h3 := h1.sub h2
    have h4 := fourier_greenG_eq (α := α) h0 hw 0
    simp only [Int.cast_zero, zero_mul, neg_zero, ex_zero, one_mul, add_zero, greenCol_zero] at h4
    rw [h4] at h3
    exact h3.congr_deriv (by rw [mul_comm (1 / (lam : ℂ))]; exact sub_self _)
  have hconst : ∀ w : ℂ, 0 < w.im → Δ z = Δ w := fun w hw ↦
    isOpen_upper.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).deriv) hz hw
  have hre : ∀ w : ℂ, 0 < w.im →
      (Δ w).re = lyap (amoV (1 / lam)) α (w / lam) - lyap (amoV lam) α w := by
    intro w hw
    simp only [hΔ]
    rw [Complex.sub_re, logMean_re (hv _) (hB _) α hw,
      logMean_re (hv _) (hB _) α (im_div_pos h0 hw)]
    ring
  -- asymptotics at `i ∞`
  set C₁ : ℝ := 2 * |1 / lam| + lam with hC₁
  set C₂ : ℝ := 2 * |lam| + 1 with hC₂
  have hlim : Tendsto (fun t : ℝ ↦ Real.log ((t / lam - C₁) / (t + C₂))) atTop
      (𝓝 (Real.log (1 / lam))) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 / lam - C₁ / t) / (1 + C₂ / t)) atTop
        (𝓝 ((1 / lam - 0) / (1 + 0))) := by
      refine Tendsto.div (tendsto_const_nhds.sub ?_) (tendsto_const_nhds.add ?_) (by norm_num)
      · exact tendsto_const_nhds.div_atTop tendsto_id
      · exact tendsto_const_nhds.div_atTop tendsto_id
    rw [sub_zero, add_zero, div_one] at h1
    have h2 := h1.log (by positivity : (1 / lam) ≠ 0)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    congr 1
    have : 0 < t + C₂ := by positivity
    have h3 : 0 < 1 + C₂ / t := by positivity
    field_simp
  have hΔre : Real.log (1 / lam) ≤ (Δ z).re := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (C₁ * lam)] with t ht1 ht2
    have ht0 : 0 < t := by linarith
    have him : 0 < ((t : ℂ) * I).im := by simpa using ht0
    have him' : ((t : ℂ) * I).im = t := by simp
    have hnorm : ‖(t : ℂ) * I‖ = t := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    rw [hconst _ him, hre _ him]
    have hpos1 : 0 < t / lam - C₁ := by
      rw [sub_pos, lt_div_iff₀ h0]; exact ht2
    have hpos2 : 0 < t + C₂ := by positivity
    rw [Real.log_div hpos1.ne' hpos2.ne']
    have e1 : lyap (amoV lam) α (t * I) ≤ Real.log (t + C₂) := by
      refine (lyap_le_log (hv lam) (hB lam) α him).trans (Real.log_le_log ?_ ?_)
      · rw [hnorm, him']; positivity
      · rw [hnorm, him', hC₂]
        have : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht1
        linarith
    have e2 : Real.log (t / lam - C₁) ≤ lyap (amoV (1 / lam)) α (t * I / lam) := by
      have h3 : ‖(t : ℂ) * I / lam‖ = t / lam := by
        rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
      have h4 : ((t : ℂ) * I / lam).im = t / lam := by rw [Complex.div_ofReal_im, him']
      have h5 : 1 / (t / lam) ≤ lam := by
        rw [one_div_div, div_le_iff₀ ht0]
        nlinarith
      have h6 : t / lam - C₁ ≤
          ‖(t : ℂ) * I / lam‖ - 2 * |1 / lam| - 1 / ((t : ℂ) * I / lam).im := by
        rw [h3, h4, hC₁]; linarith
      exact (Real.log_le_log hpos1 h6).trans
        (log_le_lyap (hv _) (hB _) α (im_div_pos h0 him) (hpos1.trans_le h6))
    linarith
  have h5 := hre z hz
  have h6 := lyap_nonneg (hv lam) (hp lam) (hB lam) α hz
  linarith

section Birkhoff

variable {v : ℝ → ℝ} {B : ℝ}

/- Uniform upper bound for Birkhoff sums of the logarithm of the Weyl function, uniform for
energies in a compact subset of the upper half-plane. -/
private theorem exists_sum_log_weylM_le (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {β : ℝ} (hβ : Irrational β) {K : Set ℂ} (hK : IsCompact K)
    (hKim : ∀ z ∈ K, 0 < z.im) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ y, ∀ n : ℕ,
      ∑ j ∈ Finset.range n, Real.log ‖weylM v β (y + j * β) z‖ ≤ n * (-lyap v β z + κ) + C := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set φ : ℝ → K → ℝ := fun x z ↦ Real.log ‖weylM v β x z‖ with hφ
  have hφc : Continuous fun p : ℝ × K ↦ φ p.1 p.2 := by
    have h1 : Continuous fun p : ℝ × K ↦ weylM v β p.1 (p.2 : ℂ) :=
      (continuousOn_weylM_prod hv hB β).comp_continuous
        (f := fun p : ℝ × K ↦ ((p.1, (p.2 : ℂ)) : ℝ × ℂ)) (by fun_prop)
        fun p ↦ ⟨mem_univ _, hKim _ p.2.2⟩
    exact h1.norm.log fun p ↦ (norm_pos_iff.mpr (weylM_ne_zero hB β p.1 (hKim _ p.2.2))).ne'
  have hφp : ∀ x z, φ (x + 1) z = φ x z := by
    intro x z; simp only [hφ, weylM_add_one hp]
  have hφ1 : ∀ z : K, Continuous fun x ↦ φ x z := fun z ↦
    Continuous.comp (g := fun p : ℝ × K ↦ φ p.1 p.2) (f := fun x : ℝ ↦ ((x, z) : ℝ × K)) hφc
      (by fun_prop)
  have hKK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set K)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hKK.exists_bound_of_continuousOn hφc.continuousOn
  have hC' : ∀ x, ∀ z, |φ x z| ≤ max C 0 := by
    refine forall_of_periodic (fun x ↦ by simp only [hφp]) fun x hx z ↦ ?_
    exact (hC (x, z) ⟨hx, mem_univ _⟩).trans (le_max_left _ _)
  have hc2 : Continuous fun p : ℝ × (ℝ × K) ↦ φ (p.2.1 + p.1) p.2.2 :=
    Continuous.comp (g := fun p : ℝ × K ↦ φ p.1 p.2)
      (f := fun p : ℝ × (ℝ × K) ↦ ((p.2.1 + p.1, p.2.2) : ℝ × K)) hφc (by fun_prop)
  have h1 := eventually_forall_abs_sub_lt (F := fun s (y : ℝ × K) ↦ φ (y.1 + s) y.2) hc2 hKK 0
    (show 0 < κ / 2 by positivity)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  have hmod : ∀ x, ∀ s : ℝ, |s| ≤ δ / 2 → ∀ z, |φ (x + s) z - φ x z| ≤ κ / 2 := by
    refine forall_of_periodic (fun x ↦ ?_) fun x hx s hs z ↦ ?_
    · have : ∀ s z, φ (x + 1 + s) z = φ (x + s) z := by
        intro s z
        rw [show x + 1 + s = x + s + 1 by ring, hφp]
      simp only [this, hφp]
    · have h3 := h2 (y := s) (by rw [Real.dist_eq, sub_zero]; linarith) (x, z) ⟨hx, mem_univ _⟩
      simpa using h3.le
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (δ / 2))
  obtain ⟨p, q, hq, hq0, hcop, hpq⟩ := exists_coprime_approx hβ N
  have hqpos : (0 : ℝ) < q := by positivity
  have hqδ : 2 / (q : ℝ) ≤ δ / 2 := by
    rw [div_le_iff₀ hqpos]
    have h3 : (N : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_le_iff₀ (by positivity)] at hN
    calc (2 : ℝ) ≤ N * (δ / 2) := hN
      _ ≤ q * (δ / 2) := by gcongr
      _ = δ / 2 * q := mul_comm _ _
  refine ⟨2 * q * max C 0, by positivity, fun z hz y n ↦ ?_⟩
  have h5 : |β - p / q| ≤ 2 / (q : ℝ) ^ 2 := by
    refine hpq.le.trans ?_
    gcongr
    norm_num
  have h6 := birkhoff_sum_le (φ := fun x ↦ φ x ⟨z, hz⟩) (hφ1 _) (fun x ↦ hφp x _) hq0 hcop
    (κ := κ / 2) (Cφ := max C 0) (fun y s hs ↦ hmod y s (hs.trans hqδ) _) (fun y ↦ hC' y _) h5 n y
  have h7 : ∫ x in (0 : ℝ)..1, φ x ⟨z, hz⟩ = -lyap v β z := by rw [lyap, neg_neg]
  rw [h7] at h6
  linarith

/- Uniform exponential bound of the column of the Green function on compact sets. -/
private theorem exists_norm_greenCol_le_exp (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (he : ∀ x, v (-x) = v x) {α : ℝ} (hα : Irrational α) {ε R : ℝ}
    (hε : 0 < ε) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 < C ∧ ∀ z : ℂ, ε ≤ z.im → ‖z‖ ≤ R → ∀ x, ∀ n : ℤ,
      ‖greenCol v α x z n‖ ≤ C * Real.exp (n.natAbs * (-lyap v α z + κ)) := by
  set K : Set ℂ := closedBall 0 R ∩ {z | ε ≤ z.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hKim : ∀ z ∈ K, 0 < z.im := fun z hz ↦ hε.trans_le hz.2
  obtain ⟨C₁, hC₁, h1⟩ := exists_sum_log_weylM_le hv hB hp hα hKc hKim hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_sum_log_weylM_le hv hB hp hα.neg hKc hKim hκ
  refine ⟨1 / ε * Real.exp (max C₁ C₂), by positivity, fun z hz hR x n ↦ ?_⟩
  have hzK : z ∈ K := ⟨by simpa using hR, hz⟩
  have hz0 : 0 < z.im := hKim z hzK
  have key : ∀ (β : ℝ) (C : ℝ), C ≤ max C₁ C₂ → lyap v β z = lyap v α z →
      (∀ y, ∀ n : ℕ, ∑ j ∈ Finset.range n, Real.log ‖weylM v β (y + j * β) z‖ ≤
        n * (-lyap v β z + κ) + C) → ∀ k : ℕ,
      ‖greenG v α x z * ∏ j ∈ Finset.range k, -weylM v β (x + j * β) z‖ ≤
        1 / ε * Real.exp (max C₁ C₂) * Real.exp (k * (-lyap v α z + κ)) := by
    intro β C hC hly h k
    have h3 : ‖∏ j ∈ Finset.range k, -weylM v β (x + j * β) z‖ =
        Real.exp (∑ j ∈ Finset.range k, Real.log ‖weylM v β (x + j * β) z‖) := by
      rw [norm_prod, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_neg, Real.exp_log]
      exact norm_pos_iff.mpr (weylM_ne_zero hB _ _ hz0)
    rw [norm_mul, h3, mul_assoc, ← Real.exp_add]
    refine mul_le_mul ((norm_greenG_le hB α x hz0).trans (by gcongr)) ?_ (by positivity)
      (by positivity)
    refine Real.exp_le_exp.mpr ((h x k).trans ?_)
    rw [hly]
    linarith
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [greenCol_natCast, Int.natAbs_natCast]
    exact key α C₁ (le_max_left _ _) rfl (h1 z hzK) k
  · rw [greenCol_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact key (-α) C₂ (le_max_right _ _) (lyap_neg hp he α z) (h2 z hzK) k

end Birkhoff

/-- The Fourier coefficient of index `k` in the phase of the diagonal Green function of the almost
Mathieu operator with coupling `lam`. -/
noncomputable def fgreen (lam α : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ex (-(k * x)) * greenG (amoV lam) α x z

private theorem norm_fgreen_le_of_dual {lam : ℝ} (h0 : 0 < lam) {α : ℝ} {z : ℂ} (hz : 0 < z.im)
    {k : ℤ} {C : ℝ} (h : ∀ θ, ‖greenCol (amoV (1 / lam)) α θ (z / lam) (-k)‖ ≤ C) :
    ‖fgreen lam α k z‖ ≤ 1 / lam * C := by
  rw [fgreen, fourier_greenG_eq h0 hz, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h0]
  gcongr
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun θ ↦ greenCol (amoV (1 / lam)) α (θ + k * α) (z / lam) (-k)) (C := C)
    fun θ _ ↦ h _
  simpa using h1

/-- Let `λ > 0`, `Im z ≥ 1` and `k ≠ 0`. The Fourier coefficient `fgreen lam α k z` has modulus at
most `exp (-log (1 / λ) |k|) / (Im z) ^ 2`. -/
theorem norm_fgreen_le_far {lam : ℝ} (h0 : 0 < lam) {α : ℝ} {z : ℂ} (hz : 1 ≤ z.im) {k : ℤ}
    (hk : k ≠ 0) :
    ‖fgreen lam α k z‖ ≤ Real.exp (-(Real.log (1 / lam) * k.natAbs)) * (1 / z.im ^ 2) := by
  have hz0 : 0 < z.im := by linarith
  refine (norm_fgreen_le_of_dual h0 hz0 fun θ ↦
    norm_greenCol_le_pow (abs_amoV_le _) α θ (im_div_pos h0 hz0) (-k)).trans ?_
  have h1 : Real.exp (-(Real.log (1 / lam) * k.natAbs)) = lam ^ k.natAbs := by
    rw [one_div, Real.log_inv, neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h0]
  rw [h1, Int.natAbs_neg, Complex.div_ofReal_im, one_div_div, div_pow, pow_succ lam]
  have h2 : 1 / lam * (lam ^ k.natAbs * lam / z.im ^ (k.natAbs + 1)) =
      lam ^ k.natAbs * (1 / z.im ^ (k.natAbs + 1)) := by field_simp
  rw [h2]
  gcongr 1
  refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hz ?_)
  have := Int.natAbs_pos.mpr hk
  omega

/-- Let `0 < λ < 1`, let `α` be irrational, let `ε > 0` and let `R` be real. There is a constant
`C > 0` with `‖fgreen lam α k z‖ ≤ C exp (-(15 / 16) log (1 / λ) |k|)` for all integers `k` and all
`z` with `Im z ≥ ε` and `‖z‖ ≤ R`. -/
theorem exists_norm_fgreen_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {α : ℝ}
    (hα : Irrational α) {ε R : ℝ} (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ z : ℂ, ε ≤ z.im → ‖z‖ ≤ R → ∀ k : ℤ,
      ‖fgreen lam α k z‖ ≤ C * Real.exp (-(15 / 16 * Real.log (1 / lam) * k.natAbs)) := by
  have hΛ : 0 < Real.log (1 / lam) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  obtain ⟨C, hC, h⟩ := exists_norm_greenCol_le_exp (continuous_amoV (1 / lam)) (abs_amoV_le _)
    (amoV_add_one _) (amoV_neg _) hα (ε := ε / lam) (R := R / lam) (by positivity)
    (show 0 < Real.log (1 / lam) / 16 by positivity)
  refine ⟨1 / lam * C, by positivity, fun z hz hR k ↦ ?_⟩
  have hz0 : 0 < z.im := hε.trans_le hz
  rw [mul_assoc]
  refine norm_fgreen_le_of_dual h0 hz0 fun θ ↦ ?_
  refine (h (z / lam) (by rw [Complex.div_ofReal_im]; gcongr)
    (by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; gcongr) θ (-k)).trans ?_
  rw [Int.natAbs_neg]
  gcongr
  have h2 := log_le_lyap_dual h0 α hz0
  have h3 : (0 : ℝ) ≤ k.natAbs := by positivity
  nlinarith

/-- The function `1 / (conj (M x (conj z)) - M x z)`; for an extension `M` of the Weyl function
(`KotExt`) it extends the diagonal Green function. -/
noncomputable def extG (M : ℝ → ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ := 1 / (conj (M x (conj z)) - M x z)

private theorem conj_mem_ball {E₀ ρ : ℝ} {z : ℂ} (hz : z ∈ ball (E₀ : ℂ) ρ) :
    conj z ∈ ball (E₀ : ℂ) ρ := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  rwa [show conj z - (E₀ : ℂ) = conj (z - E₀) by simp, RCLike.norm_conj]

namespace KotExt

section

variable {v : ℝ → ℝ} {α E₀ ρ : ℝ} {M : ℝ → ℂ → ℂ}

private theorem extG_den_im (h : KotExt v α E₀ ρ M) (x : ℝ) {z : ℂ} (hz : z ∈ ball (E₀ : ℂ) ρ) :
    (conj (M x (conj z)) - M x z).im < 0 := by
  rw [Complex.sub_im, Complex.conj_im]
  linarith [h.im_pos x z hz, h.im_pos x _ (conj_mem_ball hz)]

private theorem extG_den_ne_zero (h : KotExt v α E₀ ρ M) (x : ℝ) {z : ℂ}
    (hz : z ∈ ball (E₀ : ℂ) ρ) : conj (M x (conj z)) - M x z ≠ 0 := by
  intro h0
  have := h.extG_den_im x hz
  rw [h0] at this
  simp at this

/-- Let `M` extend the Weyl function to the disc of radius `ρ` around `E₀` (`KotExt`). At the points
of this disc above the real axis, `extG M` is the diagonal Green function. -/
theorem extG_eq_greenG (h : KotExt v α E₀ ρ M) (x : ℝ) {z : ℂ} (hz : z ∈ ball (E₀ : ℂ) ρ)
    (hz0 : 0 < z.im) : extG M x z = greenG v α x z := by
  rw [extG, greenG, h.up x z hz hz0, h.low x _ (conj_mem_ball hz) (by simpa using hz0),
    Complex.conj_conj, Complex.conj_conj]

private theorem extG_eq_neg_conj (h : KotExt v α E₀ ρ M) (x : ℝ) {z : ℂ} (hz : z ∈ ball (E₀ : ℂ) ρ)
    (hz0 : z.im < 0) : extG M x z = -conj (greenG v α x (conj z)) := by
  rw [extG, greenG, h.low x z hz hz0, h.up x _ (conj_mem_ball hz) (by simpa using hz0), map_div₀,
    map_one, map_sub, ← div_neg, neg_sub]

/-- Let `M` extend the Weyl function to the disc of radius `ρ` around `E₀` (`KotExt`). Then `extG M`
is jointly continuous in the phase in `ℝ` and the energy in this disc. -/
theorem continuousOn_extG (h : KotExt v α E₀ ρ M) :
    ContinuousOn (fun p : ℝ × ℂ ↦ extG M p.1 p.2) (univ ×ˢ ball (E₀ : ℂ) ρ) := by
  refine continuousOn_const.div (ContinuousOn.sub ?_ h.cont) fun p hp ↦ h.extG_den_ne_zero p.1 hp.2
  refine Complex.continuous_conj.comp_continuousOn ?_
  exact h.cont.comp (f := fun p : ℝ × ℂ ↦ ((p.1, conj p.2) : ℝ × ℂ))
    (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ⟨mem_univ _, conj_mem_ball hp.2⟩

private theorem differentiableOn_extG (h : KotExt v α E₀ ρ M) (x : ℝ) :
    DifferentiableOn ℂ (extG M x) (ball (E₀ : ℂ) ρ) := by
  intro z hz
  have h1 : HasDerivAt (fun w ↦ conj (M x (conj w))) (conj (deriv (M x) (conj z))) z :=
    hasDerivAt_conj_conj ((h.diff x).differentiableAt
      (isOpen_ball.mem_nhds (conj_mem_ball hz))).hasDerivAt
  have h2 := (h.diff x).differentiableAt (isOpen_ball.mem_nhds hz)
  exact ((differentiableAt_const _).div (h1.differentiableAt.sub h2)
    (h.extG_den_ne_zero x hz)).differentiableWithinAt

end

variable {lam α E₀ ρ : ℝ} {M : ℝ → ℂ → ℂ}

private theorem fourier_extG_of_pos (h : KotExt (amoV lam) α E₀ ρ M) (k : ℤ) {z : ℂ}
    (hz : z ∈ ball (E₀ : ℂ) ρ) (hz0 : 0 < z.im) :
    ∫ x in (0 : ℝ)..1, ex (-(k * x)) * extG M x z = fgreen lam α k z :=
  intervalIntegral.integral_congr fun x _ ↦ by
    rw [h.extG_eq_greenG x hz hz0]

private theorem fourier_extG_of_neg (h : KotExt (amoV lam) α E₀ ρ M) (k : ℤ) {z : ℂ}
    (hz : z ∈ ball (E₀ : ℂ) ρ) (hz0 : z.im < 0) :
    ∫ x in (0 : ℝ)..1, ex (-(k * x)) * extG M x z = -conj (fgreen lam α (-k) (conj z)) := by
  have hz1 : 0 < (conj z).im := by simpa using hz0
  have hc : Continuous fun x : ℝ ↦ ex (-(((-k : ℤ) : ℝ) * x)) * greenG (amoV lam) α x (conj z) :=
    (continuous_ex.comp (by fun_prop)).mul (continuous_of_continuousOn_prod
      (continuousOn_greenG_prod (continuous_amoV lam) (abs_amoV_le lam) α) hz1)
  have h1 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 1)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h1
  rw [fgreen, ← h1, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [h.extG_eq_neg_conj x hz hz0, map_mul]
  have h2 : conj (ex (-(((-k : ℤ) : ℝ) * x))) = ex (-(k * x)) := by
    rw [← Complex.inv_eq_conj (norm_ex _), ← ex_neg]
    congr 1
    push_cast
    ring
  rw [h2]
  ring

/-- **Decay of the Fourier coefficients of the Green function up to the real axis.** Let
`0 < λ < 1`, let `α` be irrational and let the Weyl function of the almost Mathieu operator with
coupling `λ` and frequency `α` extend to the disc of radius `ρ > 0` around `E₀` (`KotExt`). There is
a constant `C > 0` with `‖fgreen lam α k (E + i t)‖ ≤ C exp (-(3 / 4) log (1 / λ) |k|)` for all
integers `k`, all real `E` with `|E - E₀| ≤ ρ / 4` and all `0 < t ≤ 1`. -/
theorem exists_norm_fgreen_le_near (h : KotExt (amoV lam) α E₀ ρ M) (hρ : 0 < ρ) (h0 : 0 < lam)
    (h1 : lam < 1) (hα : Irrational α) :
    ∃ C, 0 < C ∧ ∀ E : ℝ, |E - E₀| ≤ ρ / 4 → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k : ℤ,
      ‖fgreen lam α k (E + t * I)‖ ≤
        C * Real.exp (-(3 / 4 * Real.log (1 / lam) * k.natAbs)) := by
  have hΛ : 0 < Real.log (1 / lam) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  obtain ⟨C₁, hC₁, hfar⟩ := exists_norm_fgreen_le h0 h1 hα (ε := ρ / 4 / 10) (R := |E₀| + ρ + 1)
    (by positivity)
  have hsub : closedBall (E₀ : ℂ) (3 * ρ / 4) ⊆ ball (E₀ : ℂ) ρ :=
    closedBall_subset_ball (by linarith)
  -- a bound of the extended Green function
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (E₀ : ℂ) (3 * ρ / 4))).exists_bound_of_continuousOn
    (h.continuousOn_extG.mono (prod_mono (subset_univ _) hsub))
  set A' : ℝ := max A C₁ with hA'
  have hA'0 : 0 < A' := hC₁.trans_le (le_max_right _ _)
  refine ⟨A', hA'0, fun E hE t ht0 ht1 k ↦ ?_⟩
  set K : ℝ := (k.natAbs : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have him : ((E : ℂ) + t * I).im = t := by simp
  have hEE : |E| ≤ |E₀| + ρ / 4 := by
    have := abs_sub_abs_le_abs_sub E E₀
    linarith
  rcases le_or_gt (ρ / 4 / 10) t with hle | hlt
  · refine (hfar (E + t * I) (by rw [him]; exact hle) ?_ k).trans ?_
    · calc ‖(E : ℂ) + t * I‖ ≤ ‖(E : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = |E| + t := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ _ := by linarith
    · refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
        hA'0.le
      nlinarith [mul_nonneg hΛ.le hK0]
  · set z₀ : ℂ := E + t * I with hz₀
    have hdist : dist z₀ (E₀ : ℂ) ≤ ρ / 4 + ρ / 4 / 10 := by
      rw [dist_eq_norm, hz₀,
        show (E : ℂ) + t * I - E₀ = ((E - E₀ : ℝ) : ℂ) + t * I by push_cast; ring]
      calc _ ≤ ‖((E - E₀ : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = |E - E₀| + t := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0]
        _ ≤ _ := by linarith
    have hballs : closedBall z₀ (ρ / 4) ⊆ closedBall (E₀ : ℂ) (3 * ρ / 4) :=
      closedBall_subset_closedBall' (by linarith)
    have hz₀b : z₀ ∈ ball (E₀ : ℂ) ρ := hsub (hballs (mem_closedBall_self (by positivity)))
    set f : ℂ → ℂ := fun z ↦ ∫ x in (0 : ℝ)..1, ex (-(k * x)) * extG M x z with hf
    have hfd : DifferentiableOn ℂ f (ball (E₀ : ℂ) ρ) := by
      intro z hz
      refine (hasDerivAt_intervalIntegral_param (F := fun x z ↦ ex (-(k * x)) * extG M x z)
        isOpen_ball ?_ (fun x ↦ ?_) 0 1 hz).differentiableAt.differentiableWithinAt
      · refine ContinuousOn.mul ?_ h.continuousOn_extG
        exact (continuous_ex.comp (by fun_prop :
          Continuous fun p : ℝ × ℂ ↦ -(k * p.1))).continuousOn
      · exact (h.differentiableOn_extG x).const_mul _
    have hfA : ∀ ζ ∈ closedBall z₀ (ρ / 4), ‖f ζ‖ ≤ A' := by
      intro ζ hζ
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun x ↦ ex (-(k * x)) * extG M x ζ) (C := A) fun x hx ↦ by
          rw [uIoc_of_le zero_le_one] at hx
          rw [norm_mul, norm_ex, one_mul]
          exact hA (x, ζ) ⟨⟨hx.1.le, hx.2⟩, hballs hζ⟩
      rw [sub_zero, abs_one, mul_one] at h2
      exact h2.trans (le_max_left _ _)
    set e : ℝ := Real.exp (-(15 / 16 * Real.log (1 / lam) * K)) with he
    have he1 : e ≤ 1 := by
      rw [he, Real.exp_le_one_iff, neg_nonpos]; positivity
    have hfB : ∀ ζ ∈ closedBall z₀ (ρ / 4), ρ / 4 / 10 ≤ |ζ.im| → ‖f ζ‖ ≤ C₁ * e := by
      intro ζ hζ hζi
      have hζb := hsub (hballs hζ)
      have hζn : ‖ζ‖ ≤ |E₀| + ρ + 1 := by
        rw [mem_ball, dist_eq_norm] at hζb
        calc ‖ζ‖ = ‖(E₀ : ℂ) + (ζ - E₀)‖ := by ring_nf
          _ ≤ ‖(E₀ : ℂ)‖ + ‖ζ - E₀‖ := norm_add_le _ _
          _ ≤ |E₀| + ρ + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            linarith
      have hpos : 0 < ρ / 4 / 10 := by positivity
      rcases lt_trichotomy ζ.im 0 with h2 | h2 | h2
      · rw [hf]
        beta_reduce
        rw [h.fourier_extG_of_neg k hζb h2, norm_neg, RCLike.norm_conj]
        have h3 := hfar (conj ζ) (by rw [abs_of_neg h2] at hζi; simpa using hζi)
          (by rw [RCLike.norm_conj]; exact hζn) (-k)
        rwa [Int.natAbs_neg] at h3
      · rw [h2, abs_zero] at hζi; linarith
      · rw [hf]
        beta_reduce
        rw [h.fourier_extG_of_pos k hζb h2]
        exact hfar ζ (by rw [abs_of_pos h2] at hζi; exact hζi) hζn k
    have h5 : ‖f z₀‖ ^ 5 ≤ A' * (C₁ * e) ^ 4 := by
      refine norm_pow_five_le (r := ρ / 4) (by positivity) ?_ ?_ (by positivity) ?_
        (fun ζ hζ ↦ hfA ζ (sphere_subset_closedBall hζ))
        (fun ζ hζ hζ' ↦ hfB ζ (sphere_subset_closedBall hζ) hζ')
      · apply DifferentiableOn.diffContOnCl
        rw [closure_ball _ (by positivity)]
        exact hfd.mono (hballs.trans hsub)
      · rw [him, abs_of_pos ht0]; exact hlt.le
      · calc C₁ * e ≤ C₁ * 1 := by gcongr
          _ ≤ A' := by rw [mul_one]; exact le_max_right _ _
    have h6 : fgreen lam α k z₀ = f z₀ :=
      (h.fourier_extG_of_pos k hz₀b (by rw [him]; exact ht0)).symm
    rw [h6]
    have h7 : ‖f z₀‖ ^ 5 ≤ (A' * Real.exp (-(3 / 4 * Real.log (1 / lam) * K))) ^ 5 := by
      refine h5.trans ?_
      have h8 : e ^ 4 = Real.exp (-(3 / 4 * Real.log (1 / lam) * K)) ^ 5 := by
        rw [he, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      calc A' * (C₁ * e) ^ 4 = A' * C₁ ^ 4 * e ^ 4 := by ring
        _ ≤ A' * A' ^ 4 * e ^ 4 := by gcongr; exact le_max_right _ _
        _ = _ := by rw [h8]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h7

end KotExt

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
