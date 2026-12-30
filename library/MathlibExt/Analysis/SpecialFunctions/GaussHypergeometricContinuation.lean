/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuation of the Gauss hypergeometric series

We first integrate the binomial series against a beta weight. Two contiguous relations
then remove the real-part restrictions on the parameters of the integral.
-/

open Complex Filter MeasureTheory Set
open scoped Topology

namespace MetaMathlibExt.GeneralizedHypergeometric

private lemma segment_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 1 - z * t ∈ slitPlane := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h]
  simp only [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero,
    mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, sub_zero] at hz ⊢
  rcases hz with hz | hz
  · exact .inl (sub_pos.mpr ((mul_lt_mul_of_pos_right (sub_pos.mp hz) h).trans_le
      (by simpa using ht.2)))
  · exact .inr (mul_ne_zero hz h.ne')

private lemma binomial_hasSum (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => Ring.choose (a + n - 1) n * z ^ n) ((1 - z) ^ (-a)) := by
  have h : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hz
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero,
    cpow_neg, one_div] using (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum_sub h

private lemma choose_eq_rising (a : ℂ) (n : ℕ) :
    Ring.choose (a + n - 1) n = (n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a := by
  rw [Ring.choose, show a + n - 1 - n + 1 = a by ring,
    ← Polynomial.ascPochhammer_smeval_eq_eval, ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast n.factorial_ne_zero)]

-- Uniform domination only needs compactness for the kernel derivative. The weight
-- itself need not be bounded at either endpoint.
private lemma differentiableOn_weightedIntegral (a : ℂ) {w : ℝ → ℂ}
    (hw : IntervalIntegrable w volume 0 1) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in Ioc (0 : ℝ) 1, w t * (1 - z * t) ^ (-a))
      {z | 1 - z ∈ slitPlane} := by
  intro z hz
  have hopen : IsOpen {u : ℂ | 1 - u ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hz)
  let s := Metric.closedBall z r
  let K := fun (u : ℂ) (t : ℝ) => (1 - u * t) ^ (-a)
  let D := fun (u : ℂ) (t : ℝ) => -a * (1 - u * t) ^ (-a - 1) * (-(1 * (t : ℂ)))
  have hK (u : ℂ) (hu : u ∈ s) : ContinuousOn (K u) (Icc 0 1) := by
    exact ContinuousOn.cpow (by fun_prop) continuousOn_const
      (fun _ ht => segment_mem_slitPlane (hsub hu) ht)
  have hD : ContinuousOn (fun p : ℂ × ℝ => D p.1 p.2) (s ×ˢ Icc 0 1) := by
    have hpow : ContinuousOn (fun p : ℂ × ℝ => (1 - p.1 * p.2) ^ (-a - 1))
        (s ×ˢ Icc (0 : ℝ) 1) := by
      apply ContinuousOn.cpow (by fun_prop) continuousOn_const
      exact fun _ hp => segment_mem_slitPlane (hsub hp.1) hp.2
    exact (continuousOn_const.mul hpow).mul (by fun_prop)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hs : s ∈ 𝓝 z := Metric.closedBall_mem_nhds z hr
  have hint (k : ℝ → ℂ) (hk : ContinuousOn k (Icc 0 1)) :
      IntegrableOn (fun t => w t * k t) (Ioc 0 1) :=
    (hw.mul_continuousOn (by rwa [uIcc_of_le zero_le_one])).1
  have hDz : ContinuousOn (D z) (Icc 0 1) :=
    hD.comp (f := fun t => (z, t)) (by fun_prop) (fun _ ht => ⟨mem_of_mem_nhds hs, ht⟩)
  refine DifferentiableAt.differentiableWithinAt (HasDerivAt.differentiableAt
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u t => w t * K u t) (F' := fun u t => w t * D u t)
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) hs ?_ (hint _ (hK z (mem_of_mem_nhds hs)))
      (hint _ hDz).aestronglyMeasurable ?_ (hw.1.norm.mul_const C) ?_).2)
  · filter_upwards [hs] with u hu using (hint _ (hK u hu)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (u, t) ⟨hu, Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht u hu
    exact (((hasDerivAt_id' u).mul_const (t : ℂ)).const_sub 1 |>.cpow_const
      (segment_mem_slitPlane (hsub hu) (Ioc_subset_Icc_self ht))).const_mul (w t)

private lemma hasSum_weightedIntegral (a : ℂ) {w : ℝ → ℂ}
    (hw : IntervalIntegrable w volume 0 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (Ring.choose (a + n - 1) n * z ^ n) *
        ∫ t in Ioc (0 : ℝ) 1, w t * (t : ℂ) ^ n)
      (∫ t in Ioc (0 : ℝ) 1, w t * (1 - z * t) ^ (-a)) := by
  let A := fun n : ℕ => Ring.choose (a + n - 1) n * z ^ n
  have hA : Summable (fun n => ‖A n‖) := (binomial_hasSum a hz).summable.norm
  have ht_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : ‖(t : ℂ)‖ ≤ 1 := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun n t => ‖A n‖ * ‖w t‖) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (hw.1.aestronglyMeasurable.mul
      (show Continuous (fun t : ℝ => (t : ℂ) ^ n) by fun_prop).aestronglyMeasurable).const_mul _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, norm_mul (w t), norm_pow (t : ℂ)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ht_le ht))) (norm_nonneg _)
  · exact Eventually.of_forall fun t => hA.mul_right ‖w t‖
  · simp_rw [tsum_mul_right]
    exact hw.1.norm.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hzt : ‖z * t‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ht_le ht)).trans_lt hz
    convert (binomial_hasSum a hzt).mul_left (w t) using 1
    ext1 n
    rw [mul_pow]
    ring

private lemma beta_moment (b d : ℂ) (n : ℕ) :
    (∫ t in Ioc (0 : ℝ) 1, ((t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (d - 1)) * (t : ℂ) ^ n) =
      betaIntegral (b + n) d := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [show b + n - 1 = b - 1 + n by ring, cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),
    cpow_natCast, mul_right_comm]

private lemma beta_moment_ratio {b c : ℂ} (hb : 0 < b.re) (hd : 0 < (c - b).re) (n : ℕ) :
    (betaIntegral b (c - b))⁻¹ * betaIntegral (b + n) (c - b) =
      (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval c)⁻¹ := by
  have hc : 0 < c.re := by rw [sub_re] at hd; linarith
  have hbn : 0 < (b + n).re := by rw [add_re, natCast_re]; positivity
  have hne {x : ℂ} (hx : 0 < x.re) : ∀ k : ℕ, x ≠ -k := by
    rintro k rfl
    exact (Nat.cast_nonneg (α := ℝ) k).not_gt (by simpa using hx)
  rw [betaIntegral_eq_Gamma_mul_div _ _ hb hd, betaIntegral_eq_Gamma_mul_div _ _ hbn hd,
    show b + (c - b) = c by ring, show b + n + (c - b) = c + n by ring,
    ← Gamma_add_nat_div_Gamma_eq _ (hne hb), ← Gamma_add_nat_div_Gamma_eq _ (hne hc)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have h := Gamma_ne_zero_of_re_pos hd
  field_simp

/-- There exists a holomorphic function off `[1, ∞)` that sums the Gauss series
on the open unit disc. -/
private def Continues (a b c : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 1 - z ∈ slitPlane} ∧
    ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => ordinaryHypergeometricCoefficient a b c n * z ^ n) (F z)

private lemma continues_of_re_pos (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hd : 0 < (c - b).re) :
    Continues a b c := by
  have hw := betaIntegral_convergent hb hd
  refine ⟨_, (differentiableOn_weightedIntegral a hw).const_mul (betaIntegral b (c - b))⁻¹, ?_⟩
  intro z hz
  convert (hasSum_weightedIntegral a hw hz).mul_left (betaIntegral b (c - b))⁻¹ using 1
  ext1 n
  rw [beta_moment, mul_left_comm, beta_moment_ratio hb hd, choose_eq_rising,
    ordinaryHypergeometricCoefficient]
  ring

/-! ### Contiguous relations

We divide only by factors of the lower rising factorial and by natural factorials,
never by an upper parameter. This includes terminating series.
-/

private lemma inv_factorial_step (n : ℕ) :
    (n.factorial : ℂ)⁻¹ = (n + 1 : ℂ) * ((n + 1).factorial : ℂ)⁻¹ := by
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_inv_cancel_left₀ hn]

private lemma shift_lower {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (k : ℕ) : c + 1 ≠ -k := by
  intro h
  apply hc (k + 1)
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination h

private lemma coefficient_lower (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a b (c + 1) (n + 1) +
        a * b / (c * (c + 1)) *
          ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1 + 1) n := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hn : c + 1 + n ≠ 0 := mt add_eq_zero_iff_eq_neg.mp (shift_lower hc n)
  have hshift : ((ascPochhammer ℂ n).eval (c + 1))⁻¹ =
      (c + 1 + n) * ((c + 1) * (ascPochhammer ℂ n).eval (c + 1 + 1))⁻¹ := by
    rw [ascPochhammer_eval_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
    ← ascPochhammer_eval_succ n a, ← ascPochhammer_eval_succ n b,
    ← ascPochhammer_eval_succ n c, ← ascPochhammer_eval_succ n (c + 1)]
  rw [mul_inv c, hshift, inv_factorial_step n]
  have hc1 : c + 1 ≠ 0 := by simpa using shift_lower hc 0
  have hf : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  field_simp
  ring

private lemma coefficient_upper (a b c : ℂ) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a (b + 1) c (n + 1) +
        (-(a / c)) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
    ← ascPochhammer_eval_succ n a, ← ascPochhammer_eval_succ n b, ← ascPochhammer_eval_succ n c]
  rw [inv_factorial_step n, mul_inv c]
  ring

-- Multiplying the second series by `z` shifts it by one place. Subtract the equal
-- constant terms before combining the tails.
private lemma continues_of_contiguous {a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℂ} (k : ℂ)
    (h : ∀ n : ℕ, ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a₁ b₁ c₁ (n + 1) +
        k * ordinaryHypergeometricCoefficient a₂ b₂ c₂ n)
    (h₁ : Continues a₁ b₁ c₁) (h₂ : Continues a₂ b₂ c₂) : Continues a b c := by
  obtain ⟨F, hF, hFsum⟩ := h₁
  obtain ⟨G, hG, hGsum⟩ := h₂
  refine ⟨fun z => F z + k * z * G z,
    hF.add ((differentiableOn_id.const_mul k).mul hG), ?_⟩
  intro z hz
  have htail := (hasSum_nat_add_iff' 1).mpr (hFsum z hz)
  rw [← hasSum_nat_add_iff' 1]
  convert htail.add ((hGsum z hz).mul_left (k * z)) using 1
  · ext1 n
    rw [h n, pow_succ]
    ring
  · simp [ordinaryHypergeometricCoefficient]
    ring

-- Raising `c` by one (or by two when `b` is also raised) increases `re (c - b)`.
private lemma continues_of_upper_pos (a b c : ℂ) (hc : ∀ k : ℕ, c ≠ -k) (hb : 0 < b.re) :
    Continues a b c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-(c - b).re)
  induction n generalizing a b c with
  | zero => exact continues_of_re_pos a hb (by simpa using hn)
  | succ n ih =>
    rw [Nat.cast_succ, sub_re] at hn
    refine continues_of_contiguous _ (coefficient_lower a b hc) ?_ ?_
    · apply ih _ _ _ (shift_lower hc) hb
      rw [sub_re, add_re, one_re]
      linarith
    · apply ih _ _ _ (shift_lower (shift_lower hc))
      · rw [add_re, one_re]; positivity
      · simp only [sub_re, add_re, one_re]
        linarith

-- Raising `b` now suffices, with no restriction on `re (c - b)`.
private lemma continues_of_admissible (a b c : ℂ) (hc : ∀ k : ℕ, c ≠ -k) :
    Continues a b c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-b.re)
  induction n generalizing a b c with
  | zero => exact continues_of_upper_pos a b c hc (by simpa using hn)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hb : -(b + 1).re < (n : ℝ) := by rw [add_re, one_re]; linarith
    exact continues_of_contiguous _ (coefficient_upper a b c) (ih _ _ _ hc hb)
      (ih _ _ _ (shift_lower hc) hb)

/-- For complex parameters `a`, `b`, `c` with `c` neither zero nor a negative integer,
there is a function holomorphic on the plane cut along the real ray `[1, ∞)` which,
at every `z` with `‖z‖ < 1`, is the sum of the Gauss hypergeometric series and equals
`generalizedHypergeometricValue {a, b} {c} z`. -/
public theorem gaussHypergeometric_slitPlane (a b c : ℂ) (hc : LowerParametersAdmissible {c}) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 1 - z ∈ slitPlane} ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        HasSum (fun n => generalizedHypergeometricCoefficient {a, b} {c} n * z ^ n) (F z) ∧
        generalizedHypergeometricValue {a, b} {c} z = F z := by
  obtain ⟨F, hF, hsum⟩ := continues_of_admissible a b c
    (fun k hk => hc k (Multiset.mem_singleton.mpr hk.symm))
  refine ⟨F, hF, fun z hz => ?_⟩
  have h : HasSum (fun n => generalizedHypergeometricCoefficient {a, b} {c} n * z ^ n) (F z) := by
    simpa only [generalizedHypergeometricCoefficient_two_one] using hsum z hz
  exact ⟨h, h.tsum_eq⟩

end MetaMathlibExt.GeneralizedHypergeometric
