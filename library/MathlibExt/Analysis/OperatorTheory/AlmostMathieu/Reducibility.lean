/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Cohomological

/-!
# The absence of intervals in the spectrum

If the Weyl function of the almost Mathieu operator with irrational frequency and coupling
`0 < λ < 1` extends across a real energy in the sense of `KotExt`, then the frequency is well
approximated by rational numbers. The approximate eigenvalues of the almost Mathieu operators
with irrational frequency and coupling `0 < λ ≤ 1` contain no nontrivial interval.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/- Two solutions of a second-order recurrence on `ℤ` which tend to zero have vanishing
Wronskian. -/
private theorem wronskian_eq_zero {A B c : ℤ → ℂ} (hA : ∀ n, A (n - 1) + A (n + 1) + c n * A n = 0)
    (hB : ∀ n, B (n - 1) + B (n + 1) + c n * B n = 0) (hA0 : Tendsto A cofinite (𝓝 0))
    (hB0 : Tendsto B cofinite (𝓝 0)) (n : ℤ) : A n * B (n + 1) - A (n + 1) * B n = 0 := by
  set w : ℤ → ℂ := fun n ↦ A n * B (n + 1) - A (n + 1) * B n with hw
  have h1 : ∀ n, w (n + 1) = w n := by
    intro n
    have h2 := hA (n + 1)
    have h3 := hB (n + 1)
    rw [add_sub_cancel_right] at h2 h3
    simp only [hw]
    linear_combination A (n + 1) * h3 - B (n + 1) * h2
  have h2 : ∀ m : ℕ, w (n + m) = w n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← add_assoc, h1, ih]
  have h3 : ∀ s : ℤ, Tendsto (fun m : ℕ ↦ n + (m : ℤ) + s) atTop cofinite := by
    intro s
    rw [← Nat.cofinite_eq_atTop]
    refine Function.Injective.tendsto_cofinite fun a b hab ↦ ?_
    omega
  have h4 : Tendsto (fun m : ℕ ↦ w (n + m)) atTop (𝓝 0) := by
    have a0 := hA0.comp (h3 0)
    have a1 := hA0.comp (h3 1)
    have b0 := hB0.comp (h3 0)
    have b1 := hB0.comp (h3 1)
    have := (a0.mul b1).sub (a1.mul b0)
    simpa [Function.comp_def, hw] using this
  simp only [h2] at h4
  exact tendsto_nhds_unique tendsto_const_nhds h4

/-- Let `A, B : ℤ → ℂ` be two solutions of the recurrence `u (n - 1) + u (n + 1) + c n * u n = 0`,
`n ∈ ℤ`, with the same coefficients `c : ℤ → ℂ`, which both tend to zero as `|n| → ∞`. If `A` is not
identically zero, then `B` is a constant multiple of `A`. -/
theorem exists_eq_mul_of_recurrence {A B c : ℤ → ℂ}
    (hA : ∀ n, A (n - 1) + A (n + 1) + c n * A n = 0)
    (hB : ∀ n, B (n - 1) + B (n + 1) + c n * B n = 0) (hA0 : Tendsto A cofinite (𝓝 0))
    (hB0 : Tendsto B cofinite (𝓝 0)) (hne : ∃ n, A n ≠ 0) : ∃ s : ℂ, ∀ n, B n = s * A n := by
  obtain ⟨n₀, hn₀⟩ := hne
  refine ⟨B n₀ / A n₀, ?_⟩
  set s := B n₀ / A n₀ with hs
  have h0 : B n₀ = s * A n₀ := by rw [hs]; field_simp
  have h1 : B (n₀ + 1) = s * A (n₀ + 1) := by
    have := wronskian_eq_zero hA hB hA0 hB0 n₀
    rw [hs]
    field_simp
    linear_combination this
  have hup : ∀ m : ℕ, B (n₀ + m) = s * A (n₀ + m) ∧ B (n₀ + m + 1) = s * A (n₀ + m + 1) := by
    intro m
    induction m with
    | zero => simpa using ⟨h0, h1⟩
    | succ m ih =>
      have h2 := hA (n₀ + m + 1)
      have h3 := hB (n₀ + m + 1)
      rw [add_sub_cancel_right] at h2 h3
      rw [Nat.cast_succ, ← add_assoc]
      exact ⟨ih.2, by linear_combination h3 - s * h2 - ih.1 - c (n₀ + m + 1) * ih.2⟩
  have hdown : ∀ m : ℕ, B (n₀ - m) = s * A (n₀ - m) ∧ B (n₀ - m + 1) = s * A (n₀ - m + 1) := by
    intro m
    induction m with
    | zero => simpa using ⟨h0, h1⟩
    | succ m ih =>
      have h2 := hA (n₀ - m)
      have h3 := hB (n₀ - m)
      rw [Nat.cast_succ, show n₀ - ((m : ℤ) + 1) = n₀ - m - 1 by ring, sub_add_cancel]
      exact ⟨by linear_combination h3 - s * h2 - ih.2 - c (n₀ - m) * ih.1, ih.1⟩
  intro n
  rcases le_total n₀ n with h | h
  · have := (hup (n - n₀).toNat).1
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  · have := (hdown (n₀ - n).toNat).1
    rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this

/- The recurrence of the Fourier coefficients of a Bloch solution. -/
private theorem fc_recurrence {lam α : ℝ} {ζ E : ℂ} {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1)
    (h : ∀ x, ζ * f (x + α) + ζ⁻¹ * f (x - α) + ((amoV lam x : ℂ) - E) * f x = 0) (n : ℤ) :
    lam * (fc f (n - 1) + fc f (n + 1)) +
      (ζ * ex (n * α) + ζ⁻¹ * ex (-(n * α)) - E) * fc f n = 0 := by
  have hc : ∀ (j : ℤ) (s : ℝ), Continuous fun x ↦ ex (-(j * x)) * f (x + s) := fun j s ↦
    (continuous_ex.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  have hi : ∀ (j : ℤ) (s : ℝ), IntervalIntegrable (fun x ↦ ex (-(j * x)) * f (x + s)) volume 0 1 :=
    fun j s ↦ (hc j s).intervalIntegrable _ _
  have hshift : ∀ s : ℝ, ∫ x in (0 : ℝ)..1, ex (-(n * x)) * f (x + s) = ex (n * s) * fc f n := by
    intro s
    have h1 : Function.Periodic (fun x ↦ ex (-(n * x)) * f x) 1 := by
      intro x
      have h2 : ex (-(n * (x + 1))) = ex (-(n * x)) := by
        have := ex_add_int (-(n * x)) (-n)
        rw [← this]
        congr 1
        push_cast
        ring
      simp only [h2, hp x]
    have h2 := intervalIntegral_add_right_eq h1 s
    rw [fc, ← h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← mul_assoc, ← ex_add]
    congr 2
    ring
  have h0 : ∀ j : ℤ, fc f j = ∫ x in (0 : ℝ)..1, ex (-(j * x)) * f (x + 0) := by
    intro j; simp only [add_zero]; rfl
  have hpt : ∀ x : ℝ, ζ * (ex (-(n * x)) * f (x + α)) + ζ⁻¹ * (ex (-(n * x)) * f (x + -α)) +
      (lam * (ex (-(((n - 1 : ℤ) : ℝ) * x)) * f (x + 0)) +
        lam * (ex (-(((n + 1 : ℤ) : ℝ) * x)) * f (x + 0))) -
      E * (ex (-(n * x)) * f (x + 0)) = 0 := by
    intro x
    have h1 := h x
    rw [ofReal_amoV] at h1
    have h2 : ex (-(((n - 1 : ℤ) : ℝ) * x)) = ex (-(n * x)) * ex x := by
      rw [← ex_add]; congr 1; push_cast; ring
    have h3 : ex (-(((n + 1 : ℤ) : ℝ) * x)) = ex (-(n * x)) * (ex x)⁻¹ := by
      rw [← ex_neg, ← ex_add]; congr 1; push_cast; ring
    rw [h2, h3, add_zero, ← sub_eq_add_neg]
    linear_combination ex (-(n * x)) * h1
  have h5 : ∫ x in (0 : ℝ)..1, (ζ * (ex (-(n * x)) * f (x + α)) +
      ζ⁻¹ * (ex (-(n * x)) * f (x + -α)) +
      (lam * (ex (-(((n - 1 : ℤ) : ℝ) * x)) * f (x + 0)) +
        lam * (ex (-(((n + 1 : ℤ) : ℝ) * x)) * f (x + 0))) -
      E * (ex (-(n * x)) * f (x + 0))) = 0 := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hpt x]
    simp
  rw [intervalIntegral.integral_sub ((((hi _ _).const_mul _).add ((hi _ _).const_mul _)).add
      (((hi _ _).const_mul _).add ((hi _ _).const_mul _))) ((hi _ _).const_mul _),
    intervalIntegral.integral_add (((hi _ _).const_mul _).add ((hi _ _).const_mul _))
      (((hi _ _).const_mul _).add ((hi _ _).const_mul _)),
    intervalIntegral.integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _),
    intervalIntegral.integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hshift, hshift, ← h0, ← h0, ← h0,
    show (n : ℝ) * -α = -(n * α) by ring] at h5
  linear_combination h5

namespace KotExt

variable {v : ℝ → ℝ} {lam α E₀ ρ : ℝ} {M : ℝ → ℂ → ℂ}

/- At real energies the mean logarithm of the modulus of the extended Weyl function vanishes. -/
private theorem re_mean_log_eq_zero (h : KotExt v α E₀ ρ M) {E : ℝ}
    (hE : (E : ℂ) ∈ ball (E₀ : ℂ) ρ) : (∫ y in (0 : ℝ)..1, Complex.log (M y E)).re = 0 := by
  have hc : Continuous fun y ↦ M y E := continuous_of_continuousOn_prod h.cont hE
  have him : ∀ y, 0 < (M y E).im := fun y ↦ h.im_pos y E hE
  have hne : ∀ y, M y E ≠ 0 := by
    intro y h0
    have := him y
    rw [h0] at this
    simp at this
  have hlc : Continuous fun y ↦ Complex.log (M y E) := hc.clog fun y ↦ by
    rw [mem_slitPlane_iff]; exact Or.inr (him y).ne'
  have hilc : Continuous fun y ↦ Real.log (M y E).im :=
    (Complex.continuous_im.comp hc).log fun y ↦ (him y).ne'
  have h1 := Complex.reCLM.intervalIntegral_comp_comm (hlc.intervalIntegrable (μ := volume) 0 1)
  simp only [Complex.reCLM_apply, Complex.log_re] at h1
  rw [← h1]
  have h2 : ∀ y, Real.log ‖M y E‖ =
      1 / 2 * (Real.log (M y E).im - Real.log (M (y + α) E).im) := by
    intro y
    have h3 := im_eq_of_mul_eq (h.ric y E hE)
    have h4 : ((E : ℂ) - v (y + α)).im = 0 := by simp
    rw [h4, zero_add] at h3
    have h5 : 0 < ‖M y E‖ := norm_pos_iff.mpr (hne y)
    rw [h3, Real.log_mul (him _).ne' (by positivity), Real.log_pow]
    push_cast
    ring
  simp only [h2]
  have hper : Function.Periodic (fun y ↦ Real.log (M y E).im) 1 := fun y ↦ by simp only [h.per]
  have hi2 : IntervalIntegrable (fun y ↦ Real.log (M (y + α) E).im) volume 0 1 :=
    (hilc.comp (by fun_prop : Continuous fun y : ℝ ↦ y + α)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (hilc.intervalIntegrable _ _) hi2, intervalIntegral_add_right_eq hper α, sub_self, mul_zero]

/- The mean logarithm is not constant on real energies. -/
private theorem exists_im_mean_log_ne {B : ℝ} (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ)
    (hv : Continuous v) (hp : Function.Periodic v 1) (hB : ∀ x, |v x| ≤ B) :
    ∃ E₁ E₂ : ℝ, |E₁ - E₀| ≤ ρ / 4 ∧ |E₂ - E₀| ≤ ρ / 4 ∧
      (∫ y in (0 : ℝ)..1, Complex.log (M y E₁)).im <
        (∫ y in (0 : ℝ)..1, Complex.log (M y E₂)).im := by
  by_contra hcon
  push Not at hcon
  set W : ℂ → ℂ := fun z ↦ ∫ y in (0 : ℝ)..1, Complex.log (M y z) with hW
  have hmem : ∀ E : ℝ, |E - E₀| ≤ ρ / 4 → (E : ℂ) ∈ ball (E₀ : ℂ) ρ := by
    intro E hE
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hE₀ : |E₀ - E₀| ≤ ρ / 4 := by rw [sub_self, abs_zero]; positivity
  have hconst : ∀ E : ℝ, |E - E₀| ≤ ρ / 4 → W E = W E₀ := by
    intro E hE
    apply Complex.ext
    · rw [h.re_mean_log_eq_zero (hmem E hE), h.re_mean_log_eq_zero (hmem E₀ hE₀)]
    · exact le_antisymm (hcon E₀ E hE₀ hE) (hcon E E₀ hE hE₀)
  have hd : DifferentiableOn ℂ W (ball (E₀ : ℂ) ρ) := fun z hz ↦
    (h.hasDerivAt_mean_log hz).differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (E₀ : ℂ), W z = (fun _ ↦ W E₀) z := by
    have h1 : Tendsto (fun t : ℝ ↦ ((E₀ + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (E₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h2 : Continuous fun t : ℝ ↦ ((E₀ + t : ℝ) : ℂ) := by fun_prop
        have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h3
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : (0 : ℝ) < t := ht
        simp [ht'.ne']
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ / 4 by positivity)] with t ht
    exact hconst (E₀ + t) (by rw [add_sub_cancel_left, abs_of_pos ht.1]; exact ht.2.le)
  have heq : EqOn W (fun _ ↦ W E₀) (ball (E₀ : ℂ) ρ) :=
    (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball _ _).isPreconnected (mem_ball_self hρ) hfreq
  obtain ⟨c, hc, hgrow⟩ := h.exists_lyap_growth hρ hv hp hB
  have hlz : ∀ t : ℝ, 0 < t → t ≤ ρ / 2 → lyap v α (E₀ + t * I) = 0 := by
    intro t ht htρ
    have him : 0 < ((E₀ : ℂ) + t * I).im := by simpa using ht
    have hz : (E₀ : ℂ) + t * I ∈ ball (E₀ : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      linarith
    have h1 : W (E₀ + t * I) = logMean v α (E₀ + t * I) := by
      simp only [hW, logMean, h.up _ _ hz him]
    have h2 := logMean_re hv hB α him
    rw [← h1, heq hz] at h2
    have h3 : (W E₀).re = 0 := h.re_mean_log_eq_zero (hmem E₀ hE₀)
    beta_reduce at h2
    rw [h3] at h2
    linarith
  have h1 := hgrow (ρ / 4) (by positivity) le_rfl
  rw [hlz _ (by positivity) (by linarith), hlz _ (by positivity) (by linarith)] at h1
  have : 0 < c * (ρ / 4) := by positivity
  linarith

/- There is an energy with rationally related rotation. -/
private theorem exists_resonant_energy {B : ℝ} (h : KotExt v α E₀ ρ M) (hρ : 0 < ρ)
    (hv : Continuous v) (hp : Function.Periodic v 1) (hB : ∀ x, |v x| ≤ B) (hα : Irrational α) :
    ∃ (E : ℝ) (k : ℤ), |E - E₀| ≤ ρ / 4 ∧
      Complex.exp (∫ y in (0 : ℝ)..1, Complex.log (M y E)) ^ 2 = ex (-(k * α)) := by
  obtain ⟨E₁, E₂, h1, h2, hlt⟩ := h.exists_im_mean_log_ne hρ hv hp hB
  set V : ℝ → ℝ := fun E ↦ (∫ y in (0 : ℝ)..1, Complex.log (M y E)).im with hV
  have hmem : ∀ E : ℝ, |E - E₀| ≤ ρ / 4 → (E : ℂ) ∈ ball (E₀ : ℂ) ρ := by
    intro E hE
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hS : ∀ E ∈ uIcc E₁ E₂, |E - E₀| ≤ ρ / 4 := by
    intro E hE
    rw [abs_le] at h1 h2 ⊢
    rcases le_total E₁ E₂ with h3 | h3
    · rw [uIcc_of_le h3] at hE
      exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
    · rw [uIcc_of_ge h3] at hE
      exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hVc : ContinuousOn V (uIcc E₁ E₂) := by
    intro E hE
    have h3 := (h.hasDerivAt_mean_log (hmem E (hS E hE))).continuousAt
    have h4 : ContinuousAt V E :=
      Complex.continuous_im.continuousAt.comp (h3.comp Complex.continuous_ofReal.continuousAt)
    exact h4.continuousWithinAt
  have hdense : Dense ((AddSubgroup.closure {α, 1} : AddSubgroup ℝ) : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one]; exact hα
  obtain ⟨y, hy, hy1⟩ := hdense.exists_between
    (show V E₁ / Real.pi < V E₂ / Real.pi by gcongr)
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.mp hy
  have h3 : y * Real.pi ∈ V '' uIcc E₁ E₂ := by
    refine intermediate_value_uIcc hVc ?_
    rw [uIcc_of_le hlt.le]
    have := Real.pi_pos
    exact ⟨((div_lt_iff₀ this).mp hy1.1).le, ((lt_div_iff₀ this).mp hy1.2).le⟩
  obtain ⟨E, hE, hVE⟩ := h3
  refine ⟨E, -m, hS E hE, ?_⟩
  have h4 : ∫ y in (0 : ℝ)..1, Complex.log (M y E) = ((y * Real.pi : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [h.re_mean_log_eq_zero (hmem E (hS E hE))]; simp
    · rw [show (∫ y in (0 : ℝ)..1, Complex.log (M y E)).im = V E from rfl, hVE]; simp
  rw [h4, ← Complex.exp_nat_mul, ← ex_add_int _ n, ex, ← hmn]
  congr 1
  simp only [zsmul_eq_mul]
  push_cast
  ring

/- **The case of a frequency which is not well approximated.** -/
private theorem false_of_not_wellApprox (h : KotExt (amoV lam) α E₀ ρ M) (hρ : 0 < ρ) (h0 : 0 < lam)
    (h1 : lam < 1) (hα : Irrational α) (hWA : ¬ WellApprox lam α) : False := by
  have hv : Continuous (amoV lam) := continuous_amoV lam
  have hp : Function.Periodic (amoV lam) 1 := amoV_add_one lam
  have hB : ∀ x, |amoV lam x| ≤ 2 * |lam| := abs_amoV_le lam
  obtain ⟨E, k, hE, hres⟩ := h.exists_resonant_energy hρ hv hp hB hα
  have hEb : (E : ℂ) ∈ ball (E₀ : ℂ) ρ := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  obtain ⟨ψ, hψc, hψp, hψ⟩ := h.exists_coboundary hρ h0 h1 hα hWA hE
  set W : ℂ := ∫ y in (0 : ℝ)..1, Complex.log (M y E) with hW
  have hM0 : ∀ x, M x E ≠ 0 := by
    intro x h2
    have := h.im_pos x E hEb
    rw [h2] at this
    simp at this
  set ζ : ℂ := -Complex.exp W with hζ
  have hζ0 : ζ ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hζn : ‖ζ‖ = 1 := by
    rw [hζ, norm_neg, Complex.norm_exp, h.re_mean_log_eq_zero hEb, Real.exp_zero]
  have hζc : conj ζ = ζ⁻¹ := (Complex.inv_eq_conj hζn).symm
  have hζ2 : ζ ^ 2 = ex (-(k * α)) := by rw [hζ, neg_sq]; exact hres
  set ξ : ℝ → ℂ := fun x ↦ Complex.exp (ψ x) with hξ
  have hξc : Continuous ξ := Complex.continuous_exp.comp hψc
  have hξp : Function.Periodic ξ 1 := fun x ↦ by simp only [hξ, hψp x]
  have hξ0 : ∀ x, ξ x ≠ 0 := fun x ↦ Complex.exp_ne_zero _
  have hstep : ∀ x, ζ * ξ (x + α) = -M x E * ξ x := by
    intro x
    have h2 : M x E = Complex.exp (W + (ψ (x + α) - ψ x)) := by
      rw [hψ x, add_sub_cancel, Complex.exp_log (hM0 x)]
    simp only [hξ, hζ]
    rw [h2, neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  have hbloch : ∀ x, ζ * ξ (x + α) + ζ⁻¹ * ξ (x - α) + ((amoV lam x : ℂ) - E) * ξ x = 0 := by
    intro x
    have h2 := hstep (x - α)
    rw [sub_add_cancel] at h2
    have h3 := h.ric (x - α) E hEb
    rw [sub_add_cancel] at h3
    have h4 : ζ⁻¹ * ξ (x - α) = ξ x * (E - amoV lam x + M x E) := by
      have h5 : ξ (x - α) = ζ * ξ x * (E - amoV lam x + M x E) := by
        linear_combination ξ (x - α) * h3 - (E - amoV lam x + M x E) * h2
      rw [h5]
      field_simp
    rw [h4, hstep x]
    ring
  -- the second solution
  set χ : ℝ → ℂ := fun x ↦ ex (k * x) * conj (ξ x) with hχ
  have hχc : Continuous χ :=
    (continuous_ex.comp (by fun_prop)).mul (Complex.continuous_conj.comp hξc)
  have hχp : Function.Periodic χ 1 := by
    intro x
    simp only [hχ, hξp x]
    rw [show (k : ℝ) * (x + 1) = k * x + k by ring, ex_add_int]
  have hζe : ζ * ex (k * α) = ζ⁻¹ := by
    have h2 : ex (k * α) = (ζ ^ 2)⁻¹ := by rw [hζ2, ex_neg, inv_inv]
    rw [h2]
    field_simp
  have hζe' : ζ⁻¹ * ex (-(k * α)) = ζ := by rw [← hζ2]; field_simp
  have hbloch' : ∀ x, ζ * χ (x + α) + ζ⁻¹ * χ (x - α) + ((amoV lam x : ℂ) - E) * χ x = 0 := by
    intro x
    have h2 := congrArg conj (hbloch x)
    simp only [map_add, map_mul, map_sub, map_zero, map_inv₀, Complex.conj_ofReal, hζc, inv_inv]
      at h2
    simp only [hχ]
    rw [show (k : ℝ) * (x + α) = k * x + k * α by ring,
      show (k : ℝ) * (x - α) = k * x + -(k * α) by ring, ex_add, ex_add]
    linear_combination ex (k * x) * h2 + ex (k * x) * conj (ξ (x + α)) * hζe +
      ex (k * x) * conj (ξ (x - α)) * hζe'
  -- the Fourier coefficients
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hrec : ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
      (∀ x, ζ * f (x + α) + ζ⁻¹ * f (x - α) + ((amoV lam x : ℂ) - E) * f x = 0) → ∀ n : ℤ,
      fc f (n - 1) + fc f (n + 1) +
        (ζ * ex (n * α) + ζ⁻¹ * ex (-(n * α)) - E) / lam * fc f n = 0 := by
    intro f hf hfp hfb n
    have h2 := fc_recurrence hf hfp hfb n
    generalize ζ * ex (n * α) + ζ⁻¹ * ex (-(n * α)) - (E : ℂ) = C at h2 ⊢
    field_simp
    linear_combination h2
  have hne : ∃ n, fc ξ n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hξ0 0 (eq_zero_of_fc_eq_zero hξc hξp hcon 0)
  obtain ⟨s, hs⟩ := exists_eq_mul_of_recurrence (hrec ξ hξc hξp hbloch) (hrec χ hχc hχp hbloch')
    (tendsto_fc ξ) (tendsto_fc χ) hne
  have hprop : ∀ x, χ x = s * ξ x := by
    intro x
    have h2 : ∀ n, fc (fun x ↦ χ x - s * ξ x) n = 0 := by
      intro n
      have i1 : IntervalIntegrable (fun x : ℝ ↦ ex (-(n * x)) * χ x) volume 0 1 :=
        ((continuous_ex.comp (by fun_prop : Continuous fun x : ℝ ↦ -(n * x))).mul
          hχc).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun x : ℝ ↦ ex (-(n * x)) * ξ x) volume 0 1 :=
        ((continuous_ex.comp (by fun_prop : Continuous fun x : ℝ ↦ -(n * x))).mul
          hξc).intervalIntegrable _ _
      have h3 : fc (fun x ↦ χ x - s * ξ x) n = fc χ n - s * fc ξ n := by
        simp only [fc]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1
          (i2.const_mul s)]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        ring
      rw [h3, hs n, sub_self]
    have h3 := eq_zero_of_fc_eq_zero (hχc.sub (continuous_const.mul hξc))
      (fun x ↦ by
        change χ (x + 1) - s * ξ (x + 1) = χ x - s * ξ x
        rw [hχp x, hξp x]) h2 x
    exact sub_eq_zero.mp h3
  have hs0 : s ≠ 0 := by
    rintro rfl
    have h2 := hprop 0
    rw [zero_mul] at h2
    exact mul_ne_zero (ex_ne_zero _) ((map_ne_zero _).mpr (hξ0 0)) h2
  -- the Weyl function is real
  have h2 := congrArg conj (hstep 0)
  simp only [map_mul, map_neg, hζc] at h2
  have h3 := hprop (0 + α)
  have h4 := hprop 0
  simp only [hχ] at h3 h4
  rw [show (k : ℝ) * (0 + α) = k * α by ring] at h3
  rw [mul_zero, ex_zero, one_mul] at h4
  have h5 : ζ * (s * ξ (0 + α)) = -conj (M 0 E) * (s * ξ 0) := by
    rw [← h3, ← h4, ← h2, ← mul_assoc, hζe]
  have h6 : conj (M 0 E) = M 0 E := by
    have h7 := hstep 0
    have h8 : s * ξ 0 ≠ 0 := mul_ne_zero hs0 (hξ0 0)
    refine mul_right_cancel₀ h8 ?_
    linear_combination h5 - s * h7
  have h7 := h.im_pos 0 E hEb
  rw [Complex.conj_eq_iff_im] at h6
  linarith

end KotExt

/-- **No intervals of approximate eigenvalues.** Let `0 < λ ≤ 1` and let `α` be irrational. There is
no interval `[a, b]` with `a < b` all of whose points are approximate eigenvalues (`IsApproxEnergy`)
of the almost Mathieu operators with coupling `λ` and frequency `α`. -/
theorem false_of_interval {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {α : ℝ} (hα : Irrational α)
    {a b : ℝ} (hab : a < b) (hE : ∀ E ∈ Icc a b, IsApproxEnergy (amoV lam) α E) : False := by
  have hL := ae_tendsto_lyap_zero h0 h1 hα hE
  obtain ⟨ρ, hρ, M, hM⟩ := exists_kotExt (continuous_amoV lam) (abs_amoV_le lam) (amoV_add_one lam)
    (amoV_neg lam) α hL (E₀ := (a + b) / 2) ⟨by linarith, by linarith⟩
  by_cases hWA : WellApprox lam α
  · exact false_of_wellApprox h0 h1 hWA hM hρ
  · rcases h1.lt_or_eq with h2 | rfl
    · exact hM.false_of_not_wellApprox hρ h0 h2 hα hWA
    · exact hWA (wellApprox_one hα)

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
