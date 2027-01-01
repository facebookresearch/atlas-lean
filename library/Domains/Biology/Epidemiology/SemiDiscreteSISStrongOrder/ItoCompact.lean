/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.ItoPathwise
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.LeftStepIto
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.QuadraticVariation

/-!
# Itô's formula for an SIS solution while it stays in a compact interval

`ito_on_compact`: let `I` be a solution of the stochastic SIS equation driven by `B` (`BM`,
`Params`), with the drift `a(x) = η x - (β / K) x²`, and let `f` have derivatives `f1` and `f2` on
`[c, d]`, with `f2` continuous there. Almost surely, if `I` stays in `[c, d]` on `[0, t]`, then
`f(I_t) - f(I_0) = ∫_0^t (f1(I) a(I) + f2(I) σ²(K - I)²I² / 2) ds + ∫_0^t f1(I) σ(K - I)I dB`.
In the Itô integral, `f1` is continued outside `[c, d]` by its values at the end points and
`σ(K - x)x` outside `[0, K]` by `0`, which makes the integrand bounded. The proof follows the plan
of `ito_formula` in `MathlibExt.Probability.ItoFormula`, which treats functions of a Brownian
motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B I : ℝ≥0 → Ω → ℝ} {K β b γ σ I₀ : ℝ}

/-! ### A common almost surely convergent subsequence -/

omit [IsProbabilityMeasure P] in
/-- Finitely many sequences of measurable functions that tend to `0` in `L¹` tend to `0` almost
surely along a common subsequence. -/
private theorem exists_subseq_ae_tendsto_zero {m : ℕ} {T : Fin m → ℕ → Ω → ℝ}
    (hm : ∀ i n, AEStronglyMeasurable (T i n) P)
    (hT : ∀ i, Tendsto (fun n ↦ eLpNorm (T i n) 1 P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun j ↦ T i (ns j) ω) atTop (𝓝 0) := by
  set S : ℕ → Ω → ℝ := fun n ↦ ∑ i, fun ω ↦ ‖T i n ω‖ with hS
  have hSle : ∀ n, eLpNorm (S n) 1 P ≤ ∑ i, eLpNorm (T i n) 1 P := by
    intro n
    refine (eLpNorm_sum_le le_rfl).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ (eLpNorm_norm _ (hm i n)).le
  have hS0 : Tendsto (fun n ↦ eLpNorm (S n - 0) 1 P) atTop (𝓝 0) := by
    simp only [sub_zero]
    have h : Tendsto (fun n ↦ ∑ i, eLpNorm (T i n) 1 P) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hT i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ bot_le) hSle
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hS0
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with ω hω i
  refine squeeze_zero_norm (fun j ↦ ?_) hω
  have h : ‖T i (ns j) ω‖ ≤ ∑ i, ‖T i (ns j) ω‖ :=
    Finset.single_le_sum (f := fun i ↦ ‖T i (ns j) ω‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)
  simpa only [S, Finset.sum_apply] using h

/-- On a probability space, square-integrable functions whose second moments are eventually
bounded by a null sequence tend to `0` in `L¹`. -/
private theorem tendsto_eLpNorm_one_of_sq {T : ℕ → Ω → ℝ} (hT : ∀ n, MemLp (T n) 2 P) {a : ℕ → ℝ}
    (hle : ∀ᶠ n in atTop, ∫ ω, T n ω ^ 2 ∂P ≤ a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (T n) 1 P) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (Real.sqrt (a n))) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto 0).comp ha)
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hle] with n hn
  refine (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)).trans ?_
  rw [(hT n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hn

/-! ### The equation with a bounded diffusion coefficient -/

/-- The diffusion coefficient `σ (K - x) x`, continued by `0` outside `[0, K]`. -/
noncomputable def diffC (K σ x : ℝ) : ℝ := sisDiff K σ (max 0 (min K x))

private theorem continuous_sisDiff (K σ : ℝ) : Continuous (sisDiff K σ) := by
  unfold sisDiff
  fun_prop

private theorem continuous_sisDrift (K β b γ : ℝ) : Continuous (sisDrift K β b γ) := by
  unfold sisDrift
  fun_prop

theorem continuous_diffC (K σ : ℝ) : Continuous (diffC K σ) :=
  (continuous_sisDiff K σ).comp (by fun_prop)

theorem diffC_of_mem {x : ℝ} (hx : x ∈ Set.Icc 0 K) : diffC K σ x = sisDiff K σ x := by
  rw [diffC, min_eq_right hx.2, max_eq_right hx.1]

/-- For `K ≥ 0`, `diffC` is bounded. -/
theorem exists_abs_diffC_le (hK : 0 ≤ K) (σ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x, |diffC K σ x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).exists_bound_of_continuousOn
    (continuous_sisDiff K σ).continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, hK⟩), fun x ↦ ?_⟩
  simpa only [Real.norm_eq_abs, diffC] using hC _
    ⟨le_max_left _ _, max_le hK (min_le_left _ _)⟩

omit [IsProbabilityMeasure P] in
/-- The energy of an integrand only depends on its almost sure class of paths. -/
private theorem energy_congr_ae {H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (h : ∀ᵐ ω ∂P, ∀ u, H₁ u ω = H₂ u ω) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H₁ u.toNNReal ω‖ₑ ^ 2) ∂P =
      ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H₂ u.toNNReal ω‖ₑ ^ 2) ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with ω hω
  simp only [hω]

/-- The SIS equation with the bounded diffusion coefficient `diffC`. -/
private theorem equation_diffC (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, I t ω = I₀ + (∫ u in (0 : ℝ)..t, sisDrift K β b γ (I u.toNNReal ω)) +
      itoIntegral P F B (fun u ω ↦ diffC K σ (I u ω)) t ω := by
  obtain ⟨C, -, hC⟩ := exists_abs_diffC_le hp.K_pos.le σ
  have heq : ∀ᵐ ω ∂P, ∀ u, σ * (K - I u ω) * I u ω = diffC K σ (I u ω) := by
    filter_upwards [hI.mem_Ioo] with ω hω u
    rw [diffC_of_mem ⟨(hω u).1.le, (hω u).2.le⟩, sisDiff]
  have h2 := energy_ne_top_of_bounded (P := P) (X := fun u ω ↦ diffC K σ (I u ω))
    (fun u ω ↦ hC (I u ω)) t
  have h1 : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t,
      ‖σ * (K - I u.toNNReal ω) * I u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
    rw [energy_congr_ae (H₁ := fun u ω ↦ σ * (K - I u ω) * I u ω) heq t]
    exact h2
  have hito := itoIntegral_ae_eq_of_ae hB.brownian.toIsPreBrownianReal hB.adapted hB.indep
    (H₁ := fun u ω ↦ σ * (K - I u ω) * I u ω) (H₂ := fun u ω ↦ diffC K σ (I u ω))
    (isProgressive_of_continuous (adapted_comp hI.adapted (continuous_sisDiff K σ))
      fun ω ↦ (continuous_sisDiff K σ).comp (hI.continuous ω))
    (isProgressive_of_continuous (adapted_comp hI.adapted (continuous_diffC K σ))
      fun ω ↦ (continuous_diffC K σ).comp (hI.continuous ω)) t h1 h2
    (heq.mono fun ω hω u _ ↦ hω u)
  filter_upwards [hI.equation t, hito] with ω h3 h4
  rw [h3, h4]
  rfl

private theorem toNNReal_grid (t : ℝ≥0) (k n : ℕ) : ((t : ℝ) * k / n).toNNReal = t * k / n := by
  have h : ((t : ℝ) * k / n) = ((t * k / n : ℝ≥0) : ℝ) := by push_cast; rfl
  rw [h, Real.toNNReal_coe]

private theorem toNNReal_grid_succ (t : ℝ≥0) (k n : ℕ) :
    ((t : ℝ) * (k + 1) / n).toNNReal = t * (k + 1) / n := by
  have h : ((t : ℝ) * (k + 1) / n) = ((t * (k + 1) / n : ℝ≥0) : ℝ) := by push_cast; rfl
  rw [h, Real.toNNReal_coe]

/-- **Increments of the solution along uniform partitions.** For fixed `t`, almost surely, for
all `n` and `k < n` the increment of `I` over the `k`-th cell is the drift integral plus the
increment of the remainder plus `diffC (I_{t_k}) ΔB_k`. -/
private theorem grid_decomposition (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ k < n, I (t * (k + 1) / n) ω - I (t * k / n) ω =
      (∫ s in ((t : ℝ) * k / n)..((t : ℝ) * (k + 1) / n), sisDrift K β b γ (I s.toNNReal ω)) +
        (remainder P F B (diffC K σ) I t n (t * (k + 1) / n) ω -
          remainder P F B (diffC K σ) I t n (t * k / n) ω)
        + diffC K σ (I (t * k / n) ω) * (B (t * (k + 1) / n) ω - B (t * k / n) ω) := by
  have hpre := hB.brownian.toIsPreBrownianReal
  obtain ⟨C, -, hC⟩ := exists_abs_diffC_le hp.K_pos.le σ
  have hg := (continuous_diffC K σ).measurable
  have h1 : ∀ᵐ ω ∂P, ∀ n k : ℕ, I (t * k / n) ω = I₀ +
      (∫ u in (0 : ℝ)..(t * k / n : ℝ≥0), sisDrift K β b γ (I u.toNNReal ω)) +
      itoIntegral P F B (fun u ω ↦ diffC K σ (I u ω)) (t * k / n) ω :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ equation_diffC hB hp hI _
  have h2 : ∀ᵐ ω ∂P, ∀ n k : ℕ,
      itoIntegral P F B (leftPointProcess (diffC K σ) I t n) (t * k / n) ω =
        (ElementaryIntegrand.leftPoint F hI.adapted hg hC t n).itoIntegral B (t * k / n) ω :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ by
      rw [← ElementaryIntegrand.toProcess_leftPoint F hI.adapted hg hC t n]
      exact itoIntegral_toProcess_ae_eq hpre hB.adapted hB.indep _ _
  filter_upwards [h1, h2] with ω e1 e2 n k hk
  have a1 := e1 n k
  have a2 := e1 n (k + 1)
  have b1 := e2 n k
  have b2 := e2 n (k + 1)
  have hstep := itoIntegral_leftPoint_sub (B := B) hI.adapted hg hC t hk ω
  push_cast at a1 a2 b2
  have hcont : Continuous fun s : ℝ ↦ sisDrift K β b γ (I s.toNNReal ω) :=
    (continuous_sisDrift K β b γ).comp ((hI.continuous ω).comp continuous_real_toNNReal)
  have hint := intervalIntegral.integral_interval_sub_left
    (hcont.intervalIntegrable (μ := volume) 0 ((t : ℝ) * (k + 1) / n))
    (hcont.intervalIntegrable (μ := volume) 0 ((t : ℝ) * k / n))
  rw [← hint]
  simp only [remainder, b1, b2]
  linarith [hstep, a1, a2]

/-- **Itô's formula for an SIS solution while it stays in `[c, d]`.** Let `I` solve the SIS equation
driven by `B` as in `BM`, with parameters as in `Params`, and let `f` have derivatives `f1` and `f2`
on `[c, d]`, with `f2` continuous there. Almost surely, if `I` stays in `[c, d]` on `[0, t]`, then
`f(I_t) - f(I_0)` is the time integral of `f1(I) a(I) + f2(I) σ²(K - I)²I² / 2`, where
`a = sisDrift`, plus the Itô integral of the bounded integrand `f1(projIcc c d I) diffC(I)`. -/
theorem ito_on_compact (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {f f1 f2 : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ∀ x ∈ Set.Icc c d, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Set.Icc c d, HasDerivAt f1 (f2 x) x) (hf2 : ContinuousOn f2 (Set.Icc c d))
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ≤ t, I s ω ∈ Set.Icc c d) → f (I t ω) - f (I 0 ω) =
      (∫ s in (0 : ℝ)..t, (f1 (I s.toNNReal ω) * sisDrift K β b γ (I s.toNNReal ω) +
        1 / 2 * f2 (I s.toNNReal ω) * diffC K σ (I s.toNNReal ω) ^ 2)) +
      itoIntegral P F B (fun u ω ↦ f1 (Set.projIcc c d hcd (I u ω)) * diffC K σ (I u ω)) t ω := by
  have hpre := hB.brownian.toIsPreBrownianReal
  have hf1c : ContinuousOn f1 (Set.Icc c d) := fun x hx ↦
    (hf1 x hx).continuousAt.continuousWithinAt
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_diffC_le hp.K_pos.le σ
  obtain ⟨L1, hL1'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf1c
  obtain ⟨L2, hL2'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2
  have hL1 (x : ℝ) : |f1 (Set.projIcc c d hcd x)| ≤ L1 := by
    simpa only [Real.norm_eq_abs] using hL1' _ (Set.projIcc c d hcd x).2
  have hL2 (x : ℝ) : |f2 (Set.projIcc c d hcd x)| ≤ L2 := by
    simpa only [Real.norm_eq_abs] using hL2' _ (Set.projIcc c d hcd x).2
  have hg1c : Continuous fun x ↦ f1 (Set.projIcc c d hcd x) :=
    hf1c.domRestrict.comp continuous_projIcc
  have hg2c : Continuous fun x ↦ f2 (Set.projIcc c d hcd x) :=
    hf2.domRestrict.comp continuous_projIcc
  -- the bounded integrands
  have hYφ : Continuous fun x ↦ f1 (Set.projIcc c d hcd x) * diffC K σ x :=
    hg1c.mul (continuous_diffC K σ)
  have hL10 : 0 ≤ L1 := (abs_nonneg _).trans (hL1 0)
  have hL20 : 0 ≤ L2 := (abs_nonneg _).trans (hL2 0)
  have hYC : ∀ x, |f1 (Set.projIcc c d hcd x) * diffC K σ x| ≤ L1 * Cb := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul (hL1 _) (hCb _) (abs_nonneg _) hL10
  have hQφ : Continuous fun x ↦ f2 (Set.projIcc c d hcd x) * diffC K σ x ^ 2 :=
    hg2c.mul ((continuous_diffC K σ).pow 2)
  have hQC : ∀ x, |f2 (Set.projIcc c d hcd x) * diffC K σ x ^ 2| ≤ L2 * Cb ^ 2 := fun x ↦ by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hL2 _) (pow_le_pow_left₀ (abs_nonneg _) (hCb _) 2) (by positivity) hL20
  -- the remainder martingales
  set N : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ remainder P F B (diffC K σ) I t n with hNdef
  have hNm (n : ℕ) : Martingale (N n) F P :=
    martingale_remainder hpre hB.adapted hB.indep hI.adapted hI.continuous
      (continuous_diffC K σ) hCb t n
  have hN2 (n : ℕ) (s : ℝ≥0) : MemLp (N n s) 2 P :=
    memLp_remainder P F B (diffC K σ) I t n s
  have hNlim : Tendsto (fun n ↦ ∫ ω, N n t ω ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_integral_remainder_sq hpre hB.adapted hB.indep hI.adapted hI.continuous
      (continuous_diffC K σ) hCb t
  set dN : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ N n (t * (k + 1) / n) ω - N n (t * k / n) ω with hdN
  set dB : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ B (t * (k + 1) / n) ω - B (t * k / n) ω with hdB
  have hdN2 (n k : ℕ) : MemLp (dN n k) 2 P := (hN2 n _).sub (hN2 n _)
  -- the five error sequences
  set T0 : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, dN n k ω ^ 2 with hT0def
  set T1 : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n,
    (1 : ℝ) * ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n) with hT1def
  set T2 : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n,
    f1 (Set.projIcc c d hcd (I (t * k / n) ω)) * dN n k ω with hT2def
  set T3 : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n,
    (f2 (Set.projIcc c d hcd (I (t * k / n) ω)) * diffC K σ (I (t * k / n) ω) ^ 2) *
      ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n) with hT3def
  set T4 : ℕ → Ω → ℝ := fun n ↦
    (ElementaryIntegrand.leftPoint F hI.adapted hYφ.measurable hYC t n).itoIntegral B t -
    itoIntegral P F B (fun u ω ↦ f1 (Set.projIcc c d hcd (I u ω)) * diffC K σ (I u ω)) t with hT4def
  have hIm (u : ℝ≥0) : Measurable (I u) := (hI.adapted u).mono (F.le u) le_rfl
  have hquot (a : ℝ) : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  have hT0i (n : ℕ) : Integrable (T0 n) P :=
    integrable_finsetSum _ fun k _ ↦ (hdN2 n k).integrable_sq
  have hT0 : Tendsto (fun n ↦ eLpNorm (T0 n) 1 P) atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (T0 n) 1 P = ENNReal.ofReal (∫ ω, T0 n ω ∂P) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hT0i n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hT0i n)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hle : ∀ᶠ n in atTop, ∫ ω, T0 n ω ∂P ≤ ∫ ω, N n t ω ^ 2 ∂P := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h1 : ∫ ω, T0 n ω ∂P = ∑ k ∈ Finset.range n, ∫ ω, dN n k ω ^ 2 ∂P :=
        integral_finsetSum _ fun k _ ↦ (hdN2 n k).integrable_sq
      have h2 := sum_integral_increment_sq (hNm n) (hN2 n) (fun k : ℕ ↦ t * k / n)
        (partition_monotone t n) n
      have htn : t * (n : ℝ≥0) / n = t := by
        rw [mul_div_assoc, div_self (by exact_mod_cast hn.ne'), mul_one]
      simp only [Nat.cast_add, Nat.cast_one, htn] at h2
      rw [h1]
      refine h2.le.trans (integral_increment_sq_le (hNm n) (hN2 n) ?_)
      simp
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hNlim
    rw [ENNReal.ofReal_zero] at hlim
    simp_rw [heq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) (hle.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn)
  have hT12 (n : ℕ) : MemLp (T1 n) 2 P := memLp_sum_weight hpre hB.adapted t n
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) (C := 1) fun _ _ ↦ by simp
  have hT1 : Tendsto (fun n ↦ eLpNorm (T1 n) 1 P) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_one_of_sq hT12 ?_ (hquot (2 * 1 ^ 2 * (t : ℝ) ^ 2))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact integral_sum_weight_sq_le hpre hB.adapted hB.indep t hn (fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ measurable_const) (C := 1) fun _ _ ↦ by simp
  have hw2 (n k : ℕ) : StronglyMeasurable[F (t * k / n)]
      fun ω ↦ f1 (Set.projIcc c d hcd (I (t * k / n) ω)) :=
    (hg1c.measurable.comp (hI.adapted _)).stronglyMeasurable
  have hT22 (n : ℕ) : MemLp (T2 n) 2 P := by
    refine memLp_finsetSum _ fun k _ ↦ ((hdN2 n k).const_mul L1).of_le
      ((hg1c.measurable.comp (hIm _)).aestronglyMeasurable.mul
        (hdN2 n k).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hL10]
    exact mul_le_mul_of_nonneg_right (hL1 _) (abs_nonneg _)
  have hT2 : Tendsto (fun n ↦ eLpNorm (T2 n) 1 P) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_one_of_sq hT22 (a := fun n ↦ L1 ^ 2 * ∫ ω, N n t ω ^ 2 ∂P) ?_
      (by simpa using hNlim.const_mul (L1 ^ 2))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact integral_remainder_sq_le hpre hB.adapted hB.indep hI.adapted hI.continuous
      (continuous_diffC K σ) hCb t hn
      (fun k ω ↦ f1 (Set.projIcc c d hcd (I (t * k / n) ω))) (hw2 n) fun k ω ↦ hL1 _
  have hT32 (n : ℕ) : MemLp (T3 n) 2 P := memLp_sum_weight hpre hB.adapted t n
    (fun k ω ↦ f2 (Set.projIcc c d hcd (I (t * k / n) ω)) * diffC K σ (I (t * k / n) ω) ^ 2)
    (fun k ↦ hQφ.measurable.comp (hIm _)) fun k ω ↦ hQC _
  have hT3 : Tendsto (fun n ↦ eLpNorm (T3 n) 1 P) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_one_of_sq hT32 ?_ (hquot (2 * (L2 * Cb ^ 2) ^ 2 * (t : ℝ) ^ 2))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact integral_sum_weight_sq_le hpre hB.adapted hB.indep t hn
      (fun k ω ↦ f2 (Set.projIcc c d hcd (I (t * k / n) ω)) * diffC K σ (I (t * k / n) ω) ^ 2)
      (fun k ↦ hQφ.measurable.comp (hI.adapted _)) fun k ω ↦ hQC _
  have hT4' := tendsto_eLpNorm_itoIntegral_leftPoint hpre hB.adapted hB.indep hI.adapted
    hI.continuous hYφ hYC t
  have hT4 : Tendsto (fun n ↦ eLpNorm (T4 n) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT4' (fun _ ↦ bot_le)
      fun n ↦ eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
  have hT42 (n : ℕ) : AEStronglyMeasurable (T4 n) P :=
    ((ElementaryIntegrand.leftPoint F hI.adapted hYφ.measurable hYC t n).memLp_itoIntegral
      hpre t).aestronglyMeasurable.sub
      (memLp_itoIntegral P F B _ t).aestronglyMeasurable
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_zero (P := P) (T := ![T0, T1, T2, T3, T4])
    (by
      intro i n
      fin_cases i
      · exact (hT0i n).aestronglyMeasurable
      · exact (hT12 n).aestronglyMeasurable
      · exact (hT22 n).aestronglyMeasurable
      · exact (hT32 n).aestronglyMeasurable
      · exact hT42 n)
    (by
      intro i
      fin_cases i
      · exact hT0
      · exact hT1
      · exact hT2
      · exact hT3
      · exact hT4)
  filter_upwards [hae, grid_decomposition hB hp hI t] with ω hω hgrid hG
  have h0 : Tendsto (fun j ↦ T0 (ns j) ω) atTop (𝓝 0) := hω 0
  have h1 : Tendsto (fun j ↦ T1 (ns j) ω) atTop (𝓝 0) := hω 1
  have h2 : Tendsto (fun j ↦ T2 (ns j) ω) atTop (𝓝 0) := hω 2
  have h3 : Tendsto (fun j ↦ T3 (ns j) ω) atTop (𝓝 0) := hω 3
  have h4 : Tendsto (fun j ↦ T4 (ns j) ω) atTop (𝓝 0) := hω 4
  set w : ℝ → ℝ := fun s ↦ I s.toNNReal ω with hw
  have hwg (n k : ℕ) : w ((t : ℝ) * k / n) = I (t * k / n) ω := by
    simp only [hw, toNNReal_grid]
  have hwg' (n k : ℕ) : w ((t : ℝ) * (k + 1) / n) = I (t * (k + 1) / n) ω := by
    simp only [hw, toNNReal_grid_succ]
  have hproj {n k : ℕ} (hk : k < n) :
      (Set.projIcc c d hcd (I (t * k / n) ω) : ℝ) = I (t * k / n) ω :=
    congrArg Subtype.val (Set.projIcc_of_mem hcd
      (hG _ (ElementaryIntegrand.mul_natCast_div_le_self hk.le)))
  have hmain := ito_pathwise hcd t.coe_nonneg hf hf1 hf2 (continuous_sisDrift K β b γ)
    (continuous_diffC K σ) (w := w) ((hI.continuous ω).comp continuous_real_toNNReal)
    (fun s hs ↦ hG _ (Real.toNNReal_le_iff_le_coe.2 hs.2)) hns.tendsto_atTop
    (fun j k ↦ dN (ns j) k ω) (fun j k ↦ dB (ns j) k ω)
    (fun j k hk ↦ by
      rw [hwg, hwg']
      exact hgrid (ns j) k hk) h0
    (by simpa only [hT1def, hdB, one_mul] using h1)
    (h2.congr fun j ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [hproj (Finset.mem_range.1 hk), hwg])
    (h3.congr fun j ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [hproj (Finset.mem_range.1 hk), hwg])
    (Z := itoIntegral P F B (fun u ω ↦ f1 (Set.projIcc c d hcd (I u ω)) * diffC K σ (I u ω)) t ω)
    (by
      have h5 := h4.add_const
        (itoIntegral P F B (fun u ω ↦ f1 (Set.projIcc c d hcd (I u ω)) * diffC K σ (I u ω)) t ω)
      rw [zero_add] at h5
      refine h5.congr fun j ↦ ?_
      simp only [hT4def, Pi.sub_apply, sub_add_cancel, itoIntegral_leftPoint_at]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk
      have e1 : t * ((k : ℝ≥0) + 1) / (ns j) ≤ t := by
        have := ElementaryIntegrand.mul_natCast_div_le_self (t := t) (Nat.succ_le_of_lt hk')
        simpa only [Nat.cast_succ] using this
      rw [min_eq_left e1, min_eq_left (ElementaryIntegrand.mul_natCast_div_le_self hk'.le),
        hproj hk', hwg])
  simpa only [hw, Real.toNNReal_coe, Real.toNNReal_zero] using hmain

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
