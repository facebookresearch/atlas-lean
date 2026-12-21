/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the go-or-grow haptotaxis model

Non-vacuity witnesses for `Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis`, all on the unit
ball of `ℝ¹`:

* the unit ball with defining function `‖x‖² - 1` is a bounded smooth domain;
* unit parameters, the constant diffusivity `1`, constant initial data `1` with the constant
  approximating families `1`, `C₂ = 1` and `θ = 3` satisfy every hypothesis of the deferred
  global existence statement, with `A = L = 1` and `B = |Ω| = 2`;
* the spatially constant steady state `(m, p, v) = (1/2, 1/2, 0)` is a global weak solution for
  unit parameters and constant diffusivity;
* the constant steady state `(1/4, 1/4, 1/4)` is a classical solution of the regularized
  problem for `ε = 1/2`, `θ = 4` and suitable parameters;
* the constant state `(1, 0, 0)` with data `(1, 0, 0)` is not a weak solution, since its
  switching term `γm` violates the `p`-equation.

The two solution witnesses are spatially constant steady states: they make every gradient and
flux term vanish and test the reaction terms, the weak time derivative and the initial terms
only.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

/-- The defining function `‖x‖² - 1` of the unit ball in `ℝ¹`. -/
noncomputable def ballFn : E 1 → ℝ := fun x => ‖x‖ ^ 2 - 1

/-- The unit ball of `ℝ¹` as the sublevel set `{ballFn < 0}`. -/
def ball1 : Set (E 1) := {x | ballFn x < 0}

theorem ball1_eq : ball1 = Metric.ball 0 1 := by
  ext x
  simp only [ball1, ballFn, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    nlinarith [norm_nonneg x]

theorem zero_mem_ball1 : (0 : E 1) ∈ ball1 := by
  simp [ball1, ballFn]

theorem isBounded_ball1 : Bornology.IsBounded ball1 := by
  rw [ball1_eq]
  exact Metric.isBounded_ball

theorem measurableSet_ball1 : MeasurableSet ball1 := by
  rw [ball1_eq]
  exact measurableSet_ball

instance : IsFiniteMeasure (volume.restrict ball1) :=
  isFiniteMeasure_restrict.2 isBounded_ball1.measure_lt_top.ne

theorem isFiniteMeasure_cyl (T : ℝ) : IsFiniteMeasure (volume.restrict (ball1 ×ˢ Ioo 0 T)) := by
  refine isFiniteMeasure_restrict.2 ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top isBounded_ball1.measure_lt_top.ne measure_Ioo_lt_top.ne

/-- The unit ball of `ℝ¹` is a bounded smooth domain with defining function `‖x‖² - 1`. -/
theorem isSmoothBoundedDomain_ball1 : IsSmoothBoundedDomain ball1 ballFn := by
  refine ⟨(contDiff_norm_sq ℝ).sub contDiff_const, rfl, ?_, isBounded_ball1, ?_⟩
  · intro x hx h0
    have hd : HasFDerivAt ballFn (2 • innerSL ℝ x) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 1
    rw [hd.fderiv] at h0
    have h1 : (2 • innerSL ℝ x) x = 0 := by rw [h0]; rfl
    have hx1 : ‖x‖ ^ 2 = 1 := by simp only [ballFn] at hx; linarith
    norm_num [real_inner_self_eq_norm_sq, hx1] at h1
  · rw [ball1_eq]
    exact (convex_ball 0 1).isConnected (Metric.nonempty_ball.2 one_pos)

/-- The integral over `U` of a partial derivative of a test function on `U` vanishes. -/
theorem integral_partialDeriv_eq_zero {n : ℕ} {U : Set (E n)} {φ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin n) : ∫ x in U, partialDeriv i φ x = 0 := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hcf : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hzero : ∀ x, x ∉ U → partialDeriv i φ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hφ.2.2 (tsupport_fderiv_subset ℝ h))
    simp [partialDeriv, image_eq_zero_of_notMem_tsupport hx']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E n => (1 : ℝ)) (g := φ) (v := EuclideanSpace.single i 1) ?_ ?_ ?_ ?_ ?_
  · simpa [partialDeriv] using key
  · simp
  · simpa using (hcf.clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply (𝕜 := ℝ) _)
  · simpa using hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  · intro x _
    exact differentiableAt_const _
  · intro x _
    exact hdiff x

/-- A constant has weak partial derivative `0` on any set. -/
theorem isWeakPartialDerivOn_const {n : ℕ} (U : Set (E n)) (i : Fin n) (c : ℝ) :
    IsWeakPartialDerivOn U i (fun _ => c) (fun _ => 0) := by
  intro φ hφ
  simp [integral_const_mul, integral_partialDeriv_eq_zero hφ i]

/-- Constants lie in `H¹` of the unit ball. -/
theorem memH1On_const (c : ℝ) : MemH1On ball1 (fun _ => c) :=
  ⟨memLp_const c, fun i => ⟨fun _ => 0, memLp_const 0, isWeakPartialDerivOn_const _ i c⟩⟩

/-- Unit parameters. -/
def P₁ : Parameters where
  c₁ := 1
  c₂ := 1
  lam := 1
  γ := 1
  μ := 1
  η₁ := 1
  μv := 1
  α := 1
  β := 1
  c₁_pos := one_pos
  c₂_pos := one_pos
  lam_pos := one_pos
  γ_pos := one_pos
  μ_pos := one_pos
  η₁_pos := one_pos
  μv_pos := one_pos
  α_pos := one_pos
  β_pos := one_pos

/-- The constant diffusivity `1` satisfies assumption (3.5). -/
theorem diffusivityAssumption_one : DiffusivityAssumption (fun _ _ _ => 1) := by
  refine ⟨contDiffOn_const, fun A L _ _ => ⟨fun k _ => ⟨1, fun q _ => ?_⟩,
    1, 1, one_pos, one_pos, fun _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDerivWithin_const_of_ne hk.ne']
    simp

/-- Constant initial data `1` on the unit ball satisfy (3.4). -/
theorem initialData_one : InitialData ball1 (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
  ⟨continuousOn_const, continuousOn_const, continuousOn_const, memH1On_const 1, memH1On_const 1,
    fun _ _ => ⟨zero_le_one, zero_le_one, zero_le_one⟩⟩

theorem tendstoW12_const (c : ℝ) : TendstoW12 ball1 (fun _ _ => c) (fun _ => c) := by
  refine ⟨memLp_const c, fun _ => fun _ => 0,
    fun i => ⟨memLp_const 0, isWeakPartialDerivOn_const _ i c⟩, ?_, fun i => ?_⟩
  · simp
  · simp [partialDeriv]

/-- The constant families `1` approximate the constant data `1` as in (3.10)–(3.11). -/
theorem approxData_one :
    ApproxData ball1 ballFn (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => 1) := by
  refine ⟨fun ε _ => ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const,
    fun _ _ => ⟨one_pos, one_pos, one_pos⟩, fun x _ => ?_⟩,
    tendsto_const_nhds.tendstoUniformlyOn_const _, tendsto_const_nhds.tendstoUniformlyOn_const _,
    tendsto_const_nhds.tendstoUniformlyOn_const _,
    tendstoW12_const 1, tendstoW12_const 1⟩
  simp [normalDeriv]

theorem initialSup_one : initialSup ball1 (fun _ _ => (1 : ℝ)) = 1 := by
  have h : {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ ball1, (fun _ _ => (1 : ℝ)) ε x = y} = {1} := by
    ext y
    constructor
    · rintro ⟨_, _, _, _, rfl⟩
      rfl
    · rintro rfl
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 0, zero_mem_ball1, rfl⟩
  rw [initialSup, h, csSup_singleton]

/-- For unit parameters and the constant families `1`, `A = 1`. -/
theorem pBound_one : pBound P₁ ball1 (fun _ _ => 1) = 1 := by
  simp [pBound, initialSup_one, P₁]

/-- For the constant family `1`, `L = 1`. -/
theorem vBound_one : vBound ball1 (fun _ _ => 1) = 1 := by
  simp [vBound, initialSup_one]

/-- The unit ball of `ℝ¹` has Lebesgue measure `2`. -/
theorem volume_ball1 : (volume ball1).toReal = 2 := by
  have hg : Real.Gamma ((1 : ℝ) / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [ball1_eq, EuclideanSpace.volume_ball (Fin 1) 0 1]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_mul, pow_one, Nat.cast_one]
  rw [hg, ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem integral_one_ball1 : ∫ _ in ball1, (1 : ℝ) = 2 := by
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact volume_ball1

/-- For the constant family `1`, the supremum of the initial masses is `|Ω| = 2`. -/
theorem initialMassSup_one : initialMassSup ball1 (fun _ _ => (1 : ℝ)) = 2 := by
  have h : {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∫ x in ball1, (fun _ _ => (1 : ℝ)) ε x = y} = {2} := by
    ext y
    constructor
    · rintro ⟨_, _, rfl⟩
      exact integral_one_ball1
    · rintro rfl
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, integral_one_ball1⟩
  rw [initialMassSup, h, csSup_singleton]

/-- For unit parameters and the constant families `1`, `B = max {2, λA|Ω|/γ} = 2`. -/
theorem massBound_one : massBound P₁ ball1 (fun _ _ => 1) (fun _ _ => 1) = 2 := by
  rw [massBound, initialMassSup_one, pBound_one, volume_ball1]
  norm_num [P₁]

/-- Every hypothesis of the deferred global existence statement holds for the unit ball of
`ℝ¹`, unit parameters, the constant diffusivity `1`, constant data `1` with constant
approximating families `1`, `θ = 3` and `C₂ = 1`. -/
theorem wanted_hypotheses_satisfiable :
    (1 ≤ 1 ∧ 1 ≤ 3) ∧ IsSmoothBoundedDomain ball1 ballFn ∧
      DiffusivityAssumption (fun _ _ _ => 1) ∧
      InitialData ball1 (fun _ => 1) (fun _ => 1) (fun _ => 1) ∧
      max 2 ((1 : ℕ) : ℝ) < 3 ∧
      ApproxData ball1 ballFn (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ => 1)
        (fun _ _ => 1) (fun _ _ => 1) ∧
      BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ ball1, (fun _ _ => (1 : ℝ)) ε x = y} ∧
      BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∫ x in ball1, (fun _ _ => (1 : ℝ)) ε x = y} ∧
      (∀ m p v : ℝ, 0 ≤ m → p ∈ Icc 0 (pBound P₁ ball1 (fun _ _ => 1)) →
        v ∈ Icc 0 (vBound ball1 (fun _ _ => 1)) → (1 : ℝ) ≤ (fun _ _ _ => (1 : ℝ)) m p v) ∧
      P₁.c₂ < 4 * P₁.γ * 1 / (P₁.μ * pBound P₁ ball1 (fun _ _ => 1) ^ 2) := by
  refine ⟨⟨le_rfl, by norm_num⟩, isSmoothBoundedDomain_ball1, diffusivityAssumption_one,
    initialData_one, by norm_num, approxData_one, ⟨1, ?_⟩, ⟨∫ x in ball1, (1 : ℝ), ?_⟩,
    fun _ _ _ _ _ _ => le_rfl, ?_⟩
  · rintro y ⟨_, _, _, _, rfl⟩
    exact le_rfl
  · rintro y ⟨_, _, rfl⟩
    exact le_rfl
  · rw [pBound_one]
    norm_num [P₁]

/-- The weak time derivative of a test function: `∫_{Ω × (0, T)} ∂ₜφ = -∫_Ω φ(·, 0)` on the unit
ball. -/
theorem integral_timeDeriv {T : ℝ} (hT : 0 < T) {φ : E 1 → ℝ → ℝ} (hφ : IsTestFunction T φ) :
    ∫ z in ball1 ×ˢ Ioo 0 T, deriv (φ z.1) z.2 = -∫ x in ball1, φ x 0 := by
  obtain ⟨hs, T', hT', hzero⟩ := hφ
  have hdiff : Differentiable ℝ (fun z : E 1 × ℝ => φ z.1 z.2) := hs.differentiable (by simp)
  have hderiv : ∀ x t, HasDerivAt (φ x)
      (fderiv ℝ (fun z : E 1 × ℝ => φ z.1 z.2) (x, t) (0, 1)) t := by
    intro x t
    have h := (hdiff (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    exact h
  have hcont : Continuous (fun z : E 1 × ℝ => deriv (φ z.1) z.2) := by
    have h := (hs.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous fun _ : E 1 × ℝ => ((0 : E 1), (1 : ℝ)))
    refine h.congr fun z => ?_
    exact ((hderiv z.1 z.2).deriv).symm
  have hint : IntegrableOn (fun z : E 1 × ℝ => deriv (φ z.1) z.2) (ball1 ×ˢ Ioo 0 T) :=
    (hcont.continuousOn.integrableOn_compact
      (isBounded_ball1.isCompact_closure.prod isCompact_Icc)).mono_set
      (prod_mono subset_closure Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_ball1 fun x _ => ?_
  have hφT : φ x T = 0 := hzero x T hT'.le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hderiv x t).differentiableAt)
      ((hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _), hφT]
  ring

theorem memL2H1_const (T : ℝ) (c : ℝ) :
    MemL2H1 ball1 T (fun _ _ => c) (fun _ _ _ => 0) := by
  have := isFiniteMeasure_cyl T
  exact ⟨memLp_const c, fun _ => memLp_const 0, Eventually.of_forall fun _ =>
    ⟨memLp_const c, fun i => ⟨memLp_const 0, isWeakPartialDerivOn_const _ i c⟩⟩⟩

/-- The spatially constant steady state `(1/2, 1/2, 0)` is a global weak solution for unit
parameters, the constant diffusivity `1` and the constant initial data `(1/2, 1/2, 0)`. -/
theorem isGlobalWeakSolution_steady :
    IsGlobalWeakSolution ball1 P₁ (fun _ _ _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2)
      (fun _ => 0) (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) (fun _ _ => 0) := by
  intro T hT
  have := isFiniteMeasure_cyl T
  refine ⟨integrableOn_const isBounded_ball1.measure_lt_top.ne,
    integrableOn_const isBounded_ball1.measure_lt_top.ne,
    integrableOn_const isBounded_ball1.measure_lt_top.ne,
    Eventually.of_forall fun _ => ⟨by norm_num, by norm_num, le_rfl⟩, aestronglyMeasurable_const,
    Eventually.of_forall fun _ => memLp_const _, integrableOn_const measure_Ioo_lt_top.ne,
    memLp_top_const _, memLp_top_const _, memLp_top_const _, fun _ _ _ => 0, fun _ _ _ => 0,
    fun _ _ _ => 0, memL2H1_const T _, memL2H1_const T _, memL2H1_const T _, fun _ => ?_,
    fun _ => ?_, fun φ hφ => ⟨?_, ?_, ?_⟩⟩
  · simp
  · simp
  · have h := integral_timeDeriv hT hφ
    simp only [mul_zero, Finset.sum_const_zero, integral_zero, zero_mul, integral_const_mul, h,
      P₁]
    ring
  · have h := integral_timeDeriv hT hφ
    norm_num [P₁, integral_const_mul, h]
  · simp

/-- A test function that is positive for `t < 1` and vanishes for `t ≥ 1`. -/
noncomputable def bumpTest : E 1 → ℝ → ℝ := fun _ t => Real.smoothTransition (1 - t)

theorem isTestFunction_bumpTest : IsTestFunction 2 bumpTest := by
  unfold bumpTest
  exact ⟨(Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_snd), 1,
    by norm_num, fun _ t ht => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

theorem integral_bumpTest_pos : 0 < ∫ z in ball1 ×ˢ Ioo 0 2, bumpTest z.1 z.2 := by
  have hc : Continuous fun z : E 1 × ℝ => bumpTest z.1 z.2 := by
    unfold bumpTest
    exact Real.smoothTransition.continuous.comp (continuous_const.sub continuous_snd)
  have hint : IntegrableOn (fun z : E 1 × ℝ => bumpTest z.1 z.2) (ball1 ×ˢ Ioo 0 2) :=
    (hc.continuousOn.integrableOn_compact
      (isBounded_ball1.isCompact_closure.prod isCompact_Icc)).mono_set
      (prod_mono subset_closure Ioo_subset_Icc_self)
  have hf : Continuous fun t : ℝ => Real.smoothTransition (1 - t) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  have h01 : 0 < ∫ t in (0 : ℝ)..1, Real.smoothTransition (1 - t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _)
      (fun t ht => Real.smoothTransition.pos_of_pos (by linarith [ht.2])) one_pos
  have h02 : 0 < ∫ t in Ioo (0 : ℝ) 2, Real.smoothTransition (1 - t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h01
    refine lt_of_lt_of_le h01 (setIntegral_mono_set (hf.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (Eventually.of_forall fun _ => Real.smoothTransition.nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 2))))
  have hvol : 0 < (volume ball1).toReal := by
    rw [ball1_eq]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
      (measure_ball_lt_top).ne
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp only [bumpTest, setIntegral_const, smul_eq_mul]
  exact mul_pos hvol h02

/-- The constant state `(1, 0, 0)` with constant data `(1, 0, 0)` is not a weak solution: the
switching term `γm` feeds the `p`-equation, whose left side vanishes. -/
theorem not_isWeakSolution_switching :
    ¬ IsWeakSolution ball1 P₁ (fun _ _ _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) 2
      (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, _, _, _, -, -, -, -, -, hw⟩
  have h := (hw bumpTest isTestFunction_bumpTest).2.1
  norm_num [P₁] at h
  linarith [integral_bumpTest_pos]

/-- Parameters for which `(1/4, 1/4, 1/4)` is a steady state of the regularized problem with
`ε = 1/2` and `θ = 4`. -/
noncomputable def P₂ : Parameters where
  c₁ := 1
  c₂ := 1
  lam := 129 / 128
  γ := 1
  μ := 1 / 32
  η₁ := 1
  μv := 2 / 3
  α := 1
  β := 1
  c₁_pos := one_pos
  c₂_pos := one_pos
  lam_pos := by norm_num
  γ_pos := one_pos
  μ_pos := by norm_num
  η₁_pos := one_pos
  μv_pos := by norm_num
  α_pos := one_pos
  β_pos := one_pos

theorem isC21_const (c : ℝ) : IsC21 ball1 (fun _ _ => c) := by
  refine ⟨continuousOn_const, fun _ _ => contDiffOn_const, ?_, ?_, fun _ _ => ?_, ?_⟩
  · simp only [fderivWithin_const_apply]
    exact continuousOn_const
  · simp only [iteratedFDerivWithin_const_of_ne (two_ne_zero)]
    exact continuousOn_const
  · exact differentiableOn_const _
  · simp only [derivWithin_fun_const, Pi.zero_apply]
    exact continuousOn_const

theorem partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) :
    partialDeriv i (fun _ : E n => c) = fun _ => 0 := by
  funext x
  simp [partialDeriv]

/-- The constant steady state `(1/4, 1/4, 1/4)` is a classical solution of the regularized
problem with parameters `P₂`, constant diffusivity `1`, `θ = 4` and `ε = 1/2`. -/
theorem isClassicalSolutionReg_steady :
    IsClassicalSolutionReg ball1 ballFn P₂ (fun _ _ _ => 1) 4 (1 / 2) (fun _ => 1 / 4)
      (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ _ => 1 / 4) (fun _ _ => 1 / 4)
      (fun _ _ => 1 / 4) := by
  have hpow : ((1 : ℝ) / 4) ^ (4 : ℝ) = 1 / 256 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨isC21_const _, isC21_const _, isC21_const _, fun x _ t _ => ⟨?_, ?_, ?_⟩,
    fun x _ t _ => ⟨?_, ?_, ?_⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · simp only [partialDeriv_const, mul_zero, sub_zero, add_zero, deriv_const,
      Finset.sum_const_zero, zero_add, hpow, P₂]
    norm_num
  · simp only [partialDeriv_const, deriv_const, Finset.sum_const_zero, mul_zero, zero_add, P₂]
    norm_num
  · simp only [partialDeriv_const, deriv_const, Finset.sum_const_zero, mul_zero, P₂]
    norm_num
  all_goals simp [normalDeriv]

end DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis
