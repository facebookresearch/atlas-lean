/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tests for weak solutions of no-flux Fokker–Planck problems with diagonal diffusion, on the
unit disc `B = B(0, 1)` of `ℝ²`.

* The zero density is a weak solution for all coefficients (`isDiagonalNoFluxWeakSolution_zero`).
* With the variable coefficients `a = (1 + x₁, 2 + x₂)` and the drift `V = (1/2, 1/2)`, the
  constant `1` is a stationary weak solution: `½ ∂ⱼaⱼ = Vⱼ` makes each flux vanish
  (`isDiagonalNoFluxWeakSolution_one`).
* With the constant coefficients `a = (2, 3)` and the drift `V = (1, 0)`, the density `exp(x₁)` is a
  stationary weak solution, its flux `½ a₁ ∂₁f - f` vanishing (`isDiagonalNoFluxWeakSolution_exp`),
  and, through `isDiagonalNoFluxWeakSolution_const_iff`, a weak solution of the constant-dispersion
  problem with `σ = (√2, √3)` (`isNoFluxWeakSolution_exp`).
* With the time-dependent coefficients `a(t) = (2 (1 + t) x₁, 0)` and the drift
  `V(t) = (2 (1 + t), 0)`, the density `x₁` is a stationary weak solution, its flux
  `½ (a₁ ∂₁f + (∂₁a₁) f) - V₁ f` vanishing (`isDiagonalNoFluxWeakSolution_coord`).
* With zero diffusion, a bump `w` supported in `B̄(0, 1/2)` with `|∂₁w| ≤ 1/2`, `h = -∂₁w` and
  the drift `V(t) = (w / (1 + t h), 0)`, the density `1 + t h` is a weak solution on `[0, 1]` with
  the time-independent flux `(-w, 0)` (`isDiagonalNoFluxWeakSolution_transport`).
* With zero diffusion and the drift `V = (1, 0)`, the constant `1` solves `∂ₜf + ∇ · (V f) = 0` in
  `B` but has the nonzero normal flux `-V · n̂` on `∂B`, so it is not a weak solution
  (`not_isDiagonalNoFluxWeakSolution_one_drift`).
* With zero diffusion and the drift `V(t) = (t - 1/2, 0)`, whose time integral over `[0, 1]`
  vanishes, the constant `1` is not a weak solution, its weak form failing at `t = 1/2`
  (`not_isDiagonalNoFluxWeakSolution_one_oscillating`).
* With zero coefficients, the constant `1` with initial density `0` is not a weak solution, its
  weak form at `t = 0` reading `∫_B 1 = 0` (`not_isDiagonalNoFluxWeakSolution_one_initial`).
* The constant `1` with initial density `0` is not a weak solution for any coefficients
  (`not_isDiagonalNoFluxWeakSolution_one`), by conservation of mass
  (`integral_eq_integral_initial`).
* With the constant coefficients `a = (2, 0)` and no drift, the profile `1 + t h` is not a weak
  solution on `[0, 1]`: for a test function `ψ` equal to `x₁` near the support of `w`, its weak
  form at `t = 1` and `t = 1/2` forces `∫_B h ψ = 0`, while `∫_B h ψ = ∫_B w > 0`
  (`not_isDiagonalNoFluxWeakSolution_diffusive`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (cylinder IsWeakDerivOn MemCSobolev isWeakDerivOn_zero memCSobolev_zero memSobolevOn_zero_order
    sobolevNorm isWeakDerivOn_zero_self)
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanck (IsNoFluxWeakSolution)
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal

@[expose] public section

namespace MathlibExtTest.Analysis.PDE.NoFluxFokkerPlanckDiagonal

/-- The density `exp(x₁)` of the first coordinate. -/
noncomputable def expX (x : E 2) : ℝ := Real.exp (x 0)

theorem isDiagonalNoFluxWeakSolution_zero (Ω : Set (E 2)) (Tf : ℝ) (a : ℝ → E 2 → Fin 2 → ℝ)
    (V : ℝ → E 2 → E 2) : IsDiagonalNoFluxWeakSolution Ω Tf a V 0 0 := by
  refine ⟨MemLp.zero, memCSobolev_zero 0 Tf Ω, MemLp.zero, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ _ => isWeakDerivOn_zero Ω _, fun ψ _ t _ => ?_⟩
  simp

private theorem mixedDeriv_single (j : Fin 2) (ψ : E 2 → ℝ) :
    mixedDeriv (Pi.single j 1) ψ = partialDeriv j ψ := by
  fin_cases j <;> simp [mixedDeriv, List.finRange_succ, Pi.single_apply]

private theorem setIntegral_mul_partialDeriv {Ω : Set (E 2)} {g ψ : E 2 → ℝ}
    (hg : ContDiff ℝ 1 g) (hψ : IsTestFunctionOn Ω ψ) (j : Fin 2) :
    ∫ x in Ω, g x * partialDeriv j ψ x = -∫ x in Ω, partialDeriv j g x * ψ x := by
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hψc : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single j 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    hψ.2.1.fderiv_apply (𝕜 := ℝ) _
  have hout : ∀ x, x ∉ Ω → x ∉ tsupport ψ := fun x hx h => hx (hψ.2.2 h)
  have hz : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx =>
    Function.notMem_support.mp fun h => hout x hx (subset_tsupport _ h)
  have hfd : ∀ x, x ∉ Ω → fderiv ℝ ψ x = 0 := fun x hx => by
    by_contra h
    exact hout x hx (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [partialDeriv, hfd x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hgc.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hg.continuous.mul hψc).integrable_of_hasCompactSupport hcs.mul_left)
    ((hg.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hgd x) (fun x _ => hψd x)

private theorem isWeakDerivOn_of_contDiff (Ω : Set (E 2)) {g : E 2 → ℝ} (hg : ContDiff ℝ 1 g)
    (j : Fin 2) : IsWeakDerivOn Ω (Pi.single j 1) g (partialDeriv j g) := by
  have hsum : (∑ i, (Pi.single j 1 : Fin 2 → ℕ) i) = 1 := by
    fin_cases j <;> simp
  have hgc : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single j 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn _,
    hgc.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  rw [mixedDeriv_single, setIntegral_mul_partialDeriv hg hψ j, hsum, pow_one, neg_one_mul]

private theorem partialDeriv_const_add_coord (c : ℝ) (i j : Fin 2) (x : E 2) :
    partialDeriv j (fun y : E 2 => c + y i) x = (EuclideanSpace.single j (1 : ℝ) : E 2) i := by
  have h : HasFDerivAt (fun y : E 2 => c + y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : E 2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_add c
  simp [partialDeriv, h.fderiv]

private theorem partialDeriv_const (c : ℝ) (j : Fin 2) (x : E 2) :
    partialDeriv j (fun _ : E 2 => c) x = 0 := by
  simp [partialDeriv]

private theorem finite_ball : volume (Metric.ball (0 : E 2) 1) < ⊤ := measure_ball_lt_top

private theorem finite_cylinder (Tf : ℝ) : volume (cylinder Tf (Metric.ball (0 : E 2) 1)) < ⊤ := by
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top finite_ball

theorem isDiagonalNoFluxWeakSolution_one (Tf : ℝ) :
    IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) Tf
      (fun _ x => ![1 + x 0, 2 + x 1]) (fun _ _ => WithLp.toLp 2 ![1 / 2, 1 / 2])
      (fun _ => 1) (fun _ _ => 1) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have : IsFiniteMeasure (volume.restrict (cylinder Tf (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder Tf).ne
  refine ⟨memLp_const 1, ⟨fun _ _ => memSobolevOn_zero_order (memLp_const 1)
    (locallyIntegrableOn_const 1), fun t _ => ?_⟩, memLp_const 1, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ j => ?_, fun ψ _ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · have h := isWeakDerivOn_of_contDiff (Metric.ball (0 : E 2) 1)
      (contDiff_const (c := (1 : ℝ))) j
    rwa [show partialDeriv j (fun _ : E 2 => (1 : ℝ)) = 0 from
      funext fun x => partialDeriv_const 1 j x] at h
  · have h0 : ∀ x : E 2, partialDeriv 0 (fun y : E 2 => 1 + y 0) x = 1 := fun x => by
      simpa using partialDeriv_const_add_coord 1 0 0 x
    have h1 : ∀ x : E 2, partialDeriv 1 (fun y : E 2 => 2 + y 1) x = 1 := fun x => by
      simpa using partialDeriv_const_add_coord 2 1 1 x
    simp [Fin.sum_univ_two, h0, h1]

theorem contDiff_expX : ContDiff ℝ 1 expX :=
  Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

theorem partialDeriv_expX (j : Fin 2) (x : E 2) :
    partialDeriv j expX x = Real.exp (x 0) * (EuclideanSpace.single j (1 : ℝ) : E 2) 0 := by
  have h : HasFDerivAt expX (Real.exp (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (x 0))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  simp [partialDeriv, h.fderiv]

private theorem expX_le {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) 1) : expX x ≤ Real.exp 1 := by
  have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have h2 : ‖x‖ < 1 := by simpa using hx
  rw [Real.norm_eq_abs] at h1
  exact Real.exp_le_exp.mpr (by linarith [le_abs_self (x 0)])

private theorem abs_partialDeriv_expX_le {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) 1)
    (j : Fin 2) : |partialDeriv j expX x| ≤ Real.exp 1 := by
  rw [partialDeriv_expX, abs_mul, Real.abs_exp]
  have hs : |(EuclideanSpace.single j (1 : ℝ) : E 2) 0| ≤ 1 := by
    fin_cases j <;> simp
  calc Real.exp (x 0) * |(EuclideanSpace.single j (1 : ℝ) : E 2) 0| ≤ Real.exp 1 * 1 :=
        mul_le_mul (expX_le hx) hs (abs_nonneg _) (Real.exp_pos 1).le
    _ = Real.exp 1 := mul_one _

theorem isDiagonalNoFluxWeakSolution_exp (Tf : ℝ) :
    IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) Tf (fun _ _ => ![2, 3])
      (fun _ _ => WithLp.toLp 2 ![1, 0]) expX (fun _ => expX) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hQm : MeasurableSet (cylinder Tf (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cylinder Tf (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder Tf).ne
  have hc : Continuous expX := contDiff_expX.continuous
  have hdc : ∀ j, Continuous (partialDeriv j expX) := fun j => by
    have h : partialDeriv j expX =
        fun x => Real.exp (x 0) * (EuclideanSpace.single j (1 : ℝ) : E 2) 0 :=
      funext (partialDeriv_expX j)
    rw [h]
    exact (Real.continuous_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
      continuous_const
  have hL2 : MemLp expX 2 (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    MemLp.of_bound hc.aestronglyMeasurable (Real.exp 1)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (show 0 < expX x from Real.exp_pos _)]
        exact expX_le hx)
  refine ⟨hL2, ⟨fun _ _ => memSobolevOn_zero_order hL2 (hc.locallyIntegrable.locallyIntegrableOn _),
    fun t _ => ?_⟩, ?_, fun j _ x => partialDeriv j expX x, fun j => ?_,
    ae_of_all _ fun _ j => isWeakDerivOn_of_contDiff _ contDiff_expX j, fun ψ _ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · exact MemLp.of_bound (hc.comp continuous_snd).aestronglyMeasurable (Real.exp 1)
      (ae_restrict_of_forall_mem hQm fun p hp => by
        change ‖expX p.2‖ ≤ Real.exp 1
        rw [Real.norm_eq_abs, abs_of_pos (show 0 < expX p.2 from Real.exp_pos _)]
        exact expX_le hp.2)
  · exact MemLp.of_bound ((hdc j).comp continuous_snd).aestronglyMeasurable (Real.exp 1)
      (ae_restrict_of_forall_mem hQm fun p hp => by
        rw [Real.norm_eq_abs]
        exact abs_partialDeriv_expX_le hp.2 j)
  · simp [partialDeriv_expX, Fin.sum_univ_two, expX, partialDeriv_const]

theorem isNoFluxWeakSolution_exp (Tf : ℝ) :
    IsNoFluxWeakSolution (Metric.ball (0 : E 2) 1) Tf ![√2, √3]
      (fun _ _ => WithLp.toLp 2 ![1, 0]) expX (fun _ => expX) := by
  rw [← isDiagonalNoFluxWeakSolution_const_iff]
  have ha : (fun (_ : ℝ) (_ : E 2) (j : Fin 2) => (![√2, √3] : Fin 2 → ℝ) j ^ 2) =
      fun _ _ => ![2, 3] := by
    funext _ _ j
    fin_cases j <;> simp
  rw [ha]
  exact isDiagonalNoFluxWeakSolution_exp Tf

/-- A test function equal to `x₁` on the closed unit disc. -/
private theorem exists_coord_test : ∃ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ ∧
    ∀ x ∈ Metric.ball (0 : E 2) 1, partialDeriv 0 ψ x = 1 := by
  let φ : ContDiffBump (0 : E 2) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => x 0 * φ x, ⟨?_, φ.hasCompactSupport.mul_left, subset_univ _⟩, fun x hx => ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul φ.contDiff
  · have hev : (fun y : E 2 => y 0 * φ y) =ᶠ[𝓝 x] fun y => y 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]
    have h : HasFDerivAt (fun y : E 2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    simp [partialDeriv, hev.fderiv_eq, h.fderiv]

/-- A test function on `ℝ²` equal to `1` on the closed unit disc. -/
private theorem exists_one_test : ∃ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ ∧
    ∀ x ∈ Metric.ball (0 : E 2) 1, ψ x = 1 := by
  let φ : ContDiffBump (0 : E 2) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨φ, ⟨φ.contDiff, φ.hasCompactSupport, subset_univ _⟩,
    fun x hx => φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)⟩

private theorem partialDeriv_mul_coord (c : ℝ) (i j : Fin 2) (x : E 2) :
    partialDeriv j (fun y : E 2 => c * y i) x = c * (EuclideanSpace.single j (1 : ℝ) : E 2) i := by
  have h : HasFDerivAt (fun y : E 2 => c * y i)
      (c • (EuclideanSpace.proj (𝕜 := ℝ) i : E 2 →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul c
  simp [partialDeriv, h.fderiv]

private theorem partialDeriv_coord (i j : Fin 2) (x : E 2) :
    partialDeriv j (fun y : E 2 => y i) x = (EuclideanSpace.single j (1 : ℝ) : E 2) i := by
  simpa using partialDeriv_mul_coord 1 i j x

/-- The gradient field of `x₁`, constant in time and space. -/
noncomputable def gradS (j : Fin 2) (_ : ℝ) (_ : E 2) : ℝ :=
  (EuclideanSpace.single j (1 : ℝ) : E 2) 0

theorem isDiagonalNoFluxWeakSolution_coord (Tf : ℝ) :
    IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) Tf
      (fun τ x => ![2 * (1 + τ) * x 0, 0]) (fun τ _ => WithLp.toLp 2 ![2 * (1 + τ), 0])
      (fun x => x 0) (fun _ x => x 0) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hQm : MeasurableSet (cylinder Tf (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cylinder Tf (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder Tf).ne
  have hcoord : ∀ x ∈ Metric.ball (0 : E 2) 1, |x 0| ≤ 1 := fun x hx => by
    have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have h2 : ‖x‖ < 1 := by simpa using hx
    rw [Real.norm_eq_abs] at h1
    linarith
  have hc : ContDiff ℝ 1 fun x : E 2 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hL2 : MemLp (fun x : E 2 => x 0) 2 (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    MemLp.of_bound hc.continuous.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        rw [Real.norm_eq_abs]; exact hcoord x hx)
  refine ⟨hL2, ⟨fun _ _ => memSobolevOn_zero_order hL2
    (hc.continuous.locallyIntegrable.locallyIntegrableOn _), fun t _ => ?_⟩,
    MemLp.of_bound (hc.continuous.comp continuous_snd).aestronglyMeasurable 1
      (ae_restrict_of_forall_mem hQm fun z hz => by
        rw [Real.norm_eq_abs]; exact hcoord z.2 hz.2), gradS, fun j => memLp_const _,
    ae_of_all _ fun t j => ?_, fun ψ _ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · have h := isWeakDerivOn_of_contDiff (Metric.ball (0 : E 2) 1) hc j
    rwa [show partialDeriv j (fun x : E 2 => x 0) = gradS j t from
      funext fun x => partialDeriv_coord 0 j x] at h
  · have hz : ∀ (τ : ℝ) (x : E 2), (∑ j : Fin 2, ((![2 * (1 + τ) * x 0, 0] j * gradS j τ x +
        partialDeriv j (fun y => ![2 * (1 + τ) * y 0, 0] j) x * x 0) / 2 -
          (WithLp.toLp 2 ![2 * (1 + τ), (0 : ℝ)] : E 2) j * x 0) * partialDeriv j ψ x) = 0 := by
      intro τ x
      have e0 : partialDeriv 0 (fun y => ![2 * (1 + τ) * y 0, (0 : ℝ)] 0) x = 2 * (1 + τ) := by
        simpa using partialDeriv_mul_coord (2 * (1 + τ)) 0 0 x
      have e1 : partialDeriv 1 (fun y => ![2 * (1 + τ) * y 0, (0 : ℝ)] 1) x = 0 := by
        simpa using partialDeriv_const 0 1 x
      rw [Fin.sum_univ_two, e0, e1]
      simp [gradS]
    simp only [hz, integral_zero, sub_zero]

theorem not_isDiagonalNoFluxWeakSolution_one_initial :
    ¬ IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) 1 0 0 0 (fun _ _ => 1) := fun h => by
  obtain ⟨-, -, -, Df, -, -, hweak⟩ := h
  obtain ⟨ψ, hψ, h1⟩ := exists_one_test
  have key := hweak ψ hψ 0 ⟨le_rfl, zero_le_one⟩
  have hI : ∫ x in Metric.ball (0 : E 2) 1, ψ x = volume.real (Metric.ball (0 : E 2) 1) := by
    rw [setIntegral_congr_fun measurableSet_ball h1, setIntegral_const, smul_eq_mul, mul_one]
  have hpos : 0 < volume.real (Metric.ball (0 : E 2) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, Ioo_self,
    Measure.restrict_empty, integral_zero_measure, sub_zero, hI] at key
  linarith

theorem not_isDiagonalNoFluxWeakSolution_one_drift :
    ¬ IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) 1 (fun _ _ => 0)
      (fun _ _ => WithLp.toLp 2 ![1, 0]) (fun _ => 1) (fun _ _ => 1) := fun h => by
  obtain ⟨-, -, -, Df, -, -, hweak⟩ := h
  obtain ⟨ψ, hψ, hd⟩ := exists_coord_test
  have key := hweak ψ hψ 1 ⟨zero_le_one, le_rfl⟩
  have hin : (∫ x in Metric.ball (0 : E 2) 1, ∑ j : Fin 2, (((fun _ _ => (0 : Fin 2 → ℝ))
      (0 : ℝ) x j * Df j 0 x + partialDeriv j (fun y => (fun _ _ => (0 : Fin 2 → ℝ)) (0 : ℝ) y j)
        x * 1) / 2 - (WithLp.toLp 2 ![(1 : ℝ), 0] : E 2) j * 1) * partialDeriv j ψ x) =
      -volume.real (Metric.ball (0 : E 2) 1) := by
    rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => (-1 : ℝ)) (fun x hx => by
      simp [Fin.sum_univ_two, partialDeriv_const, hd x hx])]
    simp only [setIntegral_const, smul_eq_mul]
    ring
  have hpos : 0 < volume.real (Metric.ball (0 : E 2) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [Pi.zero_apply, zero_mul, partialDeriv_const, mul_one] at key hin
  simp only [hin] at key
  simp at key
  linarith

theorem not_isDiagonalNoFluxWeakSolution_one_oscillating :
    ¬ IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) 1 (fun _ _ => 0)
      (fun τ _ => WithLp.toLp 2 ![τ - 1 / 2, 0]) (fun _ => 1) (fun _ _ => 1) := fun h => by
  obtain ⟨-, -, -, Df, -, -, hweak⟩ := h
  obtain ⟨ψ, hψ, hd⟩ := exists_coord_test
  have key := hweak ψ hψ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hin : ∀ τ : ℝ, (∫ x in Metric.ball (0 : E 2) 1, ∑ j : Fin 2,
      (((fun _ _ => (0 : Fin 2 → ℝ)) τ x j * Df j τ x +
        partialDeriv j (fun y => (fun _ _ => (0 : Fin 2 → ℝ)) τ y j) x * 1) / 2 -
          (WithLp.toLp 2 ![τ - 1 / 2, (0 : ℝ)] : E 2) j * 1) * partialDeriv j ψ x) =
      -((τ - 1 / 2) * volume.real (Metric.ball (0 : E 2) 1)) := by
    intro τ
    rw [setIntegral_congr_fun measurableSet_ball (g := fun _ => -(τ - 1 / 2)) (fun x hx => by
      simp [Fin.sum_univ_two, partialDeriv_const, hd x hx])]
    simp only [setIntegral_const, smul_eq_mul]
    ring
  have hpos : 0 < volume.real (Metric.ball (0 : E 2) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hτ : ∫ a in Ioo (0 : ℝ) (1 / 2), -((a - 1 / 2) * volume.real (Metric.ball (0 : E 2) 1)) =
      volume.real (Metric.ball (0 : E 2) 1) / 8 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x), integral_id]
    norm_num
    ring
  simp only [Pi.zero_apply, zero_mul, partialDeriv_const, mul_one] at key hin
  simp only [hin] at key
  rw [hτ] at key
  linarith

theorem not_isDiagonalNoFluxWeakSolution_one (a : ℝ → E 2 → Fin 2 → ℝ) (V : ℝ → E 2 → E 2) :
    ¬ IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) 1 a V 0 (fun _ _ => 1) := fun h => by
  have key := integral_eq_integral_initial Metric.isBounded_ball measurableSet_ball h
    (t := 0) ⟨le_rfl, zero_le_one⟩
  have hpos : 0 < volume.real (Metric.ball (0 : E 2) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [Pi.zero_apply, integral_zero, setIntegral_const, smul_eq_mul, mul_one] at key
  linarith

/-! ### A time-dependent weak solution -/

/-- The bump with radii `1/4` and `1/2` centred at `0`. -/
noncomputable def bumpB : ContDiffBump (0 : E 2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem continuous_partialDeriv_of_contDiff {g : E 2 → ℝ} (hg : ContDiff ℝ 1 g)
    (j : Fin 2) : Continuous (partialDeriv j g) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

theorem exists_bound_partialDeriv_bumpB :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |partialDeriv 0 bumpB x| ≤ C := by
  obtain ⟨C, hC⟩ := (continuous_partialDeriv_of_contDiff (bumpB.contDiff (n := 1))
    0).bounded_above_of_compact_support (bumpB.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _)
  exact ⟨|C| + 1, by positivity, fun x =>
    ((Real.norm_eq_abs _).symm.le.trans (hC x)).trans (by linarith [le_abs_self C])⟩

/-- The scale `c = 1 / (2 C)`, `C` a bound of `|∂₁` of the bump `|`. -/
noncomputable def cW : ℝ := 1 / (2 * Classical.choose exists_bound_partialDeriv_bumpB)

/-- The flux profile `w = c · bump`, supported in `B̄(0, 1/2)`. -/
noncomputable def wW (x : E 2) : ℝ := cW * bumpB x

/-- The profile `h = -∂₁w`, with `|h| ≤ 1/2`. -/
noncomputable def hW (x : E 2) : ℝ := -partialDeriv 0 wW x

private theorem contDiff_wW : ContDiff ℝ ∞ wW := contDiff_const.mul bumpB.contDiff

private theorem wW_test : IsTestFunctionOn (Metric.ball (0 : E 2) 1) wW := by
  refine ⟨contDiff_wW, bumpB.hasCompactSupport.mul_left, ?_⟩
  refine (tsupport_mul_subset_right).trans ?_
  rw [bumpB.tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num [bumpB])

private theorem contDiff_hW : ContDiff ℝ 1 hW :=
  ((contDiff_wW.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).neg

private theorem abs_hW_le (x : E 2) : |hW x| ≤ 1 / 2 := by
  obtain ⟨hpos, hb⟩ := Classical.choose_spec exists_bound_partialDeriv_bumpB
  set C := Classical.choose exists_bound_partialDeriv_bumpB
  have h : HasFDerivAt wW (cW • fderiv ℝ bumpB x) x :=
    ((bumpB.contDiff (n := 1)).differentiable (by simp) x).hasFDerivAt.const_mul cW
  have hp : hW x = -(cW * partialDeriv 0 bumpB x) := by
    simp [hW, partialDeriv, h.fderiv]
  rw [hp, abs_neg, abs_mul, show cW = 1 / (2 * C) from rfl,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * C))]
  calc 1 / (2 * C) * |partialDeriv 0 bumpB x| ≤ 1 / (2 * C) * C := by gcongr; exact hb x
    _ = 1 / 2 := by field_simp

private theorem sobolevNorm_zero_le_of_bound {g : E 2 → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    sobolevNorm 0 2 (Metric.ball (0 : E 2) 1) g ≤
      volume.restrict (Metric.ball (0 : E 2) 1) univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal C := by
  rw [sobolevNorm, MathlibExt.Analysis.PDE.CylinderSobolev.multiIndices_zero,
    Finset.sum_singleton]
  refine (iInf₂_le g ⟨hg.aestronglyMeasurable,
    isWeakDerivOn_zero_self (hg.locallyIntegrable.locallyIntegrableOn _)⟩).trans ?_
  exact eLpNorm_le_of_ae_bound hg.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- The derivative field `t ∂ⱼh` of `1 + t h`. -/
noncomputable def gradTr (j : Fin 2) (t : ℝ) (x : E 2) : ℝ := t * partialDeriv j hW x

/-- With zero diffusion and the drift `V(t) = (w / (1 + t h), 0)`, the density `1 + t h` is a
weak solution: its flux `-V f = (-w, 0)` does not depend on time and `∂₁w = -h`. -/
theorem isDiagonalNoFluxWeakSolution_transport :
    IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) 1 (fun _ _ => 0)
      (fun τ x => WithLp.toLp 2 ![wW x / (1 + τ * hW x), 0]) (fun _ => 1)
      (fun t x => 1 + t * hW x) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hQm : MeasurableSet (cylinder 1 (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cylinder 1 (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder 1).ne
  have hhc : Continuous hW := contDiff_hW.continuous
  have hdh : ∀ j, Continuous (partialDeriv j hW) := fun j =>
    continuous_partialDeriv_of_contDiff contDiff_hW j
  have hcsdh : ∀ j, HasCompactSupport (partialDeriv j hW) := fun j =>
    ((wW_test.2.1.fderiv_apply (𝕜 := ℝ) _).neg).fderiv_apply (𝕜 := ℝ) _
  have hft : ∀ t : ℝ, ContDiff ℝ 1 fun x : E 2 => 1 + t * hW x := fun t =>
    contDiff_const.add (contDiff_const.mul contDiff_hW)
  have hfb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |1 + t * hW x| ≤ 3 / 2 := fun t ht x => by
    have := abs_hW_le x
    rw [abs_le] at this ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨memLp_const 1, ⟨fun t ht => memSobolevOn_zero_order
    (MemLp.of_bound (hft t).continuous.aestronglyMeasurable (3 / 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hfb t ht x))
    ((hft t).continuous.locallyIntegrable.locallyIntegrableOn _), fun t _ => ?_⟩, ?_,
    gradTr, fun j => ?_, ae_of_all _ fun t j => ?_, fun ψ hψ t ht => ?_⟩
  · have hfin : volume.restrict (Metric.ball (0 : E 2) 1) univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t|) (𝓝[Icc 0 1] t) (𝓝 0) := by
      have hcs : Continuous fun s : ℝ => ENNReal.ofReal |s - t| :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h := (hcs.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc 0 1))
      simpa using h
    have hlim := ENNReal.Tendsto.const_mul h0 (Or.inr hfin)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun s => ?_)
    have heq : ((fun x : E 2 => 1 + s * hW x) - fun x => 1 + t * hW x) =
        fun x => (s - t) * hW x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    refine sobolevNorm_zero_le_of_bound (g := fun x => (s - t) * hW x)
      (continuous_const.mul hhc) (fun x => ?_)
    rw [abs_mul]
    have := abs_hW_le x
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  · have hcont : Continuous (Function.uncurry fun (t : ℝ) (x : E 2) => 1 + t * hW x) := by
      change Continuous fun z : ℝ × E 2 => 1 + z.1 * hW z.2
      exact continuous_const.add (continuous_fst.mul (hhc.comp continuous_snd))
    exact MemLp.of_bound hcont.aestronglyMeasurable (3 / 2)
      (ae_restrict_of_forall_mem hQm fun z hz => by
        rw [Real.norm_eq_abs]
        exact hfb z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2)
  · obtain ⟨C, hC⟩ := (hdh j).bounded_above_of_compact_support (hcsdh j)
    have hcont : Continuous (Function.uncurry (gradTr j)) := by
      change Continuous fun z : ℝ × E 2 => z.1 * partialDeriv j hW z.2
      exact continuous_fst.mul ((hdh j).comp continuous_snd)
    refine MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hQm fun z hz => ?_)
    change ‖z.1 * partialDeriv j hW z.2‖ ≤ C
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hz.1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.1.2.le).trans (hC z.2)
  · have h := isWeakDerivOn_of_contDiff (Metric.ball (0 : E 2) 1) (hft t) j
    have hp : partialDeriv j (fun x : E 2 => 1 + t * hW x) = gradTr j t := funext fun x => by
      have hd : HasFDerivAt (fun y : E 2 => 1 + t * hW y) (t • fderiv ℝ hW x) x :=
        ((contDiff_hW.differentiable (by simp) x).hasFDerivAt.const_mul t).const_add 1
      simp [partialDeriv, hd.fderiv, gradTr]
    rwa [hp] at h
  · have hψc : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
    have hψi : Integrable ψ (volume.restrict (Metric.ball (0 : E 2) 1)) :=
      (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1).integrableOn
    have hhψi : Integrable (fun x => hW x * ψ x) (volume.restrict (Metric.ball (0 : E 2) 1)) :=
      ((hhc.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left).integrableOn
    have hibp : ∫ x in Metric.ball (0 : E 2) 1, ψ x * partialDeriv 0 wW x =
        -∫ x in Metric.ball (0 : E 2) 1, partialDeriv 0 ψ x * wW x :=
      setIntegral_mul_partialDeriv hψc wW_test 0
    have hin : ∀ τ ∈ Ioo (0 : ℝ) t, (∫ x in Metric.ball (0 : E 2) 1, ∑ j : Fin 2,
        (((fun _ _ => (0 : Fin 2 → ℝ)) τ x j * gradTr j τ x +
          partialDeriv j (fun y => (fun _ _ => (0 : Fin 2 → ℝ)) τ y j) x * (1 + τ * hW x)) / 2 -
            (WithLp.toLp 2 ![wW x / (1 + τ * hW x), (0 : ℝ)] : E 2) j * (1 + τ * hW x)) *
              partialDeriv j ψ x) = -∫ x in Metric.ball (0 : E 2) 1, hW x * ψ x := by
      intro τ hτ
      have hτ1 : τ < 1 := lt_of_lt_of_le hτ.2 ht.2
      refine (integral_congr_ae (g := fun x => -(wW x * partialDeriv 0 ψ x))
        (ae_of_all _ fun x => ?_)).trans ?_
      · have hne : 1 + τ * hW x ≠ 0 := by
          have := abs_hW_le x
          rw [abs_le] at this
          nlinarith [hτ.1]
        simp only [Fin.sum_univ_two, Pi.zero_apply, zero_mul, partialDeriv_const, zero_add,
          zero_div, zero_sub]
        simp [hne]
      · rw [integral_neg]
        simp only [hW, neg_mul, integral_neg, neg_neg]
        rw [show (fun x => wW x * partialDeriv 0 ψ x) = fun x => partialDeriv 0 ψ x * wW x from
          funext fun x => mul_comm _ _, ← neg_neg (∫ x in Metric.ball (0 : E 2) 1,
            partialDeriv 0 ψ x * wW x), ← hibp]
        simp only [neg_neg, mul_comm (ψ _)]
    rw [setIntegral_congr_fun measurableSet_Ioo hin, setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (by linarith [ht.1]), sub_zero, smul_eq_mul]
    simp only [one_mul]
    rw [show (fun x => (1 + t * hW x) * ψ x) = fun x => ψ x + t * (hW x * ψ x) from
      funext fun x => by ring, integral_add hψi (hhψi.const_mul t), integral_const_mul]
    ring

/-! ### A time-dependent profile with diffusion that is not a weak solution -/

private theorem isTestFunctionOn_partialDeriv {Ω : Set (E 2)} {ψ : E 2 → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) (j : Fin 2) : IsTestFunctionOn Ω (partialDeriv j ψ) :=
  ⟨(hψ.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const,
    hψ.2.1.fderiv_apply (𝕜 := ℝ) _,
    (tsupport_fderiv_apply_subset ℝ _).trans hψ.2.2⟩

/-- A test function on the unit disc equal to `x₁` on `B(0, 5/8)`. -/
private theorem exists_coord_test_ball : ∃ ψ : E 2 → ℝ,
    IsTestFunctionOn (Metric.ball (0 : E 2) 1) ψ ∧
      ∀ x ∈ Metric.ball (0 : E 2) (5 / 8), partialDeriv 0 ψ x = 1 := by
  let φ : ContDiffBump (0 : E 2) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  refine ⟨fun x => x 0 * φ x, ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
    φ.contDiff, φ.hasCompactSupport.mul_left, ?_⟩, fun x hx => ?_⟩
  · refine (tsupport_mul_subset_right).trans ?_
    rw [φ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num)
  · have hev : (fun y : E 2 => y 0 * φ y) =ᶠ[𝓝 x] fun y => y 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]
    have h : HasFDerivAt (fun y : E 2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    simp [partialDeriv, hev.fderiv_eq, h.fderiv]

/-- With the constant coefficients `a = (2, 0)` and no drift, the profile `1 + t h` is not a weak
solution on `[0, 1]`: for the test function `ψ` equal to `x₁` near the support of `w`, its weak
form at `t = 1` and `t = 1/2` forces `∫_B h ψ = 0`, while `∫_B h ψ = ∫_B w > 0`. -/
theorem not_isDiagonalNoFluxWeakSolution_diffusive :
    ¬ IsDiagonalNoFluxWeakSolution (Metric.ball (0 : E 2) 1) 1 (fun _ _ => ![2, 0])
      (fun _ _ => 0) (fun _ => 1) (fun t x => 1 + t * hW x) := fun h => by
  obtain ⟨-, -, -, Df, -, hwd, hweak⟩ := h
  obtain ⟨ψ, hψ, hψ1⟩ := exists_coord_test_ball
  have hψu : IsTestFunctionOn univ ψ := ⟨hψ.1, hψ.2.1, subset_univ _⟩
  have hdψ := isTestFunctionOn_partialDeriv hψ 0
  have hddψ := isTestFunctionOn_partialDeriv hdψ 0
  have hψi : Integrable ψ (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1).integrableOn
  have hhψi : Integrable (fun x => hW x * ψ x) (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    ((contDiff_hW.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport
      hψ.2.1.mul_left).integrableOn
  have hddi : Integrable (partialDeriv 0 (partialDeriv 0 ψ))
      (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    (hddψ.1.continuous.integrable_of_hasCompactSupport hddψ.2.1).integrableOn
  have hhddi : Integrable (fun x => hW x * partialDeriv 0 (partialDeriv 0 ψ) x)
      (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    ((contDiff_hW.continuous.mul hddψ.1.continuous).integrable_of_hasCompactSupport
      hddψ.2.1.mul_left).integrableOn
  have hzero : ∫ x in Metric.ball (0 : E 2) 1, partialDeriv 0 (partialDeriv 0 ψ) x = 0 := by
    have := setIntegral_mul_partialDeriv (g := fun _ : E 2 => (1 : ℝ)) contDiff_const hdψ 0
    simpa [partialDeriv_const] using this
  -- `X = ∫_B h ∂₁²ψ` and `Y = ∫_B h ψ`
  have hτ : ∀ τ : ℝ, IsWeakDerivOn (Metric.ball (0 : E 2) 1) (Pi.single 0 1)
      (fun x => 1 + τ * hW x) (Df 0 τ) →
      (∫ x in Metric.ball (0 : E 2) 1, ∑ j : Fin 2, (((![2, 0] : Fin 2 → ℝ) j * Df j τ x +
        partialDeriv j (fun _ : E 2 => (![2, 0] : Fin 2 → ℝ) j) x * (1 + τ * hW x)) / 2 -
          (0 : E 2) j * (1 + τ * hW x)) * partialDeriv j ψ x) =
        -(τ * ∫ x in Metric.ball (0 : E 2) 1, hW x * partialDeriv 0 (partialDeriv 0 ψ) x) := by
    intro τ hwτ
    have hw := hwτ.2.2 (partialDeriv 0 ψ) hdψ
    have hsum : (∑ i, (Pi.single 0 1 : Fin 2 → ℕ) i) = 1 := by simp
    rw [mixedDeriv_single, hsum, pow_one, neg_one_mul] at hw
    have hsplit : ∫ x in Metric.ball (0 : E 2) 1,
        (1 + τ * hW x) * partialDeriv 0 (partialDeriv 0 ψ) x =
          (∫ x in Metric.ball (0 : E 2) 1, partialDeriv 0 (partialDeriv 0 ψ) x) +
            τ * ∫ x in Metric.ball (0 : E 2) 1, hW x * partialDeriv 0 (partialDeriv 0 ψ) x := by
      rw [show (fun x => (1 + τ * hW x) * partialDeriv 0 (partialDeriv 0 ψ) x) = fun x =>
          partialDeriv 0 (partialDeriv 0 ψ) x + τ * (hW x * partialDeriv 0 (partialDeriv 0 ψ) x)
          from funext fun x => by ring, integral_add hddi (hhddi.const_mul τ), integral_const_mul]
    have hsimp : (∫ x in Metric.ball (0 : E 2) 1, ∑ j : Fin 2, (((![2, 0] : Fin 2 → ℝ) j *
        Df j τ x + partialDeriv j (fun _ : E 2 => (![2, 0] : Fin 2 → ℝ) j) x *
          (1 + τ * hW x)) / 2 - (0 : E 2) j * (1 + τ * hW x)) * partialDeriv j ψ x) =
        ∫ x in Metric.ball (0 : E 2) 1, Df 0 τ x * partialDeriv 0 ψ x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Fin.sum_univ_two, partialDeriv_const]
    rw [hsimp]
    linarith [hw, hsplit, hzero]
  have hae : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ τ ∂volume, τ ∈ Ioo 0 t →
      (∫ x in Metric.ball (0 : E 2) 1, ∑ j : Fin 2, (((![2, 0] : Fin 2 → ℝ) j * Df j τ x +
        partialDeriv j (fun _ : E 2 => (![2, 0] : Fin 2 → ℝ) j) x * (1 + τ * hW x)) / 2 -
          (0 : E 2) j * (1 + τ * hW x)) * partialDeriv j ψ x) =
        -(τ * ∫ x in Metric.ball (0 : E 2) 1, hW x * partialDeriv 0 (partialDeriv 0 ψ) x) := by
    intro t ht
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hwd] with τ hτ' hτt
    exact hτ τ (hτ' ⟨hτt.1, lt_of_lt_of_le hτt.2 ht.2⟩ 0)
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1, t * ∫ x in Metric.ball (0 : E 2) 1, hW x * ψ x =
      t ^ 2 / 2 * ∫ x in Metric.ball (0 : E 2) 1, hW x * partialDeriv 0 (partialDeriv 0 ψ) x := by
    intro t ht
    have key := hweak ψ hψu t ht
    rw [setIntegral_congr_ae measurableSet_Ioo (hae t ht)] at key
    have hint : ∫ τ in Ioo (0 : ℝ) t,
        -(τ * ∫ x in Metric.ball (0 : E 2) 1, hW x * partialDeriv 0 (partialDeriv 0 ψ) x) =
          -(t ^ 2 / 2 *
            ∫ x in Metric.ball (0 : E 2) 1, hW x * partialDeriv 0 (partialDeriv 0 ψ) x) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, integral_id]
      ring
    rw [hint] at key
    have hL : ∫ x in Metric.ball (0 : E 2) 1, (1 + t * hW x) * ψ x =
        (∫ x in Metric.ball (0 : E 2) 1, ψ x) + t * ∫ x in Metric.ball (0 : E 2) 1, hW x * ψ x := by
      rw [show (fun x => (1 + t * hW x) * ψ x) = fun x => ψ x + t * (hW x * ψ x) from
        funext fun x => by ring, integral_add hψi (hhψi.const_mul t), integral_const_mul]
    simp only [one_mul] at key
    linarith [key, hL]
  have h1 := hkey 1 ⟨zero_le_one, le_rfl⟩
  have h2 := hkey (1 / 2) ⟨by norm_num, by norm_num⟩
  have hY0 : ∫ x in Metric.ball (0 : E 2) 1, hW x * ψ x = 0 := by nlinarith [h1, h2]
  -- `∫_B h ψ = ∫_B w`
  have hwz : ∀ x, x ∉ Metric.ball (0 : E 2) (5 / 8) → wW x = 0 := fun x hx => by
    have : x ∉ Function.support bumpB := by
      rw [bumpB.support_eq]
      exact fun h' => hx (Metric.ball_subset_ball (by norm_num [bumpB]) h')
    simp [wW, Function.notMem_support.mp this]
  have hY : ∫ x in Metric.ball (0 : E 2) 1, hW x * ψ x =
      ∫ x in Metric.ball (0 : E 2) 1, wW x := by
    have hibp := setIntegral_mul_partialDeriv (hψ.1.of_le (by simp)) wW_test 0
    have e1 : ∫ x in Metric.ball (0 : E 2) 1, hW x * ψ x =
        -∫ x in Metric.ball (0 : E 2) 1, ψ x * partialDeriv 0 wW x := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hW]; ring)
    rw [e1, hibp, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ Metric.ball (0 : E 2) (5 / 8)
      · simp [hψ1 x hx]
      · simp [hwz x hx])
  have hpos : 0 < ∫ x in Metric.ball (0 : E 2) 1, wW x := by
    obtain ⟨hC, -⟩ := Classical.choose_spec exists_bound_partialDeriv_bumpB
    have hc : 0 < cW := by
      rw [cW]
      positivity
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hwz x fun h' =>
      hx (Metric.ball_subset_ball (by norm_num) h'))]
    simp only [wW, integral_const_mul]
    exact mul_pos hc bumpB.integral_pos
  linarith [hY0, hY, hpos]

end MathlibExtTest.Analysis.PDE.NoFluxFokkerPlanckDiagonal
