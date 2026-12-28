/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Metrizable.Basic

/-!
# The minimum principle for Fokker–Planck control of a stochastic SIR model

This module proves
`WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted.hamiltonian_le_of_optimal`,
the Pontryagin minimum principle of Parkinson and Roy for the Fokker–Planck control problem of
`Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl`: on a bounded Lipschitz domain
`Ω ⊆ ℝ²`, an optimal control minimizes the Pontryagin Hamiltonian over the control box at almost
every time. The squared noise intensities are jointly twice continuously differentiable, do not
depend on the control value and are bounded below by `c > 0` on `Ω`; the cost `ℓ` is continuous on
the control box; the penalties `K` and `G` are bounded and measurable; and each component of the
optimal control satisfies `eVariationOn (Us · i) [0, T] + ENNReal.ofReal (2 * ub i) ≤
ENNReal.ofReal M`.

## Proof

* Weak solutions are curves in the closed span of the jets `(ψ, ∂₁ψ, ∂₂ψ)` of test functions in
  `L²(Ω; ℝ³)`. On a bounded Lipschitz domain this space contains `(f, ∂₁f, ∂₂f)` for every
  `f ∈ L²(Ω)` with weak first derivatives in `L²(Ω)`, by duality and inward translations.
* The weak equations become evolution equations `u' = -L(U) u` in Hilbert spaces, for bounded
  operators `L(w)` that are affine in the control value `w` and satisfy a Gårding inequality
  uniformly on the control box. Integration by parts in time, the energy estimate and the
  existence of solutions are proved for such equations.
* Replacing the optimal control by a value `w` on an interval `(a, b)` raises the variation of its
  `i`-th component by at most `2 ub i`, so the new control is admissible and has a state. By
  duality with the adjoint state, its cost increment is an integral over `(a, b)`, and the states
  differ by at most a constant times `√(b - a)` in `L²(Ω)`.
* Dividing by `b - a` and letting the interval shrink to a point gives the inequality at almost
  every time for one `w`; a countable dense set of control values and continuity give all of them.

Source: proof derived here for the Pontryagin minimum principle stated in
`WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted` (C. Parkinson and
S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 3, Theorem 3.2 (not read; unverified); published in Journal of
Mathematical Biology 93 (2026), 47 (not read; unverified)).
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl

namespace WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted

section Helpers

open Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal (IsDiagonalNoFluxWeakSolution)

section Translation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [InnerProductSpace ℝ W] in
private theorem memLp_shift {f : X → W} (hf : MemLp f 2 volume) (s : X) :
    MemLp (fun t => f (s + t)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_left volume s)

omit [InnerProductSpace ℝ W] in
private theorem integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → W}
    (hf : MemLp f 2 μ) : Integrable (fun t => ‖f t‖ ^ 2) μ :=
  hf.integrable_norm_pow two_ne_zero

private theorem abs_inner_le (a b : W) : |⟪a, b⟫| ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := abs_real_inner_le_norm a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg ‖a‖, sq_nonneg ‖b‖]

private theorem integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → W}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun t => ⟪f t, g t⟫) μ :=
  ((integrable_sq hf).add (integrable_sq hg)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => abs_inner_le _ _)

/-- The correlation of two square-integrable functions depends continuously on the shift. -/
private theorem continuous_corr {f g : X → W} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Continuous fun s => ∫ t, ⟪f (s + t), g t⟫ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have h : (fun s => ∫ t, ⟪f (s + t), g t⟫) =
      fun s => ⟪DomAddAct.mk s +ᵥ hf.toLp f, hg.toLp g⟫ := by
    funext s
    rw [L2.inner_def, DomAddAct.mk_vadd_toLp]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_shift hf s).coeFn_toLp, hg.coeFn_toLp] with t h1 h2
    change _ = ⟪((memLp_shift hf s).toLp _ : X → W) t, _⟫
    rw [h1, h2]
  rw [h]
  have hc : Continuous fun s : X => DomAddAct.mk s +ᵥ hf.toLp f :=
    (DomAddAct.continuous_mk).vadd continuous_const
  exact hc.inner continuous_const

private theorem integrable_corr_prod {κ : X → ℝ} (hκ : Integrable κ) {f g : X → W}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p : X × X => κ p.2 * ⟪f (p.2 + p.1), g p.1⟫) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : X × X => κ p.2 * ⟪f (p.2 + p.1), g p.1⟫)
      ((volume : Measure X).prod volume) := by
    refine (hκ.1.comp_snd (μ := volume)).mul (AEStronglyMeasurable.inner ?_ ?_)
    · exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_swap (volume : Measure X) volume)
    · exact hg.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun y => ?_, ?_⟩
  · exact (integrable_inner (memLp_shift hf y) hg).const_mul (κ y)
  · refine (hκ.norm.mul_const ((∫ t, ‖f t‖ ^ 2) + ∫ t, ‖g t‖ ^ 2)).mono'
      hm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← integral_add_left_eq_self (μ := volume) (fun t => ‖f t‖ ^ 2) y,
      ← integral_add (integrable_sq (memLp_shift hf y)) (integrable_sq hg)]
    exact integral_mono (integrable_inner (memLp_shift hf y) hg).norm
      ((integrable_sq (memLp_shift hf y)).add (integrable_sq hg)) fun t => abs_inner_le _ _

private theorem integral_corr_swap {κ : X → ℝ} (hκ : Integrable κ) {f g : X → W}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, ∫ y, κ y * ⟪f (y + x), g x⟫ = ∫ y, κ y * ∫ x, ⟪f (y + x), g x⟫ := by
  rw [integral_integral_swap (integrable_corr_prod hκ hf hg)]
  simp only [integral_const_mul]

end Translation

section Interval

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem integral_corr_interval {a b : ℝ} (hab : a ≤ b) {f g : ℝ → W}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, ∫ y in a..b, ⟪f (y + x), g x⟫ = ∫ y in a..b, ∫ x, ⟪f (y + x), g x⟫ := by
  have hκ : Integrable ((Ioc a b).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have h := integral_corr_swap hκ hf hg
  have h1 : ∀ F : ℝ → ℝ, ∫ y, (Ioc a b).indicator (fun _ => (1 : ℝ)) y * F y =
      ∫ y in a..b, F y := by
    intro F
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext y
    by_cases hy : y ∈ Ioc a b <;> simp [hy]
  simpa only [h1] using h

private theorem tendsto_average_right {c : ℝ → ℝ} (hc : Continuous c) (a : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ s in a..a + h, c s) (𝓝[>] 0) (𝓝 (c a)) := by
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a a)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).tendsto_slope_zero_right
  simpa using h

private theorem tendsto_average_left {c : ℝ → ℝ} (hc : Continuous c) (a : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ s in a - h..a, c s) (𝓝[>] 0) (𝓝 (c a)) := by
  have h := tendsto_average_right (c := fun s => c (-s)) (hc.comp continuous_neg) (-a)
  rw [neg_neg] at h
  refine h.congr fun x => ?_
  rw [intervalIntegral.integral_comp_neg]
  congr 2 <;> ring

end Interval

section Multiplication

variable {α W : Type*} [MeasurableSpace α] {m : Measure α} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {B : ℝ} {A : α → W →L[ℝ] W}

private theorem memLp_clm (hA : AEStronglyMeasurable A m) (hB : ∀ᵐ t ∂m, ‖A t‖ ≤ B) {f : α → W}
    (hf : MemLp f 2 m) : MemLp (fun t => A t (f t)) 2 m := by
  refine hf.of_le_mul (c := B) (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hA.prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [hB] with t ht
  exact (A t).le_of_opNorm_le ht _

/-- Multiplication of square-integrable functions by a bounded family of operators. -/
private noncomputable def mulOp (hA : AEStronglyMeasurable A m) (hB : ∀ᵐ t ∂m, ‖A t‖ ≤ B) :
    Lp W 2 m →L[ℝ] Lp W 2 m :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_clm hA hB (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with t h
        rw [h, Pi.add_apply, map_add, Pi.add_apply]
      map_smul' := fun r f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul r f] with t h
        rw [h, Pi.smul_apply, map_smul, Pi.smul_apply] } B fun f => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_clm hA hB (Lp.memLp f)).coeFn_toLp, hB] with t a ht
    change ‖((memLp_clm hA hB (Lp.memLp f)).toLp _ : α → W) t‖ ≤ _
    rw [a]
    exact (A t).le_of_opNorm_le ht _

private theorem mulOp_ae (hA : AEStronglyMeasurable A m) (hB : ∀ᵐ t ∂m, ‖A t‖ ≤ B) (f : Lp W 2 m) :
    (mulOp hA hB f : α → W) =ᵐ[m] fun t => A t (f t) :=
  (memLp_clm hA hB (Lp.memLp f)).coeFn_toLp

private theorem norm_sq_eq (f : Lp W 2 m) : ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

end Multiplication

section Evolution

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `u ∈ C([0, T]; H)` equals `ι v` almost everywhere for some `v ∈ L²(0, T; V)`, and
`ζ ∈ L²(0, T; V)` represents its time derivative as a functional on `V`. -/
private structure Evol (ι : V →L[ℝ] H) (T : ℝ) (u : ℝ → H) (v ζ : ℝ → V) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  memv : MemLp v 2 (volume.restrict (Ioo 0 T))
  memz : MemLp ζ 2 (volume.restrict (Ioo 0 T))
  link : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ι (v t) = u t
  weak : ∀ t ∈ Icc 0 T, ∀ ψ : V, ⟪u t, ι ψ⟫ = ⟪u 0, ι ψ⟫ + ∫ τ in Ioo 0 t, ⟪ζ τ, ψ⟫

/-- The projection of a time to `[0, T]`. -/
private def clamp (T t : ℝ) : ℝ := max 0 (min T t)

private theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem clamp_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp T t = t := by
  rw [clamp, min_eq_right ht.2, max_eq_right ht.1]

private theorem clamp_of_nonpos {T t : ℝ} (ht : t ≤ 0) : clamp T t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

private theorem clamp_of_le {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) : clamp T t = T := by
  rw [clamp, min_eq_left ht, max_eq_right hT]

omit [InnerProductSpace ℝ H] in
private theorem continuous_clamp_comp {T : ℝ} (hT : 0 ≤ T) {u : ℝ → H}
    (hu : ContinuousOn u (Icc 0 T)) : Continuous fun t => u (clamp T t) :=
  hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (clamp_mem hT)

variable {ι : V →L[ℝ] H} {T : ℝ} {u w : ℝ → H} {v z ζ ξ : ℝ → V}

omit [InnerProductSpace ℝ V] in
private theorem memLp_zeroExt {f : ℝ → V} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp ((Ioo 0 T).indicator f) 2 volume := by
  have hs : MeasurableSet (Ioo 0 T) := measurableSet_Ioo
  rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
  exact hf

private theorem integrable_inner_const {f : ℝ → V}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (ψ : V) :
    Integrable (fun t => ⟪(Ioo 0 T).indicator f t, ψ⟫) := by
  have h : (fun t => ⟪(Ioo 0 T).indicator f t, ψ⟫) =
      (Ioo 0 T).indicator fun t => ⟪f t, ψ⟫ := by
    funext t
    by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
  rw [h, integrable_indicator_iff measurableSet_Ioo]
  exact (hf.integrable one_le_two).inner_const ψ

private theorem Evol.clamp_eq (h : Evol ι T u v ζ) (hT : 0 ≤ T) (ψ : V) (t : ℝ) :
    ⟪u (clamp T t), ι ψ⟫ = ⟪u 0, ι ψ⟫ + ∫ τ in 0..t, ⟪(Ioo 0 T).indicator ζ τ, ψ⟫ := by
  have hi : (fun t => ⟪(Ioo 0 T).indicator ζ t, ψ⟫) =
      (Ioo 0 T).indicator fun t => ⟪ζ t, ψ⟫ := by
    funext t
    by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
  rcases le_total t 0 with ht | ht
  · rw [clamp_of_nonpos ht, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc]
    · simp
    · intro τ hτ
      have : τ ∉ Ioo 0 T := fun h' => absurd h'.1 (not_lt.2 hτ.2)
      simp [this]
  · have hc : clamp T t = t ⊓ T := by
      rw [clamp, min_comm]
      exact max_eq_right (le_min ht hT)
    rw [h.weak _ (clamp_mem hT t), intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, hi, setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo,
      hc, sup_idem]

private theorem Evol.incr (h : Evol ι T u v ζ) (hT : 0 ≤ T) (ψ : V) (a b : ℝ) :
    ∫ τ in a..b, ⟪(Ioo 0 T).indicator ζ τ, ψ⟫ = ⟪u (clamp T b) - u (clamp T a), ι ψ⟫ := by
  have hi := integrable_inner_const h.memz ψ
  rw [inner_sub_left, h.clamp_eq hT ψ b, h.clamp_eq hT ψ a, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable]

private theorem Evol.corr_eq (h : Evol ι T u v ζ) (hT : 0 ≤ T)
    (hl : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ι (z t) = w t) (a b : ℝ) :
    ∫ t, ∫ y in a..b, ⟪(Ioo 0 T).indicator ζ (y + t), (Ioo 0 T).indicator z t⟫ =
      ∫ t in 0..T, ⟪u (clamp T (b + t)) - u (clamp T (a + t)), w (clamp T t)⟫ := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hl] with t ht
  rw [intervalIntegral.integral_comp_add_right
    (fun τ => ⟪(Ioo 0 T).indicator ζ τ, (Ioo 0 T).indicator z t⟫), h.incr hT]
  by_cases hm : t ∈ Ioo 0 T
  · simp only [indicator_of_mem hm]
    rw [ht hm, clamp_of_mem (Ioo_subset_Icc_self hm)]
  · simp [hm]

/-- **Integration by parts in time.** -/
private theorem Evol.ibp (h₁ : Evol ι T u v ζ) (h₂ : Evol ι T w z ξ) (hT : 0 ≤ T) :
    ⟪u T, w T⟫ - ⟪u 0, w 0⟫ = ∫ t in Ioo 0 T, (⟪ζ t, z t⟫ + ⟪ξ t, v t⟫) := by
  have hU := continuous_clamp_comp hT h₁.cont
  have hW := continuous_clamp_comp hT h₂.cont
  set U : ℝ → H := fun t => u (clamp T t) with hUd
  set W : ℝ → H := fun t => w (clamp T t) with hWd
  have hc₁ := continuous_corr (memLp_zeroExt h₁.memz) (memLp_zeroExt h₂.memv)
  have hc₂ := continuous_corr (memLp_zeroExt h₂.memz) (memLp_zeroExt h₁.memv)
  have hlim := (tendsto_average_left hc₁ 0).add (tendsto_average_right hc₂ 0)
  have hrhs : (∫ t, ⟪(Ioo 0 T).indicator ζ (0 + t), (Ioo 0 T).indicator z t⟫) +
      (∫ t, ⟪(Ioo 0 T).indicator ξ (0 + t), (Ioo 0 T).indicator v t⟫) =
      ∫ t in Ioo 0 T, (⟪ζ t, z t⟫ + ⟪ξ t, v t⟫) := by
    simp only [zero_add]
    rw [← integral_add (integrable_inner (memLp_zeroExt h₁.memz) (memLp_zeroExt h₂.memv))
      (integrable_inner (memLp_zeroExt h₂.memz) (memLp_zeroExt h₁.memv)),
      ← integral_indicator measurableSet_Ioo]
    congr 1
    funext t
    by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
  rw [hrhs] at hlim
  have hlim₂ : Tendsto (fun h : ℝ => h⁻¹ * (∫ s in T - h..T, ⟪W T, U s⟫) -
      h⁻¹ * ∫ s in 0..0 + h, ⟪W s, U 0⟫) (𝓝[>] 0) (𝓝 (⟪W T, U T⟫ - ⟪W 0, U 0⟫)) :=
    (tendsto_average_left (continuous_const.inner hU) T).sub
      (tendsto_average_right (hW.inner continuous_const) 0)
  have hU0 : U 0 = u 0 := by rw [hUd]; simp only; rw [clamp_of_nonpos le_rfl]
  have hW0 : W 0 = w 0 := by rw [hWd]; simp only; rw [clamp_of_nonpos le_rfl]
  have hUT : U T = u T := by rw [hUd]; simp only; rw [clamp_of_le hT le_rfl]
  have hWT : W T = w T := by rw [hWd]; simp only; rw [clamp_of_le hT le_rfl]
  rw [hU0, hW0, hUT, hWT, real_inner_comm, real_inner_comm (u 0)] at hlim₂
  refine tendsto_nhds_unique (hlim₂.congr' ?_) hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  rw [← mul_sub, ← mul_add]
  congr 1
  have e₁ := h₁.corr_eq hT h₂.link (0 - h) 0
  have e₂ := h₂.corr_eq hT h₁.link 0 (0 + h)
  rw [integral_corr_interval (by linarith) (memLp_zeroExt h₁.memz) (memLp_zeroExt h₂.memv)] at e₁
  rw [integral_corr_interval (by linarith) (memLp_zeroExt h₂.memz) (memLp_zeroExt h₁.memv)] at e₂
  rw [e₁, e₂]
  have hφ : Continuous fun t => ⟪W (h + t), U t⟫ :=
    (hW.comp (continuous_const.add continuous_id)).inner hU
  have hφ' : Continuous fun t => ⟪W (h + (t - h)), U (t - h)⟫ :=
    hφ.comp (continuous_id.sub continuous_const)
  have hf₁ : Continuous fun t => ⟪U (0 + t) - U (0 - h + t), W t⟫ :=
    ((hU.comp (continuous_const.add continuous_id)).sub
      (hU.comp (continuous_const.add continuous_id))).inner hW
  have hf₂ : Continuous fun t => ⟪W (0 + h + t) - W (0 + t), U t⟫ :=
    ((hW.comp (continuous_const.add continuous_id)).sub
      (hW.comp (continuous_const.add continuous_id))).inner hU
  change _ = (∫ t in 0..T, ⟪U (0 + t) - U (0 - h + t), W t⟫) +
    ∫ t in 0..T, ⟪W (0 + h + t) - W (0 + t), U t⟫
  rw [← intervalIntegral.integral_add (hf₁.intervalIntegrable _ _) (hf₂.intervalIntegrable _ _)]
  have e₃ : ∀ t, ⟪U (0 + t) - U (0 - h + t), W t⟫ + ⟪W (0 + h + t) - W (0 + t), U t⟫ =
      ⟪W (h + t), U t⟫ - ⟪W (h + (t - h)), U (t - h)⟫ := by
    intro t
    simp only [zero_add, zero_sub, inner_sub_left]
    rw [show h + (t - h) = t by ring, show -h + t = t - h by ring, real_inner_comm (W t) (U t),
      real_inner_comm (W t) (U (t - h))]
    ring
  simp only [e₃]
  rw [intervalIntegral.integral_sub (hφ.intervalIntegrable _ _)
      (hφ'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right (fun t => ⟪W (h + t), U t⟫) h,
    intervalIntegral.integral_interval_sub_interval_comm (hφ.intervalIntegrable _ _)
      (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _),
    intervalIntegral.integral_symm (T - h) T, intervalIntegral.integral_symm (0 - h) 0]
  have e₄ : ∫ t in T - h..T, ⟪W (h + t), U t⟫ = ∫ t in T - h..T, ⟪w T, U t⟫ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [hWd]
    rw [clamp_of_le hT (by linarith [ht.1] : T ≤ h + t)]
  have e₅ : ∫ t in 0 - h..0, ⟪W (h + t), U t⟫ = ∫ t in 0..0 + h, ⟪W t, u 0⟫ := by
    have : ∫ t in 0 - h..0, ⟪W (h + t), U t⟫ = ∫ t in 0 - h..0, ⟪W (h + t), u 0⟫ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [hUd]
      rw [clamp_of_nonpos ht.2]
    rw [this, intervalIntegral.integral_comp_add_left (fun t => ⟪W t, u 0⟫) h]
    congr 1 <;> ring
  rw [e₄, e₅]
  ring

private theorem Evol.integrableOn (h : Evol ι T u v ζ) {t : ℝ} (ht : t ∈ Icc 0 T) (ψ : V) :
    IntegrableOn (fun τ => ⟪ζ τ, ψ⟫) (Ioo 0 t) :=
  ((h.memz.integrable one_le_two).inner_const ψ).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)

private theorem Evol.sub (h₁ : Evol ι T u v ζ) (h₂ : Evol ι T w z ξ) :
    Evol ι T (fun t => u t - w t) (fun t => v t - z t) fun t => ζ t - ξ t where
  cont := h₁.cont.sub h₂.cont
  memv := h₁.memv.sub h₂.memv
  memz := h₁.memz.sub h₂.memz
  link := by
    filter_upwards [h₁.link, h₂.link] with t a b
    rw [map_sub, a, b]
  weak t ht ψ := by
    simp only [inner_sub_left]
    rw [integral_sub (h₁.integrableOn ht ψ) (h₂.integrableOn ht ψ), h₁.weak t ht, h₂.weak t ht]
    ring

private theorem Evol.mono (h : Evol ι T u v ζ) {S : ℝ} (hS : S ∈ Icc 0 T) : Evol ι S u v ζ where
  cont := h.cont.mono (Icc_subset_Icc_right hS.2)
  memv := h.memv.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hS.2) le_rfl)
  memz := h.memz.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hS.2) le_rfl)
  link := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hS.2) le_rfl) h.link
  weak t ht := h.weak t ⟨ht.1, ht.2.trans hS.2⟩

private theorem Evol.congr (h : Evol ι T u v ζ) {ζ' : ℝ → V}
    (hz : ζ =ᵐ[volume.restrict (Ioo 0 T)] ζ') : Evol ι T u v ζ' where
  cont := h.cont
  memv := h.memv
  memz := (memLp_congr_ae hz).1 h.memz
  link := h.link
  weak t ht ψ := by
    rw [h.weak t ht ψ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hz]
      with τ hτ
    rw [hτ]

/-- **Energy estimate** for a coercive evolution. -/
private theorem Evol.energy (h : Evol ι T u v ζ) {F : ℝ → V}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) {c : ℝ} (hc : 0 < c)
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ⟪ζ t, v t⟫ ≤ ⟪F t, v t⟫ - c * ‖v t‖ ^ 2) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 + c * ∫ τ in Ioo 0 t, ‖v τ‖ ^ 2 ≤
      ‖u 0‖ ^ 2 + c⁻¹ * ∫ τ in Ioo 0 T, ‖F τ‖ ^ 2 := by
  have hle : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hm := h.mono ht
  have hFt := hF.mono_measure hle
  have hibp := hm.ibp hm ht.1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hibp
  have hbd : ∫ τ in Ioo 0 t, (⟪ζ τ, v τ⟫ + ⟪ζ τ, v τ⟫) ≤
      ∫ τ in Ioo 0 t, (c⁻¹ * ‖F τ‖ ^ 2 - c * ‖v τ‖ ^ 2) := by
    refine integral_mono_ae ((integrable_inner hm.memz hm.memv).add
      (integrable_inner hm.memz hm.memv)) (((integrable_sq hFt).const_mul _).sub
        ((integrable_sq hm.memv).const_mul _)) ?_
    filter_upwards [ae_mono hle hz] with τ hτ
    have h1 := real_inner_le_norm (F τ) (v τ)
    have h2 : 2 * (‖F τ‖ * ‖v τ‖) ≤ c⁻¹ * ‖F τ‖ ^ 2 + c * ‖v τ‖ ^ 2 := by
      have := mul_nonneg (inv_pos.2 hc).le (sq_nonneg (‖F τ‖ - c * ‖v τ‖))
      have e : c⁻¹ * (‖F τ‖ - c * ‖v τ‖) ^ 2 =
          c⁻¹ * ‖F τ‖ ^ 2 + c * ‖v τ‖ ^ 2 - 2 * (‖F τ‖ * ‖v τ‖) := by
        field_simp
        ring
      linarith
    linarith
  rw [integral_sub ((integrable_sq hFt).const_mul _) ((integrable_sq hm.memv).const_mul _),
    integral_const_mul, integral_const_mul] at hbd
  have hFm : ∫ τ in Ioo 0 t, ‖F τ‖ ^ 2 ≤ ∫ τ in Ioo 0 T, ‖F τ‖ ^ 2 :=
    integral_mono_measure hle (ae_of_all _ fun _ => sq_nonneg _) (integrable_sq hF)
  have := mul_le_mul_of_nonneg_left hFm (inv_pos.2 hc).le
  linarith

variable [CompleteSpace V] [CompleteSpace H]

/-- A measurable bounded family of operators on `V` over the time interval `(0, T)`. -/
private structure Coeff (T C : ℝ) (A : ℝ → V →L[ℝ] V) : Prop where
  meas : AEStronglyMeasurable A (volume.restrict (Ioo 0 T))
  bound : ∀ t ∈ Ioo 0 T, ‖A t‖ ≤ C

omit [CompleteSpace V] in
private theorem Coeff.memLp {C : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A) {f : ℝ → V}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => A t (f t)) 2 (volume.restrict (Ioo 0 T)) :=
  memLp_clm hA.meas ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hA.bound)) hf

private theorem Coeff.adjoint {C : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A) :
    Coeff T C fun t => ContinuousLinearMap.adjoint (A t) where
  meas := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).continuous
    |>.comp_aestronglyMeasurable hA.meas
  bound t ht := by
    rw [LinearIsometryEquiv.norm_map]
    exact hA.bound t ht

private noncomputable def path (T : ℝ) (p : V) (k : ℝ → V) (t : ℝ) : V :=
  p + ∫ τ in 0..t, (Ioo 0 T).indicator k τ

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem integrable_zeroExt {k : ℝ → V} (hk : MemLp k 2 (volume.restrict (Ioo 0 T))) :
    Integrable ((Ioo 0 T).indicator k) :=
  (integrable_indicator_iff measurableSet_Ioo).2 (hk.integrable one_le_two)

omit [CompleteSpace V] in
private theorem continuous_path (p : V) {k : ℝ → V}
    (hk : MemLp k 2 (volume.restrict (Ioo 0 T))) : Continuous (path T p k) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => (integrable_zeroExt hk).intervalIntegrable) 0)

omit [CompleteSpace V] in
private theorem path_eq (p : V) (k : ℝ → V) {t : ℝ} (ht : t ∈ Icc 0 T) :
    path T p k t = p + ∫ τ in Ioo 0 t, k τ := by
  rw [path, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, sup_idem, min_eq_left ht.2]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem memLp_of_continuous {f : ℝ → V} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

private theorem evol_path (ι : V →L[ℝ] H) (p : V) {k : ℝ → V}
    (hk : MemLp k 2 (volume.restrict (Ioo 0 T))) :
    Evol ι T (fun t => ι (path T p k t)) (path T p k)
      fun t => ContinuousLinearMap.adjoint ι (ι (k t)) where
  cont := (ι.continuous.comp (continuous_path p hk)).continuousOn
  memv := memLp_of_continuous (continuous_path p hk)
  memz := ((ContinuousLinearMap.adjoint ι).comp ι).comp_memLp' hk
  link := ae_of_all _ fun _ => rfl
  weak t ht ψ := by
    have h0 : path T p k 0 = p := by simp [path]
    have hk' : IntegrableOn k (Ioo 0 t) := (hk.integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    simp only [h0, path_eq p k ht, map_add, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_comm, ← integral_inner hk']
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace V] in
private theorem path_add (p q : V) {k l : ℝ → V} (hk : MemLp k 2 (volume.restrict (Ioo 0 T)))
    (hl : MemLp l 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    path T (p + q) (fun s => k s + l s) t = path T p k t + path T q l t := by
  simp only [path, indicator_add]
  rw [intervalIntegral.integral_add (integrable_zeroExt hk).intervalIntegrable
    (integrable_zeroExt hl).intervalIntegrable]
  abel

omit [CompleteSpace V] in
private theorem path_smul (a : ℝ) (p : V) (k : ℝ → V) (t : ℝ) :
    path T (a • p) (fun s => a • k s) t = a • path T p k t := by
  simp only [path, indicator_const_smul, smul_add, intervalIntegral.integral_smul]

/-- The data `(ι p, ι†ι k + A P)` of absolutely continuous paths `P = p + ∫ k` with `k ∈ L²`. -/
private noncomputable def smoothData (ι : V →L[ℝ] H) (T : ℝ) (A : ℝ → V →L[ℝ] V) :
    Submodule ℝ (WithLp 2 (H × Lp V 2 (volume.restrict (Ioo 0 T)))) where
  carrier := {y | ∃ p : V, ∃ k : ℝ → V, MemLp k 2 (volume.restrict (Ioo 0 T)) ∧ y.fst = ι p ∧
    (y.snd : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => ContinuousLinearMap.adjoint ι (ι (k t)) + A t (path T p k t)}
  zero_mem' := by
    refine ⟨0, fun _ => 0, MemLp.zero', by simp, ?_⟩
    filter_upwards [Lp.coeFn_zero V 2 (volume.restrict (Ioo 0 T))] with t ht
    have h0 : path T (0 : V) (fun _ => 0) t = 0 := by simp [path]
    simp only [h0, map_zero, add_zero]
    exact ht
  add_mem' := by
    rintro y y' ⟨p, k, hk, h1, h2⟩ ⟨q, l, hl, h3, h4⟩
    refine ⟨p + q, fun s => k s + l s, hk.add hl, by simp [h1, h3], ?_⟩
    filter_upwards [Lp.coeFn_add y.snd y'.snd, h2, h4] with t a b c
    simp only [path_add p q hk hl, map_add]
    change (y.snd + y'.snd : Lp V 2 (volume.restrict (Ioo 0 T))) t = _
    rw [a, Pi.add_apply, b, c]
    abel
  smul_mem' := by
    rintro a y ⟨p, k, hk, h1, h2⟩
    refine ⟨a • p, fun s => a • k s, hk.const_smul a, by simp [h1], ?_⟩
    filter_upwards [Lp.coeFn_smul a y.snd, h2] with t b c
    simp only [path_smul, map_smul]
    change (a • y.snd : Lp V 2 (volume.restrict (Ioo 0 T))) t = _
    rw [b, Pi.smul_apply, c, smul_add]

omit [CompleteSpace V] in
private theorem path_diff {f : ℝ → V} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {h : ℝ}
    (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    path T 0 (fun s => (Ioo 0 T).indicator f s - (Ioo 0 T).indicator f (-h + s)) t =
      ∫ y in -h..0, (Ioo 0 T).indicator f (y + t) := by
  have hi := integrable_zeroExt hf
  have hi' : Integrable fun s => (Ioo 0 T).indicator f (-h + s) := hi.comp_add_left (-h)
  rw [path_eq _ _ ht, zero_add, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_sub hi.intervalIntegrable hi'.intervalIntegrable,
    intervalIntegral.integral_comp_add_left (fun s => (Ioo 0 T).indicator f s) (-h),
    intervalIntegral.integral_comp_add_right (fun s => (Ioo 0 T).indicator f s) t,
    intervalIntegral.integral_interval_sub_interval_comm hi.intervalIntegrable
      hi.intervalIntegrable hi.intervalIntegrable]
  have h0 : ∫ s in (0 : ℝ)..-h + 0, (Ioo 0 T).indicator f s = 0 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_fun (g := fun _ => (0 : V)) measurableSet_Ioc]
    · simp
    · intro τ hτ
      have : τ ∉ Ioo 0 T := fun h' => absurd h'.1 (not_lt.2 hτ.2)
      simp [this]
  rw [h0, zero_sub, ← intervalIntegral.integral_symm, zero_add]

omit [CompleteSpace H] in
private theorem shift_nonneg_aux {g : ℝ → H} (hg : MemLp g 2 volume) (h : ℝ) :
    0 ≤ ∫ t, ⟪g t - g (-h + t), g t⟫ := by
  have hs := memLp_shift hg (-h)
  have h2 : ∫ t, (2⁻¹ * ‖g t‖ ^ 2 - 2⁻¹ * ‖g (-h + t)‖ ^ 2) = 0 := by
    rw [integral_sub ((integrable_sq hg).const_mul _) ((integrable_sq hs).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add_left_eq_self (μ := volume) (fun t => ‖g t‖ ^ 2) (-h), sub_self]
  rw [← h2]
  refine integral_mono (((integrable_sq hg).const_mul _).sub ((integrable_sq hs).const_mul _))
    (integrable_inner (hg.sub hs) hg) fun t => ?_
  have h3 := real_inner_le_norm (g (-h + t)) (g t)
  simp only [inner_sub_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖g (-h + t)‖ - ‖g t‖)]

omit [CompleteSpace V] in
omit [CompleteSpace H] in
private theorem shift_nonneg (ι : V →L[ℝ] H) {f : ℝ → V}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (h : ℝ) :
    0 ≤ ∫ t in Ioo 0 T,
      ⟪ι ((Ioo 0 T).indicator f t - (Ioo 0 T).indicator f (-h + t)), ι (f t)⟫ := by
  have h0 := shift_nonneg_aux (ι.comp_memLp' (memLp_zeroExt hf)) h
  refine h0.trans_eq ?_
  rw [← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  by_cases ht : t ∈ Ioo 0 T <;> simp [ht]

private theorem inner_path_diff {f g : ℝ → V} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {h : ℝ} (hh : 0 ≤ h) :
    ∫ t in Ioo 0 T, ⟪path T 0 (fun s => (Ioo 0 T).indicator f s -
        (Ioo 0 T).indicator f (-h + s)) t, g t⟫ =
      ∫ t, ∫ y in -h..0, ⟪(Ioo 0 T).indicator f (y + t), (Ioo 0 T).indicator g t⟫ := by
  rw [← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  by_cases ht : t ∈ Ioo 0 T
  · have hint : IntervalIntegrable (fun y => (Ioo 0 T).indicator f (y + t)) volume (-h) 0 :=
      ((integrable_zeroExt hf).comp_add_right t).intervalIntegrable
    rw [indicator_of_mem ht, path_diff hf hh (Ioo_subset_Icc_self ht), indicator_of_mem ht,
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      real_inner_comm, ← integral_inner hint.1]
    simp only [real_inner_comm]
  · simp [ht]

private theorem smoothData_orthogonal {C c : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A)
    (hc : 0 < c) (hAc : ∀ t ∈ Ioo 0 T, ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A t x, x⟫)
    (hι : ∀ x : H, (∀ ψ : V, ⟪ι ψ, x⟫ = 0) → x = 0) : (smoothData ι T A)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  set v : ℝ → V := (y.snd : ℝ → V) with hvd
  have hv : MemLp v 2 (volume.restrict (Ioo 0 T)) := Lp.memLp y.snd
  have hO : ∀ (p : V) (k : ℝ → V), MemLp k 2 (volume.restrict (Ioo 0 T)) →
      ⟪ι p, y.fst⟫ + ((∫ t in Ioo 0 T, ⟪ι (k t), ι (v t)⟫) +
        ∫ t in Ioo 0 T, ⟪path T p k t, ContinuousLinearMap.adjoint (A t) (v t)⟫) = 0 := by
    intro p k hk
    have hp := memLp_of_continuous (T := T) (continuous_path p hk)
    have hm : MemLp (fun t => ContinuousLinearMap.adjoint ι (ι (k t)) + A t (path T p k t)) 2
        (volume.restrict (Ioo 0 T)) := (evol_path ι p hk).memz.add (hA.memLp hp)
    have h := hy (WithLp.toLp 2 (ι p, hm.toLp _)) ⟨p, k, hk, rfl, hm.coeFn_toLp⟩
    rw [WithLp.prod_inner_apply, L2.inner_def] at h
    refine Eq.trans ?_ h
    have hI : Integrable (fun t => ⟪ι (k t), ι (v t)⟫) (volume.restrict (Ioo 0 T)) :=
      integrable_inner (ι.comp_memLp' hk) (ι.comp_memLp' hv)
    rw [← integral_add hI (integrable_inner hp (hA.adjoint.memLp hv))]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with t ht
    change _ = ⟪(hm.toLp _ : ℝ → V) t, v t⟫
    rw [ht, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  set g : ℝ → V := fun t => ContinuousLinearMap.adjoint (A t) (v t) with hg
  have hgm : MemLp g 2 (volume.restrict (Ioo 0 T)) := hA.adjoint.memLp hv
  have hvz := memLp_zeroExt hv
  have hgz := memLp_zeroExt hgm
  have hneg : ∀ h : ℝ, 0 < h → h⁻¹ * ∫ s in 0 - h..0, ∫ t,
      ⟪(Ioo 0 T).indicator v (s + t), (Ioo 0 T).indicator g t⟫ ≤ 0 := by
    intro h hh
    refine mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hh).le ?_
    have hk : MemLp (fun s => (Ioo 0 T).indicator v s - (Ioo 0 T).indicator v (-h + s)) 2
        (volume.restrict (Ioo 0 T)) := (hvz.sub (memLp_shift hvz (-h))).restrict _
    have h0 := hO 0 _ hk
    rw [map_zero, inner_zero_left, zero_add, inner_path_diff hv hh.le] at h0
    rw [← integral_corr_interval (by linarith) hvz hgz, zero_sub]
    have := shift_nonneg ι hv h
    linarith
  have hlim := le_of_tendsto (tendsto_average_left (continuous_corr hvz hgz) 0)
    (Filter.eventually_of_mem self_mem_nhdsWithin hneg)
  have h1 : ∫ t, ⟪(Ioo 0 T).indicator v (0 + t), (Ioo 0 T).indicator g t⟫ =
      ∫ t in Ioo 0 T, ⟪A t (v t), v t⟫ := by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
    funext t
    by_cases ht : t ∈ Ioo 0 T
    · simp [ht, hg, ContinuousLinearMap.adjoint_inner_right]
    · simp [ht]
  rw [h1] at hlim
  have h2 : ∫ t in Ioo 0 T, c * ‖v t‖ ^ 2 ≤ ∫ t in Ioo 0 T, ⟪A t (v t), v t⟫ := by
    refine integral_mono_ae ((integrable_sq hv).const_mul c)
      (integrable_inner (hA.memLp hv) hv) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hAc t ht _
  rw [integral_const_mul] at h2
  have h3 : ∫ t in Ioo 0 T, ‖v t‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith) (integral_nonneg fun _ => sq_nonneg _)
  have h4 : v =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integrable_sq hv)).1 h3
    filter_upwards [this] with t ht
    simpa using ht
  have hs : y.snd = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 h4
  have hf : y.fst = 0 := by
    refine hι _ fun ψ => ?_
    have h5 := hO ψ (fun _ => 0) MemLp.zero'
    have h6 : ∫ t in Ioo 0 T, ⟪path T ψ (fun _ => 0) t, g t⟫ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h4] with t ht
      simp [hg, ht]
    rw [h6] at h5
    simpa using h5
  exact (WithLp.ofLp_injective 2) (Prod.ext hf hs)

/-- The operator `f ↦ A f` on `L²(0, T; V)`. -/
private noncomputable def Coeff.op {C : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A) :
    Lp V 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp V 2 (volume.restrict (Ioo 0 T)) :=
  mulOp hA.meas ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hA.bound))

omit [CompleteSpace V] in
private theorem Coeff.op_ae {C : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A)
    (f : Lp V 2 (volume.restrict (Ioo 0 T))) :
    (hA.op f : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] fun t => A t (f t) :=
  mulOp_ae _ _ f

omit [CompleteSpace V] in
private theorem tendsto_setIntegral_inner {f : ℕ → Lp V 2 (volume.restrict (Ioo 0 T))}
    {g : Lp V 2 (volume.restrict (Ioo 0 T))} (h : Tendsto f atTop (𝓝 g)) {t : ℝ}
    (ht : t ∈ Icc 0 T) (ψ : V) :
    Tendsto (fun n => ∫ τ in Ioo 0 t, ⟪f n τ, ψ⟫) atTop (𝓝 (∫ τ in Ioo 0 t, ⟪g τ, ψ⟫)) := by
  have key : ∀ k : Lp V 2 (volume.restrict (Ioo 0 T)), ∫ τ in Ioo 0 t, ⟪k τ, ψ⟫ =
      ⟪indicatorConstLp 2 (measurableSet_Ioo (a := (0 : ℝ)) (b := t))
        (measure_ne_top (volume.restrict (Ioo 0 T)) _) ψ, k⟫ := by
    intro k
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, Measure.restrict_restrict measurableSet_Ioo,
      Ioo_inter_Ioo, sup_idem, min_eq_left ht.2]
    simp only [real_inner_comm]
  simp only [key]
  exact tendsto_const_nhds.inner h

private theorem cauchySeq_of_norm_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {a : ℕ → X} {y : ℕ → Y} {C : ℝ} (hy : CauchySeq y)
    (h : ∀ n m, ‖a n - a m‖ ≤ C * ‖y n - y m‖) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hy ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (by simpa using hy.const_mul C)
  rw [dist_eq_norm, dist_eq_norm]
  exact h _ _

/-- **Existence for a coercive evolution.** -/
private theorem exists_evol_of_coercive {C c : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A)
    (hT : 0 ≤ T) (hc : 0 < c) (hAc : ∀ t ∈ Ioo 0 T, ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A t x, x⟫)
    (hι : ∀ x : H, (∀ ψ : V, ⟪ι ψ, x⟫ = 0) → x = 0) (u₀ : H) {F : ℝ → V}
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∃ (u : ℝ → H) (v : ℝ → V), Evol ι T u v (fun t => F t - A t (v t)) ∧ u 0 = u₀ := by
  have htop : (smoothData ι T A).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2 (smoothData_orthogonal hA hc hAc hι)
  have hmem : WithLp.toLp 2 (u₀, hF.toLp F) ∈ closure (smoothData ι T A : Set _) := by
    rw [← Submodule.topologicalClosure_coe, htop]
    trivial
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose p k hk h1 h2 using hy
  have hP := fun n => continuous_path (T := T) (p n) (hk n)
  have hPm := fun n => memLp_of_continuous (T := T) (hP n)
  have hE := fun n => evol_path ι (p n) (hk n)
  have hfst : Tendsto (fun n => (y n).fst) atTop (𝓝 u₀) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).fst.tendsto _).comp hylim
  have hsnd : Tendsto (fun n => (y n).snd) atTop (𝓝 (hF.toLp F)) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).snd.tendsto _).comp hylim
  -- the energy estimate for differences
  have hen : ∀ n m, ∀ t ∈ Icc 0 T, ‖ι (path T (p n) (k n) t) - ι (path T (p m) (k m) t)‖ ^ 2 +
      c * ∫ τ in Ioo 0 t, ‖path T (p n) (k n) τ - path T (p m) (k m) τ‖ ^ 2 ≤
      (1 + c⁻¹) * ‖y n - y m‖ ^ 2 := by
    intro n m t ht
    have hs := (Lp.memLp (y n).snd).sub (Lp.memLp (y m).snd)
    have hen := ((hE n).sub (hE m)).energy hs hc (by
      filter_upwards [h2 n, h2 m, ae_restrict_mem measurableSet_Ioo] with τ a b hτ
      have := hAc τ hτ (path T (p n) (k n) τ - path T (p m) (k m) τ)
      rw [Pi.sub_apply, a, b]
      simp only [map_sub, inner_sub_left, inner_add_left] at this ⊢
      linarith) ht
    refine hen.trans ?_
    have e1 : ‖ι (path T (p n) (k n) 0) - ι (path T (p m) (k m) 0)‖ ^ 2 =
        ‖(y n - y m).fst‖ ^ 2 := by
      rw [WithLp.sub_fst, h1, h1]
      simp [path]
    have e2 : ∫ τ in Ioo 0 T, ‖((y n).snd - (y m).snd : ℝ → V) τ‖ ^ 2 = ‖(y n - y m).snd‖ ^ 2 := by
      rw [norm_sq_eq, WithLp.sub_snd]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (y n).snd (y m).snd] with τ a
      rw [a]
    rw [e1, e2, WithLp.prod_norm_sq_eq_of_L2]
    have := inv_pos.2 hc
    nlinarith [sq_nonneg ‖(y n - y m).fst‖, sq_nonneg ‖(y n - y m).snd‖,
      mul_nonneg this.le (sq_nonneg ‖(y n - y m).fst‖)]
  set M : ℝ := √(1 + c⁻¹) with hM
  have hM0 : 0 ≤ 1 + c⁻¹ := by have := inv_pos.2 hc; linarith
  have hu : ∀ n m, ∀ t ∈ Icc 0 T,
      ‖ι (path T (p n) (k n) t) - ι (path T (p m) (k m) t)‖ ≤ M * ‖y n - y m‖ := by
    intro n m t ht
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hM, Real.sq_sqrt hM0]
    have := hen n m t ht
    have h3 : 0 ≤ c * ∫ τ in Ioo 0 t, ‖path T (p n) (k n) τ - path T (p m) (k m) τ‖ ^ 2 :=
      mul_nonneg hc.le (integral_nonneg fun _ => sq_nonneg _)
    linarith
  have hv : ∀ n m, ‖(hPm n).toLp _ - (hPm m).toLp _‖ ≤ (M * √c⁻¹) * ‖y n - y m‖ := by
    intro n m
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, hM, Real.sq_sqrt hM0, Real.sq_sqrt (inv_pos.2 hc).le, norm_sq_eq]
    have h3 := hen n m T ⟨hT, le_rfl⟩
    have h4 : ∫ t in Ioo 0 T, ‖((hPm n).toLp _ - (hPm m).toLp _ : Lp V 2 _) t‖ ^ 2 =
        ∫ τ in Ioo 0 T, ‖path T (p n) (k n) τ - path T (p m) (k m) τ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hPm n).toLp _) ((hPm m).toLp _), (hPm n).coeFn_toLp,
        (hPm m).coeFn_toLp] with τ a b d
      rw [a, Pi.sub_apply, b, d]
    rw [h4]
    have h5 := sq_nonneg ‖ι (path T (p n) (k n) T) - ι (path T (p m) (k m) T)‖
    have h6 : c * ∫ τ in Ioo 0 T, ‖path T (p n) (k n) τ - path T (p m) (k m) τ‖ ^ 2 ≤
      (1 + c⁻¹) * ‖y n - y m‖ ^ 2 := by linarith
    calc _ = c⁻¹ * (c * ∫ τ in Ioo 0 T, ‖path T (p n) (k n) τ - path T (p m) (k m) τ‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ((1 + c⁻¹) * ‖y n - y m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h6 (inv_pos.2 hc).le
      _ = _ := by ring
  have hyc := hylim.cauchySeq
  obtain ⟨v, hvlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_norm_le hyc hv)
  have hlimex : ∀ t, ∃ x : H, t ∈ Icc 0 T →
      Tendsto (fun n => ι (path T (p n) (k n) t)) atTop (𝓝 x) := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_norm_le hyc fun n m => hu n m t ht)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose u hulim using hlimex
  set Y := WithLp.toLp 2 (u₀, hF.toLp F) with hY
  have hunif : TendstoUniformlyOn (fun n t => ι (path T (p n) (k n) t)) u atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n => M * ‖y n - Y‖) atTop (𝓝 0) := by
      have := (hylim.sub_const Y).norm.const_mul M
      simpa using this
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn t ht
    refine lt_of_le_of_lt ?_ hn
    rw [dist_comm, dist_eq_norm]
    exact le_of_tendsto_of_tendsto ((hulim t ht).const_sub _).norm
      ((hylim.const_sub (y n)).norm.const_mul M) (Eventually.of_forall fun m => hu n m t ht)
  have hu0 : u 0 = u₀ := by
    refine tendsto_nhds_unique (hulim 0 ⟨le_rfl, hT⟩) (hfst.congr fun n => ?_)
    rw [h1]
    simp [path]
  have hG : Tendsto (fun n => (y n).snd - hA.op ((hPm n).toLp _)) atTop
      (𝓝 (hF.toLp F - hA.op v)) :=
    hsnd.sub ((hA.op.continuous.tendsto _).comp hvlim)
  refine ⟨u, v, ⟨?_, Lp.memLp v, hF.sub (hA.memLp (Lp.memLp v)), ?_, ?_⟩, hu0⟩
  · exact hunif.continuousOn (Frequently.of_forall fun n => (hE n).cont)
  · obtain ⟨ns, hns0, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hvlim).exists_seq_tendsto_ae
    have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n,
        ((hPm n).toLp _ : ℝ → V) t = path T (p n) (k n) t :=
      ae_all_iff.2 fun n => (hPm n).coeFn_toLp
    filter_upwards [hns, hall, ae_restrict_mem measurableSet_Ioo] with t ha hb ht
    simp only [hb] at ha
    exact tendsto_nhds_unique ((ι.continuous.tendsto _).comp ha)
      ((hulim t (Ioo_subset_Icc_self ht)).comp hns0.tendsto_atTop)
  · intro t ht ψ
    have hL : Tendsto (fun n => ⟪ι (path T (p n) (k n) t), ι ψ⟫) atTop (𝓝 ⟪u t, ι ψ⟫) :=
      (hulim t ht).inner tendsto_const_nhds
    have hR := (hfst.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ι ψ))).add
      (tendsto_setIntegral_inner hG ht ψ)
    rw [hu0]
    have hle : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
    have e : ∫ τ in Ioo 0 t, ⟪(hF.toLp F - hA.op v : Lp V 2 _) τ, ψ⟫ =
        ∫ τ in Ioo 0 t, ⟪F τ - A τ (v τ), ψ⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mono hle (Lp.coeFn_sub (hF.toLp F) (hA.op v)),
        ae_mono hle hF.coeFn_toLp, ae_mono hle (hA.op_ae v)] with τ a b d
      rw [a, Pi.sub_apply, b, d]
    rw [e] at hR
    refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
    rw [(hE n).weak t ht ψ]
    have h0 : path T (p n) (k n) 0 = p n := by simp [path]
    rw [h0, h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mono hle (Lp.coeFn_sub (y n).snd (hA.op ((hPm n).toLp _))),
      ae_mono hle (h2 n), ae_mono hle (hA.op_ae ((hPm n).toLp _)),
      ae_mono hle (hPm n).coeFn_toLp] with τ a b d e
    rw [a, Pi.sub_apply, b, d, e, add_sub_cancel_right]

omit [CompleteSpace V] in
private theorem memLp_exp_smul (a : ℝ) {f : ℝ → V} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => Real.exp (a * t) • f t) 2 (volume.restrict (Ioo 0 T)) := by
  have hc : Continuous fun t => Real.exp (a * t) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hc.continuousOn
  refine hf.of_le_mul (c := C) (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC t (Ioo_subset_Icc_self ht)) (norm_nonneg _)

/-- Multiplication of an evolution by `exp (a t)`. -/
private theorem Evol.expScale (h : Evol ι T u v ζ) (a : ℝ) :
    Evol ι T (fun t => Real.exp (a * t) • u t) (fun t => Real.exp (a * t) • v t)
      fun t => Real.exp (a * t) • (ζ t + a • ContinuousLinearMap.adjoint ι (ι (v t))) where
  cont := (by fun_prop : Continuous fun t => Real.exp (a * t)).continuousOn.smul h.cont
  memv := memLp_exp_smul a h.memv
  memz := memLp_exp_smul a (h.memz.add
    ((((ContinuousLinearMap.adjoint ι).comp ι).comp_memLp' h.memv).const_smul a))
  link := by
    filter_upwards [h.link] with t ht
    rw [map_smul, ht]
  weak t ht ψ := by
    have hψ : Evol ι t (fun s => Real.exp (a * s) • ι ψ) (fun s => Real.exp (a * s) • ψ)
        fun s => Real.exp (a * s) • (a • ContinuousLinearMap.adjoint ι (ι ψ)) := by
      refine ⟨by fun_prop, memLp_of_continuous (by fun_prop), memLp_of_continuous (by fun_prop),
        ae_of_all _ fun s => map_smul _ _ _, fun s hs φ => ?_⟩
      simp only [inner_smul_left, ContinuousLinearMap.adjoint_inner_left, conj_trivial, mul_zero,
        Real.exp_zero, one_mul]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun τ => Real.exp (a * τ) * ⟪ι ψ, ι φ⟫)]
      · simp
      · intro τ _
        have h1 : HasDerivAt (fun τ => a * τ) a τ := by simpa using (hasDerivAt_id τ).const_mul a
        have h2 := (h1.exp).mul_const ⟪ι ψ, ι φ⟫
        rwa [mul_assoc] at h2
      · exact (by fun_prop : Continuous fun τ => Real.exp (a * τ) * (a * ⟪ι ψ, ι φ⟫))
          |>.intervalIntegrable _ _
    have hm := (h.mono ht).ibp hψ ht.1
    simp only [mul_zero, Real.exp_zero, one_smul] at hm ⊢
    rw [real_inner_smul_left, ← real_inner_smul_right, ← sub_eq_iff_eq_add', hm]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm (ι ψ) (ι (v s))]
    ring

/-- The coefficient family shifted by a multiple of `ι†ι`. -/
private theorem Coeff.shift {C : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A) (ι : V →L[ℝ] H)
    (a : ℝ) : Coeff T (C + ‖a • (ContinuousLinearMap.adjoint ι).comp ι‖)
      fun t => A t + a • (ContinuousLinearMap.adjoint ι).comp ι where
  meas := hA.meas.add aestronglyMeasurable_const
  bound t ht := (norm_add_le _ _).trans (add_le_add (hA.bound t ht) le_rfl)

/-- **Existence under a Gårding inequality.** -/
private theorem exists_evol {C c l : ℝ} {A : ℝ → V →L[ℝ] V} (hA : Coeff T C A)
    (hT : 0 ≤ T) (hc : 0 < c)
    (hAc : ∀ t ∈ Ioo 0 T, ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A t x, x⟫ + l * ‖ι x‖ ^ 2)
    (hι : ∀ x : H, (∀ ψ : V, ⟪ι ψ, x⟫ = 0) → x = 0) (u₀ : H) :
    ∃ (u : ℝ → H) (v : ℝ → V), Evol ι T u v (fun t => -A t (v t)) ∧ u 0 = u₀ := by
  obtain ⟨u, v, huv, hu0⟩ := exists_evol_of_coercive (hA.shift ι l) hT hc (fun t ht x => by
    have := hAc t ht x
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact this) hι u₀ (F := fun _ => 0) MemLp.zero'
  refine ⟨_, _, (huv.expScale l).congr (ae_of_all _ fun t => ?_), by simp [hu0]⟩
  simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, map_smul, ← smul_neg]
  congr 1
  abel

/-- **Energy estimate under a Gårding inequality.** -/
private theorem Evol.energy_garding {c l : ℝ} {A : ℝ → V →L[ℝ] V} {F : ℝ → V}
    (h : Evol ι T u v fun t => F t - A t (v t)) (hc : 0 < c) (hl : 0 ≤ l)
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hAc : ∀ t ∈ Ioo 0 T, ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A t x, x⟫ + l * ‖ι x‖ ^ 2) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 ≤ Real.exp (l * T) ^ 2 * (‖u 0‖ ^ 2 + c⁻¹ * ∫ τ in Ioo 0 T, ‖F τ‖ ^ 2) := by
  have hF' := memLp_exp_smul (-l) hF
  have hen := (h.expScale (-l)).energy hF' hc (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have := hAc τ hτ (Real.exp (-l * τ) • v τ)
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_nonneg _)] at this ⊢
    nlinarith) ht
  have h1 : 0 ≤ c * ∫ τ in Ioo 0 t, ‖Real.exp (-l * τ) • v τ‖ ^ 2 :=
    mul_nonneg hc.le (integral_nonneg fun _ => sq_nonneg _)
  have h2 : ∫ τ in Ioo 0 T, ‖Real.exp (-l * τ) • F τ‖ ^ 2 ≤ ∫ τ in Ioo 0 T, ‖F τ‖ ^ 2 := by
    refine integral_mono_ae (integrable_sq hF') (integrable_sq hF) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
    have : Real.exp (-l * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.1])
    have h3 : Real.exp (-l * τ) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_nonneg _) this
    nlinarith [sq_nonneg ‖F τ‖]
  have h4 : ‖u t‖ ^ 2 = Real.exp (l * t) ^ 2 * ‖Real.exp (-l * t) • u t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_pow, ← mul_assoc,
      ← Real.exp_add]
    simp
  have h5 : Real.exp (l * t) ^ 2 ≤ Real.exp (l * T) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hl)) 2
  have h6 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hc).le
  simp only [mul_zero, Real.exp_zero, one_smul] at hen
  rw [h4]
  exact mul_le_mul h5 (by linarith) (sq_nonneg _) (sq_nonneg _)

end Evolution

section Control

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]
  {ι : V →L[ℝ] H} {T : ℝ}

/-- The control equal to `w` on `(a, b)` and to `U` elsewhere. -/
private noncomputable def spike (a b : ℝ) (w : Fin 3 → ℝ) (U : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  open scoped Classical in if t ∈ Ioo a b then w else U t

/-- Operators depending continuously on a control value, uniformly bounded and satisfying a
Gårding inequality over a set of control values, whose differences only see `ι`. -/
private structure ControlOp (ι : V →L[ℝ] H) (box : Set (Fin 3 → ℝ)) (L : (Fin 3 → ℝ) → V →L[ℝ] V)
    (c l C : ℝ) : Prop where
  cont : Continuous L
  cpos : 0 < c
  lpos : 0 ≤ l
  Cpos : 0 ≤ C
  bound : ∀ w ∈ box, ‖L w‖ ≤ C
  garding : ∀ w ∈ box, ∀ x, c * ‖x‖ ^ 2 ≤ ⟪L w x, x⟫ + l * ‖ι x‖ ^ 2
  lower : ∀ w ∈ box, ∀ w' ∈ box, ∀ x, ‖(L w - L w') x‖ ≤ C * ‖ι x‖

/-- A measurable control over `(0, T)` with values in a set. -/
private structure IsCtrl (T : ℝ) (box : Set (Fin 3 → ℝ)) (U : ℝ → Fin 3 → ℝ) : Prop where
  meas : AEStronglyMeasurable U (volume.restrict (Ioo 0 T))
  mem : ∀ t ∈ Icc 0 T, U t ∈ box

variable {box : Set (Fin 3 → ℝ)} {L : (Fin 3 → ℝ) → V →L[ℝ] V} {c l C : ℝ}
  {U : ℝ → Fin 3 → ℝ}

private theorem IsCtrl.needle (hU : IsCtrl T box U) {w : Fin 3 → ℝ} (hw : w ∈ box) (a b : ℝ) :
    IsCtrl T box (spike a b w U) where
  meas := by
    classical
    have h : spike a b w U = (Ioo a b).piecewise (fun _ => w) U := by
      funext t
      simp only [spike, piecewise]
    rw [h]
    exact AEStronglyMeasurable.piecewise measurableSet_Ioo.nullMeasurableSet
      aestronglyMeasurable_const
      hU.meas.restrict
  mem t ht := by
    unfold spike
    split_ifs
    exacts [hw, hU.mem t ht]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem ControlOp.coeff (h : ControlOp ι box L c l C) (hU : IsCtrl T box U) :
    Coeff T C fun t => L (U t) where
  meas := h.cont.comp_aestronglyMeasurable hU.meas
  bound t ht := h.bound _ (hU.mem t (Ioo_subset_Icc_self ht))

/-- States for a needle variation stay close to the reference state. -/
private theorem ControlOp.perturb (h : ControlOp ι box L c l C) (hU : IsCtrl T box U)
    {w : Fin 3 → ℝ}
    (hw : w ∈ box) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {uf ug : ℝ → H}
    {vf vg : ℝ → V} (hf : Evol ι T uf vf fun t => -L (U t) (vf t))
    (hg : Evol ι T ug vg fun t => -L (spike a b w U t) (vg t)) (h0 : ug 0 = uf 0) {M : ℝ}
    (hM : ∀ t ∈ Icc 0 T, ‖uf t‖ ≤ M) :
    ∀ t ∈ Icc 0 T, ‖ug t - uf t‖ ≤ Real.exp (l * T) * √(c⁻¹ * (C * M) ^ 2) * √(b - a) := by
  intro t ht
  have hn := hU.needle hw a b
  set F : ℝ → V := fun t => L (U t) (vf t) - L (spike a b w U t) (vf t) with hF
  have hFm : MemLp F 2 (volume.restrict (Ioo 0 T)) :=
    ((h.coeff hU).memLp hf.memv).sub ((h.coeff hn).memLp hf.memv)
  have hd := (hg.sub hf).congr (ζ' := fun t => F t - L (spike a b w U t) (vg t - vf t))
    (ae_of_all _ fun t => by simp only [hF, map_sub]; abel)
  have hen := hd.energy_garding h.cpos h.lpos hFm
    (fun s hs => h.garding _ (hn.mem s (Ioo_subset_Icc_self hs))) ht
  rw [h0, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hen
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
  have hint : ∫ τ in Ioo 0 T, ‖F τ‖ ^ 2 ≤ (C * M) ^ 2 * (b - a) := by
    have hi : ∫ τ in Ioo 0 T, (Ioo a b).indicator (fun _ => (C * M) ^ 2) τ =
        (C * M) ^ 2 * (b - a) := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 (Ioo_subset_Ioo ha hb),
        setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul, mul_comm]
    rw [← hi]
    refine integral_mono_ae (integrable_sq hFm)
      ((integrable_const _).indicator measurableSet_Ioo) ?_
    filter_upwards [hf.link, ae_restrict_mem measurableSet_Ioo] with τ h1 h2
    have hτ := Ioo_subset_Icc_self h2
    by_cases hm : τ ∈ Ioo a b
    · rw [indicator_of_mem hm]
      have h3 := h.lower _ (hU.mem τ hτ) _ (hn.mem τ hτ) (vf τ)
      rw [h1] at h3
      exact pow_le_pow_left₀ (norm_nonneg _)
        (h3.trans (mul_le_mul_of_nonneg_left (hM τ hτ) h.Cpos)) 2
    · rw [indicator_of_notMem hm]
      have : spike a b w U τ = U τ := ite_eq_right hm
      simp [hF, this]
  have hc := inv_pos.2 h.cpos
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (sub_nonneg.2 hab), mul_assoc]
  refine hen.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hint hc.le

/-- **Duality.** The cost increment of a needle variation is an integral over the needle. -/
private theorem ControlOp.duality (h : ControlOp ι box L c l C) (hT : 0 ≤ T) (hU : IsCtrl T box U)
    {w : Fin 3 → ℝ} (hw : w ∈ box) {a b : ℝ} {uf ug uq G : ℝ → H}
    {vf vg vq : ℝ → V} (hf : Evol ι T uf vf fun t => -L (U t) (vf t))
    (hg : Evol ι T ug vg fun t => -L (spike a b w U t) (vg t)) (h0 : ug 0 = uf 0)
    (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hq : Evol ι T uq vq fun t => ContinuousLinearMap.adjoint (L (U t)) (vq t) +
      ContinuousLinearMap.adjoint ι (G t)) :
    -⟪uq T, ug T - uf T⟫ + ∫ t in Ioo 0 T, ⟪G t, ug t - uf t⟫ =
      ∫ t in Ioo 0 T, ⟪(L (spike a b w U t) - L (U t)) (vg t), vq t⟫ := by
  have hn := hU.needle hw a b
  have hd := hg.sub hf
  have hibp := hd.ibp hq hT
  rw [h0, sub_self, inner_zero_left, sub_zero, real_inner_comm] at hibp
  have hI1 : Integrable (fun t => ⟪G t, ug t - uf t⟫) (volume.restrict (Ioo 0 T)) := by
    refine (integrable_inner hG (ι.comp_memLp' hd.memv)).congr ?_
    filter_upwards [hd.link] with t ht
    rw [Function.comp_apply, ht]
  have hI2 : Integrable (fun t => ⟪(L (spike a b w U t) - L (U t)) (vg t), vq t⟫)
      (volume.restrict (Ioo 0 T)) := by
    refine integrable_inner (f := fun t => (L (spike a b w U t) - L (U t)) (vg t)) ?_ hq.memv
    simp only [_root_.sub_apply]
    exact ((h.coeff hn).memLp hg.memv).sub ((h.coeff hU).memLp hg.memv)
  rw [hibp, ← sub_eq_zero, neg_add_eq_sub, sub_sub, add_comm (∫ t in Ioo 0 T, (_ + _)),
    ← integral_add hI2, ← integral_sub hI1]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [hd.link] with t ht
    rw [← ht]
    simp only [inner_add_left, inner_sub_left, inner_neg_left, map_sub, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left, _root_.sub_apply, Pi.zero_apply]
    rw [real_inner_comm (vq t) (L (U t) (vg t)), real_inner_comm (vq t) (L (U t) (vf t))]
    ring
  · refine hI2.add ((integrable_inner hd.memz hq.memv).add (integrable_inner hq.memz hd.memv))
  · exact (integrable_inner hd.memz hq.memv).add (integrable_inner hq.memz hd.memv)

end Control

section Minimum

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]
  {ι : V →L[ℝ] H} {T : ℝ} {box : Set (Fin 3 → ℝ)} {L : (Fin 3 → ℝ) → V →L[ℝ] V} {c l C : ℝ}
  {U : ℝ → Fin 3 → ℝ}

/-- One-sided averages of an integrable function converge at almost every time. -/
private theorem ae_tendsto_average {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun h : ℝ => h⁻¹ * ∫ s in Ioo t (t + h), φ s) (𝓝[>] 0) (𝓝 (φ t)) := by
  have hi : Integrable ((Ioo 0 T).indicator φ) := (integrable_indicator_iff measurableSet_Ioo).2 hφ
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable] with t ht hm
  have h := (ht 0).tendsto_slope_zero_right
  rw [indicator_of_mem hm] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.2)] with r hr
  rw [smul_eq_mul, intervalIntegral.integral_interval_sub_left hi.intervalIntegrable
    hi.intervalIntegrable, intervalIntegral.integral_of_le (by linarith [hr.1]),
    integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo hm.1.le (by linarith [hr.2]))]

/-- **Abstract minimum principle.** If no needle variation lowers the cost, then the reference
control minimizes the Hamiltonian increment at almost every time. -/
private theorem ControlOp.minimum (h : ControlOp ι box L c l C) (hT : 0 < T) (hbox : IsCompact box)
    (hU : IsCtrl T box U) {ℓ : (Fin 3 → ℝ) → ℝ} (hℓ : Continuous ℓ) {uf uq G : ℝ → H}
    {vf vq : ℝ → V} (hf : Evol ι T uf vf fun t => -L (U t) (vf t))
    (hG : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hq : Evol ι T uq vq fun t => ContinuousLinearMap.adjoint (L (U t)) (vq t) +
      ContinuousLinearMap.adjoint ι (G t))
    (hcomp : ∀ w ∈ box, ∀ a b, 0 ≤ a → a < b → b ≤ T → ∃ (ug : ℝ → H) (vg : ℝ → V),
      Evol ι T ug vg (fun t => -L (spike a b w U t) (vg t)) ∧ ug 0 = uf 0 ∧
        0 ≤ (∫ t in Ioo 0 T, (ℓ (spike a b w U t) - ℓ (U t))) +
          (-⟪uq T, ug T - uf T⟫ + ∫ t in Ioo 0 T, ⟪G t, ug t - uf t⟫)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w ∈ box,
      0 ≤ ℓ w - ℓ (U t) + ⟪(L w - L (U t)) (vf t), vq t⟫ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.cont
  set K : ℝ := C * (Real.exp (l * T) * √(c⁻¹ * (C * M) ^ 2)) with hK
  set φ : (Fin 3 → ℝ) → ℝ → ℝ := fun w t => ℓ w - ℓ (U t) + ⟪(L w - L (U t)) (vf t), vq t⟫
    with hφ
  have hN : Integrable (fun t => ‖vq t‖) (volume.restrict (Ioo 0 T)) :=
    (hq.memv.integrable one_le_two).norm
  obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn hℓ.continuousOn
  have hℓi : ∀ {W : ℝ → Fin 3 → ℝ}, IsCtrl T box W →
      Integrable (fun t => ℓ (W t)) (volume.restrict (Ioo 0 T)) := fun hW =>
    Integrable.of_bound (hℓ.comp_aestronglyMeasurable hW.meas) B (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hB _ (hW.mem t (Ioo_subset_Icc_self ht)))
  have hφi : ∀ w, Integrable (φ w) (volume.restrict (Ioo 0 T)) := by
    intro w
    refine ((integrable_const _).sub (hℓi hU)).add
      (integrable_inner (f := fun t => (L w - L (U t)) (vf t)) ?_ hq.memv)
    simp only [_root_.sub_apply]
    exact ((L w).comp_memLp' hf.memv).sub ((h.coeff hU).memLp hf.memv)
  -- the integrated inequality on a needle
  have key : ∀ w ∈ box, ∀ a b, 0 ≤ a → a < b → b ≤ T →
      0 ≤ (∫ t in Ioo a b, φ w t) + K * √(b - a) * ∫ t in Ioo a b, ‖vq t‖ := by
    intro w hw a b ha hab hb
    obtain ⟨ug, vg, hg, h0, hpos⟩ := hcomp w hw a b ha hab hb
    have hn := hU.needle hw a b
    have hsub : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha hb
    have hclose := h.perturb hU hw ha hab.le hb hf hg h0 hM
    have hi : Integrable (fun t => ℓ (spike a b w U t) - ℓ (U t)) (volume.restrict (Ioo 0 T)) :=
      (hℓi hn).sub (hℓi hU)
    rw [h.duality hT.le hU hw hf hg h0 hG hq, ← integral_add hi] at hpos
    · have hr : (∫ t in Ioo a b, φ w t) + K * √(b - a) * ∫ t in Ioo a b, ‖vq t‖ =
          ∫ t in Ioo 0 T, (Ioo a b).indicator (fun t => φ w t + K * √(b - a) * ‖vq t‖) t := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub, ← integral_const_mul]
        exact (integral_add ((hφi w).mono_measure (Measure.restrict_mono hsub le_rfl))
          ((hN.mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul _)).symm
      rw [hr]
      refine hpos.trans (integral_mono_ae ?_
        (((hφi w).add (hN.const_mul _)).indicator measurableSet_Ioo) ?_)
      · refine ((hℓi hn).sub (hℓi hU)).add (integrable_inner
          (f := fun t => (L (spike a b w U t) - L (U t)) (vg t)) ?_ hq.memv)
        simp only [_root_.sub_apply]
        exact ((h.coeff hn).memLp hg.memv).sub ((h.coeff hU).memLp hg.memv)
      · filter_upwards [hf.link, hg.link, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
        have ht := Ioo_subset_Icc_self h3
        by_cases hm : t ∈ Ioo a b
        · have e : spike a b w U t = w := ite_eq_left hm
          rw [indicator_of_mem hm, e]
          have h4 := real_inner_le_norm ((L w - L (U t)) (vg t - vf t)) (vq t)
          have h5 := h.lower w hw _ (hU.mem t ht) (vg t - vf t)
          rw [map_sub ι, h1, h2] at h5
          have h6 : ‖(L w - L (U t)) (vg t - vf t)‖ ≤ K * √(b - a) := by
            refine h5.trans ?_
            rw [hK, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hclose t ht) h.Cpos
          have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg (vq t))
          rw [map_sub, inner_sub_left] at h4
          simp only [hφ]
          rw [map_sub] at h7
          linarith
        · have e : spike a b w U t = U t := ite_eq_right hm
          rw [indicator_of_notMem hm, e]
          simp
    · refine integrable_inner (f := fun t => (L (spike a b w U t) - L (U t)) (vg t)) ?_ hq.memv
      simp only [_root_.sub_apply]
      exact ((h.coeff hn).memLp hg.memv).sub ((h.coeff hU).memLp hg.memv)
  -- one control value at a time
  have point : ∀ w ∈ box, ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ φ w t := by
    intro w hw
    filter_upwards [ae_tendsto_average (hφi w), ae_tendsto_average hN,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    have h3 : Tendsto (fun r : ℝ => K * √r) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => K * √r := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := h1.add (h3.mul h2)
    rw [zero_mul, add_zero] at h4
    refine ge_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht.2)] with r hr
    have h5 := key w hw t (t + r) ht.1.le (by linarith [hr.1]) (by linarith [hr.2])
    rw [add_sub_cancel_left] at h5
    have h6 := mul_nonneg (inv_pos.2 hr.1).le h5
    linarith
  obtain ⟨D, hDs, hDc, hDd⟩ := hbox.isSeparable.exists_countable_dense_subset
  filter_upwards [(ae_ball_iff hDc).2 fun w hw => point w (hDs hw)] with t ht w hw
  have hcl : IsClosed {w | 0 ≤ φ w t} := by
    refine isClosed_le continuous_const ?_
    have h1 : Continuous fun w => (L w - L (U t)) (vf t) :=
      (h.cont.sub continuous_const).clm_apply continuous_const
    exact (hℓ.sub continuous_const).add (h1.inner continuous_const)
  exact closure_minimal (show D ⊆ {w | 0 ≤ φ w t} from ht) hcl (hDd hw)

end Minimum

private lemma mixedDeriv_single {n : ℕ} (j : Fin n) (φ : E n → ℝ) :
    mixedDeriv (Pi.single j 1) φ = partialDeriv j φ := by
  have key : ∀ l : List (Fin n), l.Nodup →
      l.foldr (fun i ψ => (partialDeriv i)^[(Pi.single j 1 : Fin n → ℕ) i] ψ) φ =
        if j ∈ l then partialDeriv j φ else φ := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, ih hl.2]
      rcases eq_or_ne a j with rfl | hne
      · simp [hl.1]
      · simp [hne.symm]
  rw [mixedDeriv, key _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange j)]

private lemma partialDeriv_mul {n : ℕ} {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin n) (x : E n) :
    partialDeriv j (fun y => f y * g y) x =
      f x * partialDeriv j g x + partialDeriv j f x * g x := by
  have h1 := (hf.differentiable (by norm_num)) x
  have h2 := (hg.differentiable (by norm_num)) x
  simp only [partialDeriv]
  rw [fderiv_fun_mul h1 h2]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma continuous_partialDeriv {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    Continuous (partialDeriv j f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Correlations of square integrable functions are continuous. -/
private lemma continuous_correlation_sub {n : ℕ} {f g : E n → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Continuous fun v : E n => ∫ x, f x * g (x - v) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hc : Continuous fun y : E n => DomAddAct.mk (-y) +ᵥ hg.toLp g :=
    (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  convert hc.inner (𝕜 := ℝ) (continuous_const (y := hf.toLp f)) using 1
  funext v
  rw [L2.inner_def, DomAddAct.mk_vadd_toLp]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (hg.comp_measurePreserving
    (measurePreserving_add_left volume (-v))).coeFn_toLp] with x h1 h2
  rw [h1]
  simp only [vadd_eq_add]
  rw [show (MemLp.toLp (fun x => g (-v + x)) _ : E n → ℝ) x = g (-v + x) from h2]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [neg_add_eq_sub]
/-- Interior charts: every point `x₀ ∈ closure Ω` has a closed ball whose intersection with
`closure Ω` can be shifted into `Ω`. -/
private lemma exists_inward_shift {n : ℕ} {Ω : Set (E n)} (hΩ : IsBoundedLipschitzDomain Ω)
    {x₀ : E n}
    (hx₀ : x₀ ∈ closure Ω) : ∃ r > 0, ∃ ν : E n, ∃ c > 0, ∃ s₀ > 0, ∀ s ∈ Ioo 0 s₀,
      ∀ y ∈ closure Ω ∩ Metric.closedBall x₀ r, ∀ z : E n, ‖z‖ ≤ c * s → y + s • ν + z ∈ Ω := by
  obtain ⟨hΩo, -, hchart⟩ := hΩ
  by_cases hin : x₀ ∈ Ω
  · obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩo x₀ hin
    refine ⟨R / 2, half_pos hR, 0, 1, one_pos, R / 2, half_pos hR, ?_⟩
    intro s hs y hy z hz
    apply hball
    have h1 : dist y x₀ ≤ R / 2 := hy.2
    rw [dist_eq_norm] at h1
    rw [smul_zero, add_zero, Metric.mem_ball, dist_eq_norm]
    calc ‖y + z - x₀‖ = ‖(y - x₀) + z‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖z‖ := norm_add_le _ _
      _ < R := by linarith [hs.2]
  · have hfr : x₀ ∈ frontier Ω := by
      rw [frontier, hΩo.interior_eq]
      exact ⟨hx₀, hin⟩
    obtain ⟨r, hr, ν, hν, K, γ, hγ, hγν, hset⟩ := hchart x₀ hfr
    have hK : (0 : ℝ) < 2 * (1 + K) := by positivity
    refine ⟨r / 4, by positivity, ν, 1 / (2 * (1 + K)), by positivity, r / 4, by positivity, ?_⟩
    intro s hs y hy z hz
    have hs0 : 0 < s := hs.1
    have hz' : (1 + K) * ‖z‖ ≤ s / 2 := by
      calc (1 + K) * ‖z‖ ≤ (1 + K) * (1 / (2 * (1 + K)) * s) := by gcongr
        _ = s / 2 := by field_simp
    have hzs : ‖z‖ ≤ s / 2 := by
      have : (0 : ℝ) ≤ K * ‖z‖ := by positivity
      linarith
    have h1 : dist y x₀ ≤ r / 4 := hy.2
    have hyball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball]; linarith
    -- closure points satisfy the weak graph inequality
    have hyle : γ y ≤ ⟪y, ν⟫ := by
      have hcl : y ∈ closure (Ω ∩ Metric.ball x₀ r) :=
        Metric.isOpen_ball.closure_inter ⟨hy.1, hyball⟩
      have hclosed : IsClosed {y : E n | γ y ≤ ⟪y, ν⟫} :=
        isClosed_le hγ.continuous (continuous_id.inner continuous_const)
      refine hclosed.closure_subset_iff.2 ?_ hcl
      intro v hv
      rw [hset] at hv
      exact hv.2.le
    have hmem : y + s • ν + z ∈ Ω ∩ Metric.ball x₀ r := by
      rw [hset]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        rw [dist_eq_norm] at h1
        calc ‖y + s • ν + z - x₀‖ = ‖(y - x₀) + s • ν + z‖ := by congr 1; abel
          _ ≤ ‖y - x₀‖ + ‖s • ν‖ + ‖z‖ := norm_add₃_le
          _ < r := by
            rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
            linarith [hs.2]
      · have h2 : γ (y + s • ν + z) ≤ γ y + K * ‖z‖ := by
          have h3 := hγ.dist_le_mul (y + s • ν + z) (y + s • ν)
          rw [hγν y s, Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h3
          linarith [(abs_le.1 h3).2]
        have h4 : ⟪y + s • ν + z, ν⟫ = ⟪y, ν⟫ + s + ⟪z, ν⟫ := by
          rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            hν]
          ring
        have h5 : -‖z‖ ≤ ⟪z, ν⟫ := by
          have := abs_real_inner_le_norm z ν
          rw [hν, mul_one] at this
          exact (abs_le.1 this).1
        change γ (y + s • ν + z) < ⟪y + s • ν + z, ν⟫
        rw [h4]
        nlinarith
    exact hmem.1
/-- Pairing with a shifted mollification is an average of correlations. -/
private lemma integral_mul_mollify {n : ℕ} {f g ρ : E n → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (a : E n) :
    ∫ x, f x * (∫ y, g y * ρ (x - a - y)) = ∫ z, ρ z * ∫ x, f x * g (x - (a + z)) := by
  have hshift : ∀ v : E n, MemLp (fun x => g (x - v)) 2 volume := fun v =>
    hg.comp_measurePreserving (measurePreserving_sub_right volume v)
  have hint : Integrable (Function.uncurry fun x z : E n => f x * (g (x - (a + z)) * ρ z))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun x z : E n =>
        f x * (g (x - (a + z)) * ρ z)) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : E n × E n => g (p.1 - (a + p.2)))
          (volume.prod volume) := by
        have h2 := (hshift a).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure (E n)) volume)
        refine h2.congr (ae_of_all _ fun p => ?_)
        simp only [Function.comp_apply]
        congr 1
        abel
      exact hf.aestronglyMeasurable.comp_fst.mul
        (h1.mul (hρ.comp continuous_snd).aestronglyMeasurable)
    rw [integrable_prod_iff' hm]
    refine ⟨ae_of_all _ fun z => ?_, ?_⟩
    · refine ((hf.integrable_mul (hshift (a + z))).mul_const (ρ z)).congr (ae_of_all _ fun x => ?_)
      simp only [Function.uncurry, Pi.mul_apply]
      ring
    · have hc : Continuous fun z => ‖ρ z‖ * ∫ x, ‖f x‖ * ‖g (x - (a + z))‖ :=
        hρ.norm.mul ((continuous_correlation_sub hf.norm hg.norm).comp
          (continuous_const.add continuous_id))
      have hcs : HasCompactSupport fun z => ‖ρ z‖ * ∫ x, ‖f x‖ * ‖g (x - (a + z))‖ :=
        hρc.norm.mul_right
      refine (hc.integrable_of_hasCompactSupport hcs).congr (ae_of_all _ fun z => ?_)
      simp only [Function.uncurry]
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [norm_mul, norm_mul]
      ring
  calc ∫ x, f x * (∫ y, g y * ρ (x - a - y))
      = ∫ x, ∫ z, f x * (g (x - (a + z)) * ρ z) := by
        congr 1
        funext x
        rw [integral_const_mul, ← integral_sub_left_eq_self _ volume (x - a)]
        congr 2
        funext z
        rw [sub_sub_cancel, sub_sub]
    _ = ∫ z, ∫ x, f x * (g (x - (a + z)) * ρ z) := integral_integral_swap hint
    _ = _ := by
        congr 1
        funext z
        rw [← integral_const_mul]
        congr 1
        funext x
        ring

/-- A shifted mollification of a compactly supported function is a test function. -/
private lemma mollify_test {n : ℕ} {Ω A : Set (E n)} (hA : IsCompact A) {a : E n} {r : ℝ}
    (hsh : ∀ y ∈ A, ∀ z : E n, ‖z‖ ≤ r → y + a + z ∈ Ω) {g ρ : E n → ℝ}
    (hg : MemLp g 2 volume) (hgA : ∀ x ∉ A, g x = 0) (hρ : ContDiff ℝ ∞ ρ)
    (hρs : ∀ z : E n, r < ‖z‖ → ρ z = 0) :
    IsTestFunctionOn Ω (fun x => ∫ y, g y * ρ (x - a - y)) ∧
      ∀ j x, partialDeriv j (fun x => ∫ y, g y * ρ (x - a - y)) x =
        ∫ y, g y * partialDeriv j ρ (x - a - y) := by
  have hρc : HasCompactSupport ρ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E n) r) fun z hz => hρs z ?_
    simpa using hz
  have hloc : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hconv : (fun x => ∫ y, g y * ρ (x - a - y)) =
      fun x => (convolution g ρ (ContinuousLinearMap.mul ℝ ℝ) volume) (x - a) := by
    funext x
    simp [convolution_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hconv]
    exact (hρc.contDiff_convolution_right _ hloc hρ).comp (contDiff_id.sub contDiff_const)
  · set B : Set (E n) := (fun p : E n × E n => p.1 + a + p.2) '' (A ×ˢ Metric.closedBall 0 r)
      with hB
    have hBc : IsCompact B := (hA.prod (isCompact_closedBall 0 r)).image (by fun_prop)
    have hBΩ : B ⊆ Ω := by
      rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      exact hsh y hy z (by simpa using hz)
    have hzero : ∀ x ∉ B, (∫ y, g y * ρ (x - a - y)) = 0 := by
      intro x hx
      rw [← integral_zero (E n) ℝ (μ := volume)]
      congr 1
      funext y
      by_cases hy : y ∈ A
      · rw [hρs, mul_zero]
        by_contra hcon
        exact hx ⟨(y, x - a - y), ⟨hy, by simpa using not_lt.1 hcon⟩, by
          change y + a + (x - a - y) = x
          abel⟩
      · rw [hgA y hy, zero_mul]
    exact ⟨HasCompactSupport.intro hBc hzero, (closure_minimal (fun x hx => by
      by_contra hcon
      exact hx (hzero x hcon)) hBc.isClosed).trans hBΩ⟩
  · intro j x
    rw [hconv]
    have h1 := hρc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hloc
      (hρ.of_le (by norm_num)) (x - a)
    have h2 := HasFDerivAt.comp (g := convolution g ρ (ContinuousLinearMap.mul ℝ ℝ) volume)
      (f := fun x : E n => x - a) x h1 ((hasFDerivAt_id x).sub_const a)
    have h3 : fderiv ℝ (fun x => (convolution g ρ (ContinuousLinearMap.mul ℝ ℝ) volume)
        (x - a)) x = _ := h2.fderiv
    rw [partialDeriv, h3, ContinuousLinearMap.comp_id]
    rw [convolution_precompR_apply _ hloc (hρc.fderiv ℝ) (hρ.continuous_fderiv (by norm_num))]
    simp [convolution_def, partialDeriv]

/-- Reflected and shifted mollifiers are test functions. -/
private lemma reflect_test {n : ℕ} {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (b : E n) : IsTestFunctionOn univ (fun y => ρ (b - y)) ∧
      ∀ j y, partialDeriv j (fun y => ρ (b - y)) y = -partialDeriv j ρ (b - y) := by
  refine ⟨⟨hρ.comp (contDiff_const.sub contDiff_id), ?_, subset_univ _⟩, fun j y => ?_⟩
  · exact hρc.comp_homeomorph (Homeomorph.subLeft b)
  · have h1 : HasFDerivAt (fun y => ρ (b - y)) ((fderiv ℝ ρ (b - y)).comp
        (-(ContinuousLinearMap.id ℝ (E n)))) y :=
      ((hρ.differentiable (by norm_num)) (b - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub b)
    rw [partialDeriv, h1.fderiv]
    simp [partialDeriv]
/-- Local duality: if `(η₀, η)` supported in a chart satisfies `∫ (η₀ ψ + η · ∇ψ) = 0` for all
smooth tests `ψ`, the same identity extends to weakly differentiable `u ∈ H¹(Ω)`. -/
private lemma local_dual {n : ℕ} {Ω A : Set (E n)} (hΩo : IsOpen Ω) {u : E n → ℝ}
    {D : Fin n → E n → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ j, MemLp (D j) 2 (volume.restrict Ω))
    (hw : ∀ j, IsWeakDerivOn Ω (Pi.single j 1) u (D j)) (hA : IsCompact A) {ν : E n} {c s₀ : ℝ}
    (hc : 0 < c) (hs₀ : 0 < s₀)
    (hsh : ∀ s ∈ Ioo 0 s₀, ∀ y ∈ A, ∀ z : E n, ‖z‖ ≤ c * s → y + s • ν + z ∈ Ω)
    {η₀ : E n → ℝ} {η : Fin n → E n → ℝ} (hη₀ : MemLp η₀ 2 volume)
    (hη : ∀ j, MemLp (η j) 2 volume) (h0 : ∀ x ∉ A, η₀ x = 0) (h1 : ∀ j, ∀ x ∉ A, η j x = 0)
    (hid : ∀ ψ : E n → ℝ, IsTestFunctionOn univ ψ →
      ∫ x, (η₀ x * ψ x + ∑ j, η j x * partialDeriv j ψ x) = 0) :
    (∫ x in Ω, u x * η₀ x) + ∑ j, ∫ x in Ω, D j x * η j x = 0 := by
  have hΩm := hΩo.measurableSet
  have hu' : MemLp (Ω.indicator u) 2 volume :=
      (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 hu
  have hD' : ∀ j, MemLp (Ω.indicator (D j)) 2 volume := fun j =>
    (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 (hD j)
  have hind : ∀ f g : E n → ℝ, ∫ x, Ω.indicator f x * g x = ∫ x in Ω, f x * g x := by
    intro f g
    rw [← integral_indicator hΩm]
    congr 1
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  set C : E n → ℝ := fun v => (∫ x, Ω.indicator u x * η₀ (x - v)) +
    ∑ j, ∫ x, Ω.indicator (D j) x * η j (x - v) with hC
  have hCc : Continuous C := (continuous_correlation_sub hu' hη₀).add
    (continuous_finsetSum _ fun j _ => continuous_correlation_sub (hD' j) (hη j))
  have hC0 : C 0 = (∫ x in Ω, u x * η₀ x) + ∑ j, ∫ x in Ω, D j x * η j x := by
    simp only [hC, sub_zero, hind]
  rw [← hC0]
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hCc 0 ε hε
  obtain ⟨s, hs, hsδ⟩ : ∃ s ∈ Ioo 0 s₀, s * (‖ν‖ + c) < δ := by
    have hpos : 0 < ‖ν‖ + c := by positivity
    refine ⟨min (s₀ / 2) (δ / (2 * (‖ν‖ + c))), ⟨by positivity,
      (min_le_left _ _).trans_lt (half_lt_self hs₀)⟩, ?_⟩
    calc min (s₀ / 2) (δ / (2 * (‖ν‖ + c))) * (‖ν‖ + c)
        ≤ δ / (2 * (‖ν‖ + c)) * (‖ν‖ + c) := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hcs : 0 < c * s := mul_pos hc hs.1
  let φ : ContDiffBump (0 : E n) := ⟨c * s / 2, c * s, half_pos hcs, half_lt_self hcs⟩
  set ρ : E n → ℝ := φ.normed volume with hρdef
  have hρ : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρi : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hρs : ∀ z : E n, c * s < ‖z‖ → ρ z = 0 := by
    intro z hz
    by_contra hcon
    have : z ∈ Function.support ρ := hcon
    rw [hρdef, φ.support_normed_eq, mem_ball_zero_iff] at this
    exact absurd this (not_lt.2 hz.le)
  have hpc : ∀ j, Continuous (partialDeriv j ρ) := fun j => continuous_partialDeriv hρ j
  obtain ⟨hz0, -⟩ := mollify_test hA (hsh s hs) hη₀ h0 hρ hρs
  have hz1 := fun j => mollify_test hA (hsh s hs) (hη j) (h1 j) hρ hρs
  -- the divergence of the mollified field is the mollified divergence
  have hdiv : ∀ x, (∫ y, η₀ y * ρ (x - s • ν - y)) =
      ∑ j, partialDeriv j (fun x => ∫ y, η j y * ρ (x - s • ν - y)) x := by
    intro x
    obtain ⟨ht, htd⟩ := reflect_test hρ hρc (x - s • ν)
    have hmul : ∀ {g k : E n → ℝ}, MemLp g 2 volume → Continuous k → HasCompactSupport k →
        Integrable (fun y => g y * k y) volume := fun hg hk hkc =>
      MemLp.integrable_mul (p := 2) (q := 2) hg (hk.memLp_of_hasCompactSupport hkc)
    have e1 := hid _ ht
    rw [integral_add (hmul hη₀ ht.1.continuous ht.2.1)
      (integrable_finsetSum _ fun j _ => hmul (hη j) (continuous_partialDeriv ht.1 j)
        (ht.2.1.fderiv_apply ℝ _)),
      integral_finsetSum _ fun j _ => hmul (hη j) (continuous_partialDeriv ht.1 j)
        (ht.2.1.fderiv_apply ℝ _)] at e1
    simp only [htd, mul_neg, integral_neg, Finset.sum_neg_distrib] at e1
    simp only [fun j => (hz1 j).2 j x]
    linarith
  have hzero : ∫ z, ρ z * C (s • ν + z) = 0 := by
    have hci : ∀ {f g : E n → ℝ}, MemLp f 2 volume → MemLp g 2 volume →
        Integrable (fun z => ρ z * ∫ x, f x * g (x - (s • ν + z))) volume := fun hf hg =>
      (hρ.continuous.mul ((continuous_correlation_sub hf hg).comp
        (continuous_const.add continuous_id))).integrable_of_hasCompactSupport hρc.mul_right
    have e1 : ∫ z, ρ z * C (s • ν + z) =
        (∫ x in Ω, u x * ∫ y, η₀ y * ρ (x - s • ν - y)) +
          ∑ j, ∫ x in Ω, D j x * ∫ y, η j y * ρ (x - s • ν - y) := by
      simp only [hC, mul_add, Finset.mul_sum]
      rw [integral_add (hci hu' hη₀) (integrable_finsetSum _ fun j _ => hci (hD' j) (hη j)),
        integral_finsetSum _ fun j _ => hci (hD' j) (hη j),
        ← integral_mul_mollify hu' hη₀ hρ.continuous hρc, hind]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_mul_mollify (hD' j) (hη j) hρ.continuous hρc, hind]
    rw [e1]
    simp only [hdiv, Finset.mul_sum]
    rw [integral_finsetSum]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := (hw j).2.2 _ (hz1 j).1
      rw [mixedDeriv_single] at this
      rw [this]
      simp
    · intro j _
      exact MemLp.integrable_mul (p := 2) (q := 2) hu
        (((continuous_partialDeriv (hz1 j).1.1 j).memLp_of_hasCompactSupport
        ((hz1 j).1.2.1.fderiv_apply ℝ _)).restrict Ω)
  have hone : ∫ z, ρ z = 1 := φ.integral_normed
  have hcC : Integrable (fun z => ρ z * C (s • ν + z)) volume :=
    (hρ.continuous.mul
      (hCc.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
      hρc.mul_right
  have e2 : C 0 = ∫ z, ρ z * (C 0 - C (s • ν + z)) := by
    simp only [mul_sub]
    rw [integral_sub (hρi.mul_const _) hcC, hzero, integral_mul_const, hone]
    ring
  rw [e2, ← Real.norm_eq_abs]
  calc ‖∫ z, ρ z * (C 0 - C (s • ν + z))‖ ≤ ∫ z, ρ z * ε := by
        refine norm_integral_le_of_norm_le (hρi.mul_const ε) (ae_of_all _ fun z => ?_)
        rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed z)]
        by_cases hz : c * s < ‖z‖
        · have hz0 : φ.normed volume z = 0 := hρs z hz
          simp [hρdef, hz0]
        · refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed z)
          rw [← dist_eq_norm, dist_comm]
          refine (hd _ ?_).le
          rw [dist_zero_right]
          calc ‖s • ν + z‖ ≤ ‖s • ν‖ + ‖z‖ := norm_add_le _ _
            _ ≤ s * ‖ν‖ + c * s := by
              rw [norm_smul, Real.norm_of_nonneg hs.1.le]
              linarith [not_lt.1 hz]
            _ < δ := by linarith
    _ = ε := by rw [integral_mul_const, hone, one_mul]
private lemma memLp_mul_continuous {n : ℕ} {Ω : Set (E n)} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {k f : E n → ℝ} (hk : Continuous k)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x => k x * f x) 2 (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hk.continuousOn
  refine hf.of_le_mul (c := C) (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩm] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)

private lemma isTestFunctionOn_mul {n : ℕ} {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : IsTestFunctionOn univ g) : IsTestFunctionOn univ (fun x => f x * g x) :=
  ⟨hf.mul hg.1, hg.2.1.mul_left, subset_univ _⟩

/-- Duality on a bounded Lipschitz domain: if `(η₀, η)` satisfies `∫ (η₀ ψ + η · ∇ψ) = 0` for
all smooth tests `ψ`, the same identity extends to weakly differentiable `u ∈ H¹(Ω)`. -/
private lemma weak_dual {n : ℕ} {Ω : Set (E n)} (hΩ : IsBoundedLipschitzDomain Ω) {u : E n → ℝ}
    {D : Fin n → E n → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ j, MemLp (D j) 2 (volume.restrict Ω))
    (hw : ∀ j, IsWeakDerivOn Ω (Pi.single j 1) u (D j)) {η₀ : E n → ℝ} {η : Fin n → E n → ℝ}
    (hη₀ : MemLp η₀ 2 (volume.restrict Ω)) (hη : ∀ j, MemLp (η j) 2 (volume.restrict Ω))
    (hid : ∀ ψ : E n → ℝ, IsTestFunctionOn univ ψ →
      ∫ x in Ω, (η₀ x * ψ x + ∑ j, η j x * partialDeriv j ψ x) = 0) :
    (∫ x in Ω, u x * η₀ x) + ∑ j, ∫ x in Ω, D j x * η j x = 0 := by
  have hΩm : MeasurableSet Ω := hΩ.1.measurableSet
  have hcpt : IsCompact (closure Ω) := hΩ.2.1.isCompact_closure
  choose! r hr ν c hc s₀ hs₀ hsh using fun x (hx : x ∈ closure Ω) => exists_inward_shift hΩ hx
  obtain ⟨t, htΩ, htcov⟩ := hcpt.elim_nhds_subcover (fun x => Metric.ball x (r x / 2))
    fun x hx => Metric.ball_mem_nhds x (half_pos (hr x hx))
  -- induction on the balls where the field may be nonzero
  have key : ∀ s : Finset (E n), (∀ x ∈ s, x ∈ closure Ω) →
      ∀ (η₀ : E n → ℝ) (η : Fin n → E n → ℝ), MemLp η₀ 2 (volume.restrict Ω) →
      (∀ j, MemLp (η j) 2 (volume.restrict Ω)) →
      (∀ ψ : E n → ℝ, IsTestFunctionOn univ ψ →
        ∫ x in Ω, (η₀ x * ψ x + ∑ j, η j x * partialDeriv j ψ x) = 0) →
      (∀ x ∈ Ω, (∀ a ∈ s, x ∉ Metric.ball a (r a / 2)) → η₀ x = 0 ∧ ∀ j, η j x = 0) →
      (∫ x in Ω, u x * η₀ x) + ∑ j, ∫ x in Ω, D j x * η j x = 0 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ η₀ η _ _ _ hz
      have h0 : ∫ x in Ω, u x * η₀ x = 0 := by
        rw [setIntegral_congr_fun hΩm (g := fun _ => (0 : ℝ)) fun x hx => by
          simp [(hz x hx (by simp)).1]]
        simp
      have h1 : ∀ j, ∫ x in Ω, D j x * η j x = 0 := fun j => by
        rw [setIntegral_congr_fun hΩm (g := fun _ => (0 : ℝ)) fun x hx => by
          simp [(hz x hx (by simp)).2 j]]
        simp
      simp [h0, h1]
    | insert a s _ ih =>
      intro hs η₀ η hη₀ hη hid hz
      have ha : a ∈ closure Ω := hs a (Finset.mem_insert_self a s)
      let χ : ContDiffBump a := ⟨r a / 2, r a, half_pos (hr a ha), half_lt_self (hr a ha)⟩
      have hχ : ContDiff ℝ ∞ (χ : E n → ℝ) := χ.contDiff
      -- multiplication of the field by a smooth function keeps the identity
      have hloc : ∀ g : E n → ℝ, ContDiff ℝ ∞ g →
          MemLp (fun x => g x * η₀ x + ∑ j, partialDeriv j g x * η j x) 2 (volume.restrict Ω) ∧
          (∀ j, MemLp (fun x => g x * η j x) 2 (volume.restrict Ω)) ∧
          ∀ ψ : E n → ℝ, IsTestFunctionOn univ ψ →
            ∫ x in Ω, ((g x * η₀ x + ∑ j, partialDeriv j g x * η j x) * ψ x +
              ∑ j, (g x * η j x) * partialDeriv j ψ x) = 0 := by
        intro g hg
        refine ⟨(memLp_mul_continuous hΩ.2.1 hΩm hg.continuous hη₀).add
          (memLp_finsetSum _ fun j _ => memLp_mul_continuous hΩ.2.1 hΩm
            (continuous_partialDeriv hg j) (hη j)),
          fun j => memLp_mul_continuous hΩ.2.1 hΩm hg.continuous (hη j), fun ψ hψ => ?_⟩
        rw [← hid _ (isTestFunctionOn_mul hg hψ)]
        congr 1
        funext x
        simp only [partialDeriv_mul hg hψ.1, mul_add, Finset.sum_add_distrib, add_mul,
          Finset.sum_mul]
        have e1 : ∑ j, partialDeriv j g x * η j x * ψ x =
            ∑ j, η j x * (partialDeriv j g x * ψ x) :=
          Finset.sum_congr rfl fun j _ => by ring
        have e2 : ∑ j, g x * η j x * partialDeriv j ψ x =
            ∑ j, η j x * (g x * partialDeriv j ψ x) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [e1, e2]
        ring
      obtain ⟨a1, a2, a3⟩ := hloc χ hχ
      obtain ⟨b1, b2, b3⟩ := hloc (fun x => 1 - χ x) (contDiff_const.sub hχ)
      have hpd : ∀ j x, partialDeriv j (fun x => 1 - χ x) x = -partialDeriv j χ x := by
        intro j x
        rw [partialDeriv, fderiv_const_sub]
        simp [partialDeriv]
      -- the part inside the chart
      have hin : (∫ x in Ω, u x * (χ x * η₀ x + ∑ j, partialDeriv j χ x * η j x)) +
          ∑ j, ∫ x in Ω, D j x * (χ x * η j x) = 0 := by
        have hoff : ∀ x ∉ closure Ω ∩ Metric.closedBall a (r a), x ∈ Ω →
            χ x = 0 ∧ ∀ j, partialDeriv j χ x = 0 := by
          intro x hx hxΩ
          have hx' : x ∉ tsupport χ := by
            rw [χ.tsupport_eq]
            exact fun h => hx ⟨subset_closure hxΩ, h⟩
          refine ⟨image_eq_zero_of_notMem_tsupport hx', fun j => ?_⟩
          rw [partialDeriv, image_eq_zero_of_notMem_tsupport
            (fun h => hx' (tsupport_fderiv_subset ℝ h))]
          rfl
        have := local_dual (A := closure Ω ∩ Metric.closedBall a (r a)) hΩ.1 hu hD hw
          (hcpt.inter_right Metric.isClosed_closedBall) (hc a ha) (hs₀ a ha) (hsh a ha)
          (η₀ := Ω.indicator fun x => χ x * η₀ x + ∑ j, partialDeriv j χ x * η j x)
          (η := fun j => Ω.indicator fun x => χ x * η j x)
          ((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 a1)
          (fun j => (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 (a2 j))
          (fun x hx => by
            by_cases hxΩ : x ∈ Ω
            · obtain ⟨h1, h2⟩ := hoff x hx hxΩ
              simp [hxΩ, h1, h2]
            · simp [hxΩ])
          (fun j x hx => by
            by_cases hxΩ : x ∈ Ω
            · simp [hxΩ, (hoff x hx hxΩ).1]
            · simp [hxΩ])
          (fun ψ hψ => by
            rw [← a3 ψ hψ, ← integral_indicator hΩm]
            congr 1
            funext x
            by_cases hxΩ : x ∈ Ω <;> simp [hxΩ])
        rw [← this]
        congr 1
        · exact setIntegral_congr_fun hΩm fun x hx => by simp [hx]
        · exact Finset.sum_congr rfl fun j _ =>
            setIntegral_congr_fun hΩm fun x hx => by simp [hx]
      -- the remaining part vanishes near the chart
      have hout := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) _ _ b1 b2 b3 (by
        intro x hx hxs
        by_cases hxa : x ∈ Metric.ball a (r a / 2)
        · have hev : (fun x => 1 - χ x) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hxa] with y hy
            rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), sub_self]
          have h1 : (1 : ℝ) - χ x = 0 := hev.eq_of_nhds
          have h2 : ∀ j, partialDeriv j (fun x => 1 - χ x) x = 0 := fun j => by
            rw [partialDeriv, hev.fderiv_eq]
            simp
          simp [h1, h2]
        · obtain ⟨h1, h2⟩ := hz x hx fun b hb => by
            rcases Finset.mem_insert.1 hb with rfl | hb
            exacts [hxa, hxs b hb]
          simp [h1, h2])
      have hmul : ∀ {f g : E n → ℝ}, MemLp f 2 (volume.restrict Ω) →
          MemLp g 2 (volume.restrict Ω) → Integrable (fun x => f x * g x) (volume.restrict Ω) :=
        fun hf hg => MemLp.integrable_mul (p := 2) (q := 2) hf hg
      calc (∫ x in Ω, u x * η₀ x) + ∑ j, ∫ x in Ω, D j x * η j x
          = ((∫ x in Ω, u x * (χ x * η₀ x + ∑ j, partialDeriv j χ x * η j x)) +
              ∑ j, ∫ x in Ω, D j x * (χ x * η j x)) +
            ((∫ x in Ω, u x * ((1 - χ x) * η₀ x +
                ∑ j, partialDeriv j (fun x => 1 - χ x) x * η j x)) +
              ∑ j, ∫ x in Ω, D j x * ((1 - χ x) * η j x)) := by
            rw [add_add_add_comm, ← integral_add (hmul hu a1) (hmul hu b1),
              ← Finset.sum_add_distrib]
            congr 1
            · congr 1
              funext x
              simp only [hpd, neg_mul, Finset.sum_neg_distrib]
              ring
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [← integral_add (hmul (hD j) (a2 j)) (hmul (hD j) (b2 j))]
              congr 1
              funext x
              ring
        _ = 0 := by rw [hin, hout, add_zero]
  refine key t htΩ η₀ η hη₀ hη hid fun x hx hxt => ?_
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (htcov (subset_closure hx))
  exact absurd hxa (hxt a ha)
/-- The first-order jet `(ψ, ∂₀ψ, ∂₁ψ)` of a function on the plane. -/
private noncomputable def jet (ψ : E 2 → ℝ) (x : E 2) : E 3 :=
  !₂[ψ x, partialDeriv 0 ψ x, partialDeriv 1 ψ x]

/-- The closed span of the jets of test functions in `L²(μ; ℝ³)`. -/
private noncomputable def jetSpace (μ : Measure (E 2)) : Submodule ℝ (Lp (E 3) 2 μ) :=
  (Submodule.span ℝ {v : Lp (E 3) 2 μ |
    ∃ ψ, IsTestFunctionOn univ ψ ∧ v =ᵐ[μ] jet ψ}).topologicalClosure

private lemma continuous_jet {ψ : E 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) : Continuous (jet ψ) := by
  have h0 := continuous_partialDeriv hψ 0
  have h1 := continuous_partialDeriv hψ 1
  have h2 := hψ.continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [h2, h0, h1]

private lemma memLp_continuous_restrict {n : ℕ} {V : Type*} [NormedAddCommGroup V] {Ω : Set (E n)}
    (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) {f : E n → V} (hf : Continuous f)
    [SecondCountableTopology V] : MemLp f 2 (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hΩm] with x hx
  exact hC x (subset_closure hx)

/-- The jet of a weakly differentiable function lies in the closed span of smooth jets. -/
private lemma mem_jetSpace_of_isWeakDerivOn {Ω : Set (E 2)} (hΩ : IsBoundedLipschitzDomain Ω)
    {u : E 2 → ℝ} {D : Fin 2 → E 2 → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ j, MemLp (D j) 2 (volume.restrict Ω))
    (hw : ∀ j, IsWeakDerivOn Ω (Pi.single j 1) u (D j)) {v : Lp (E 3) 2 (volume.restrict Ω)}
    (hv : v =ᵐ[volume.restrict Ω] fun x => !₂[u x, D 0 x, D 1 x]) :
    v ∈ jetSpace (volume.restrict Ω) := by
  set μ := volume.restrict Ω with hμ
  have hclosed : IsClosed (jetSpace μ : Set (Lp (E 3) 2 μ)) :=
    Submodule.isClosed_topologicalClosure _
  have instLocalAuto2 : CompleteSpace (jetSpace μ) := hclosed.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal (jetSpace μ), Submodule.mem_orthogonal]
  intro η hη
  rw [Submodule.mem_orthogonal] at hη
  have hcomp : ∀ i, MemLp (fun x => η x i) 2 μ := fun i => (Lp.memLp η).eval_piLp i
  have hmul : ∀ {f g : E 2 → ℝ}, MemLp f 2 μ → MemLp g 2 μ → Integrable (fun x => f x * g x) μ :=
    fun hf hg => MemLp.integrable_mul (p := 2) (q := 2) hf hg
  have hid : ∀ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ →
      ∫ x in Ω, (η x 0 * ψ x + ∑ j : Fin 2, η x (Fin.succ j) * partialDeriv j ψ x) = 0 := by
    intro ψ hψ
    have hjm : MemLp (jet ψ) 2 μ :=
      memLp_continuous_restrict hΩ.2.1 hΩ.1.measurableSet (continuous_jet hψ.1)
    have h1 := hη (hjm.toLp (jet ψ)) (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ψ, hψ, hjm.coeFn_toLp⟩))
    rw [L2.inner_def] at h1
    rw [← h1]
    apply integral_congr_ae
    filter_upwards [hjm.coeFn_toLp] with x hx
    rw [hx, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [jet, add_assoc]
  have hdual := weak_dual hΩ hu hD hw (hcomp 0) (fun j => hcomp (Fin.succ j)) hid
  have hI : Integrable (fun x => D 0 x * η x (Fin.succ 0) + D 1 x * η x (Fin.succ 1)) μ :=
    (hmul (hD 0) (hcomp _)).add (hmul (hD 1) (hcomp _))
  rw [L2.inner_def, ← hdual, Fin.sum_univ_two, ← integral_add (hmul (hD 0) (hcomp _))
    (hmul (hD 1) (hcomp _)), ← integral_add (hmul hu (hcomp 0)) hI]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx, PiLp.inner_apply, Fin.sum_univ_three]
  simp [add_assoc]

/-- On a bounded set, the jet of any smooth function lies in the closed span of test jets. -/
private lemma mem_jetSpace_of_contDiff {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {ψ : E 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {v : Lp (E 3) 2 (volume.restrict Ω)} (hv : v =ᵐ[volume.restrict Ω] jet ψ) :
    v ∈ jetSpace (volume.restrict Ω) := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E 2)
  let χ : ContDiffBump (0 : E 2) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have htest : IsTestFunctionOn univ (fun x => ψ x * χ x) :=
    isTestFunctionOn_mul hψ ⟨χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, htest, hv.trans ?_⟩)
  filter_upwards [ae_restrict_mem hΩm] with x hx
  have hxR : x ∈ Metric.ball (0 : E 2) (|R| + 1) := by
    have := hR hx
    rw [Metric.mem_ball] at this ⊢
    linarith [le_abs_self R]
  have hev : (fun x => ψ x * χ x) =ᶠ[𝓝 x] ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with y hy
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]
  simp only [jet, partialDeriv, hev.fderiv_eq]
  rw [hev.eq_of_nhds]

private instance instCompleteSpaceJetSpace (μ : Measure (E 2)) : CompleteSpace (jetSpace μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The coordinate `L²(μ; ℝ³) → L²(μ)`. -/
private noncomputable def coord (μ : Measure (E 2)) (i : Fin 3) : Lp (E 3) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).compLpL 2 μ

private theorem coord_ae {μ : Measure (E 2)} (i : Fin 3) (v : Lp (E 3) 2 μ) :
    coord μ i v =ᵐ[μ] fun x => v x i :=
  (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).coeFn_compLpL v

/-- An isometric parametrization of the jet space by a Hilbert space. -/
private structure IsJet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure (E 2)}
    (em : V →L[ℝ] Lp (E 3) 2 μ) : Prop where
  inner : ∀ v w, ⟪em v, em w⟫ = ⟪v, w⟫
  mem : ∀ v, em v ∈ jetSpace μ
  surj : ∀ y ∈ jetSpace μ, ∃ v, em v = y

private theorem isJet_subtypeL (μ : Measure (E 2)) : IsJet (jetSpace μ).subtypeL where
  inner _ _ := rfl
  mem v := v.2
  surj y hy := ⟨⟨y, hy⟩, rfl⟩

/-- The value `L²(μ)` of a jet. -/
private noncomputable def jval {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure (E 2)} (em : V →L[ℝ] Lp (E 3) 2 μ) : V →L[ℝ] Lp ℝ 2 μ :=
  (coord μ 0).comp em

section Operators

private theorem int_add {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → ℝ} {a b : ℝ}
    (hf : Integrable f m ∧ ∫ x, f x ∂m = a) (hg : Integrable g m ∧ ∫ x, g x ∂m = b) :
    Integrable (fun x => f x + g x) m ∧ ∫ x, f x + g x ∂m = a + b :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem int_smul {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → ℝ} {a : ℝ} (r : ℝ)
    (hf : Integrable f m ∧ ∫ x, f x ∂m = a) :
    Integrable (fun x => r * f x) m ∧ ∫ x, r * f x ∂m = r * a :=
  ⟨hf.1.const_mul r, by rw [integral_const_mul, hf.2]⟩

private theorem int_congr {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → ℝ} {a b : ℝ}
    (hf : Integrable f m ∧ ∫ x, f x ∂m = a) (h : f =ᵐ[m] g) (hab : a = b) :
    Integrable g m ∧ ∫ x, g x ∂m = b :=
  ⟨hf.1.congr h, by rw [← integral_congr_ae h, hf.2, hab]⟩

/-- Representation of `(h, ψ) ↦ ∫ c h ψⱼ` by a bounded operator. -/
private theorem exists_load {Ω : Set (E 2)} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [CompleteSpace V] (em : V →L[ℝ] Lp (E 3) 2 (volume.restrict Ω)) (hb : Bornology.IsBounded Ω)
      (hm : MeasurableSet Ω)
    {c : E 2 → ℝ} (hc : Continuous c) (j : Fin 3) :
    ∃ A : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] V,
      ∀ (h : Lp ℝ 2 (volume.restrict Ω)) (ψ : V),
      Integrable (fun x => c x * (h x * (em ψ) x j))
        (volume.restrict Ω) ∧
      ∫ x in Ω, c x * (h x * (em ψ) x j) = ⟪A h, ψ⟫ := by
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  have hA : AEStronglyMeasurable (fun x => c x • ContinuousLinearMap.id ℝ ℝ)
      (volume.restrict Ω) := (hc.smul continuous_const).aestronglyMeasurable
  have hBd : ∀ᵐ x ∂volume.restrict Ω, ‖c x • ContinuousLinearMap.id ℝ ℝ‖ ≤ B := by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact hB x (subset_closure hx)
  refine ⟨(ContinuousLinearMap.adjoint ((coord (volume.restrict Ω) j).comp em)).comp
    (mulOp hA hBd), fun h ψ => ?_⟩
  have hae : (fun x => ⟪mulOp hA hBd h x,
      coord (volume.restrict Ω) j (em ψ) x⟫) =ᵐ[volume.restrict Ω]
      fun x => c x * (h x * (em ψ) x j) := by
    filter_upwards [mulOp_ae hA hBd h, coord_ae j (em ψ)]
      with x h1 h2
    rw [h1, h2]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial]
    ring
  refine ⟨(integrable_inner (Lp.memLp _) (Lp.memLp _)).congr hae, ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, L2.inner_def]
  exact (integral_congr_ae hae).symm

/-- The integrand of the Fokker–Planck form for diffusion coefficients `s` with derivatives `d`. -/
private noncomputable def flux (P : Params) (s d : Fin 2 → E 2 → ℝ) (w : Fin 3 → ℝ) (x : E 2)
    (y z : E 3) : ℝ :=
  ((s 0 x * y 1 + d 0 x * y 0) / 2 - drift P x w 0 * y 0) * z 1 +
    ((s 1 x * y 2 + d 1 x * y 0) / 2 - drift P x w 1 * y 0) * z 2

private theorem continuous_drift (P : Params) (j : Fin 2) :
    Continuous fun p : E 2 × (Fin 3 → ℝ) => drift P p.1 p.2 j := by
  have h : ∀ i : Fin 2, Continuous fun p : E 2 × (Fin 3 → ℝ) => p.1 i := fun i =>
    (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).continuous.comp continuous_fst
  have h' : ∀ i : Fin 3, Continuous fun p : E 2 × (Fin 3 → ℝ) => p.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have h0 := h 0
  have h1 := h 1
  have k0 := h' 0
  have k1 := h' 1
  have k2 := h' 2
  fin_cases j
  · change Continuous fun p : E 2 × (Fin 3 → ℝ) =>
      P.b - (1 - p.2 0) * P.β * p.1 0 * p.1 1 - (p.2 2 + P.δ) * p.1 0
    fun_prop
  · change Continuous fun p : E 2 × (Fin 3 → ℝ) =>
      (1 - p.2 0) * P.β * p.1 0 * p.1 1 - (P.γ + p.2 1 + P.δ) * p.1 1
    fun_prop

/-- Operators affine in the control value, with a Gårding inequality on a bounded box. -/
private theorem controlOp_of_affine {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {ub : Fin 3 → ℝ}
    (L₀ : V →L[ℝ] V) (R : Fin 3 → H →L[ℝ] V) {c l : ℝ} (hc : 0 < c) (hl : 0 ≤ l)
    (hub : ∀ i, 0 ≤ ub i)
    (hg : ∀ w ∈ controlBox ub, ∀ x, c * ‖x‖ ^ 2 ≤
      ⟪(L₀ + (∑ i, w i • R i).comp ι) x, x⟫ + l * ‖ι x‖ ^ 2) :
    ∃ C, ControlOp ι (controlBox ub) (fun w => L₀ + (∑ i, w i • R i).comp ι) c l C := by
  have hR : ∀ w : Fin 3 → ℝ, (∀ i, |w i| ≤ ub i) →
      ‖∑ i, w i • R i‖ ≤ ∑ i, ub i * ‖R i‖ := fun w hw =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _))
  have hS : 0 ≤ ∑ i, ub i * ‖R i‖ := Finset.sum_nonneg fun i _ => mul_nonneg (hub i) (norm_nonneg _)
  set S := ∑ i, ub i * ‖R i‖
  refine ⟨‖L₀‖ + S * ‖ι‖ + S, ?_, hc, hl, by positivity, fun w hw => ?_, hg,
    fun w hw w' hw' x => ?_⟩
  · refine continuous_const.add (Continuous.clm_comp ?_ continuous_const)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  · have h1 := hR w fun i => by rw [abs_of_nonneg (hw i).1]; exact (hw i).2
    calc _ ≤ ‖L₀‖ + ‖∑ i, w i • R i‖ * ‖ι‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ ‖L₀‖ + S * ‖ι‖ := by gcongr
      _ ≤ _ := le_add_of_nonneg_right hS
  · have e : (L₀ + (∑ i, w i • R i).comp ι - (L₀ + (∑ i, w' i • R i).comp ι)) x =
        (∑ i, (w i - w' i) • R i) (ι x) := by
      simp [sub_smul, Finset.sum_sub_distrib]
    rw [e]
    have h1 := hR (fun i => w i - w' i) fun i => abs_sub_le_iff.2
      ⟨by linarith [(hw i).2, (hw' i).1], by linarith [(hw i).1, (hw' i).2]⟩
    refine ((∑ i, (w i - w' i) • R i).le_of_opNorm_le h1 _).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)

/-- Pointwise ellipticity up to a zeroth-order term. -/
private theorem flux_self_ge {P : Params} {s d : Fin 2 → E 2 → ℝ} {w : Fin 3 → ℝ} {x : E 2}
    {c K : ℝ}
    (hc : 0 < c) (hs : ∀ j, c ≤ s j x) (hK : ∀ j, |d j x / 2 - drift P x w j| ≤ K) (y : E 3) :
    c / 4 * ‖y‖ ^ 2 ≤ flux P s d w x y y + (2 * K ^ 2 / c + c / 4) * y 0 ^ 2 := by
  have key : ∀ a b β σ : ℝ, |β| ≤ K → c ≤ σ →
      c / 4 * b ^ 2 ≤ (σ * b / 2 + β * a) * b + K ^ 2 / c * a ^ 2 := by
    intro a b β σ hβ hσ
    have h1 : c * b ^ 2 ≤ σ * b ^ 2 := mul_le_mul_of_nonneg_right hσ (sq_nonneg b)
    have h2 : |β * a * b| ≤ K * |a| * |b| := by
      rw [abs_mul, abs_mul]
      gcongr
    have h4 : 0 ≤ (c * |b| / 2 - K * |a|) ^ 2 / c := by positivity
    have h5 : (c * |b| / 2 - K * |a|) ^ 2 / c =
        c / 4 * |b| ^ 2 + K ^ 2 / c * |a| ^ 2 - K * |a| * |b| := by
      field_simp
      ring
    rw [h5, sq_abs, sq_abs] at h4
    linarith [(abs_le.1 h2).1]
  have k1 := key (y 0) (y 1) _ _ (hK 0) (hs 0)
  have k2 := key (y 0) (y 2) _ _ (hK 1) (hs 1)
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [hn]
  unfold flux
  have e : 2 * K ^ 2 / c = K ^ 2 / c + K ^ 2 / c := by ring
  rw [e]
  linarith

private theorem isCompact_controlBox (ub : Fin 3 → ℝ) : IsCompact (controlBox ub) := by
  have h : controlBox ub = Icc 0 ub := by
    ext w
    simp only [controlBox, mem_ofPred_eq, mem_Icc, Pi.le_def, Pi.zero_apply]
    exact forall_and
  rw [h]
  exact isCompact_Icc

end Operators

section Representation

variable {Ω : Set (E 2)}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (em : V →L[ℝ] Lp (E 3) 2 (volume.restrict Ω))

/-- A simultaneous choice of the operators representing `(h, ψ) ↦ ∫ c h ψⱼ`. -/
private theorem exists_loads (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω) :
    ∃ A : (E 2 → ℝ) → Fin 3 → Lp ℝ 2 (volume.restrict Ω) →L[ℝ] V,
      ∀ c, Continuous c → ∀ (j : Fin 3) (h : Lp ℝ 2 (volume.restrict Ω))
        (ψ : V),
        Integrable (fun x => c x * (h x * (em ψ) x j))
          (volume.restrict Ω) ∧
        ∫ x in Ω, c x * (h x * (em ψ) x j) = ⟪A c j h, ψ⟫ := by
  classical
  refine ⟨fun c j => if h : Continuous c then (exists_load em hb hm h j).choose else 0,
    fun c hc j => ?_⟩
  simp only [dite_eq_left hc]
  exact (exists_load em hb hm hc j).choose_spec

private theorem pointwise_flux (P : Params) (s d : Fin 2 → E 2 → ℝ) (w : Fin 3 → ℝ) (x : E 2)
    (y z : E 3) :
    s 0 x / 2 * (y 1 * z 1) + s 1 x / 2 * (y 2 * z 2) +
        (d 0 x / 2 - drift P x 0 0) * (y 0 * z 1) + (d 1 x / 2 - drift P x 0 1) * (y 0 * z 2) +
        w 0 * (-(P.β * x 0 * x 1) * (y 0 * z 1)) + w 0 * (P.β * x 0 * x 1 * (y 0 * z 2)) +
        w 1 * (x 1 * (y 0 * z 2)) + w 2 * (x 0 * (y 0 * z 1)) = flux P s d w x y z := by
  simp only [flux, drift, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply]
  ring

omit [CompleteSpace V] in
private theorem exists_affine (A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] V) :
    ∃ (L₀ : V →L[ℝ] V) (R : Fin 3 → Lp ℝ 2 (volume.restrict Ω) →L[ℝ] V),
      ∀ (w : Fin 3 → ℝ) (v ψ : V), ⟪(L₀ + (∑ i, w i • R i).comp (jval em)) v, ψ⟫ =
        ⟪A₁ (coord (volume.restrict Ω) 1 (em v)), ψ⟫ +
        ⟪A₂ (coord (volume.restrict Ω) 2 (em v)), ψ⟫ +
        ⟪A₃ (jval em v), ψ⟫ + ⟪A₄ (jval em v), ψ⟫ +
        w 0 * ⟪A₅ (jval em v), ψ⟫ + w 0 * ⟪A₆ (jval em v), ψ⟫ + w 1 * ⟪A₇ (jval em v), ψ⟫ +
        w 2 * ⟪A₈ (jval em v), ψ⟫ := by
  refine ⟨A₁.comp ((coord (volume.restrict Ω) 1).comp em) +
    A₂.comp ((coord (volume.restrict Ω) 2).comp em) + (A₃ + A₄).comp (jval em),
    ![A₅ + A₆, A₇, A₈], fun w v ψ => ?_⟩
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, Fin.sum_univ_three,
    _root_.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_add_left, real_inner_smul_left]
  ring

private theorem int_sum {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ F : α → ℝ} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ r u₀ u₁ u₂ : ℝ}
    (k₁ : Integrable f₁ m ∧ ∫ x, f₁ x ∂m = a₁) (k₂ : Integrable f₂ m ∧ ∫ x, f₂ x ∂m = a₂)
    (k₃ : Integrable f₃ m ∧ ∫ x, f₃ x ∂m = a₃) (k₄ : Integrable f₄ m ∧ ∫ x, f₄ x ∂m = a₄)
    (k₅ : Integrable f₅ m ∧ ∫ x, f₅ x ∂m = a₅) (k₆ : Integrable f₆ m ∧ ∫ x, f₆ x ∂m = a₆)
    (k₇ : Integrable f₇ m ∧ ∫ x, f₇ x ∂m = a₇) (k₈ : Integrable f₈ m ∧ ∫ x, f₈ x ∂m = a₈)
    (hF : ∀ᵐ x ∂m, f₁ x + f₂ x + f₃ x + f₄ x + u₀ * f₅ x + u₀ * f₆ x + u₁ * f₇ x + u₂ * f₈ x =
      F x)
    (hr : r = a₁ + a₂ + a₃ + a₄ + u₀ * a₅ + u₀ * a₆ + u₁ * a₇ + u₂ * a₈) :
    Integrable F m ∧ ∫ x, F x ∂m = r :=
  int_congr (int_add (int_add (int_add (int_add (int_add (int_add (int_add k₁ k₂) k₃) k₄)
    (int_smul u₀ k₅)) (int_smul u₀ k₆)) (int_smul u₁ k₇)) (int_smul u₂ k₈)) hF hr.symm

omit [CompleteSpace V] in
private theorem flux_ae (P : Params) (s d : Fin 2 → E 2 → ℝ) (w : Fin 3 → ℝ) (v ψ : V) :
    ∀ᵐ x ∂volume.restrict Ω,
      s 0 x / 2 * (coord (volume.restrict Ω) 1 (em v) x * em ψ x 1) +
        s 1 x / 2 * (coord (volume.restrict Ω) 2 (em v) x * em ψ x 2) +
        (d 0 x / 2 - drift P x 0 0) * (jval em v x * em ψ x 1) +
        (d 1 x / 2 - drift P x 0 1) * (jval em v x * em ψ x 2) +
        w 0 * (-(P.β * x 0 * x 1) * (jval em v x * em ψ x 1)) +
        w 0 * (P.β * x 0 * x 1 * (jval em v x * em ψ x 2)) +
        w 1 * (x 1 * (jval em v x * em ψ x 2)) + w 2 * (x 0 * (jval em v x * em ψ x 1)) =
          flux P s d w x (em v x) (em ψ x) := by
  filter_upwards [coord_ae 0 (em v), coord_ae 1 (em v), coord_ae 2 (em v)] with x a b c
  have a' : jval em v x = (em v) x 0 := a
  rw [a', b, c]
  exact pointwise_flux P s d w x _ _

/-- The Fokker–Planck form is represented by operators affine in the control value. -/
private theorem exists_op (P : Params) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) {s d : Fin 2 → E 2 → ℝ} (hs : ∀ j, Continuous (s j))
    (hd : ∀ j, Continuous (d j)) :
    ∃ (L₀ : V →L[ℝ] V)
      (R : Fin 3 → Lp ℝ 2 (volume.restrict Ω) →L[ℝ] V),
      ∀ (w : Fin 3 → ℝ) (v ψ : V),
        Integrable (fun x => flux P s d w x ((em v) x)
          ((em ψ) x)) (volume.restrict Ω) ∧
        ∫ x in Ω, flux P s d w x ((em v) x)
          ((em ψ) x) =
            ⟪(L₀ + (∑ i, w i • R i).comp (jval em)) v, ψ⟫ := by
  have hx : ∀ i : Fin 2, Continuous fun x : E 2 => x i := fun i =>
    (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).continuous
  have h0 := hx 0
  have h1 := hx 1
  have hD : ∀ j, Continuous fun x => drift P x 0 j := fun j =>
    (continuous_drift P j).comp (continuous_id.prodMk continuous_const)
  have c1 : Continuous fun x => s 0 x / 2 := (hs 0).div_const 2
  have c2 : Continuous fun x => s 1 x / 2 := (hs 1).div_const 2
  have c3 : Continuous fun x => d 0 x / 2 - drift P x 0 0 := ((hd 0).div_const 2).sub (hD 0)
  have c4 : Continuous fun x => d 1 x / 2 - drift P x 0 1 := ((hd 1).div_const 2).sub (hD 1)
  have c5 : Continuous fun x : E 2 => -(P.β * x 0 * x 1) := by fun_prop
  have c6 : Continuous fun x : E 2 => P.β * x 0 * x 1 := by fun_prop
  clear hD hx hs hd
  obtain ⟨A, k⟩ := exists_loads em hb hm
  obtain ⟨L₀, R, hLR⟩ := exists_affine em (A (fun x => s 0 x / 2) 1)
    (A (fun x => s 1 x / 2) 2) (A (fun x => d 0 x / 2 - drift P x 0 0) 1)
    (A (fun x => d 1 x / 2 - drift P x 0 1) 2) (A (fun x => -(P.β * x 0 * x 1)) 1)
    (A (fun x => P.β * x 0 * x 1) 2) (A (fun x => x 1) 2) (A (fun x => x 0) 1)
  refine ⟨L₀, R, fun w v ψ => ?_⟩
  exact int_sum (k _ c1 1 _ ψ) (k _ c2 2 _ ψ) (k _ c3 1 _ ψ) (k _ c4 2 _ ψ) (k _ c5 1 _ ψ)
    (k _ c6 2 _ ψ) (k _ h1 2 _ ψ) (k _ h0 1 _ ψ) (flux_ae em P s d w v ψ) (hLR w v ψ)

end Representation

section Slices

private theorem measurable_of_edist {α Y : Type*} [MeasurableSpace α] [PseudoEMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {f : α → Y}
    (hf : ∀ c, Measurable fun t => edist (f t) c) : Measurable f := by
  refine measurable_of_isOpen fun s hs => ?_
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
  have hs' : f ⁻¹' s = ⋃ d ∈ D, ⋃ n : ℕ, ⋃ (_ : Metric.eball d ((n : ℝ≥0∞) + 1)⁻¹ ⊆ s),
      {t | edist (f t) d < ((n : ℝ≥0∞) + 1)⁻¹} := by
    ext t
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro ht
      obtain ⟨ε, hε, hb⟩ := EMetric.isOpen_iff.1 hs _ ht
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.half_pos hε.ne').ne'
      have hn' : ((n : ℝ≥0∞) + 1)⁻¹ < ε / 2 :=
        lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hn
      have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
      obtain ⟨d, hdD, hd⟩ := EMetric.mem_closure_iff.1 (hDd (f t)) _ hpos
      refine ⟨d, hdD, n, fun y hy => hb ?_, hd⟩
      calc edist y (f t) ≤ edist y d + edist d (f t) := edist_triangle _ _ _
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (lt_trans hy hn')
            (by rw [edist_comm]; exact hd.trans hn')
        _ = ε := ENNReal.add_halves ε
    · rintro ⟨d, -, n, hsub, ht⟩
      exact hsub ht
  rw [hs']
  refine MeasurableSet.biUnion hDc fun d _ => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => measurableSet_lt (hf d) measurable_const

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν] [IsSeparable ν]

private theorem eLpNorm_two_sq {γ W : Type*} [MeasurableSpace γ] {m : Measure γ}
    [NormedAddCommGroup W] {f : γ → W} (hf : AEStronglyMeasurable f m) :
    eLpNorm f 2 m = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂m) ^ (2⁻¹ : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp

omit [SFinite μ] in
/-- Slices of a square-integrable function on a product form a square-integrable map. -/
private theorem exists_slices {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    ∃ s : α → Lp ℝ 2 ν, MemLp s 2 μ ∧ (∀ᵐ t ∂μ, (s t : β → ℝ) =ᵐ[ν] fun x => F (t, x)) ∧
      eLpNorm s 2 μ = eLpNorm F 2 (μ.prod ν) := by
  classical
  set F' := hF.aestronglyMeasurable.mk F with hF'
  have hm : StronglyMeasurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : F =ᵐ[μ.prod ν] F' := hF.aestronglyMeasurable.ae_eq_mk
  have hFm : MemLp F' 2 (μ.prod ν) := (memLp_congr_ae hae).1 hF
  have hsm : ∀ t, StronglyMeasurable fun x => F' (t, x) := fun t =>
    hm.comp_measurable measurable_prodMk_left
  have hsq : ∀ c : β → ℝ, Measurable c → Measurable fun t => ∫⁻ x, ‖F' (t, x) - c x‖ₑ ^ 2 ∂ν := by
    intro c hc
    exact Measurable.lintegral_prod_right'
      (f := fun p : α × β => ‖F' p - c p.2‖ₑ ^ 2)
      ((hm.measurable.sub (hc.comp measurable_snd)).eNorm.pow_const 2)
  set s : α → Lp ℝ 2 ν := fun t =>
    if h : MemLp (fun x => F' (t, x)) 2 ν then h.toLp _ else 0 with hs
  have hgood : ∀ t, MemLp (fun x => F' (t, x)) 2 ν ↔ ∫⁻ x, ‖F' (t, x) - 0‖ₑ ^ 2 ∂ν < ⊤ := by
    intro t
    rw [memLp_iff, eLpNorm_two_sq (hsm t).aestronglyMeasurable,
      ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
    simp
  let instLocalAuto1 : MeasurableSpace (Lp ℝ 2 ν) := borel _
  have _ : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hsmeas : Measurable s := by
    refine measurable_of_edist fun c => ?_
    set c' := (Lp.aestronglyMeasurable c).mk c with hc'
    have hc'm : Measurable c' := (Lp.aestronglyMeasurable c).stronglyMeasurable_mk.measurable
    have hcc : (c : β → ℝ) =ᵐ[ν] c' := (Lp.aestronglyMeasurable c).ae_eq_mk
    have hform : (fun t => edist (s t) c) = fun t =>
        if ∫⁻ x, ‖F' (t, x) - 0‖ₑ ^ 2 ∂ν < ⊤ then
          (∫⁻ x, ‖F' (t, x) - c' x‖ₑ ^ 2 ∂ν) ^ (2⁻¹ : ℝ) else edist 0 c := by
      funext t
      by_cases h : MemLp (fun x => F' (t, x)) 2 ν
      · rw [ite_eq_left ((hgood t).1 h)]
        simp only [hs, h, dite_eq_left]
        rw [Lp.edist_def]
        refine (eLpNorm_congr_ae ?_).trans (eLpNorm_two_sq (f := fun x => F' (t, x) - c' x)
          ((hsm t).aestronglyMeasurable.sub hc'm.aestronglyMeasurable))
        filter_upwards [h.coeFn_toLp, hcc] with x a b
        rw [Pi.sub_apply, a, b]
      · rw [ite_eq_right (fun h' => h ((hgood t).2 h'))]
        simp only [hs, h, dite_eq_right, not_false_iff]
    rw [hform]
    exact Measurable.ite (measurableSet_lt (hsq _ measurable_const) measurable_const)
      ((hsq c' hc'm).pow_const _) measurable_const
  have hfin : ∀ᵐ t ∂μ, MemLp (fun x => F' (t, x)) 2 ν := by
    have h1 : ∫⁻ p, ‖F' p‖ₑ ^ 2 ∂μ.prod ν ≠ ⊤ := by
      have := hFm
      rw [memLp_iff, eLpNorm_two_sq hm.aestronglyMeasurable,
        ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at this
      exact this.ne
    rw [lintegral_prod _ (hm.measurable.eNorm.pow_const 2).aemeasurable] at h1
    filter_upwards [ae_lt_top (hm.measurable.eNorm.pow_const 2).lintegral_prod_right' h1] with t ht
    rw [hgood]
    simpa using ht
  have hsae : ∀ᵐ t ∂μ, (s t : β → ℝ) =ᵐ[ν] fun x => F' (t, x) := by
    filter_upwards [hfin] with t ht
    simp only [hs, ht, dite_eq_left]
    exact ht.coeFn_toLp
  have hnorm : eLpNorm s 2 μ = eLpNorm F 2 (μ.prod ν) := by
    rw [eLpNorm_congr_ae hae, eLpNorm_two_sq hsmeas.aestronglyMeasurable,
      eLpNorm_two_sq hm.aestronglyMeasurable,
      lintegral_prod _ (hm.measurable.eNorm.pow_const 2).aemeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with t ht
    simp only [hs, ht, dite_eq_left]
    rw [Lp.eNorm_toLp, eLpNorm_two_sq ht.aestronglyMeasurable, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    simp
  refine ⟨s, ?_, ?_, hnorm⟩
  · rw [memLp_iff, hnorm]
    exact hF
  · filter_upwards [hsae, Measure.ae_ae_of_ae_prod hae] with t h1 h2
    filter_upwards [h1, h2] with x a b
    rw [a, b]

omit [SFinite μ] in
private theorem joint_norm {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) {s : α → Lp ℝ 2 ν}
    (hs : ∀ᵐ t ∂μ, (s t : β → ℝ) =ᵐ[ν] fun x => F (t, x)) :
    eLpNorm s 2 μ = eLpNorm F 2 (μ.prod ν) := by
  obtain ⟨s', -, h, hn⟩ := exists_slices hF
  rw [← hn]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hs, h] with t a b
  exact Lp.ext (a.trans b.symm)

omit [SFinite μ] in
/-- Every square-integrable map into `L²` has a jointly square-integrable representative. -/
private theorem exists_joint {s : α → Lp ℝ 2 ν} (hs : MemLp s 2 μ) :
    ∃ F : α × β → ℝ, MemLp F 2 (μ.prod ν) ∧ ∀ᵐ t ∂μ, (s t : β → ℝ) =ᵐ[ν] fun x => F (t, x) := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  suffices h : ∀ s : Lp (Lp ℝ 2 ν) 2 μ, ∃ F : α × β → ℝ, MemLp F 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, (s t : β → ℝ) =ᵐ[ν] fun x => F (t, x) by
    obtain ⟨F, hF, hF'⟩ := h (hs.toLp s)
    refine ⟨F, hF, ?_⟩
    filter_upwards [hF', hs.coeFn_toLp] with t a b
    rwa [← b]
  refine Lp.induction ENNReal.ofNat_ne_top _ ?_ ?_ ?_
  · intro c A hA hμA
    refine ⟨fun p => A.indicator (fun _ => (1 : ℝ)) p.1 * c p.2, ?_, ?_⟩
    · have hm1 : AEStronglyMeasurable (A.indicator fun _ => (1 : ℝ)) μ :=
        (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
      have hm : AEStronglyMeasurable (fun p : α × β => A.indicator (fun _ => (1 : ℝ)) p.1 * c p.2)
          (μ.prod ν) := hm1.comp_fst.mul (Lp.aestronglyMeasurable c).comp_snd
      have hc := Lp.memLp c
      rw [memLp_iff, eLpNorm_two_sq (Lp.aestronglyMeasurable c),
        ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hc
      rw [memLp_iff, eLpNorm_two_sq hm, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
      have e : ∀ p : α × β, ‖A.indicator (fun _ => (1 : ℝ)) p.1 * c p.2‖ₑ ^ 2 =
          A.indicator 1 p.1 * ‖c p.2‖ₑ ^ 2 := by
        intro p
        by_cases hp : p.1 ∈ A <;> simp [hp]
      simp only [e]
      rw [lintegral_prod_mul (f := A.indicator 1) (g := fun x => ‖c x‖ₑ ^ 2)
        ((measurable_one.indicator hA).aemeasurable)
        ((Lp.aestronglyMeasurable c).aemeasurable.eNorm.pow_const 2), lintegral_indicator_one hA]
      exact ENNReal.mul_lt_top hμA hc
    · rw [Lp.simpleFunc.coe_indicatorConst]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμA.ne) (c := c)] with t ht
      rw [ht]
      by_cases htA : t ∈ A
      · simp [htA]
      · simp only [htA, not_false_iff, indicator_of_notMem, zero_mul]
        exact Lp.coeFn_zero _ _ _
  · rintro f g hf hg - ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    refine ⟨F + G, hF.add hG, ?_⟩
    filter_upwards [hF', hG', Lp.coeFn_add (hf.toLp f) (hg.toLp g)] with t a b c
    rw [c]
    filter_upwards [a, b, Lp.coeFn_add (hf.toLp f t) (hg.toLp g t)] with x a' b' c'
    simp only [Pi.add_apply] at c' ⊢
    rw [c', a', b']
  · refine IsSeqClosed.isClosed fun f g hf hg => ?_
    choose F hF hF' using hf
    have hd : ∀ n m, ∀ᵐ t ∂μ, ((f n - f m) t : β → ℝ) =ᵐ[ν] fun x => (F n - F m) (t, x) := by
      intro n m
      filter_upwards [hF' n, hF' m, Lp.coeFn_sub (f n) (f m)] with t a b c
      rw [c]
      filter_upwards [a, b, Lp.coeFn_sub (f n t) (f m t)] with x a' b' c'
      simp only [Pi.sub_apply] at c' ⊢
      rw [c', a', b']
    have hc : CauchySeq fun n => (hF n).toLp (F n) := by
      have hfc := hg.cauchySeq
      rw [EMetric.cauchySeq_iff] at hfc ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hfc ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hN m hm n hn
      rw [Lp.edist_toLp_toLp, ← joint_norm ((hF m).sub (hF n)) (hd m n)]
      rwa [eDist_eq_eNorm_sub, Lp.eNorm_def] at this
    obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
    obtain ⟨s', hs', hsG, -⟩ := exists_slices (Lp.memLp G)
    refine ⟨G, Lp.memLp G, ?_⟩
    have hlim : Tendsto f atTop (𝓝 (hs'.toLp s')) := by
      rw [tendsto_iff_edist_tendsto_0] at hG ⊢
      refine hG.congr fun n => ?_
      rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Lp.eNorm_def, Lp.eNorm_def,
        eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
      rw [eLpNorm_congr_ae ((hF n).coeFn_toLp.sub (EventuallyEq.refl _ _))]
      refine (joint_norm ((hF n).sub (Lp.memLp G)) ?_).symm
      filter_upwards [hF' n, hsG, Lp.coeFn_sub (f n) (hs'.toLp s'), hs'.coeFn_toLp] with t a b c d
      rw [c, Pi.sub_apply, d]
      filter_upwards [a, b, Lp.coeFn_sub (f n t) (s' t)] with x a' b' c'
      simp only [Pi.sub_apply] at c' ⊢
      rw [c', a', b']
    rw [tendsto_nhds_unique hg hlim]
    filter_upwards [hsG, hs'.coeFn_toLp] with t a b
    rwa [b]

end Slices

section Bridge

variable {Ω : Set (E 2)} {T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {em : V →L[ℝ] Lp (E 3) 2 (volume.restrict Ω)}

/-- The class in `L²` of a function, `0` if it is not square integrable. -/
private noncomputable def cls (μ : Measure (E 2)) (f : E 2 → ℝ) : Lp ℝ 2 μ :=
  open scoped Classical in if h : MemLp f 2 μ then h.toLp f else 0

private theorem cls_eq {μ : Measure (E 2)} {f : E 2 → ℝ} (h : MemLp f 2 μ) : cls μ f =
    h.toLp f := by
  rw [cls, dite_eq_left h]

private theorem cls_ae {μ : Measure (E 2)} {f : E 2 → ℝ} (h : MemLp f 2 μ) : cls μ f =ᵐ[μ] f := by
  rw [cls_eq h]
  exact h.coeFn_toLp

private theorem inner_eq_integral {μ : Measure (E 2)} {f g : Lp ℝ 2 μ} {f' g' : E 2 → ℝ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') : ⟪f, g⟫ = ∫ x, f' x * g' x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x a b
  rw [a, b, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem locInt_of_memLp {f : E 2 → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    LocallyIntegrableOn f Ω :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable one_le_two)

private theorem integrable_mul_testOn {f ψ : E 2 → ℝ} (hf : LocallyIntegrableOn f Ω)
    (hψ : IsTestFunctionOn Ω ψ) : Integrable (fun x => f x * ψ x) (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  have h1 : IntegrableOn f (tsupport ψ) := hf.integrableOn_compact_subset hψ.2.2 hψ.2.1
  have h2 : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) :=
    h1.mul_bdd (c := C) hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  refine ((integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h2).restrict
  exact subset_tsupport _ (right_ne_zero_of_mul hx)

private theorem ae_zero_of_test (hΩ : IsOpen Ω) {f : E 2 → ℝ} (hf : LocallyIntegrableOn f Ω)
    (h : ∀ ψ, IsTestFunctionOn Ω ψ → ∫ x in Ω, f x * ψ x = 0) :
    f =ᵐ[volume.restrict Ω] 0 := by
  refine (ae_restrict_iff' hΩ.measurableSet).2
    (hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun g hg hc hs => ?_)
  rw [← h g ⟨hg, hc, hs⟩, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]

private theorem sobolevNorm_order_zero (hΩ : IsOpen Ω) {g : E 2 → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    sobolevNorm 0 2 Ω g = eLpNorm g 2 (volume.restrict Ω) := by
  have hl := locInt_of_memLp hg
  rw [sobolevNorm, multiIndices_zero, Finset.sum_singleton]
  refine le_antisymm (iInf₂_le g ⟨hg.aestronglyMeasurable, isWeakDerivOn_zero_self hl⟩)
    (le_iInf₂ fun k hk => (eLpNorm_congr_ae ?_).le)
  have h := ae_zero_of_test hΩ (hl.sub hk.2.2.1) fun ψ hψ => by
    have h1 := (isWeakDerivOn_zero_self hl).2.2 ψ hψ
    rw [hk.2.2.2 ψ hψ] at h1
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul_testOn hl hψ) (integrable_mul_testOn hk.2.2.1 hψ)]
    simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul] at h1
    rw [h1, sub_self]
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

private theorem continuousOn_cls (hΩ : IsOpen Ω) {f : ℝ → E 2 → ℝ} (h : MemCSobolev 0 T Ω f) :
    ContinuousOn (fun t => cls (volume.restrict Ω) (f t)) (Icc 0 T) := by
  intro t ht
  refine tendsto_iff_edist_tendsto_0.2 ((h.2 t ht).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [sobolevNorm_order_zero hΩ ((h.1 s hs).1.sub (h.1 t ht).1), cls_eq (h.1 s hs).1,
    cls_eq (h.1 t ht).1, Lp.edist_toLp_toLp]

private theorem memCSobolev_of_continuousOn (hΩ : IsOpen Ω) {u : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hu : ContinuousOn u (Icc 0 T)) {g : ℝ → E 2 → ℝ}
    (hg : ∀ t, u t =ᵐ[volume.restrict Ω] g t) : MemCSobolev 0 T Ω g := by
  have hm : ∀ t, MemLp (g t) 2 (volume.restrict Ω) := fun t =>
    (memLp_congr_ae (hg t)).1 (Lp.memLp _)
  refine ⟨fun t _ => memSobolevOn_zero_order (hm t) (locInt_of_memLp (hm t)), fun t ht => ?_⟩
  refine (tendsto_iff_edist_tendsto_0.1 (hu t ht)).congr fun s => ?_
  rw [sobolevNorm_order_zero hΩ ((hm s).sub (hm t)), Lp.edist_def]
  exact eLpNorm_congr_ae ((hg s).sub (hg t))

private theorem memLp_test (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω) {f : E 2 → ℝ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict Ω) := memLp_continuous_restrict hb hm hf

omit [CompleteSpace V] in
/-- The jet of a test function as an element of the jet space. -/
private theorem exists_jet (hem : IsJet em) (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    {ψ : E 2 → ℝ}
    (hψ : IsTestFunctionOn univ ψ) : ∃ Ψ : V,
      (em Ψ) =ᵐ[volume.restrict Ω] jet ψ ∧
        jval em Ψ =ᵐ[volume.restrict Ω] ψ := by
  have hj : MemLp (jet ψ) 2 (volume.restrict Ω) :=
    memLp_continuous_restrict hb hm (continuous_jet hψ.1)
  obtain ⟨Ψ, hΨ⟩ := hem.surj (hj.toLp _) (Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨ψ, hψ, hj.coeFn_toLp⟩))
  have h1 : em Ψ =ᵐ[volume.restrict Ω] jet ψ := hΨ ▸ hj.coeFn_toLp
  refine ⟨Ψ, h1, (coord_ae 0 (em Ψ)).trans ?_⟩
  filter_upwards [h1] with x hx
  rw [hx]
  simp [jet]

omit [CompleteSpace V] in
/-- The values of jets are dense in `L²(Ω)`. -/
private theorem jval_dense (hem : IsJet em) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) (h : ∀ Ψ, ⟪jval em Ψ, f⟫ = 0) : f = 0 := by
  refine (Lp.eq_zero_iff_ae_eq_zero).2
    (ae_zero_of_test hΩ (locInt_of_memLp (Lp.memLp f)) fun ψ hψ => ?_)
  obtain ⟨Ψ, -, h2⟩ := exists_jet hem hb hΩ.measurableSet ⟨hψ.1, hψ.2.1, subset_univ _⟩
  rw [← h Ψ, real_inner_comm, inner_eq_integral (EventuallyEq.refl _ _) h2]

/-- Components of elements of the jet space are weak derivatives. -/
private theorem weakDeriv_jetSpace (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {y : Lp (E 3) 2 (volume.restrict Ω)} (hy : y ∈ jetSpace (volume.restrict Ω)) (j : Fin 2)
    {ψ : E 2 → ℝ} (hψ : IsTestFunctionOn Ω ψ) :
    ∫ x in Ω, y x 0 * partialDeriv j ψ x = -∫ x in Ω, y x j.succ * ψ x := by
  have hm := hΩ.measurableSet
  have hdc := continuous_partialDeriv hψ.1 j
  have m1 := memLp_test hb hm hdc
  have m2 := memLp_test hb hm hψ.1.continuous
  let Λ : Lp (E 3) 2 (volume.restrict Ω) →L[ℝ] ℝ :=
    (innerSL ℝ (cls _ (partialDeriv j ψ))).comp (coord _ 0) +
      (innerSL ℝ (cls _ ψ)).comp (coord _ j.succ)
  have hΛ : ∀ y, Λ y = (∫ x in Ω, y x 0 * partialDeriv j ψ x) + ∫ x in Ω, y x j.succ * ψ x := by
    intro y
    simp only [Λ, _root_.add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm, inner_eq_integral (coord_ae 0 y) (cls_ae m1), real_inner_comm,
      inner_eq_integral (coord_ae j.succ y) (cls_ae m2)]
  have hle : jetSpace (volume.restrict Ω) ≤ LinearMap.ker Λ.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) Λ.isClosed_ker
    rintro v ⟨φ, hφ, hv⟩
    change Λ v = 0
    have hφd := continuous_partialDeriv hφ.1 j
    have hcs : HasCompactSupport (partialDeriv j ψ) := hψ.2.1.fderiv_apply ℝ _
    have hz : ∀ x ∉ Ω, ψ x = 0 ∧ partialDeriv j ψ x = 0 := fun x hx =>
      ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h),
        image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2
          (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1) h))⟩
    have e1 : ∫ x in Ω, v x 0 * partialDeriv j ψ x = ∫ x, φ x * partialDeriv j ψ x := by
      refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ω) fun x hx => by rw [(hz x hx).2, mul_zero])
      filter_upwards [hv] with x hx
      simp [hx, jet]
    have e2 : ∫ x in Ω, v x j.succ * ψ x = ∫ x, partialDeriv j φ x * ψ x := by
      refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ω) fun x hx => by rw [(hz x hx).1, mul_zero])
      filter_upwards [hv] with x hx
      rw [hx]
      fin_cases j <;> simp [jet]
    rw [hΛ, e1, e2]
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E 2)))
      (f := φ) (g := ψ) (v := EuclideanSpace.single j (1 : ℝ))
      ((hφd.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
      ((hφ.1.continuous.mul hdc).integrable_of_hasCompactSupport hcs.mul_left)
      ((hφ.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
      (fun x _ => hφ.1.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)
    change (∫ x, φ x * partialDeriv j ψ x) = -∫ x, partialDeriv j φ x * ψ x at h
    rw [h, neg_add_cancel]
  have h0 : Λ y = 0 := hle hy
  rw [hΛ] at h0
  linarith

private theorem isWeakDerivOn_jetSpace (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {y : Lp (E 3) 2 (volume.restrict Ω)} (hy : y ∈ jetSpace (volume.restrict Ω)) (j : Fin 2)
    {f g : E 2 → ℝ} (hf : f =ᵐ[volume.restrict Ω] fun x => y x 0)
    (hg : g =ᵐ[volume.restrict Ω] fun x => y x j.succ) :
    IsWeakDerivOn Ω (Pi.single j 1) f g := by
  have hc : ∀ i, MemLp (fun x => y x i) 2 (volume.restrict Ω) := fun i =>
    (Lp.memLp y).eval_piLp i
  refine ⟨locInt_of_memLp ((memLp_congr_ae hf).2 (hc _)),
    locInt_of_memLp ((memLp_congr_ae hg).2 (hc _)), fun ψ hψ => ?_⟩
  have h := weakDeriv_jetSpace hΩ hb hy j hψ
  rw [mixedDeriv_single, integral_congr_ae (g := fun x => y x 0 * partialDeriv j ψ x) (by
    filter_upwards [hf] with x hx; rw [hx]), h, integral_congr_ae
    (f := fun x => g x * ψ x) (g := fun x => y x j.succ * ψ x) (by
    filter_upwards [hg] with x hx; rw [hx])]
  simp

private theorem restrict_cylinder (T : ℝ) (Ω : Set (E 2)) : volume.restrict (cylinder T Ω) =
    (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω) := by
  rw [Measure.prod_restrict]
  rfl

/-- Space-time functions with weak spatial derivatives form a curve in the jet space. -/
private theorem exists_jet_curve (hem : IsJet em) (hΩ : IsBoundedLipschitzDomain Ω)
    {F : Fin 3 → ℝ → E 2 → ℝ}
    (hF : ∀ i, MemLp (Function.uncurry (F i)) 2 (volume.restrict (cylinder T Ω)))
    (hw : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j : Fin 2,
      IsWeakDerivOn Ω (Pi.single j 1) (F 0 t) (F j.succ t)) :
    ∃ v : ℝ → V, MemLp v 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i,
        coord (volume.restrict Ω) i (em (v t))
          =ᵐ[volume.restrict Ω] F i t := by
  choose s hs hsF _ using fun i => exists_slices ((restrict_cylinder T Ω) ▸ hF i)
  let inj : Fin 3 → Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp (E 3) 2 (volume.restrict Ω) := fun i =>
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ) : E 3)).compLpL 2 _
  let W : ℝ → Lp (E 3) 2 (volume.restrict Ω) :=
      fun t => inj 0 (s 0 t) + inj 1 (s 1 t) + inj 2 (s 2 t)
  have hW : MemLp W 2 (volume.restrict (Ioo 0 T)) :=
    (((inj 0).comp_memLp' (hs 0)).add ((inj 1).comp_memLp' (hs 1))).add ((inj 2).comp_memLp' (hs 2))
  refine ⟨fun t => ContinuousLinearMap.adjoint em (W t),
    (ContinuousLinearMap.adjoint em).comp_memLp' hW, ?_⟩
  filter_upwards [hw, ae_all_iff.2 hsF] with t h1 h2
  have hWt : W t =ᵐ[volume.restrict Ω] fun x => !₂[F 0 t x, F 1 t x, F 2 t x] := by
    have k := fun i => (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ) : E 3)).coeFn_compLpL (s i t)
    filter_upwards [Lp.coeFn_add (inj 0 (s 0 t) + inj 1 (s 1 t)) (inj 2 (s 2 t)),
      Lp.coeFn_add (inj 0 (s 0 t)) (inj 1 (s 1 t)), k 0, k 1, k 2, h2 0, h2 1, h2 2]
      with x a b c d e f g h
    rw [a, Pi.add_apply, b, Pi.add_apply, c, d, e, f, g, h]
    ext i
    fin_cases i <;> simp
  have hm : ∀ i, MemLp (F i t) 2 (volume.restrict Ω) := fun i =>
    (memLp_congr_ae (h2 i)).1 (Lp.memLp _)
  have hmem : W t ∈ jetSpace (volume.restrict Ω) :=
    mem_jetSpace_of_isWeakDerivOn hΩ (hm 0) (D := fun j => F j.succ t) (fun j => hm _) h1 hWt
  intro i
  obtain ⟨y, hy⟩ := hem.surj _ hmem
  have hP : ContinuousLinearMap.adjoint em (W t) = y := ext_inner_right ℝ fun z => by
    rw [ContinuousLinearMap.adjoint_inner_left, ← hy, hem.inner]
  rw [hP, hy]
  refine (coord_ae i (W t)).trans ?_
  filter_upwards [hWt] with x hx
  rw [hx]
  fin_cases i <;> rfl

end Bridge

section Translate

variable {Ω : Set (E 2)} {T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {em : V →L[ℝ] Lp (E 3) 2 (volume.restrict Ω)}

/-- Weak identities extend from jets of test functions to the whole jet space. -/
private theorem weak_ext {μ : Measure (E 2)} {em : V →L[ℝ] Lp (E 3) 2 μ} (hem : IsJet em)
    {ζ : ℝ → V}
    (hζ : MemLp ζ 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) {a b : Lp ℝ 2 μ}
    (h : ∀ ψ, IsTestFunctionOn univ ψ → ∀ Ψ : V, (em Ψ) =ᵐ[μ] jet ψ →
      ⟪a, jval em Ψ⟫ = ⟪b, jval em Ψ⟫ + ∫ τ in Ioo 0 t, ⟪ζ τ, Ψ⟫) (Ψ : V) :
    ⟪a, jval em Ψ⟫ = ⟪b, jval em Ψ⟫ + ∫ τ in Ioo 0 t, ⟪ζ τ, Ψ⟫ := by
  have hi : IntegrableOn ζ (Ioo 0 t) := (hζ.integrable one_le_two).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
  set x : V := ContinuousLinearMap.adjoint (jval em) (a - b) - ∫ τ in Ioo 0 t, ζ τ
  have hx : ∀ Ψ : V, ⟪x, Ψ⟫ =
      ⟪a, jval em Ψ⟫ - (⟪b, jval em Ψ⟫ + ∫ τ in Ioo 0 t, ⟪ζ τ, Ψ⟫) := by
    intro Ψ
    have e : ∫ τ in Ioo 0 t, ⟪ζ τ, Ψ⟫ = ⟪∫ τ in Ioo 0 t, ζ τ, Ψ⟫ := by
      rw [real_inner_comm, ← integral_inner hi]
      simp only [real_inner_comm]
    rw [e, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_left]
    ring
  have hle : jetSpace μ ≤ LinearMap.ker (innerSL ℝ (em x)).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (innerSL ℝ (em x)).isClosed_ker
    rintro v ⟨ψ, hψ, hv⟩
    obtain ⟨Ψ, rfl⟩ := hem.surj v
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, hv⟩))
    have h1 := hx Ψ
    rw [h ψ hψ Ψ hv, sub_self, ← hem.inner] at h1
    exact h1
  have h0 : ⟪x, Ψ⟫ = 0 := by
    rw [← hem.inner]
    exact hle (hem.mem Ψ)
  rw [hx] at h0
  linarith

omit [CompleteSpace V] in
private theorem jval_ae {μ : Measure (E 2)} {em : V →L[ℝ] Lp (E 3) 2 μ} {ψ : E 2 → ℝ} {Ψ : V}
    (h : (em Ψ) =ᵐ[μ] jet ψ) : jval em Ψ =ᵐ[μ] ψ := by
  refine (coord_ae 0 (em Ψ)).trans ?_
  filter_upwards [h] with x hx
  rw [hx]
  simp [jet]

/-- `L` represents the Fokker–Planck form for the diffusion coefficients `s`. -/
private def Rep (P : Params) (s : Fin 2 → E 2 → ℝ) (em : V →L[ℝ] Lp (E 3) 2 (volume.restrict Ω))
    (L : (Fin 3 → ℝ) → V →L[ℝ] V) : Prop :=
  ∀ (w : Fin 3 → ℝ) (v ψ : V),
    Integrable (fun x => flux P s (fun j => partialDeriv j (s j)) w x
      ((em v) x) ((em ψ) x))
      (volume.restrict Ω) ∧
    ∫ x in Ω, flux P s (fun j => partialDeriv j (s j)) w x
      ((em v) x) ((em ψ) x) =
        ⟪L w v, ψ⟫

variable {P : Params} {s : Fin 2 → E 2 → ℝ}
  {L : (Fin 3 → ℝ) → V →L[ℝ] V}
  {box : Set (Fin 3 → ℝ)} {c l C : ℝ} {U : ℝ → Fin 3 → ℝ}

omit [CompleteSpace V] in
private theorem inner_rep (hL : Rep P s em L) {w : Fin 3 → ℝ} {v Ψ : V}
    {ψ : E 2 → ℝ} (hΨ : (em Ψ) =ᵐ[volume.restrict Ω] jet ψ)
    {f : E 2 → ℝ} {D : Fin 2 → E 2 → ℝ} (hf : jval em v =ᵐ[volume.restrict Ω] f)
    (hD : ∀ j : Fin 2, coord (volume.restrict Ω) j.succ (em v)
      =ᵐ[volume.restrict Ω] D j) :
    ⟪-L w v, Ψ⟫ = -∫ x in Ω, ∑ j, ((s j x * D j x + partialDeriv j (s j) x * f x) / 2 -
      drift P x w j * f x) * partialDeriv j ψ x := by
  rw [inner_neg_left, ← (hL w v Ψ).2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf, hD 0, hD 1, coord_ae 0 (em v),
    coord_ae 1 (em v),
    coord_ae 2 (em v), hΨ] with x a0 a1 a2 b0 b1 b2 e
  have a0' : coord (volume.restrict Ω) 0 (em v) x = f x := a0
  have a1' : coord (volume.restrict Ω) 1 (em v) x = D 0 x := a1
  have a2' : coord (volume.restrict Ω) 2 (em v) x = D 1 x := a2
  rw [e, flux, ← b0, ← b1, ← b2, a0', a1', a2', Fin.sum_univ_two]
  simp [jet]

/-- States are evolutions in the jet space. -/
private theorem state_evol (hem : IsJet em) (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 ≤ T)
    (hL : Rep P s em L)
    (hc : ControlOp (jval em) box L c l C) (hU : IsCtrl T box U)
    {f₀ : E 2 → ℝ} {f : ℝ → E 2 → ℝ}
    (hf : IsDiagonalNoFluxWeakSolution Ω T (fun _ x j => s j x) (fun t x => drift P x (U t)) f₀ f) :
    ∃ v, Evol (jval em) T (fun t => cls (volume.restrict Ω) (f t)) v
      (fun t => -L (U t) (v t)) ∧
        cls (volume.restrict Ω) (f 0) = cls (volume.restrict Ω) f₀ := by
  obtain ⟨h0, hC, hfm, Df, hDf, hw, hweak⟩ := hf
  obtain ⟨v, hv, hvF⟩ := exists_jet_curve (T := T) hem hΩ (F := ![f, Df 0, Df 1])
    (fun i => by fin_cases i; exacts [hfm, hDf 0, hDf 1]) (by
      filter_upwards [hw] with t ht j
      fin_cases j
      exacts [ht 0, ht 1])
  have hζ : MemLp (fun t => -L (U t) (v t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((hc.coeff hU).memLp hv).neg
  have hmem : ∀ t ∈ Icc 0 T, MemLp (f t) 2 (volume.restrict Ω) := fun t ht => (hC.1 t ht).1
  have key : ∀ t ∈ Icc 0 T, ∀ Ψ, ⟪cls (volume.restrict Ω) (f t), jval em Ψ⟫ =
      ⟪cls (volume.restrict Ω) f₀, jval em Ψ⟫ +
        ∫ τ in Ioo 0 t, ⟪-L (U τ) (v τ), Ψ⟫ := fun t ht => weak_ext hem hζ ht fun ψ hψ Ψ hΨ => by
    rw [inner_eq_integral (cls_ae (hmem t ht)) (jval_ae hΨ),
      inner_eq_integral (cls_ae h0) (jval_ae hΨ), hweak ψ hψ t ht, sub_eq_add_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hvF]
      with τ hτ
    exact (inner_rep hL hΨ (hτ 0) (D := fun j => Df j τ) fun j => by
      fin_cases j
      exacts [hτ 1, hτ 2]).symm
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have k0 : ∀ Ψ, ⟪cls (volume.restrict Ω) (f 0), jval em Ψ⟫ =
      ⟪cls (volume.restrict Ω) f₀, jval em Ψ⟫ := fun Ψ => by
    simpa using key 0 hz Ψ
  refine ⟨v, ⟨continuousOn_cls hΩ.1 hC, hv, hζ, ?_, fun t ht Ψ => by rw [key t ht, k0]⟩, ?_⟩
  · filter_upwards [hvF, ae_restrict_mem measurableSet_Ioo] with t h1 h2
    exact Lp.ext ((h1 0).trans (cls_ae (hmem t (Ioo_subset_Icc_self h2))).symm)
  · refine sub_eq_zero.1 (jval_dense hem hΩ.1 hΩ.2.1 _ fun Ψ => ?_)
    rw [real_inner_comm, inner_sub_left, k0, sub_self]

private theorem integral_split {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∫ τ in Ioo t T, g τ = (∫ τ in Ioo 0 T, g τ) - ∫ τ in Ioo 0 t, g τ := by
  have h1 : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (hg.mono_set (Ioo_subset_Ioo_right ht.2))
  have h2 : IntervalIntegrable g volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2).2 (hg.mono_set (Ioo_subset_Ioo_left ht.1))
  have h := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.2,
    intervalIntegral.integral_of_le (ht.1.trans ht.2)] at h
  simp only [integral_Ioc_eq_integral_Ioo] at h
  linarith

/-- The integrand of the adjoint equation as a functional on the jet space. -/
private theorem inner_adjoint_rep (hL : Rep P s em L) {w : Fin 3 → ℝ} {v Ψ : V} {ψ : E 2 → ℝ}
    (hΨ : (em Ψ) =ᵐ[volume.restrict Ω] jet ψ) {γ : Lp ℝ 2 (volume.restrict Ω)} {g : E 2 → ℝ}
    (hγ : γ =ᵐ[volume.restrict Ω] g) {D : Fin 2 → E 2 → ℝ}
    (hD : ∀ j : Fin 2, coord (volume.restrict Ω) j.succ (em v) =ᵐ[volume.restrict Ω] D j) :
    ∫ x in Ω, (g x * ψ x - ψ x * ∑ j, drift P x w j * D j x +
      ∑ j, D j x * (partialDeriv j (s j) x * ψ x + s j x * partialDeriv j ψ x) / 2) =
        ⟪ContinuousLinearMap.adjoint (L w) v + ContinuousLinearMap.adjoint (jval em) γ, Ψ⟫ := by
  have e1 : Integrable (fun x => g x * ψ x) (volume.restrict Ω) ∧
      ∫ x in Ω, g x * ψ x = ⟪γ, jval em Ψ⟫ := by
    refine ⟨?_, (inner_eq_integral hγ (jval_ae hΨ)).symm⟩
    refine (integrable_inner (Lp.memLp γ) (Lp.memLp (jval em Ψ))).congr ?_
    filter_upwards [hγ, jval_ae hΨ] with x a b
    rw [a, b, RCLike.inner_apply, conj_trivial, mul_comm]
  have e2 := hL w Ψ v
  have e3 : ⟪ContinuousLinearMap.adjoint (L w) v + ContinuousLinearMap.adjoint (jval em) γ, Ψ⟫ =
      ⟪γ, jval em Ψ⟫ + ⟪L w Ψ, v⟫ := by
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm v, add_comm]
  rw [e3, ← e1.2, ← e2.2, ← integral_add e1.1 e2.1]
  refine integral_congr_ae ?_
  filter_upwards [hD 0, hD 1, coord_ae 1 (em v), coord_ae 2 (em v), hΨ] with x a1 a2 b1 b2 e
  have a1' : coord (volume.restrict Ω) 1 (em v) x = D 0 x := a1
  have a2' : coord (volume.restrict Ω) 2 (em v) x = D 1 x := a2
  rw [e, flux, ← b1, ← b2, a1', a2', Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [jet, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Backward weak identities with a terminal value give forward ones. -/
private theorem backward_weak (hem : IsJet em) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hT : 0 ≤ T)
    {ζ : ℝ → V} (hζ : MemLp ζ 2 (volume.restrict (Ioo 0 T)))
    {u : ℝ → Lp ℝ 2 (volume.restrict Ω)} {k : Lp ℝ 2 (volume.restrict Ω)}
    (h : ∀ t ∈ Icc 0 T, ∀ ψ, IsTestFunctionOn univ ψ → ∀ Ψ : V,
      (em Ψ) =ᵐ[volume.restrict Ω] jet ψ →
        ⟪u t, jval em Ψ⟫ = ⟪k, jval em Ψ⟫ - ∫ τ in Ioo t T, ⟪ζ τ, Ψ⟫) :
    (∀ t ∈ Icc 0 T, ∀ Ψ : V,
      ⟪u t, jval em Ψ⟫ = ⟪u 0, jval em Ψ⟫ + ∫ τ in Ioo 0 t, ⟪ζ τ, Ψ⟫) ∧ u T = k := by
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hgi : ∀ Ψ, IntegrableOn (fun τ => ⟪ζ τ, Ψ⟫) (Ioo 0 T) := fun Ψ =>
    (hζ.integrable one_le_two).inner_const Ψ
  refine ⟨fun t ht => weak_ext hem hζ ht fun ψ hψ Ψ hΨ => ?_, ?_⟩
  · rw [h t ht ψ hψ Ψ hΨ, h 0 hz ψ hψ Ψ hΨ, integral_split (hgi Ψ) ht]
    ring
  · have h1 := weak_ext (a := u T) (b := k) hem hζ hz fun ψ hψ Ψ hΨ => by
      rw [h T ⟨hT, le_rfl⟩ ψ hψ Ψ hΨ]
      simp
    refine sub_eq_zero.1 (jval_dense hem hΩ hb _ fun Ψ => ?_)
    rw [real_inner_comm, inner_sub_left, h1 Ψ]
    simp

/-- The adjoint equation as a weak identity in the jet space. -/
private theorem adjoint_weak (hem : IsJet em) (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 ≤ T)
    (hL : Rep P s em L) {K : E 2 → ℝ} {G : ℝ → E 2 → ℝ} {q : ℝ → E 2 → ℝ}
    {Dq : Fin 2 → ℝ → E 2 → ℝ} {g : ℝ → Lp ℝ 2 (volume.restrict Ω)} {v ζ : ℝ → V}
    (hζe : ∀ t, ζ t = ContinuousLinearMap.adjoint (L (U t)) (v t) +
      ContinuousLinearMap.adjoint (jval em) (g t))
    (hζ : MemLp ζ 2 (volume.restrict (Ioo 0 T)))
    (hgG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), g t =ᵐ[volume.restrict Ω] G t)
    (hK : MemLp K 2 (volume.restrict Ω)) (hC : MemCSobolev 0 T Ω q)
    (hvD : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j : Fin 2,
      coord (volume.restrict Ω) j.succ (em (v t)) =ᵐ[volume.restrict Ω] Dq j t)
    (hweak : ∀ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ → ∀ t ∈ Icc 0 T,
      ∫ x in Ω, q t x * ψ x = -(∫ x in Ω, K x * ψ x) - ∫ τ in Ioo t T, ∫ x in Ω,
        (G τ x * ψ x - ψ x * ∑ j, drift P x (U τ) j * Dq j τ x +
          ∑ j, Dq j τ x * (partialDeriv j (s j) x * ψ x + s j x * partialDeriv j ψ x) / 2)) :
    (∀ t ∈ Icc 0 T, ∀ Ψ : V, ⟪cls (volume.restrict Ω) (q t), jval em Ψ⟫ =
      ⟪cls (volume.restrict Ω) (q 0), jval em Ψ⟫ + ∫ τ in Ioo 0 t, ⟪ζ τ, Ψ⟫) ∧
      cls (volume.restrict Ω) (q T) = -cls (volume.restrict Ω) K := by
  refine backward_weak (u := fun t => cls (volume.restrict Ω) (q t)) hem hΩ.1 hΩ.2.1 hT hζ ?_
  intro t ht ψ hψ Ψ hΨ
  rw [inner_neg_left, inner_eq_integral (cls_ae (hC.1 t ht).1) (jval_ae hΨ),
    inner_eq_integral (cls_ae hK) (jval_ae hΨ), hweak ψ hψ t ht]
  congr 1
  refine integral_congr_ae ?_
  have hle : volume.restrict (Ioo t T) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left ht.1) le_rfl
  filter_upwards [ae_mono hle hvD, ae_mono hle hgG] with τ a b
  rw [hζe τ]
  exact inner_adjoint_rep hL hΨ b a

/-- Adjoint states are evolutions in the jet space. -/
private theorem adjoint_evol (hem : IsJet em) (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 ≤ T)
    (hL : Rep P s em L) (hc : ControlOp (jval em) box L c l C) (hU : IsCtrl T box U)
    {K : E 2 → ℝ} {G : ℝ → E 2 → ℝ} {q : ℝ → E 2 → ℝ} {Dq : Fin 2 → ℝ → E 2 → ℝ}
    {g : ℝ → Lp ℝ 2 (volume.restrict Ω)} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hgG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), g t =ᵐ[volume.restrict Ω] G t)
    (hK : MemLp K 2 (volume.restrict Ω)) (hC : MemCSobolev 0 T Ω q)
    (hqm : MemLp (Function.uncurry q) 2 (volume.restrict (cylinder T Ω)))
    (hDq : ∀ j, MemLp (Function.uncurry (Dq j)) 2 (volume.restrict (cylinder T Ω)))
    (hw : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j, IsWeakDerivOn Ω (Pi.single j 1) (q t) (Dq j t))
    (hweak : ∀ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ → ∀ t ∈ Icc 0 T,
      ∫ x in Ω, q t x * ψ x = -(∫ x in Ω, K x * ψ x) - ∫ τ in Ioo t T, ∫ x in Ω,
        (G τ x * ψ x - ψ x * ∑ j, drift P x (U τ) j * Dq j τ x +
          ∑ j, Dq j τ x * (partialDeriv j (s j) x * ψ x + s j x * partialDeriv j ψ x) / 2)) :
    ∃ v, Evol (jval em) T (fun t => cls (volume.restrict Ω) (q t)) v
      (fun t => ContinuousLinearMap.adjoint (L (U t)) (v t) +
        ContinuousLinearMap.adjoint (jval em) (g t)) ∧
      cls (volume.restrict Ω) (q T) = -cls (volume.restrict Ω) K ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j : Fin 2,
        coord (volume.restrict Ω) j.succ (em (v t)) =ᵐ[volume.restrict Ω] Dq j t := by
  obtain ⟨v, hv, hvF⟩ := exists_jet_curve (T := T) hem hΩ (F := ![q, Dq 0, Dq 1])
    (fun i => by fin_cases i; exacts [hqm, hDq 0, hDq 1]) (by
      filter_upwards [hw] with t ht j
      fin_cases j
      exacts [ht 0, ht 1])
  have hvD : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j : Fin 2,
      coord (volume.restrict Ω) j.succ (em (v t)) =ᵐ[volume.restrict Ω] Dq j t := by
    filter_upwards [hvF] with t ht j
    fin_cases j
    exacts [ht 1, ht 2]
  have hζ : MemLp (fun t => ContinuousLinearMap.adjoint (L (U t)) (v t) +
      ContinuousLinearMap.adjoint (jval em) (g t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((hc.coeff hU).adjoint.memLp hv).add
      ((ContinuousLinearMap.adjoint (jval em)).comp_memLp' hg)
  obtain ⟨h1, h2⟩ := adjoint_weak hem hΩ hT hL (fun _ => rfl) hζ hgG hK hC hvD hweak
  refine ⟨v, ⟨continuousOn_cls hΩ.1 hC, hv, hζ, ?_, h1⟩, h2, hvD⟩
  filter_upwards [hvF, ae_restrict_mem measurableSet_Ioo] with t a b
  exact Lp.ext ((a 0).trans (cls_ae (hC.1 t (Ioo_subset_Icc_self b)).1).symm)

omit [CompleteSpace V] in
/-- Evolutions in the jet space are states. -/
private theorem exists_state (hem : IsJet em) (hΩ : IsBoundedLipschitzDomain Ω) (hL : Rep P s em L)
    {f₀ : E 2 → ℝ} (h₀ : MemLp f₀ 2 (volume.restrict Ω))
    {u : ℝ → Lp ℝ 2 (volume.restrict Ω)} {v : ℝ → V}
    (h : Evol (jval em) T u v fun t => -L (U t) (v t))
    (hu0 : u 0 = cls (volume.restrict Ω) f₀) :
    ∃ g : ℝ → E 2 → ℝ, IsDiagonalNoFluxWeakSolution Ω T (fun _ x j => s j x)
      (fun t x => drift P x (U t)) f₀ g ∧ ∀ t, u t =ᵐ[volume.restrict Ω] g t := by
  classical
  choose F hF hFs using fun i => exists_joint
    (((coord (volume.restrict Ω) i).comp em).comp_memLp'
      h.memv)
  set g : ℝ → E 2 → ℝ := fun t =>
    if u t =ᵐ[volume.restrict Ω] fun x => F 0 (t, x) then fun x => F 0 (t, x) else u t with hgd
  have hg : ∀ t, u t =ᵐ[volume.restrict Ω] g t := by
    intro t
    by_cases ht : u t =ᵐ[volume.restrict Ω] fun x => F 0 (t, x)
    · simp only [hgd, ite_eq_left ht]
      exact ht
    · simp only [hgd, ite_eq_right ht]
      exact EventuallyEq.refl _ _
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t =ᵐ[volume.restrict Ω] fun x => F 0 (t, x) := by
    filter_upwards [h.link, hFs 0] with t a b
    rw [← a]
    exact b
  have hgF : Function.uncurry g =ᵐ[(volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)] F 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood] with p hp
    simp only [Function.uncurry, hgd, ite_eq_left hp]
  refine ⟨g, ⟨h₀, memCSobolev_of_continuousOn hΩ.1 h.cont hg, ?_,
    fun j t x => F j.succ (t, x), fun j => ?_, ?_, fun ψ hψ t ht => ?_⟩, hg⟩
  · rw [restrict_cylinder]
    exact (memLp_congr_ae hgF).2 (hF 0)
  · rw [restrict_cylinder]
    exact hF j.succ
  · filter_upwards [h.link, ae_all_iff.2 hFs] with t a b j
    refine isWeakDerivOn_jetSpace hΩ.1 hΩ.2.1 (hem.mem (v t)) j ((hg t).symm.trans ?_)
      ((b j.succ).symm.trans (coord_ae j.succ (em (v t))))
    rw [← a]
    exact coord_ae 0 (em (v t))
  · obtain ⟨Ψ, hΨ, hjΨ⟩ := exists_jet hem hΩ.2.1 hΩ.1.measurableSet hψ
    have h1 := h.weak t ht Ψ
    rw [hu0, inner_eq_integral (hg t) hjΨ, inner_eq_integral (cls_ae h₀) hjΨ] at h1
    rw [h1, sub_eq_add_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae ?_
    have hle : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
    filter_upwards [ae_mono hle h.link, ae_mono hle (ae_all_iff.2 hFs)] with τ a b
    exact inner_rep hL hΨ (a ▸ hg τ) fun j => b j.succ

end Translate

/-- A function constant in the interior of an interval has variation at most the two jumps. -/
private theorem eVariationOn_const_interior {f : ℝ → ℝ} {a b c B : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Ioo a b, f t = c) (ha : |f a - c| ≤ B) (hb : |f b - c| ≤ B) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (2 * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans ha
  obtain ⟨m, hm⟩ := exists_between hab
  set φ : ℝ → ℝ := fun t => if t = a then a else if t = b then b else m with hφ
  have hfφ : EqOn f (f ∘ φ) (Icc a b) := by
    intro t ht
    simp only [hφ, Function.comp_apply]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rw [hf t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩, hf m hm]
  have hmono : MonotoneOn φ (Icc a b) := by
    intro s hs t ht hst
    simp only [hφ]
    have := hm.1
    have := hm.2
    have := hs.1
    have := hs.2
    have := ht.1
    have := ht.2
    split_ifs <;> grind
  have hmaps : MapsTo φ (Icc a b) ({a, m} ∪ {m, b}) := by
    intro t _
    simp only [hφ]
    split_ifs <;> simp
  have hg : IsGreatest ({a, m} : Set ℝ) m := ⟨by simp, by
    rintro x (rfl | rfl)
    exacts [hm.1.le, le_rfl]⟩
  have hl : IsLeast ({m, b} : Set ℝ) m := ⟨by simp, by
    rintro x (rfl | rfl)
    exacts [le_rfl, hm.2.le]⟩
  rw [eVariationOn.congr hfφ]
  refine (eVariationOn.comp_le_of_monotoneOn f φ hmono hmaps).trans ?_
  rw [eVariationOn.union f hg hl, eVariationOn.pair, eVariationOn.pair, hf m hm, two_mul,
    ENNReal.ofReal_add hB hB, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, abs_sub_comm c]
  exact add_le_add (ENNReal.ofReal_le_ofReal ha) (ENNReal.ofReal_le_ofReal hb)

/-- Replacing a control by a constant on an open subinterval raises its variation by at most
the two jumps. -/
private theorem eVariationOn_needle {f : ℝ → ℝ} {T a b c B : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ T) (h1 : |f a - c| ≤ B) (h2 : |f b - c| ≤ B) :
    eVariationOn (fun t => if t ∈ Ioo a b then c else f t) (Icc 0 T) ≤
      eVariationOn f (Icc 0 T) + ENNReal.ofReal (2 * B) := by
  set g : ℝ → ℝ := fun t => if t ∈ Ioo a b then c else f t with hg
  have e1 : ∀ h : ℝ → ℝ, eVariationOn h (Icc 0 a) + eVariationOn h (Icc a b) +
      eVariationOn h (Icc b T) = eVariationOn h (Icc 0 T) := by
    intro h
    have h3 := eVariationOn.Icc_add_Icc h (s := univ) ha hab.le (mem_univ a)
    have h4 := eVariationOn.Icc_add_Icc h (s := univ) (ha.trans hab.le) hb (mem_univ b)
    simp only [univ_inter] at h3 h4
    rw [h3, h4]
  rw [← e1 g, ← e1 f]
  have e2 : eVariationOn g (Icc 0 a) = eVariationOn f (Icc 0 a) :=
    eVariationOn.eq_of_eqOn fun t ht => ite_eq_right fun h => absurd h.1 (not_lt.2 ht.2)
  have e3 : eVariationOn g (Icc b T) = eVariationOn f (Icc b T) :=
    eVariationOn.eq_of_eqOn fun t ht => ite_eq_right fun h => absurd h.2 (not_lt.2 ht.1)
  have e4 : eVariationOn g (Icc a b) ≤ ENNReal.ofReal (2 * B) := by
    refine eVariationOn_const_interior hab (fun t ht => ite_eq_left ht) ?_ ?_
    · simpa [hg] using h1
    · simpa [hg] using h2
  rw [e2, e3]
  calc _ ≤ eVariationOn f (Icc 0 a) + ENNReal.ofReal (2 * B) + eVariationOn f (Icc b T) := by
        gcongr
    _ ≤ eVariationOn f (Icc 0 a) + eVariationOn f (Icc a b) + eVariationOn f (Icc b T) +
        ENNReal.ofReal (2 * B) := by
        rw [add_right_comm]
        gcongr
        exact le_self_add

private theorem aestronglyMeasurable_of_variation {f : ℝ → ℝ} {T M : ℝ}
    (hf : eVariationOn f (Icc 0 T) ≤ ENNReal.ofReal M) :
    AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) := by
  have hb : LocallyBoundedVariationOn f (Icc 0 T) :=
    (show BoundedVariationOn f (Icc 0 T) from (hf.trans_lt ENNReal.ofReal_lt_top).ne)
      |>.locallyBoundedVariationOn
  obtain ⟨p, q, hp, hq, rfl⟩ := hb.exists_monotoneOn_sub_monotoneOn
  have h : AEMeasurable (p - q) (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hp).sub
      (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hq)
  exact (h.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable

section Assembly

variable {Ω : Set (E 2)} {T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {em : V →L[ℝ] Lp (E 3) 2 (volume.restrict Ω)}
  {P : Params} {s : Fin 2 → E 2 → ℝ} {L : (Fin 3 → ℝ) → V →L[ℝ] V}

omit [CompleteSpace V] in
/-- The Fokker–Planck form satisfies a Gårding inequality, uniformly on the control box. -/
private theorem exists_garding (hem : IsJet em) (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hd : ∀ j, Continuous (partialDeriv j (s j))) {c : ℝ} (hc : 0 < c)
    (hell : ∀ x ∈ Ω, ∀ j, c ≤ s j x) (ub : Fin 3 → ℝ) (hL : Rep P s em L) :
    ∃ l, 0 ≤ l ∧ ∀ w ∈ controlBox ub, ∀ v,
      c / 4 * ‖v‖ ^ 2 ≤ ⟪L w v, v⟫ + l * ‖jval em v‖ ^ 2 := by
  have hK : ∀ j : Fin 2, ∃ K, ∀ p ∈ closure Ω ×ˢ controlBox ub,
      ‖partialDeriv j (s j) p.1 / 2 - drift P p.1 p.2 j‖ ≤ K := fun j =>
    (hb.isCompact_closure.prod (isCompact_controlBox ub)).exists_bound_of_continuousOn
      ((((hd j).comp continuous_fst).div_const 2).sub (continuous_drift P j)).continuousOn
  choose K hK using hK
  refine ⟨2 * (max (K 0) (K 1)) ^ 2 / c + c / 4, by positivity, fun w hw v => ?_⟩
  have hn : ‖v‖ ^ 2 = ‖em v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hem.inner]
  have i1 : Integrable (fun x => ‖em v x‖ ^ 2) (volume.restrict Ω) := integrable_sq (Lp.memLp _)
  have i2 : Integrable (fun x => ‖jval em v x‖ ^ 2) (volume.restrict Ω) :=
    integrable_sq (Lp.memLp _)
  rw [← (hL w v v).2, hn, norm_sq_eq, norm_sq_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hL w v v).1 (i2.const_mul _)]
  refine integral_mono_ae (i1.const_mul _) ((hL w v v).1.add (i2.const_mul _)) ?_
  filter_upwards [ae_restrict_mem hm, coord_ae 0 (em v)] with x hx h0
  have h0' : jval em v x = em v x 0 := h0
  rw [h0', Real.norm_eq_abs (em v x 0), sq_abs]
  refine flux_self_ge hc (hell x hx) (fun j => ?_) _
  refine (hK j (x, w) ⟨subset_closure hx, hw⟩).trans ?_
  fin_cases j
  exacts [le_max_left _ _, le_max_right _ _]

private theorem integrable_cont_mul (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    {a : E 2 → ℝ}
    (ha : Continuous a) {f g : E 2 → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    Integrable (fun x => a x * (f x * g x)) (volume.restrict Ω) := by
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine (hf.integrable_mul hg).bdd_mul (c := B) ha.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  exact hB x (subset_closure hx)

/-- The integrand of the Hamiltonian is integrable. -/
private theorem integrable_hamiltonian (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} (hσs : ∀ x w j, σsq x w j = s j x)
    (hs : ∀ j, Continuous (s j)) {f : E 2 → ℝ} {D D2 : Fin 2 → E 2 → ℝ}
    (mf : MemLp f 2 (volume.restrict Ω)) (mD : ∀ j, MemLp (D j) 2 (volume.restrict Ω))
    (mD2 : ∀ j, MemLp (D2 j) 2 (volume.restrict Ω)) (w : Fin 3 → ℝ) :
    Integrable (fun x => f x * ∑ j, drift P x w j * D j x +
      ∑ j, f x * σsq x w j * D2 j x / 2) (volume.restrict Ω) := by
  have k : ∀ j, Continuous fun x => drift P x w j := fun j =>
    (continuous_drift P j).comp (continuous_id.prodMk continuous_const)
  refine (((integrable_cont_mul hb hm (k 0) mf (mD 0)).add
    (integrable_cont_mul hb hm (k 1) mf (mD 1))).add
    ((integrable_cont_mul hb hm ((hs 0).div_const 2) mf (mD2 0)).add
    (integrable_cont_mul hb hm ((hs 1).div_const 2) mf (mD2 1)))).congr
    (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Fin.sum_univ_two, hσs]
  ring

omit [CompleteSpace V] in
/-- The control part of the forms is the control part of the Hamiltonian. -/
private theorem flux_sub_ae {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} (hσs : ∀ x w j, σsq x w j = s j x)
    {vf vq : V} {f : E 2 → ℝ} {D D2 : Fin 2 → E 2 → ℝ} (d : Fin 2 → E 2 → ℝ)
    (hf : jval em vf =ᵐ[volume.restrict Ω] f)
    (hD : ∀ j : Fin 2, coord (volume.restrict Ω) j.succ (em vq) =ᵐ[volume.restrict Ω] D j)
    (w w' : Fin 3 → ℝ) : ∀ᵐ x ∂volume.restrict Ω,
      flux P s d w x (em vf x) (em vq x) - flux P s d w' x (em vf x) (em vq x) =
        (f x * ∑ j, drift P x w' j * D j x + ∑ j, f x * σsq x w' j * D2 j x / 2) -
          (f x * ∑ j, drift P x w j * D j x + ∑ j, f x * σsq x w j * D2 j x / 2) := by
  filter_upwards [hf, hD 0, hD 1, coord_ae 0 (em vf), coord_ae 1 (em vq),
    coord_ae 2 (em vq)] with x a0 a1 a2 b0 b1 b2
  have a0' : coord (volume.restrict Ω) 0 (em vf) x = f x := a0
  have a1' : coord (volume.restrict Ω) 1 (em vq) x = D 0 x := a1
  have a2' : coord (volume.restrict Ω) 2 (em vq) x = D 1 x := a2
  rw [flux, flux, ← b0, ← b1, ← b2, a0', a1', a2']
  simp only [Fin.sum_univ_two, hσs]
  ring

private theorem integral_exchange {α : Type*} [MeasurableSpace α] {m : Measure α}
    {F F' A A' : α → ℝ}
    {r r' : ℝ} (kF : Integrable F m ∧ ∫ x, F x ∂m = r) (kF' : Integrable F' m ∧ ∫ x, F' x ∂m = r')
    (hA : Integrable A m) (hA' : Integrable A' m) (h : ∀ᵐ x ∂m, F x - F' x = A' x - A x) :
    r - r' = (∫ x, A' x ∂m) - ∫ x, A x ∂m := by
  rw [← kF.2, ← kF'.2, ← integral_sub kF.1 kF'.1, ← integral_sub hA' hA]
  exact integral_congr_ae h

omit [CompleteSpace V] in
/-- Hamiltonian increments are values of increments of the operators. -/
private theorem hamiltonian_sub (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} (hσs : ∀ x w j, σsq x w j = s j x)
    (hs : ∀ j, Continuous (s j)) (hL : Rep P s em L) (ℓ : (Fin 3 → ℝ) → ℝ) {vf vq : V}
    {f : E 2 → ℝ} {Dq D2q : Fin 2 → E 2 → ℝ} (hf : jval em vf =ᵐ[volume.restrict Ω] f)
    (hDq : ∀ j : Fin 2, coord (volume.restrict Ω) j.succ (em vq) =ᵐ[volume.restrict Ω] Dq j)
    (hD2q : ∀ j, MemLp (D2q j) 2 (volume.restrict Ω)) (w w' : Fin 3 → ℝ) :
    hamiltonian P σsq ℓ Ω f Dq D2q w - hamiltonian P σsq ℓ Ω f Dq D2q w' =
      ℓ w - ℓ w' + ⟪(L w - L w') vf, vq⟫ := by
  have mf : MemLp f 2 (volume.restrict Ω) := (memLp_congr_ae hf).1 (Lp.memLp _)
  have mD : ∀ j, MemLp (Dq j) 2 (volume.restrict Ω) := fun j =>
    (memLp_congr_ae (hDq j)).1 (Lp.memLp _)
  have h := integral_exchange (hL w vf vq) (hL w' vf vq)
    (integrable_hamiltonian (P := P) hb hm hσs hs mf mD hD2q w)
    (integrable_hamiltonian (P := P) hb hm hσs hs mf mD hD2q w')
    (flux_sub_ae hσs _ hf hDq w w')
  rw [_root_.sub_apply, inner_sub_left, h, hamiltonian, hamiltonian]
  ring

/-- The running penalty as an integral of inner products. -/
private theorem running_cost {G f : ℝ → E 2 → ℝ}
    (hG : MemLp (Function.uncurry G) 2 (volume.restrict (cylinder T Ω)))
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T Ω)))
    {g u : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), g t =ᵐ[volume.restrict Ω] G t)
    (hu : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] f t) :
    Integrable (fun t => ⟪g t, u t⟫) (volume.restrict (Ioo 0 T)) ∧
      ∫ t in Ioo 0 T, ⟪g t, u t⟫ = ∫ z in cylinder T Ω, G z.1 z.2 * f z.1 z.2 := by
  rw [restrict_cylinder] at hG hf ⊢
  have hi : Integrable (fun z : ℝ × E 2 => G z.1 z.2 * f z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := hG.integrable_mul hf
  have hae : (fun t => ∫ x in Ω, G t x * f t x) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => ⟪g t, u t⟫ := by
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t a b
    exact (inner_eq_integral a (hu t (Ioo_subset_Icc_self b))).symm
  exact ⟨hi.integral_prod_left.congr hae, by rw [← integral_congr_ae hae, integral_prod _ hi]⟩

/-- Cost increments in terms of the curves in `L²(Ω)`. -/
private theorem cost_sub (hT : 0 ≤ T) {ℓ : (Fin 3 → ℝ) → ℝ} {K : E 2 → ℝ} {G f f' : ℝ → E 2 → ℝ}
    {U U' : ℝ → Fin 3 → ℝ} {g u u' : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hK : MemLp K 2 (volume.restrict Ω))
    (hG : MemLp (Function.uncurry G) 2 (volume.restrict (cylinder T Ω)))
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T Ω)))
    (hf' : MemLp (Function.uncurry f') 2 (volume.restrict (cylinder T Ω)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), g t =ᵐ[volume.restrict Ω] G t)
    (hu : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] f t)
    (hu' : ∀ t ∈ Icc 0 T, u' t =ᵐ[volume.restrict Ω] f' t)
    (hℓ : IntegrableOn (fun t => ℓ (U t)) (Ioo 0 T))
    (hℓ' : IntegrableOn (fun t => ℓ (U' t)) (Ioo 0 T)) :
    cost ℓ K G Ω T f' U' - cost ℓ K G Ω T f U = (∫ t in Ioo 0 T, (ℓ (U' t) - ℓ (U t))) +
      (-⟪-cls (volume.restrict Ω) K, u' T - u T⟫ + ∫ t in Ioo 0 T, ⟪g t, u' t - u t⟫) := by
  obtain ⟨i1, e1⟩ := running_cost hG hf hg hu
  obtain ⟨i2, e2⟩ := running_cost hG hf' hg hu'
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  simp only [inner_sub_right, inner_neg_left]
  rw [integral_sub hℓ' hℓ, integral_sub i2 i1, e1, e2,
    inner_eq_integral (cls_ae hK) (hu T hTT), inner_eq_integral (cls_ae hK) (hu' T hTT), cost, cost]
  ring

/-- The projection of a control value to the box. -/
private def toBox (ub w : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => max 0 (min (ub i) (w i))

private theorem continuous_toBox (ub : Fin 3 → ℝ) : Continuous (toBox ub) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

private theorem toBox_mem {ub : Fin 3 → ℝ} (hub : ∀ i, 0 ≤ ub i) (w : Fin 3 → ℝ) :
    toBox ub w ∈ controlBox ub := fun i =>
  ⟨le_max_left _ _, max_le (hub i) (min_le_left _ _)⟩

private theorem toBox_of_mem {ub w : Fin 3 → ℝ} (hw : w ∈ controlBox ub) : toBox ub w = w := by
  funext i
  rw [toBox, min_eq_right (hw i).2, max_eq_right (hw i).1]

/-- Admissible controls are measurable controls with values in the box. -/
private theorem isCtrl_of_admissible {ub : Fin 3 → ℝ} {M : ℝ} {U : ℝ → Fin 3 → ℝ}
    (hU : U ∈ admissibleControls T ub M) : IsCtrl T (controlBox ub) U where
  meas := (AEMeasurable.of_eval fun i =>
    (aestronglyMeasurable_of_variation (hU.2 i)).aemeasurable).aestronglyMeasurable
  mem := hU.1

/-- Needle variations of a control with slack in the variation bound are admissible. -/
private theorem needle_admissible {ub : Fin 3 → ℝ} {M : ℝ} {U : ℝ → Fin 3 → ℝ}
    (hU : U ∈ admissibleControls T ub M)
    (hslack : ∀ i, eVariationOn (fun t => U t i) (Icc 0 T) + ENNReal.ofReal (2 * ub i) ≤
      ENNReal.ofReal M) {w : Fin 3 → ℝ} (hw : w ∈ controlBox ub) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ T) : spike a b w U ∈ admissibleControls T ub M := by
  refine ⟨((isCtrl_of_admissible hU).needle hw a b).mem, fun i => ?_⟩
  have hj : ∀ t ∈ Icc 0 T, |U t i - w i| ≤ ub i := fun t ht => abs_sub_le_iff.2
    ⟨by linarith [(hU.1 t ht i).2, (hw i).1], by linarith [(hU.1 t ht i).1, (hw i).2]⟩
  have h :=
      eVariationOn_needle (f := fun t => U t i) (c := w i) ha hab hb (hj a ⟨ha, hab.le.trans hb⟩)
    (hj b ⟨ha.trans hab.le, hb⟩)
  refine (le_of_eq ?_).trans (h.trans (hslack i))
  congr 1
  funext t
  unfold spike
  split_ifs <;> rfl

/-- The minimum principle, for an abstract parametrization of the jet space. -/
private theorem minimum_principle (hem : IsJet em) {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {c M CG : ℝ} {ub : Fin 3 → ℝ} {ℓ : (Fin 3 → ℝ) → ℝ} {K : E 2 → ℝ} {G : ℝ → E 2 → ℝ}
    {f₀ : E 2 → ℝ} {Us : ℝ → Fin 3 → ℝ} {fs q : ℝ → E 2 → ℝ} {Dq D2q : Fin 2 → ℝ → E 2 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hσs : ∀ x w j, σsq x w j = s j x) (hs : ∀ j, Continuous (s j))
    (hd : ∀ j, Continuous (partialDeriv j (s j))) (hc : 0 < c)
    (hell : ∀ x ∈ Ω, ∀ j, c ≤ s j x) (hub : ∀ i, 0 ≤ ub i)
    (hℓc : ContinuousOn ℓ (controlBox ub))
    (hK : MemLp K 2 (volume.restrict Ω)) (hG : Measurable (Function.uncurry G))
    (hGb : ∀ t x, |G t x| ≤ CG) (hf₀ : MemLp f₀ 2 (volume.restrict Ω))
    (hUs : Us ∈ admissibleControls T ub M)
    (hslack : ∀ i, eVariationOn (fun t => Us t i) (Icc 0 T) + ENNReal.ofReal (2 * ub i) ≤
      ENNReal.ofReal M)
    (hfs : IsStateSolution P σsq Ω T Us f₀ fs)
    (hopt : ∀ U ∈ admissibleControls T ub M, ∀ g : ℝ → E 2 → ℝ,
      IsStateSolution P σsq Ω T U f₀ g → cost ℓ K G Ω T fs Us ≤ cost ℓ K G Ω T g U)
    (hq : IsAdjointSolution P σsq Ω T Us K G q Dq D2q) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w ∈ controlBox ub,
      hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) (Us t) ≤
        hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) w := by
  have hm := hΩ.1.measurableSet
  have hb := hΩ.2.1
  have hσf : ∀ U : ℝ → Fin 3 → ℝ, (fun t x j => σsq x (U t) j) = fun (_ : ℝ) x j => s j x :=
    fun U => funext fun t => funext fun x => funext fun j => hσs x (U t) j
  unfold IsStateSolution at hfs hopt
  simp only [hσf] at hfs hopt
  -- the operators
  obtain ⟨L₀, R, hLR⟩ := exists_op em P hb hm hs hd
  have hL : Rep P s em (fun w => L₀ + (∑ i, w i • R i).comp (jval em)) := hLR
  obtain ⟨l, hl, hgar⟩ := exists_garding hem hb hm hd hc hell ub hL
  obtain ⟨C, hop⟩ := controlOp_of_affine L₀ R (by positivity : 0 < c / 4) hl hub hgar
  have hU := isCtrl_of_admissible hUs
  -- the running penalty
  have hGm : MemLp (Function.uncurry G) 2 (volume.restrict (cylinder T Ω)) := by
    have : IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := by
      have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hb.measure_lt_top⟩
      infer_instance
    rw [restrict_cylinder]
    exact MemLp.of_bound hG.aestronglyMeasurable CG (ae_of_all _ fun z => hGb z.1 z.2)
  obtain ⟨g, hg, hgG, -⟩ := exists_slices (restrict_cylinder T Ω ▸ hGm)
  -- the state and the adjoint state
  obtain ⟨vf, hvf, hf0⟩ := state_evol hem hΩ hT.le hL hop hU hfs
  obtain ⟨-, hqC, hqm, hDq, hD2q, hqw, hqweak⟩ := hq
  simp only [hσs] at hqweak
  obtain ⟨vq, hvq, hqT, hvqD⟩ := adjoint_evol hem hΩ hT.le hL hop hU hg hgG hK hqC hqm hDq
    (hqw.mono fun t ht j => (ht j).1) hqweak
  have hfa : ∀ t ∈ Icc 0 T, cls (volume.restrict Ω) (fs t) =ᵐ[volume.restrict Ω] fs t :=
    fun t ht => cls_ae (hfs.2.1.1 t ht).1
  -- a continuous extension of the intervention cost
  have hℓ' : Continuous fun w => ℓ (toBox ub w) :=
    hℓc.comp_continuous (continuous_toBox ub) (toBox_mem hub)
  obtain ⟨B, hB⟩ := (isCompact_controlBox ub).exists_bound_of_continuousOn hℓc
  have hℓi : ∀ {W : ℝ → Fin 3 → ℝ}, IsCtrl T (controlBox ub) W →
      IntegrableOn (fun t => ℓ (toBox ub (W t))) (Ioo 0 T) := fun hW =>
    Integrable.of_bound (hℓ'.comp_aestronglyMeasurable hW.meas) B
      (ae_of_all _ fun t => hB _ (toBox_mem hub _))
  have hcost : ∀ {W : ℝ → Fin 3 → ℝ}, IsCtrl T (controlBox ub) W → ∀ h : ℝ → E 2 → ℝ,
      cost (fun w => ℓ (toBox ub w)) K G Ω T h W = cost ℓ K G Ω T h W := by
    intro W hW h
    have e : ∫ t in Ioo 0 T, ℓ (toBox ub (W t)) = ∫ t in Ioo 0 T, ℓ (W t) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [toBox_of_mem (hW.mem t (Ioo_subset_Icc_self ht))]
    rw [cost, cost, e]
  have hmin := hop.minimum hT (isCompact_controlBox ub) hU hℓ' hvf hg hvq (by
    intro w hw a b ha hab hbT
    have hn := hU.needle hw a b
    obtain ⟨ug, vg, hvg, hg0⟩ := exists_evol (hop.coeff hn) hT.le hop.cpos
      (fun t ht => hop.garding _ (hn.mem t (Ioo_subset_Icc_self ht)))
      (jval_dense hem hΩ.1 hb) (cls (volume.restrict Ω) (fs 0))
    obtain ⟨h, hh, hug⟩ := exists_state hem hΩ hL hf₀ hvg (hg0.trans hf0)
    refine ⟨ug, vg, hvg, hg0, ?_⟩
    have h1 := hopt _ (needle_admissible hUs hslack hw ha hab hbT) h hh
    rw [← hcost hU, ← hcost hn, ← sub_nonneg,
      cost_sub (ℓ := fun w => ℓ (toBox ub w)) hT.le hK hGm hfs.2.2.1 hh.2.2.1 hgG hfa
      (fun t _ => hug t) (hℓi hU) (hℓi hn)] at h1
    rw [hqT]
    exact h1)
  choose D hD hDs _ using fun j => exists_slices (restrict_cylinder T Ω ▸ hD2q j)
  filter_upwards [hmin, hvf.link, hvqD, ae_all_iff.2 hDs, ae_restrict_mem measurableSet_Ioo]
    with t h1 h2 h3 h4 ht w hw
  have ht' := Ioo_subset_Icc_self ht
  have h5 := hamiltonian_sub hb hm hσs hs hL ℓ (vf := vf t) (vq := vq t) (f := fs t)
    (Dq := fun j => Dq j t) (D2q := fun j => D2q j t) (h2 ▸ hfa t ht') h3
    (fun j => (memLp_congr_ae (h4 j)).1 (Lp.memLp _)) w (Us t)
  have h6 := h1 w hw
  rw [toBox_of_mem hw, toBox_of_mem (hU.mem t ht'), ← h5] at h6
  exact sub_nonneg.1 h6

end Assembly

end Helpers

/-- **Pontryagin minimum principle** (Parkinson and Roy, Theorem 3.2). Let `Ω ⊆ ℝ²` be a bounded
Lipschitz domain (`IsBoundedLipschitzDomain`), let `T > 0`, let the squared noise intensities
`σsq` be jointly twice continuously differentiable in `(x, w)`, independent of the control value
(`σsq x w = σsq x w'`), with `σⱼ²(x, w) ≥ c` for some `c > 0`, every `x ∈ Ω`, every
`w ∈ controlBox ub` and every `j`, let `ub i ≥ 0` for every `i`, let the intervention cost `ℓ` be
continuous on `controlBox ub`, let the penalties `K` and `G` be measurable with `|K| ≤ C_K` and
`|G| ≤ C_G`, and let `f₀ ∈ L²(Ω)`. Let `U* ∈ admissibleControls T ub M` be a control with
`TV(U*ᵢ) + 2 ub i ≤ M` on `[0, T]` for every `i`, let `f*` be a weak solution of the Fokker–Planck
system for `U*` (`IsStateSolution`) with `J(f*, U*) ≤ J(g, U)` (`cost`) for every
`U ∈ admissibleControls T ub M` and every weak solution `g` for `U`, and let `q` be a weak
solution of the adjoint equation for `U*`, `K` and `G` with fields `Dq`, `D2q`
(`IsAdjointSolution`). Then for almost every `t ∈ (0, T)`,
`H(t, f*(t), q(t), U*(t)) ≤ H(t, f*(t), q(t), w)` (`hamiltonian`) for every `w ∈ controlBox ub`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 3, Theorem 3.2, (19), with the adjoint equation (17) and the
Hamiltonian (18). -/
public theorem hamiltonian_le_of_optimal (P : Params)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)} {T c M CK CG : ℝ}
    {ub : Fin 3 → ℝ} {ℓ : (Fin 3 → ℝ) → ℝ} {K : E 2 → ℝ} {G : ℝ → E 2 → ℝ} {f₀ : E 2 → ℝ}
    {Us : ℝ → Fin 3 → ℝ} {fs q : ℝ → E 2 → ℝ} {Dq D2q : Fin 2 → ℝ → E 2 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hσ : ∀ j, ContDiff ℝ 2 fun p : E 2 × (Fin 3 → ℝ) => σsq p.1 p.2 j)
    (hσw : ∀ x w w', σsq x w = σsq x w') (hc : 0 < c)
    (hell : ∀ x ∈ Ω, ∀ w ∈ controlBox ub, ∀ j, c ≤ σsq x w j) (hub : ∀ i, 0 ≤ ub i)
    (hℓc : ContinuousOn ℓ (controlBox ub)) (hK : Measurable K) (hKb : ∀ x, |K x| ≤ CK)
    (hG : Measurable (Function.uncurry G)) (hGb : ∀ t x, |G t x| ≤ CG)
    (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) (hUs : Us ∈ admissibleControls T ub M)
    (hslack : ∀ i, eVariationOn (fun t => Us t i) (Icc 0 T) + ENNReal.ofReal (2 * ub i) ≤
      ENNReal.ofReal M)
    (hfs : IsStateSolution P σsq Ω T Us f₀ fs)
    (hopt : ∀ U ∈ admissibleControls T ub M, ∀ g : ℝ → E 2 → ℝ,
      IsStateSolution P σsq Ω T U f₀ g → cost ℓ K G Ω T fs Us ≤ cost ℓ K G Ω T g U)
    (hq : IsAdjointSolution P σsq Ω T Us K G q Dq D2q) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w ∈ controlBox ub,
      hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) (Us t) ≤
        hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) w := by
  have hσ₀ : ∀ x w j, σsq x w j = σsq x 0 j := fun x w j => congrFun (hσw x w 0) j
  have hs : ∀ j, ContDiff ℝ 2 fun x => σsq x 0 j := fun j =>
    (hσ j).comp (contDiff_id.prodMk contDiff_const)
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.2.1.measure_lt_top⟩
  exact minimum_principle (isJet_subtypeL (volume.restrict Ω)) (s := fun j x => σsq x 0 j) hΩ hT
    hσ₀ (fun j => (hs j).continuous)
    (fun j => ((hs j).continuous_fderiv two_ne_zero).clm_apply continuous_const) hc
    (fun x hx j => hell x hx 0 (fun i => ⟨le_rfl, hub i⟩) j) hub hℓc
    (MemLp.of_bound hK.aestronglyMeasurable CK (ae_of_all _ hKb)) hG hGb hf₀ hUs hslack hfs hopt
    hq

end WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted
