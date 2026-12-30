/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl
import Domains.Biology.CancerGenomics.LactateDamageControlWeakSolutionDamageSeparation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Floor
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.Analysis.PDE.WeakMollification
import MathlibExt.MeasureTheory.Measure.HausdorffEuclidean

/-!
# Energy estimate and lactate bound for the lactate–damage tumour model

This module proves the energy estimate (2.27) for weak solutions of the lactate–damage system of
`Domains.Biology.CancerGenomics.LactateDamageControl`, and an upper bound for the lactate, both
uniform over a bounded set of controls with nonnegative lactate-targeting component. The domain has
a `C³` defining function.

## Main results

* `WantedExt.Biology.CancerGenomics.LactateDamageControlWanted.weakSolution_energyBound`

## Proof

* Surface measure: the area formula for `C¹` graphs gives the Gauss–Green formula on a `C²` domain
  with the normalized Hausdorff measure, hence a trace inequality for functions in `H¹(Ω)`.
* Elliptic regularity: tangential difference quotients in `C²` charts give `H²` regularity up to the
  boundary for elliptic systems with constant coefficients, under Neumann or Dirichlet conditions.
  Applied to the derivatives of a Neumann solution along vector fields tangent to the boundary, this
  gives `H³` regularity on a `C³` domain.
* Lactate: testing with increasing functions of `σ - m(t)`, for an affine function `m`, bounds `σ`;
  testing with `σ` bounds its gradient.
* Tumour density: Steklov averages in time bound `∂ₜφ` in `L^∞(0, T; L²) ∩ L²(0, T; H¹)`, since the
  source has a gradient in `L²(Q)`. Elliptic regularity then bounds `φ` in `L^∞(0, T; H²)` and
  `L²(0, T; H³)`.
* Damage: its values stay in a compact subset of `(0, 1)`
  (`WantedExt.Biology.CancerGenomics.LactateDamageControlWanted.weakSolution_damage_separation`), so
  the source is Lipschitz in time in the integrated sense, and difference quotients in time bound
  `∂ₜz`.
* Displacement: Korn's inequality and Grönwall's inequality bound `u` and `∂ₜu` in `H¹(Ω)`. The
  momentum balance is a linear Volterra equation whose iterates stay bounded in `H²(Ω)`, by elliptic
  regularity and the embedding `H¹(Ω) ⊂ L⁴(Ω)`.

## References

* G. Cavalleri, A. Miranville, "Optimal control on a brain tumor growth model with lactate
  metabolism, viscoelastic effects, and tissue damage", *Discrete Contin. Dyn. Syst. Ser. B* 32
  (2026), 219–245, <https://doi.org/10.3934/dcdsb.2025129>. Numbering follows the preprint
  arXiv:2503.17049v1: Definition 2.5, Theorem 2.6, Proposition 2.8 and Theorem 3.1.
-/

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

variable {d : ℕ}

/-- The `L²(Ω)` norm as a real number. -/
private noncomputable def nrm (Ω : Set (E d)) (f : E d → ℝ) : ℝ :=
  (eLpNorm f 2 (volume.restrict Ω)).toReal

/-- `f ∈ L²(Ω)` with weak gradient `Df` in `L²(Ω)`. -/
private def IsH1 (Ω : Set (E d)) (f : E d → ℝ) (Df : Fin d → E d → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (Df i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i f (Df i)

/-- `C¹` functions with compact support in `V`. -/
private def TestC1 (V : Set (E d)) (η : E d → ℝ) : Prop :=
  ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ tsupport η ⊆ V

/-- `(f, Df)` is a limit in `H¹(Ω)` of `C¹` functions with compact support in `V`. -/
private def IsH1c (V Ω : Set (E d)) (f : E d → ℝ) (Df : Fin d → E d → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧ (∀ i, MemLp (Df i) 2 (volume.restrict Ω)) ∧
    ∃ η : ℕ → E d → ℝ, (∀ n, TestC1 V (η n)) ∧
      Tendsto (fun n => eLpNorm (η n - f) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (η n) - Df i) 2 (volume.restrict Ω))
        atTop (𝓝 0)

/-- The half-space `{y | y k < 0}`. -/
private def half (k : Fin d) : Set (E d) := {y | y k < 0}

/-- A `C²` chart that sends `Ω` to the half-space `half k`. -/
private structure IsChart (Ω : Set (E d)) (k : Fin d) (Φ : OpenPartialHomeomorph (E d) (E d))
    : Prop where
  smooth : ContDiffOn ℝ 2 Φ Φ.source
  smooth_symm : ContDiffOn ℝ 2 Φ.symm Φ.target
  side : ∀ x ∈ Φ.source, (x ∈ Ω ↔ Φ x ∈ half k)

/-- The graph `{x_k = γ(x̂)}` as a map of the other coordinates. -/
private noncomputable def graphMap {m : ℕ} (k : Fin (m + 1)) (γ : E m → ℝ) (y : E m) : E (m + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) k (γ y) (WithLp.ofLp y))

/-- Weak solution of the Neumann problem `∂ₜf - Δf = F`, `f(0) = f₀`. -/
private structure IsParab (D : C2Domain d) (T : ℝ) (f₀ : E d → ℝ) (f ft : ℝ → E d → ℝ)
    (Df : Fin d → ℝ → E d → ℝ) (F : ℝ → E d → ℝ) : Prop where
  time : D.IsTimePrimitive T f₀ ft f
  grad : ∀ i, D.IsSliceDeriv T i f (Df i)
  rhs : MemLp (Function.uncurry F) 2 (volume.restrict (cylinder T D.carrier))
  eq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ η : E d → ℝ, IsTestFunctionOn univ η →
    ∫ x in D.carrier, (ft t x * η x + ∑ i, Df i t x * partialDeriv i η x) =
      ∫ x in D.carrier, F t x * η x

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Basic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem inner_toLp {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

private theorem pair_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  rw [← inner_toLp hf hg, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

private theorem pair_tendsto {f : ℕ → α → ℝ} {f₀ g : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).mul_const
    (eLpNorm g 2 μ).toReal
  simp only [ENNReal.toReal_zero, zero_mul] at h1
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1
  have h2 := pair_le ((hf n).sub hf₀) hg
  have h3 : ∫ x, (f n - f₀) x * g x ∂μ = (∫ x, f n x * g x ∂μ) - ∫ x, f₀ x * g x ∂μ := by
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub ((hf n).integrable_mul hg) (hf₀.integrable_mul hg)
  rw [Real.dist_eq, ← h3]
  exact h2

private theorem cont_partial {η : E d → ℝ} (h : ContDiff ℝ 1 η) (i : Fin d) :
    Continuous (partialDeriv i η) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem partial_compact {η : E d → ℝ} (h : HasCompactSupport η) (i : Fin d) :
    HasCompactSupport (partialDeriv i η) := h.fderiv_apply ℝ _

private theorem test_memLp {V : Set (E d)} {η : E d → ℝ} (h : TestC1 V η) (μ : Measure (E d))
    [IsFiniteMeasureOnCompacts μ] : MemLp η 2 μ :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

private theorem test_partial_memLp {V : Set (E d)} {η : E d → ℝ} (h : TestC1 V η)
    (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] (i : Fin d) :
    MemLp (partialDeriv i η) 2 μ :=
  (cont_partial h.1 i).memLp_of_hasCompactSupport (partial_compact h.2.1 i)

private theorem set_ibp {Ω : Set (E d)} {φ η : E d → ℝ} (hφ : TestC1 Ω φ)
    (hη : ContDiff ℝ 1 η) (i : Fin d) :
    ∫ x in Ω, η x * partialDeriv i φ x = -∫ x in Ω, partialDeriv i η x * φ x := by
  have hs : ∀ x ∉ Ω, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  have hs' : ∀ x ∉ Ω, partialDeriv i φ x = 0 := fun x hx => by
    have h0 : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hφ.2.2 (tsupport_fderiv_subset ℝ h))
    simp [partialDeriv, image_eq_zero_of_notMem_tsupport h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hs' x hx, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hs x hx, mul_zero]]
  have c1 := cont_partial hη i
  have c2 := cont_partial hφ.1 i
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((c1.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hη.continuous.mul c2).integrable_of_hasCompactSupport (partial_compact hφ.2.1 i).mul_left)
    ((hη.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun x _ => hη.differentiable one_ne_zero x)
    fun x _ => hφ.1.differentiable one_ne_zero x

/-- The functional defined by a bounded pairing is represented by a vector. -/
private theorem riesz_of_bound {X H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (J : X →ₗ[ℝ] H) (l : X →ₗ[ℝ] ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, |l x| ≤ C * ‖J x‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ x, l x = inner ℝ w (J x) := by
  have hk : LinearMap.ker J.rangeRestrict ≤ LinearMap.ker l := fun x hx => by
    have h1 := h x
    have h2 : J x = 0 := by simpa using congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    rw [h2, norm_zero, mul_zero] at h1
    exact LinearMap.mem_ker.2 (abs_nonpos_iff.1 h1)
  obtain ⟨s, hs⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have hls (x : X) : l (s (J.rangeRestrict x)) = l x := by
    have h1 : s (J.rangeRestrict x) - x ∈ LinearMap.ker J.rangeRestrict := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs (J.rangeRestrict x)
    simpa [sub_eq_zero] using LinearMap.mem_ker.1 (hk h1)
  let L : LinearMap.range J →L[ℝ] ℝ := (l.comp s).mkContinuous C (by
    rintro ⟨_, x, rfl⟩
    have h1 := hls x
    have h2 : (⟨J x, x, rfl⟩ : LinearMap.range J) = J.rangeRestrict x := rfl
    rw [h2, LinearMap.comp_apply, h1]
    exact h x)
  obtain ⟨F, hF, hFn⟩ := exists_extension_norm_eq (LinearMap.range J) L
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F, ?_, fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hFn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · rw [InnerProductSpace.toDual_symm_apply]
    exact ((hF (J.rangeRestrict x)).trans (hls x)).symm

end Basic

open Basic

/-- `C¹` test functions are `H¹` limits of smooth test functions. -/
private theorem testC1_approx {V : Set (E d)} (hV : IsOpen V) {η : E d → ℝ} (h : TestC1 V η) :
    ∃ φ : ℕ → E d → ℝ, (∀ n, IsTestFunctionOn V (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - η) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (φ n) - partialDeriv i η) 2 volume)
        atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδV⟩ := h.2.1.isCompact.exists_cthickening_subset_open hV h.2.2
  set S := cthickening δ (tsupport η) with hS
  have hSc : IsCompact S := h.2.1.isCompact.cthickening
  let B (n : ℕ) : ContDiffBump (0 : E d) :=
    ⟨δ / 2 / (n + 1), δ / (n + 1), by positivity, by gcongr; linarith⟩
  let K (n : ℕ) : E d → ℝ := (B n).normed volume
  let φ (n : ℕ) : E d → ℝ := K n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η
  have hKi (n) : LocallyIntegrable (K n) volume := (B n).integrable_normed.locallyIntegrable
  have hpart (n) (i : Fin d) : partialDeriv i (φ n) =
      K n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] partialDeriv i η := by
    funext x
    rw [partialDeriv, (h.2.1.hasFDerivAt_convolution_right _ (hKi n) h.1 x).fderiv,
      convolution_precompR_apply _ (hKi n) (h.2.1.fderiv ℝ) (h.1.continuous_fderiv one_ne_zero)]
    rfl
  have hr (n) : (B n).rOut ≤ δ := div_le_self hδ.le (by simp)
  -- supports
  have hsup {g : E d → ℝ} (hg : Function.support g ⊆ tsupport η) (n) :
      Function.support (K n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ S := by
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [(B n).support_normed_eq] at ha
    refine mem_cthickening_of_dist_le _ b _ _ (hg hb) ?_
    simpa [dist_eq_norm] using (mem_ball_zero_iff.1 ha).le.trans (hr n)
  have hηS : tsupport η ⊆ S := self_subset_cthickening _
  -- uniform convergence gives `L²` convergence
  have key {g : E d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
      (hgs : Function.support g ⊆ tsupport η) :
      Tendsto (fun n => eLpNorm (K n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) 2 volume)
        atTop (𝓝 0) := by
    have hu : UniformContinuous g :=
      hg.uniformContinuous_of_tendsto_cocompact hgc.is_zero_at_infty
    have hvol : volume S ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by simp) hSc.measure_lt_top.ne
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * volume S ^ (1 / (2 : ℝ≥0∞).toReal))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := ENNReal.Tendsto.mul_const (b := volume S ^ (1 / (2 : ℝ≥0∞).toReal))
        (ENNReal.tendsto_ofReal
          (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) (s := Ioi 0) tendsto_id))
        (Or.inr hvol)
      simpa using h1
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    obtain ⟨ε, hε1, hε0⟩ := ((hlim.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin).exists
    obtain ⟨ρ, hρ, hρg⟩ := Metric.uniformContinuous_iff.1 hu ε hε0
    have hrn : ∀ᶠ n : ℕ in atTop, δ / ((n : ℝ) + 1) < ρ := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (gt_mem_nhds hρ)] with n hn
      simpa [div_eq_mul_inv] using hn
    filter_upwards [hrn] with n hn
    refine (eLpNorm_sub_le_of_dist_bdd volume (by simp) hSc.measurableSet.nullMeasurableSet
      (le_of_lt hε0) ?_ (fun x => ?_) (hsup hgs n) (hgs.trans hηS)).trans hε1.le
    · exact (((B n).hasCompactSupport_normed.continuous_convolution_left _
        (B n).continuous_normed hg.locallyIntegrable).sub hg).aestronglyMeasurable
    · refine (B n).dist_normed_convolution_le hg.aestronglyMeasurable fun y hy => ?_
      exact (hρg ((mem_ball.1 hy).trans hn)).le
  refine ⟨φ, fun n => ⟨?_, ?_, ?_⟩, key h.1.continuous h.2.1 (subset_tsupport _), fun i => ?_⟩
  · exact (B n).hasCompactSupport_normed.contDiff_convolution_left _ (B n).contDiff_normed
      h.1.continuous.locallyIntegrable
  · exact HasCompactSupport.of_support_subset_isCompact hSc (hsup (subset_tsupport _) n)
  · exact (closure_minimal (hsup (subset_tsupport _) n) hSc.isClosed).trans hδV
  · simp only [hpart]
    refine key (cont_partial h.1 i) (partial_compact h.2.1 i) fun x hx => ?_
    refine tsupport_fderiv_subset ℝ (subset_tsupport _ ?_)
    intro h0
    exact hx (by simp [partialDeriv, h0])

private theorem IsTestFunctionOn.testC1 {V : Set (E d)} {η : E d → ℝ} (h : IsTestFunctionOn V η) :
    TestC1 V η := ⟨h.1.of_le (by simp), h.2.1, h.2.2⟩

/-- `C¹` test functions may be used in a weak derivative. -/
private theorem weak_testC1 {Ω : Set (E d)} (hΩ : IsOpen Ω) {f g : E d → ℝ} {i : Fin d}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (h : IsWeakPartialDerivOn Ω i f g) {η : E d → ℝ} (hη : TestC1 Ω η) :
    ∫ x in Ω, f x * partialDeriv i η x = -∫ x in Ω, g x * η x := by
  obtain ⟨φ, hφ, h0, h1⟩ := testC1_approx hΩ hη
  have hr {u : ℕ → E d → ℝ} (hu : Tendsto (fun n => eLpNorm (u n) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self
  have e1 := pair_tendsto
    (fun n => test_partial_memLp (IsTestFunctionOn.testC1 (hφ n)) (volume.restrict Ω) i)
    (test_partial_memLp hη _ i) hf (hr (h1 i))
  have e2 := pair_tendsto (fun n => test_memLp (IsTestFunctionOn.testC1 (hφ n)) (volume.restrict Ω))
    (test_memLp hη _) hg (hr h0)
  have e3 (n : ℕ) : ∫ x in Ω, partialDeriv i (φ n) x * f x = -∫ x in Ω, φ n x * g x := by
    simpa only [mul_comm] using h (φ n) (hφ n)
  have := tendsto_nhds_unique e1 (e2.neg.congr fun n => (e3 n).symm)
  simpa only [mul_comm] using this

/-- Limits of test functions have the limit gradient as weak gradient. -/
private theorem IsH1c.isH1 {V Ω : Set (E d)} (_hΩ : IsOpen Ω) {f : E d → ℝ} {Df : Fin d → E d → ℝ}
    (h : IsH1c V Ω f Df) : IsH1 Ω f Df := by
  obtain ⟨hf, hD, η, hη, h0, h1⟩ := h
  refine ⟨hf, fun i => ⟨hD i, fun φ hφ => ?_⟩⟩
  have hφ' := IsTestFunctionOn.testC1 hφ
  have e1 := pair_tendsto (fun n => test_memLp (hη n) (volume.restrict Ω)) hf
    (test_partial_memLp hφ' _ i) h0
  have e2 := pair_tendsto (fun n => test_partial_memLp (hη n) (volume.restrict Ω) i) (hD i)
    (test_memLp hφ' _) (h1 i)
  exact tendsto_nhds_unique e1 (e2.neg.congr fun n => (set_ibp hφ' (hη n).1 i).symm)

private theorem TestC1.isH1c {V Ω : Set (E d)} {η : E d → ℝ} (h : TestC1 V η) :
    IsH1c V Ω η (fun i => partialDeriv i η) :=
  ⟨test_memLp h _, test_partial_memLp h _, fun _ => η, fun _ => h, by simp, by simp⟩

private theorem weak_unique {Ω : Set (E d)} (hΩ : IsOpen Ω) {f g g' : E d → ℝ} {i : Fin d}
    (hg : MemLp g 2 (volume.restrict Ω)) (hg' : MemLp g' 2 (volume.restrict Ω))
    (h : IsWeakPartialDerivOn Ω i f g) (h' : IsWeakPartialDerivOn Ω i f g') :
    g =ᵐ[volume.restrict Ω] g' := by
  have h0 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := g - g')
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hg.sub hg').locallyIntegrable (by norm_num))) fun φ hφ hc hs => by
    have ht : IsTestFunctionOn Ω φ := ⟨hφ, hc, hs⟩
    have hφ2 := test_memLp (IsTestFunctionOn.testC1 ht) (volume.restrict Ω)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_smul]]
    have e : ∫ x in Ω, g x * φ x = ∫ x in Ω, g' x * φ x :=
      neg_injective ((h φ ht).symm.trans (h' φ ht))
    have e2 : ∫ x in Ω, (g x * φ x - g' x * φ x) = (∫ x in Ω, g x * φ x) - ∫ x in Ω, g' x * φ x :=
      integral_sub (hg.integrable_mul hφ2) (hg'.integrable_mul hφ2)
    rw [e, sub_self] at e2
    rw [← e2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, smul_eq_mul]
    ring
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [h0] with x hx hxΩ
  simpa [sub_eq_zero] using hx hxΩ

private theorem memH10On_isH1c {Ω : Set (E d)} {f : E d → ℝ} (h : MemH10On Ω f) :
    ∃ Df, IsH1c Ω Ω f Df := by
  obtain ⟨hf, Df, hD, φ, hφ, h0, h1⟩ := h
  exact ⟨Df, hf, fun i => (hD i).1, φ, fun n => IsTestFunctionOn.testC1 (hφ n), h0, h1⟩

/-- Riesz representation: a bounded pairing with test derivatives gives a weak derivative. -/
private theorem weak_of_bound {Ω : Set (E d)} (_hΩ : IsOpen Ω) {f : E d → ℝ} {i : Fin d}
    (hf : MemLp f 2 (volume.restrict Ω)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ η, IsTestFunctionOn Ω η → |∫ x in Ω, f x * partialDeriv i η x| ≤ C * nrm Ω η) :
    ∃ g, MemLp g 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i f g ∧ nrm Ω g ≤ C := by
  let X : Submodule ℝ (E d → ℝ) :=
    { carrier := {η | IsTestFunctionOn Ω η}
      add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
        (tsupport_add a b).trans (union_subset ha.2.2 hb.2.2)⟩
      zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
      smul_mem' := fun c a ha => ⟨contDiff_const.smul ha.1, ha.2.1.smul_left (f := fun _ => c),
        (closure_mono (Function.support_const_smul_subset c a)).trans ha.2.2⟩ }
  have hX (η : X) : MemLp (η : E d → ℝ) 2 (volume.restrict Ω) :=
    test_memLp (IsTestFunctionOn.testC1 η.2) _
  have hXd (η : X) : MemLp (partialDeriv i (η : E d → ℝ)) 2 (volume.restrict Ω) :=
    test_partial_memLp (IsTestFunctionOn.testC1 η.2) _ i
  have hdiff (η : X) : Differentiable ℝ (η : E d → ℝ) := η.2.1.differentiable (by simp)
  let J : X →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    { toFun := fun η => (hX η).toLp _
      map_add' := fun a b => MemLp.toLp_add (hX a) (hX b)
      map_smul' := fun c a => MemLp.toLp_const_smul c (hX a) }
  let l : X →ₗ[ℝ] ℝ :=
    { toFun := fun η => ∫ x in Ω, f x * partialDeriv i (η : E d → ℝ) x
      map_add' := fun a b => by
        refine Eq.trans ?_ (integral_add (hf.integrable_mul (hXd a)) (hf.integrable_mul (hXd b)))
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [partialDeriv, Submodule.coe_add, fderiv_add (hdiff a x) (hdiff b x),
          _root_.add_apply]
        ring
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [partialDeriv, Submodule.coe_smul, fderiv_const_smul (hdiff a x),
          _root_.smul_apply, smul_eq_mul]
        ring }
  obtain ⟨w, hw, hl⟩ := riesz_of_bound J l hC fun η => by
    have h1 := h η η.2
    rwa [nrm, ← Lp.norm_toLp _ (hX η)] at h1
  refine ⟨fun x => -w x, (Lp.memLp w).neg, fun φ hφ => ?_, ?_⟩
  · have h1 := hl ⟨φ, hφ⟩
    have h2 : inner ℝ w (J ⟨φ, hφ⟩) = ∫ x in Ω, w x * φ x := by
      have := inner_toLp (Lp.memLp w) (hX ⟨φ, hφ⟩)
      rwa [Lp.toLp_coeFn] at this
    rw [h2] at h1
    simp only [neg_mul, integral_neg, neg_neg]
    exact h1
  · have h1 : nrm Ω (fun x => -w x) = nrm Ω w := by
      rw [nrm, nrm]
      exact congrArg _ (eLpNorm_neg _ _ _)
    rw [h1, nrm, ← Lp.norm_def]
    exact hw

private theorem abs_integral_mul_le {Ω : Set (E d)} {f g : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) : |∫ x in Ω, f x * g x| ≤ nrm Ω f * nrm Ω g :=
  pair_le hf hg

private theorem nrm_sq {Ω : Set (E d)} {f : E d → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    nrm Ω f ^ 2 = ∫ x in Ω, f x ^ 2 := by
  rw [nrm, ← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, inner_toLp hf hf]
  simp only [sq]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

namespace Area

variable {m : ℕ} (k : Fin (m + 1))

/-- Forget the coordinate `k`. -/
private noncomputable def drop (x : E (m + 1)) : E m := WithLp.toLp 2 fun i => x (k.succAbove i)

private theorem drop_graph (γ : E m → ℝ) (y : E m) : drop k (graphMap k γ y) = y := by
  ext i; simp [drop, graphMap]

private theorem graph_injective (γ : E m → ℝ) : Function.Injective (graphMap k γ) :=
  Function.LeftInverse.injective (drop_graph k γ)

private theorem dist_graph (γ γ' : E m → ℝ) (x y : E m) :
    ‖graphMap k γ x - graphMap k γ' y‖ ^ 2 = (γ x - γ' y) ^ 2 + ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
  simp [graphMap]

/-- The graph of a linear functional. -/
private noncomputable def lin (a : E m →L[ℝ] ℝ) : E m →ₗ[ℝ] E (m + 1) where
  toFun := graphMap k a
  map_add' x y := by
    ext i
    refine Fin.succAboveCases k ?_ (fun j => ?_) i <;> simp [graphMap]
  map_smul' c x := by
    ext i
    refine Fin.succAboveCases k ?_ (fun j => ?_) i <;> simp [graphMap]

private noncomputable def J (a : E m →L[ℝ] ℝ) : ℝ := √(1 + ‖a‖ ^ 2)

private theorem one_le_J (a : E m →L[ℝ] ℝ) : 1 ≤ J a :=
  Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖a‖])

private theorem J_le {a b : E m →L[ℝ] ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ‖a - b‖ ≤ δ) :
    J a ≤ (1 + δ) * J b := by
  have h1 : ‖a‖ ≤ ‖b‖ + δ := by
    have := norm_sub_norm_le a b
    linarith
  rw [J, J, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + δ), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h2 : ‖a‖ ^ 2 ≤ (‖b‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [mul_nonneg hδ (sq_nonneg (‖b‖ - 1)), mul_nonneg hδ (sq_nonneg ‖b‖),
    mul_nonneg (mul_nonneg hδ hδ) (sq_nonneg ‖b‖), norm_nonneg b]

private theorem normDet_lin (a : E m →L[ℝ] ℝ) : (lin k a).normDet = J a := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have h := (lin k a).normDet_sq_eq_det_gram b
  have hg : Matrix.gram ℝ (fun i => lin k a (b i)) =
      1 + Matrix.replicateCol Unit (fun i => a (b i)) *
        Matrix.replicateRow Unit (fun i => a (b i)) := by
    ext i j
    have h1 : inner ℝ (b i) (b j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      rw [b.inner_eq_ite, Matrix.one_apply]
    rw [Matrix.gram_apply, Matrix.add_apply, ← h1, Matrix.mul_apply]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succAbove _ k, add_comm]
    simp [lin, graphMap, mul_comm]
  have hn : ∑ i, a (b i) * a (b i) = ‖a‖ ^ 2 := by
    let v := (InnerProductSpace.toDual ℝ (E m)).symm a
    have hv : ‖v‖ = ‖a‖ := LinearIsometryEquiv.norm_map _ _
    rw [← hv, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : a (b i) = v i := by
      rw [← InnerProductSpace.toDual_symm_apply (y := a), PiLp.inner_apply]
      simp [b, v]
    rw [h2, Real.norm_eq_abs, sq_abs, sq]
  rw [hg, Matrix.det_one_add_replicateCol_mul_replicateRow] at h
  have h3 : (lin k a).normDet ^ 2 = 1 + ‖a‖ ^ 2 := by
    rw [← hn]
    simpa [dotProduct] using h
  rw [J, ← h3, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

private theorem lip_transfer {γ γ' : E m → ℝ} {S : Set (E m)} {δ : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, |(γ x - γ y) - (γ' x - γ' y)| ≤ δ * ‖x - y‖) :
    Measure.euclideanHausdorffMeasure m (graphMap k γ '' S) ≤
      ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ m *
        Measure.euclideanHausdorffMeasure m (graphMap k γ' '' S) := by
  have hL : LipschitzOnWith (1 + δ) (graphMap k γ ∘ drop k) (graphMap k γ' '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, drop_graph, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, dist_graph k γ γ x y, dist_graph k γ' γ' x y]
    have h1 := h x hx y hy
    set p := γ x - γ y
    set q := γ' x - γ' y
    set r := ‖x - y‖
    have hr : 0 ≤ r := norm_nonneg _
    have h2 : |p| ≤ |q| + δ * r := by
      have := abs_sub_abs_le_abs_sub p q
      linarith
    have h3 : p ^ 2 ≤ (|q| + δ * r) ^ 2 := by
      rw [← sq_abs p]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
    have hδ : (0 : ℝ) ≤ δ := δ.2
    push_cast
    rw [h4]
    nlinarith [mul_nonneg hδ (sq_nonneg (|q| - r)), mul_nonneg hδ (sq_nonneg |q|),
      mul_nonneg (mul_nonneg hδ hδ) (sq_nonneg |q|), mul_nonneg hδ (sq_nonneg r)]
  have h1 := hL.hausdorffMeasure_image_le (d := (m : ℝ)) (by positivity)
  have h2 : (graphMap k γ ∘ drop k) '' (graphMap k γ' '' S) = graphMap k γ '' S := by
    rw [image_image]
    simp only [Function.comp_apply, drop_graph]
  rw [h2, ENNReal.rpow_natCast] at h1
  simp only [MathlibExt.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, smul_apply,
    smul_eq_mul]
  calc _ ≤ _ := mul_le_mul_right h1 _
    _ = _ := by ring

private theorem hausdorff_lin (a : E m →L[ℝ] ℝ) (S : Set (E m)) :
    Measure.euclideanHausdorffMeasure m (graphMap k a '' S) = ENNReal.ofReal (J a) * volume S := by
  have h := (lin k a).euclideanHausdorffMeasure_image_eq_normDet_mul_volume S
  rw [finrank_euclideanSpace_fin, normDet_lin] at h
  exact h

/-- Comparison on a set where the derivative oscillates by at most `δ`. -/
private theorem small_piece {γ : E m → ℝ} {S B : Set (E m)} (hS : MeasurableSet S)
    (hc : Convex ℝ B) (hSB : S ⊆ B) (hd : ∀ y ∈ B, DifferentiableAt ℝ γ y) {a : E m →L[ℝ] ℝ}
    {δ : ℝ≥0} (hδ : ∀ y ∈ B, ‖fderiv ℝ γ y - a‖ ≤ δ) :
    Measure.euclideanHausdorffMeasure m (graphMap k γ '' S) ≤
        ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (m + 1) * ∫⁻ y in S, ENNReal.ofReal (J (fderiv ℝ γ y)) ∧
      ∫⁻ y in S, ENNReal.ofReal (J (fderiv ℝ γ y)) ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (m + 1) *
        Measure.euclideanHausdorffMeasure m (graphMap k γ '' S) := by
  have hap : ∀ x ∈ S, ∀ y ∈ S, |(γ x - γ y) - (a x - a y)| ≤ δ * ‖x - y‖ := by
    intro x hx y hy
    have := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := γ) (φ := a) (C := δ)
      (f' := fderiv ℝ γ) (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hδ (hSB hy) (hSB hx)
    rwa [map_sub, Real.norm_eq_abs] at this
  have hap' : ∀ x ∈ S, ∀ y ∈ S, |(a x - a y) - (γ x - γ y)| ≤ δ * ‖x - y‖ := fun x hx y hy => by
    rw [abs_sub_comm]; exact hap x hx y hy
  have e : ∀ {r s : ℝ}, 0 ≤ r → r ≤ (1 + δ) * s →
      ENNReal.ofReal r ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal s := fun {r s} _ h => by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa using h)
  have hJ0 : ∀ b : E m →L[ℝ] ℝ, 0 ≤ J b := fun b => Real.sqrt_nonneg _
  have e1 : ENNReal.ofReal (J a) * volume S ≤
      ((1 + δ : ℝ≥0) : ℝ≥0∞) * ∫⁻ y in S, ENNReal.ofReal (J (fderiv ℝ γ y)) := by
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' hS fun y hy => e (hJ0 _) (J_le δ.2 ?_)
    rw [norm_sub_rev]; exact hδ y (hSB hy)
  have e2 : ∫⁻ y in S, ENNReal.ofReal (J (fderiv ℝ γ y)) ≤
      ((1 + δ : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (J a) * volume S) := by
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' hS fun y hy => e (hJ0 _) (J_le δ.2 (hδ y (hSB hy)))
  constructor
  · refine (lip_transfer k hap).trans ?_
    rw [hausdorff_lin, pow_succ, mul_assoc]
    exact mul_le_mul_right e1 _
  · refine e2.trans ?_
    rw [← hausdorff_lin k, pow_succ', mul_assoc]
    exact mul_le_mul_right (lip_transfer k hap') _

private theorem cover {U : Set (E m)} (hU : IsOpen U) {γ : E m → ℝ} (hγ : ContDiffOn ℝ 1 γ U)
    {A : Set (E m)} (hAU : A ⊆ U) (hne : A.Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (B : ℕ → Set (E m)) (a : ℕ → E m →L[ℝ] ℝ), A ⊆ ⋃ n, B n ∧ ∀ n, IsOpen (B n) ∧
      Convex ℝ (B n) ∧ (∀ y ∈ B n, DifferentiableAt ℝ γ y) ∧
        ∀ y ∈ B n, ‖fderiv ℝ γ y - a n‖ ≤ δ := by
  have hc : ContinuousOn (fderiv ℝ γ) U := hγ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hex : ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧
      ∀ y ∈ ball x r, ‖fderiv ℝ γ y - fderiv ℝ γ x‖ ≤ δ := by
    intro x hx
    obtain ⟨r₁, h₁, h₁'⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨r₂, h₂, h₂'⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (hU.mem_nhds hx)) δ hδ
    refine ⟨min r₁ r₂, lt_min h₁ h₂, (ball_subset_ball (min_le_left _ _)).trans h₁', fun y hy => ?_⟩
    rw [← dist_eq_norm]
    exact (h₂' (lt_of_lt_of_le hy (min_le_right _ _))).le
  choose! r hr hrU hrδ using hex
  obtain ⟨t, htA, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => ball x (r x)) (s := A) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x (hAU hx)))
  have htne : t.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    obtain ⟨x, hx⟩ := hne
    simpa [h0] using ht hx
  obtain ⟨x, rfl⟩ := htc.exists_eq_range htne
  have hxU : ∀ n, x n ∈ U := fun n => hAU (htA (mem_range_self n))
  refine ⟨fun n => ball (x n) (r (x n)), fun n => fderiv ℝ γ (x n), ?_, fun n =>
    ⟨isOpen_ball, convex_ball _ _, fun y hy => ?_, hrδ _ (hxU n)⟩⟩
  · simpa using ht
  · exact ((hγ.contDiffAt (hU.mem_nhds (hrU _ (hxU n) hy))).differentiableAt (by simp))

private theorem compare {U : Set (E m)} (hU : IsOpen U) {γ : E m → ℝ} (hγ : ContDiffOn ℝ 1 γ U)
    {A : Set (E m)} (hA : MeasurableSet A) (hAU : A ⊆ U) {δ : ℝ≥0} (hδ : 0 < δ) :
    Measure.euclideanHausdorffMeasure m (graphMap k γ '' A) ≤
        ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (m + 1) * ∫⁻ y in A, ENNReal.ofReal (J (fderiv ℝ γ y)) ∧
      ∫⁻ y in A, ENNReal.ofReal (J (fderiv ℝ γ y)) ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ (m + 1) *
        Measure.euclideanHausdorffMeasure m (graphMap k γ '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨B, a, hAB, hB⟩ := cover hU hγ hAU hne hδ
  let S n := A ∩ disjointed B n
  have hSm n : MeasurableSet (S n) :=
    hA.inter (MeasurableSet.disjointed (fun n => (hB n).1.measurableSet) n)
  have hSd : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
    ((disjoint_disjointed B) hij).mono inter_subset_right inter_subset_right
  have hSU : A = ⋃ n, S n := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 hAB]
  have hgc : ContinuousOn (graphMap k γ) U := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine Fin.succAboveCases k ?_ (fun j => ?_) i
    · simpa using hγ.continuousOn
    · simpa using (EuclideanSpace.proj j : E m →L[ℝ] ℝ).continuous.continuousOn
  have h1 : Measure.euclideanHausdorffMeasure m (graphMap k γ '' A) =
      ∑' n, Measure.euclideanHausdorffMeasure m (graphMap k γ '' S n) := by
    conv_lhs => rw [hSU, image_iUnion]
    refine measure_iUnion (fun i j hij => ?_) fun n => ?_
    · exact (disjoint_image_iff (graph_injective k γ)).2 (hSd hij)
    · exact (hSm n).image_of_continuousOn_injOn
        (hgc.mono (inter_subset_left.trans hAU)) (graph_injective k γ).injOn
  have h2 : ∫⁻ y in A, ENNReal.ofReal (J (fderiv ℝ γ y)) =
      ∑' n, ∫⁻ y in S n, ENNReal.ofReal (J (fderiv ℝ γ y)) := by
    conv_lhs => rw [hSU]
    exact lintegral_iUnion hSm hSd _
  have h3 n := small_piece k (hSm n) (hB n).2.1
    (inter_subset_right.trans (disjointed_subset B n)) (hB n).2.2.1 (hB n).2.2.2
  rw [h1, h2, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun n => (h3 n).1, tsum_le_tsum fun n => (h3 n).2⟩

private theorem le_of_forall_factor {a b : ℝ≥0∞} {n : ℕ}
    (h : ∀ δ : ℝ≥0, 0 < δ → a ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ n * b) : a ≤ b := by
  have h1 : Tendsto (fun δ : ℝ≥0 => ((1 + δ : ℝ≥0) : ℝ≥0∞) ^ n * b) (𝓝[>] 0)
      (𝓝 (((1 + 0 : ℝ≥0) : ℝ≥0∞) ^ n * b)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Continuous.tendsto ?_ 0
    fun_prop
  simp only [add_zero, ENNReal.coe_one, one_pow, one_mul] at h1
  exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun δ hδ => h δ hδ)

end Area

/-- Area formula for `C¹` graphs, with the normalized Hausdorff measure. -/
private theorem graph_area {m : ℕ} (k : Fin (m + 1)) {U : Set (E m)} (hU : IsOpen U) {γ : E m → ℝ}
    (hγ : ContDiffOn ℝ 1 γ U) {A : Set (E m)} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    (volume (ball (0 : E m) 1) / 2 ^ m) *
        Measure.hausdorffMeasure ((m : ℕ) : ℝ) (graphMap k γ '' A) =
      ∫⁻ y in A, ENNReal.ofReal (√(1 + ‖fderiv ℝ γ y‖ ^ 2)) := by
  have h : Measure.euclideanHausdorffMeasure m (graphMap k γ '' A) =
      ∫⁻ y in A, ENNReal.ofReal (Area.J (fderiv ℝ γ y)) :=
    le_antisymm (Area.le_of_forall_factor fun _ hδ => (Area.compare k hU hγ hA hAU hδ).1)
      (Area.le_of_forall_factor fun _ hδ => (Area.compare k hU hγ hA hAU hδ).2)
  rwa [MathlibExt.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, smul_apply,
    smul_eq_mul] at h

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.GG

variable {m : ℕ}

/-- The point with `k`-th coordinate `s` and other coordinates `y`, as a linear map. -/
private noncomputable def ins (k : Fin (m + 1)) : (E m × ℝ) →L[ℝ] E (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2
        (Fin.insertNth (α := fun _ => ℝ) k p.2 (WithLp.ofLp p.1))
      map_add' := fun p q => by
        ext i
        refine Fin.succAboveCases k ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i
        refine Fin.succAboveCases k ?_ (fun j => ?_) i <;> simp }

private theorem ins_apply (k : Fin (m + 1)) (y : E m) (s : ℝ) : ins k (y, s) =
    WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) k s (WithLp.ofLp y)) := rfl

private theorem ins_self (k : Fin (m + 1)) (p : E m × ℝ) : ins k p k = p.2 := by
  simp [ins]

private theorem ins_above (k : Fin (m + 1)) (p : E m × ℝ) (j : Fin m) :
    ins k p (k.succAbove j) = p.1 j := by simp [ins]

/-- The coordinates other than the `k`-th. -/
private noncomputable def rem (k : Fin (m + 1)) : E (m + 1) →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun j => x (k.succAbove j)
      map_add' := fun p q => by ext i; simp
      map_smul' := fun c p => by ext i; simp }

private theorem rem_apply (k : Fin (m + 1)) (x : E (m + 1)) (j : Fin m) :
    rem k x j = x (k.succAbove j) := by simp [rem]

private theorem rem_ins (k : Fin (m + 1)) (p : E m × ℝ) : rem k (ins k p) = p.1 := by
  ext j; rw [rem_apply, ins_above]

private theorem ins_rem (k : Fin (m + 1)) (x : E (m + 1)) : ins k (rem k x, x k) = x := by
  ext i
  refine Fin.succAboveCases k ?_ (fun j => ?_) i
  · rw [ins_self]
  · rw [ins_above, rem_apply]

private theorem ins_single (k : Fin (m + 1)) (j : Fin m) :
    ins k (EuclideanSpace.single j 1, 0) = EuclideanSpace.single (k.succAbove j) 1 := by
  ext i
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · rw [ins_self]; simp
  · rw [ins_above]; simp

private theorem ins_one (k : Fin (m + 1)) :
    ins k ((0 : E m), (1 : ℝ)) = EuclideanSpace.single k 1 := by
  ext i
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · rw [ins_self]; simp
  · rw [ins_above]; simp

private theorem graphMap_eq (k : Fin (m + 1)) (γ : E m → ℝ) (y : E m) :
    graphMap k γ y = ins k (y, γ y) := rfl

private theorem mp_ins (k : Fin (m + 1)) : MeasurePreserving (ins k) := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (WithLp.ofLp : E m → Fin m → ℝ)) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  have h3 := (PiLp.volume_preserving_toLp (Fin (m + 1))).comp
    ((h2.comp h1).comp (Measure.measurePreserving_swap (μ := (volume : Measure (E m)))
      (ν := (volume : Measure ℝ))))
  exact h3

/-- Straightened graph coordinates. -/
private noncomputable def shear (k : Fin (m + 1)) (γ : E m → ℝ) (p : E m × ℝ) : E (m + 1) :=
  ins k (p.1, p.2 + γ p.1)

private theorem mp_shear (k : Fin (m + 1)) {γ : E m → ℝ} (hγ : Continuous γ) :
    MeasurePreserving (shear k γ) := by
  refine (mp_ins k).comp ?_
  refine (MeasurePreserving.id (volume : Measure (E m))).skew_product
    (g := fun y t => t + γ y) (by fun_prop) (Eventually.of_forall fun y => ?_)
  exact (measurePreserving_add_right volume (γ y)).map_eq

private theorem shear_contDiff (k : Fin (m + 1)) {γ : E m → ℝ} (hγ : ContDiff ℝ 1 γ) :
    ContDiff ℝ 1 (shear k γ) :=
  (ins k).contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add (hγ.comp contDiff_fst)))

private theorem shear_fderiv (k : Fin (m + 1)) {γ : E m → ℝ} (hγ : ContDiff ℝ 1 γ)
    (p : E m × ℝ) : HasFDerivAt (shear k γ) ((ins k).comp
      ((ContinuousLinearMap.fst ℝ (E m) ℝ).prod (ContinuousLinearMap.snd ℝ (E m) ℝ +
        (fderiv ℝ γ p.1).comp (ContinuousLinearMap.fst ℝ (E m) ℝ)))) p := by
  have h : HasFDerivAt (fun p : E m × ℝ => (p.1, p.2 + γ p.1)) _ p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
      ((hγ.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst))
  exact (ins k).hasFDerivAt.comp p h

section Global

variable {k : Fin (m + 1)} {γ : E m → ℝ} {f : E (m + 1) → ℝ}

private theorem comp_shear_support (hγ : Continuous γ) (hc : HasCompactSupport f) :
    HasCompactSupport (f ∘ shear k γ) := by
  let R : E (m + 1) → E m × ℝ := fun x => (rem k x, x k - γ (rem k x))
  have hR : Continuous R := by
    refine (rem k).continuous.prodMk (Continuous.sub ?_ (hγ.comp (rem k).continuous))
    fun_prop
  refine HasCompactSupport.intro (hc.isCompact.image hR) fun p hp => ?_
  change f (shear k γ p) = 0
  refine image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, ?_⟩
  simp only [R, shear, rem_ins, ins_self, add_sub_cancel_right]

private theorem deriv_shear_snd (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f) (p : E m × ℝ) :
    fderiv ℝ (f ∘ shear k γ) p (0, 1) = partialDeriv k f (shear k γ p) := by
  have h := (hf.differentiable (by simp) (shear k γ p)).hasFDerivAt.comp p (shear_fderiv k hγ p)
  rw [h.fderiv]
  simp [partialDeriv, ins_one]

private theorem deriv_shear_fst (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f) (p : E m × ℝ)
    (j : Fin m) : fderiv ℝ (f ∘ shear k γ) p (EuclideanSpace.single j 1, 0) =
      partialDeriv (k.succAbove j) f (shear k γ p) +
        fderiv ℝ γ p.1 (EuclideanSpace.single j 1) * partialDeriv k f (shear k γ p) := by
  have h := (hf.differentiable (by simp) (shear k γ p)).hasFDerivAt.comp p (shear_fderiv k hγ p)
  rw [h.fderiv]
  set c := fderiv ℝ γ p.1 (EuclideanSpace.single j 1) with hc
  have h2 : ((EuclideanSpace.single j (1 : ℝ) : E m), c) =
      ((EuclideanSpace.single j (1 : ℝ) : E m), (0 : ℝ)) + c • ((0 : E m), (1 : ℝ)) := by
    simp
  have h3 : ins k ((EuclideanSpace.single j (1 : ℝ) : E m), c) =
      EuclideanSpace.single (k.succAbove j) 1 + c • EuclideanSpace.single k 1 := by
    rw [h2, map_add, map_smul, ins_single, ins_one]
  have h4 : ((ins k).comp ((ContinuousLinearMap.fst ℝ (E m) ℝ).prod
      (ContinuousLinearMap.snd ℝ (E m) ℝ + (fderiv ℝ γ p.1).comp
        (ContinuousLinearMap.fst ℝ (E m) ℝ)))) (EuclideanSpace.single j 1, 0) =
      ins k ((EuclideanSpace.single j (1 : ℝ) : E m), c) := by
    simp [hc]
  rw [ContinuousLinearMap.comp_apply, h4, h3, map_add, map_smul]
  rfl

private theorem fderiv_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsFiniteMeasureOnCompacts μ]
    {h : V → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (v : V) :
    Integrable (fun x => fderiv ℝ h x v) μ :=
  ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

private theorem integral_fderiv_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
    [μ.IsAddHaarMeasure] {h : V → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (v : V) :
    ∫ x, fderiv ℝ h x v ∂μ = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := μ)
    (f := fun _ : V => (1 : ℝ)) (g := h) (v := v) (by simp)
    (by simpa using fderiv_integrable hh hc v)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hh.differentiable (by simp) x)
  simpa using this

/-- Fubini in graph coordinates. -/
private theorem integral_side (hγ : Continuous γ) {Z : Set ℝ} (hZ : MeasurableSet Z)
    {h : E (m + 1) → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    ∫ x in {x | x k - γ (rem k x) ∈ Z}, h x = ∫ y, ∫ t in Z, h (shear k γ (y, t)) := by
  have hS : MeasurableSet {x : E (m + 1) | x k - γ (rem k x) ∈ Z} := by
    have : Continuous fun x : E (m + 1) => x k - γ (rem k x) :=
      Continuous.sub (by fun_prop) (hγ.comp (rem k).continuous)
    exact this.measurable hZ
  have hT := (mp_shear k hγ).restrict_preimage hS
  have hpre : shear k γ ⁻¹' {x | x k - γ (rem k x) ∈ Z} = univ ×ˢ Z := by
    ext p; simp [shear, rem_ins, ins_self]
  have hi : Integrable (fun p => h (shear k γ p)) (volume.prod volume) :=
    (hh.comp ((ins k).continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      (comp_shear_support hγ hc)
  rw [← hT.map_eq, integral_map hT.aemeasurable hh.aestronglyMeasurable, hpre,
    Measure.volume_eq_prod, setIntegral_prod _ hi.integrableOn]
  simp

private theorem normal_line (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {Z : Set ℝ} {σ : ℝ}
    (hσ : ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → HasCompactSupport h → ∫ t in Z, deriv h t = σ * h 0)
    (y : E m) : ∫ t in Z, partialDeriv k f (shear k γ (y, t)) = σ * f (graphMap k γ y) := by
  have hF := hf.comp (shear_contDiff k hγ)
  have hFc := comp_shear_support (k := k) hγ.continuous hc
  have h1 := hσ (fun t => (f ∘ shear k γ) (y, t))
    (hF.comp (contDiff_const.prodMk contDiff_id)) (by
      refine HasCompactSupport.intro (hFc.isCompact.image continuous_snd) fun t ht => ?_
      exact image_eq_zero_of_notMem_tsupport (f := f ∘ shear k γ) fun h => ht ⟨_, h, rfl⟩)
  have h0 : (f ∘ shear k γ) (y, 0) = f (graphMap k γ y) := by simp [shear, graphMap_eq]
  rw [h0] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h2 : HasDerivAt (fun t => (f ∘ shear k γ) (y, t))
      (fderiv ℝ (f ∘ shear k γ) (y, t) (0, 1)) t :=
    (hF.differentiable (by simp) (y, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
  rw [deriv_shear_snd hγ hf] at h2
  exact h2.deriv.symm

private theorem graph_normal (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {Z : Set ℝ} (hZ : MeasurableSet Z) {σ : ℝ}
    (hσ : ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → HasCompactSupport h → ∫ t in Z, deriv h t = σ * h 0) :
    ∫ x in {x | x k - γ (rem k x) ∈ Z}, partialDeriv k f x = ∫ y, σ * f (graphMap k γ y) := by
  rw [integral_side (h := partialDeriv k f) hγ.continuous hZ
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)]
  exact integral_congr_ae (Eventually.of_forall fun y => normal_line hγ hf hc hσ y)

private theorem graph_tangent (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {Z : Set ℝ} (hZ : MeasurableSet Z) {σ : ℝ}
    (hσ : ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → HasCompactSupport h → ∫ t in Z, deriv h t = σ * h 0)
    (j : Fin m) :
    ∫ x in {x | x k - γ (rem k x) ∈ Z}, partialDeriv (k.succAbove j) f x =
      ∫ y, -(σ * fderiv ℝ γ y (EuclideanSpace.single j 1)) * f (graphMap k γ y) := by
  have hF := hf.comp (shear_contDiff k hγ)
  have hFc := comp_shear_support (k := k) hγ.continuous hc
  have hd (i : Fin (m + 1)) : Continuous (partialDeriv i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc (i : Fin (m + 1)) : HasCompactSupport (partialDeriv i f) := hc.fderiv_apply ℝ _
  rw [integral_side hγ.continuous hZ (hd _) (hdc _)]
  -- the tangential derivative in graph coordinates integrates to zero
  have i1 : Integrable (fun p : E m × ℝ => fderiv ℝ (f ∘ shear k γ) p
      (EuclideanSpace.single j 1, 0)) (volume.prod (volume.restrict Z)) := by
    have h := fderiv_integrable (μ := volume.prod (volume : Measure ℝ)) hF hFc
      ((EuclideanSpace.single j 1 : E m), (0 : ℝ))
    exact h.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have h0 : ∫ y, ∫ t in Z, fderiv ℝ (f ∘ shear k γ) (y, t) (EuclideanSpace.single j 1, 0) = 0 := by
    rw [integral_integral_swap i1]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    have h1 : ContDiff ℝ 1 (fun y => (f ∘ shear k γ) (y, t)) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    have h2 : HasCompactSupport (fun y => (f ∘ shear k γ) (y, t)) := by
      refine HasCompactSupport.intro (hFc.isCompact.image continuous_fst) fun y hy => ?_
      exact image_eq_zero_of_notMem_tsupport (f := f ∘ shear k γ) fun h => hy ⟨_, h, rfl⟩
    have h3 := integral_fderiv_zero (μ := (volume : Measure (E m))) h1 h2
      (EuclideanSpace.single j 1)
    refine Eq.trans ?_ h3
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h4 := HasFDerivAt.comp (g := f ∘ shear k γ) (f := fun y : E m => (y, t)) y
      (hF.differentiable (by simp) (y, t)).hasFDerivAt
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
    have h5 : fderiv ℝ (fun y => (f ∘ shear k γ) (y, t)) y = _ := h4.fderiv
    change fderiv ℝ (f ∘ shear k γ) (y, t) (EuclideanSpace.single j 1, 0) =
      fderiv ℝ (fun y => (f ∘ shear k γ) (y, t)) y (EuclideanSpace.single j 1)
    rw [h5]
    simp
  have iT (i : Fin (m + 1)) : Integrable (fun p : E m × ℝ => partialDeriv i f (shear k γ p))
      (volume.prod (volume.restrict Z)) := by
    have h : Integrable (partialDeriv i f ∘ shear k γ) (volume.prod (volume : Measure ℝ)) :=
      ((hd i).comp (shear_contDiff k hγ).continuous).integrable_of_hasCompactSupport
        (comp_shear_support hγ.continuous (hdc i))
    exact h.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hn (y : E m) := normal_line (k := k) hγ hf hc hσ y
  have e1 : ∀ᵐ y : E m, ∫ t in Z, partialDeriv (k.succAbove j) f (shear k γ (y, t)) =
      (∫ t in Z, fderiv ℝ (f ∘ shear k γ) (y, t) (EuclideanSpace.single j 1, 0)) +
        -(σ * fderiv ℝ γ y (EuclideanSpace.single j 1)) * f (graphMap k γ y) := by
    filter_upwards [(iT (k.succAbove j)).prod_right_ae, (iT k).prod_right_ae] with y h1 h2
    simp only [deriv_shear_fst hγ hf]
    rw [integral_add h1 (h2.const_mul _), integral_const_mul, hn]
    ring
  rw [integral_congr_ae e1, integral_add i1.integral_prod_left ?_, h0, zero_add]
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact ((continuous_const.mul ((hγ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).neg).mul (hf.continuous.comp ((ins k).continuous.comp
        (continuous_id.prodMk hγ.continuous)))
  · refine HasCompactSupport.mul_left ?_
    refine HasCompactSupport.intro (hFc.isCompact.image continuous_fst) fun y hy => ?_
    have := image_eq_zero_of_notMem_tsupport (f := f ∘ shear k γ) (x := (y, 0))
      fun h => hy ⟨_, h, rfl⟩
    simpa [shear, graphMap_eq] using this

end Global

/-! ### Local graphs of the boundary -/

private theorem partial_eq (ρ : E (m + 1) → ℝ) (x v : E (m + 1)) :
    fderiv ℝ ρ x v = ∑ i, v i * partialDeriv i ρ x := by
  have hw : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr v).symm
  conv_lhs => rw [hw]
  simp [partialDeriv]

private theorem deriv_line {ρ : E (m + 1) → ℝ} (hρ : ContDiff ℝ 1 ρ) (k : Fin (m + 1)) (y : E m)
    (s : ℝ) : HasDerivAt (fun s => ρ (ins k (y, s))) (partialDeriv k ρ (ins k (y, s))) s := by
  have h1 : HasDerivAt (fun s : ℝ => (y, s)) ((0 : E m), (1 : ℝ)) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have h2 : HasDerivAt (fun s : ℝ => ins k (y, s)) (ins k ((0 : E m), (1 : ℝ))) s :=
    (ins k).hasFDerivAt.comp_hasDerivAt s h1
  rw [ins_one] at h2
  exact (hρ.differentiable (by simp) (ins k (y, s))).hasFDerivAt.comp_hasDerivAt s h2

private theorem exists_solution {ρ : E (m + 1) → ℝ} (hρ : ContDiff ℝ 1 ρ) {x₀ : E (m + 1)}
    (h0 : ρ x₀ = 0) {k : Fin (m + 1)} (hk : partialDeriv k ρ x₀ ≠ 0) :
    ∃ γ : E m → ℝ, ContDiffAt ℝ 1 γ (rem k x₀) ∧ γ (rem k x₀) = x₀ k ∧
      ∀ᶠ y in 𝓝 (rem k x₀), ρ (ins k (y, γ y)) = 0 := by
  let Ψ : E (m + 1) → E (m + 1) := fun x => ins k (rem k x, ρ x)
  let L : E (m + 1) →L[ℝ] E (m + 1) := (ins k).comp ((rem k).prod (fderiv ℝ ρ x₀))
  have hΨ : ContDiff ℝ 1 Ψ := (ins k).contDiff.comp ((rem k).contDiff.prodMk hρ)
  have hL : HasFDerivAt Ψ L x₀ := (ins k).hasFDerivAt.comp x₀
    ((rem k).hasFDerivAt.prodMk (hρ.differentiable (by simp) x₀).hasFDerivAt)
  have hinj : Function.Injective (L : E (m + 1) →ₗ[ℝ] E (m + 1)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : ins k (rem k v, fderiv ℝ ρ x₀ v) = 0 := hv
    have h1 : rem k v = 0 := by simpa only [rem_ins, map_zero] using congrArg (rem k) hv'
    have h2 : fderiv ℝ ρ x₀ v = 0 := by
      simpa only [ins_self, PiLp.zero_apply] using congrArg (fun x : E (m + 1) => x k) hv'
    have h3 (j : Fin m) : v (k.succAbove j) = 0 := by rw [← rem_apply, h1]; rfl
    have h4 : v k = 0 := by
      rw [partial_eq, Fin.sum_univ_succAbove _ k] at h2
      simp only [h3, zero_mul, Finset.sum_const_zero, add_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_right hk
    rw [← ins_rem k v, h1, h4]
    exact map_zero _
  let e : E (m + 1) ≃L[ℝ] E (m + 1) := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have he : HasFDerivAt Ψ (e : E (m + 1) →L[ℝ] E (m + 1)) x₀ := by
    have : (e : E (m + 1) →L[ℝ] E (m + 1)) = L := ContinuousLinearMap.ext fun v => rfl
    rw [this]
    exact hL
  have hs : HasStrictFDerivAt Ψ (e : E (m + 1) →L[ℝ] E (m + 1)) x₀ :=
    hΨ.contDiffAt.hasStrictFDerivAt he (by simp)
  let G : E (m + 1) → E (m + 1) := hs.localInverse Ψ e x₀
  have hG0 : G (Ψ x₀) = x₀ := hs.localInverse_apply_image
  have hGc : ContDiffAt ℝ 1 G (Ψ x₀) := hΨ.contDiffAt.to_localInverse he (by simp)
  have hΨ0 : Ψ x₀ = ins k (rem k x₀, 0) := by simp [Ψ, h0]
  have hj : Continuous fun y : E m => ins k (y, (0 : ℝ)) :=
    (ins k).continuous.comp (by fun_prop)
  have hr : ∀ᶠ y in 𝓝 (rem k x₀), Ψ (G (ins k (y, 0))) = ins k (y, 0) := by
    have h1 := hs.eventually_right_inverse
    rw [hΨ0] at h1
    exact hj.continuousAt.eventually h1
  refine ⟨fun y => G (ins k (y, 0)) k, ?_, ?_, ?_⟩
  · rw [hΨ0] at hGc
    have h1 : ContDiffAt ℝ 1 (fun y : E m => G (ins k (y, 0))) (rem k x₀) :=
      ContDiffAt.comp (g := G) (rem k x₀) hGc
        ((ins k).contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp (rem k x₀) h1
  · change G (ins k (rem k x₀, 0)) k = x₀ k
    rw [← hΨ0, hG0]
  · filter_upwards [hr] with y hy
    have h1 : rem k (G (ins k (y, 0))) = y := by
      have := congrArg (rem k) hy
      simpa only [Ψ, rem_ins] using this
    have h2 : ρ (G (ins k (y, 0))) = 0 := by
      have := congrArg (fun x : E (m + 1) => x k) hy
      simpa only [Ψ, ins_self] using this
    have h3 := ins_rem k (G (ins k (y, 0)))
    rw [h1] at h3
    rw [h3, h2]

/-- The zero set of `ρ` near a regular point as a global graph. -/
private theorem local_graph {ρ : E (m + 1) → ℝ} (hρ : ContDiff ℝ 1 ρ) {x₀ : E (m + 1)}
    (h0 : ρ x₀ = 0) (hd : fderiv ℝ ρ x₀ ≠ 0) :
    ∃ (k : Fin (m + 1)) (γ : E m → ℝ) (N : Set (E (m + 1))) (V : Set (E m)) (σ : ℝ),
      ContDiff ℝ 1 γ ∧ IsOpen N ∧ x₀ ∈ N ∧ IsOpen V ∧ Bornology.IsBounded V ∧
      (σ = 1 ∨ σ = -1) ∧ (∀ x ∈ N, rem k x ∈ V) ∧ (∀ y ∈ V, ρ (ins k (y, γ y)) = 0) ∧
      (∀ x ∈ N, 0 < σ * partialDeriv k ρ x) ∧
      ∀ x ∈ N, (ρ x < 0 ↔ σ * (x k - γ (rem k x)) < 0) ∧ (ρ x = 0 ↔ x k = γ (rem k x)) := by
  obtain ⟨k, hk⟩ : ∃ k, partialDeriv k ρ x₀ ≠ 0 := by
    by_contra! h
    refine hd (ContinuousLinearMap.ext fun v => ?_)
    rw [partial_eq]
    simp [h]
  obtain ⟨σ, hσ, hσk⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * partialDeriv k ρ x₀ := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  obtain ⟨γ₀, hγc, hγ0, hγρ⟩ := exists_solution hρ h0 hk
  have hpc : Continuous (partialDeriv k ρ) :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hW : IsOpen {p : E m × ℝ | 0 < σ * partialDeriv k ρ (ins k p)} :=
    isOpen_lt continuous_const (continuous_const.mul (hpc.comp (ins k).continuous))
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW (rem k x₀, x₀ k) (by
    simpa only [mem_ofPred_eq, ins_rem] using hσk)
  rw [← ball_prod_same] at hδW
  have hev := ((hγc.eventually (by simp)).and hγρ).and
    (hγc.continuousAt.eventually (ball_mem_nhds _ hδ))
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and (ball_mem_nhds (rem k x₀) hδ))
  rw [hγ0] at hrb
  let χ : ContDiffBump (rem k x₀) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hχ1 : ∀ y ∈ ball (rem k x₀) (r / 3), χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hVr : ball (rem k x₀) (r / 3) ⊆ ball (rem k x₀) r := ball_subset_ball (by linarith)
  have hmono : ∀ y ∈ ball (rem k x₀) (r / 3),
      StrictMonoOn (fun s => σ * ρ (ins k (y, s))) (ball (x₀ k) δ) := by
    intro y hy
    refine strictMonoOn_of_deriv_pos (convex_ball _ _) ?_ fun s hs => ?_
    · exact (continuous_const.mul (hρ.continuous.comp
        ((ins k).continuous.comp (by fun_prop)))).continuousOn
    · rw [isOpen_ball.interior_eq] at hs
      rw [((deriv_line hρ k y s).const_mul σ).deriv]
      exact hδW (mk_mem_prod (hrb y (hVr hy)).2 hs)
  refine ⟨k, fun y => χ y * γ₀ y, {x | rem k x ∈ ball (rem k x₀) (r / 3) ∧ x k ∈ ball (x₀ k) δ},
    ball (rem k x₀) (r / 3), σ, ?_, ?_, ?_, isOpen_ball, isBounded_ball, hσ, fun x hx => hx.1,
    fun y hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ ball (rem k x₀) r
    · exact χ.contDiff.contDiffAt.mul (hrb y hy).1.1.1
    · have h1 : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro h
        exact hy (closedBall_subset_ball (by change r / 2 < r; linarith) h)
      have h2 : (fun y => χ y * γ₀ y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · refine IsOpen.inter (isOpen_ball.preimage (rem k).continuous) (isOpen_ball.preimage ?_)
    fun_prop
  · exact ⟨mem_ball_self (by positivity), mem_ball_self hδ⟩
  · change ρ (ins k (y, χ y * γ₀ y)) = 0
    rw [hχ1 y hy, one_mul]
    exact (hrb y (hVr hy)).1.1.2
  · have := hδW (mk_mem_prod (hrb _ (hVr hx.1)).2 hx.2)
    simpa only [mem_ofPred_eq, ins_rem] using this
  · obtain ⟨hx1, hx2⟩ := hx
    have h1 := (hrb _ (hVr hx1)).1
    have hm := hmono _ hx1
    simp only [hχ1 _ hx1, one_mul]
    have e1 := hm.lt_iff_lt hx2 h1.2
    have e2 := hm.lt_iff_lt h1.2 hx2
    simp only [h1.1.2, mul_zero, ins_rem] at e1 e2
    rcases hσ with rfl | rfl
    · constructor
      · constructor <;> intro h
        · have := e1.1 (by linarith); linarith
        · have := e1.2 (by linarith); linarith
      · constructor <;> intro h
        · exact le_antisymm (not_lt.1 fun h' => by have := e2.2 h'; linarith)
            (not_lt.1 fun h' => by have := e1.2 h'; linarith)
        · exact le_antisymm (not_lt.1 fun h' => by have := e2.1 (by linarith); linarith)
            (not_lt.1 fun h' => by have := e1.1 (by linarith); linarith)
    · constructor
      · constructor <;> intro h
        · have := e2.1 (by linarith); linarith
        · have := e2.2 (by linarith); linarith
      · constructor <;> intro h
        · exact le_antisymm (not_lt.1 fun h' => by have := e2.2 h'; linarith)
            (not_lt.1 fun h' => by have := e1.2 h'; linarith)
        · exact le_antisymm (not_lt.1 fun h' => by have := e1.1 (by linarith); linarith)
            (not_lt.1 fun h' => by have := e2.1 (by linarith); linarith)

/-! ### The surface measure on a local graph -/

variable (D : C2Domain (m + 1))

private theorem frontier_subset {x : E (m + 1)} (hx : x ∈ frontier D.carrier) : D.ρ x = 0 := by
  have h1 : x ∈ closure D.carrier := frontier_subset_closure hx
  have h2 : D.ρ x ≤ 0 := by
    have hc : IsClosed {x | D.ρ x ≤ 0} := isClosed_le D.contDiff_ρ.continuous continuous_const
    refine closure_minimal (fun y hy => ?_) hc h1
    rw [D.carrier_eq] at hy
    have hy' : D.ρ y < 0 := hy
    exact hy'.le
  refine le_antisymm h2 (not_lt.1 fun h3 => ?_)
  have h4 : x ∈ D.carrier := by rw [D.carrier_eq]; exact h3
  rw [D.isOpen.frontier_eq] at hx
  exact hx.2 h4

private theorem mem_frontier {x : E (m + 1)} (hx : D.ρ x = 0) : x ∈ frontier D.carrier := by
  rw [D.isOpen.frontier_eq]
  refine ⟨by_contra fun h => D.fderiv_ne_zero x hx ?_, fun h => ?_⟩
  · refine IsLocalMin.fderiv_eq_zero ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    rw [hx]
    refine not_lt.1 fun h' => hy (subset_closure ?_)
    rw [D.carrier_eq]; exact h'
  · rw [D.carrier_eq] at h
    exact absurd hx (ne_of_lt h)

private theorem surface_eq : D.surface = (volume (ball (0 : E m) 1) / 2 ^ m) •
    (Measure.hausdorffMeasure ((m : ℕ) : ℝ)).restrict (frontier D.carrier) := rfl

private theorem gradient_apply (ρ : E (m + 1) → ℝ) (x : E (m + 1)) (i : Fin (m + 1)) :
    gradient ρ x i = partialDeriv i ρ x := by
  have h : inner ℝ (gradient ρ x) (EuclideanSpace.single i (1 : ℝ)) = partialDeriv i ρ x := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]; rfl
  rw [← h, EuclideanSpace.inner_single_right, one_mul]
  simp only [conj_trivial]

private theorem norm_fderiv_sq (γ : E m → ℝ) (y : E m) :
    ‖fderiv ℝ γ y‖ ^ 2 = ∑ j, fderiv ℝ γ y (EuclideanSpace.single j 1) ^ 2 := by
  have h1 : ‖fderiv ℝ γ y‖ = ‖(InnerProductSpace.toDual ℝ (E m)).symm (fderiv ℝ γ y)‖ := by simp
  rw [h1, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : inner ℝ ((InnerProductSpace.toDual ℝ (E m)).symm (fderiv ℝ γ y))
      (EuclideanSpace.single j (1 : ℝ)) = fderiv ℝ γ y (EuclideanSpace.single j 1) := by
    rw [InnerProductSpace.toDual_symm_apply]
  rw [← h, EuclideanSpace.inner_single_right, one_mul]
  simp only [conj_trivial, Real.norm_eq_abs, sq_abs]

/-- The normal of `D` in terms of the graph. -/
private theorem normal_graph {k : Fin (m + 1)} {γ : E m → ℝ} (hγ : ContDiff ℝ 1 γ) {V : Set (E m)}
    (hV : IsOpen V) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hz : ∀ y ∈ V, D.ρ (ins k (y, γ y)) = 0) {y : E m}
    (hy : y ∈ V) (hp : 0 < σ * partialDeriv k D.ρ (ins k (y, γ y))) :
    √(1 + ‖fderiv ℝ γ y‖ ^ 2) * D.normal (ins k (y, γ y)) k = σ ∧
    ∀ j, √(1 + ‖fderiv ℝ γ y‖ ^ 2) * D.normal (ins k (y, γ y)) (k.succAbove j) =
      -(σ * fderiv ℝ γ y (EuclideanSpace.single j 1)) := by
  set x := ins k (y, γ y) with hx
  set c := partialDeriv k D.ρ x with hc
  set J := √(1 + ‖fderiv ℝ γ y‖ ^ 2) with hJ
  have hρ : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  have hJ0 : 0 < J := Real.sqrt_pos.2 (by positivity)
  have hJ2 : J ^ 2 = 1 + ‖fderiv ℝ γ y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ht (j : Fin m) : partialDeriv (k.succAbove j) D.ρ x =
      -(fderiv ℝ γ y (EuclideanSpace.single j 1) * c) := by
    have h1 : HasFDerivAt (fun y => ins k (y, γ y)) ((ins k).comp
        ((ContinuousLinearMap.id ℝ (E m)).prod (fderiv ℝ γ y))) y :=
      (ins k).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk
        (hγ.differentiable (by simp) y).hasFDerivAt)
    have h2 := (hρ.differentiable (by simp) x).hasFDerivAt.comp y h1
    have h3 : (D.ρ ∘ fun y => ins k (y, γ y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hV.mem_nhds hy] with z hzV
      exact hz z hzV
    have h4 := h2.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h3)
    have h5 := congrArg (fun L : E m →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h4
    set a := fderiv ℝ γ y (EuclideanSpace.single j 1) with ha
    have h6 : ins k ((EuclideanSpace.single j (1 : ℝ) : E m), a) =
        EuclideanSpace.single (k.succAbove j) 1 + a • EuclideanSpace.single k 1 := by
      have h7 : ((EuclideanSpace.single j (1 : ℝ) : E m), a) =
        ((EuclideanSpace.single j (1 : ℝ) : E m), (0 : ℝ)) + a • ((0 : E m), (1 : ℝ)) := by simp
      rw [h7, map_add, map_smul, ins_single, ins_one]
    have h8 : fderiv ℝ D.ρ x (ins k ((EuclideanSpace.single j (1 : ℝ) : E m), a)) = 0 := h5
    rw [h6, map_add, map_smul] at h8
    have h9 : partialDeriv (k.succAbove j) D.ρ x + a * c = 0 := h8
    linarith
  have hn : ‖gradient D.ρ x‖ = σ * c * J := by
    have h1 : ‖gradient D.ρ x‖ ^ 2 = (σ * c * J) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
      simp only [Real.norm_eq_abs, sq_abs, gradient_apply, ht]
      rw [mul_pow, hJ2, norm_fderiv_sq, ← hc]
      simp only [neg_sq, mul_pow]
      rw [← Finset.sum_mul]
      linear_combination (-(c ^ 2) * (1 + ∑ j, fderiv ℝ γ y (EuclideanSpace.single j 1) ^ 2)) * hσ2
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hc0 : c ≠ 0 := fun h => by simp [h] at hp
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hp
  have hν (i : Fin (m + 1)) : D.normal x i = (σ * c * J)⁻¹ * partialDeriv i D.ρ x := by
    rw [C2Domain.normal, hn, ← gradient_apply]; rfl
  constructor
  · rw [hν, ← hc]
    field_simp
    linear_combination -hσ2
  · intro j
    rw [hν, ht]
    field_simp
    linear_combination fderiv ℝ γ y (EuclideanSpace.single j 1) * hσ2

/-- The surface measure near a boundary point as the image of a density on the graph. -/
private theorem surface_restrict {k : Fin (m + 1)} {γ : E m → ℝ} (hγ : ContDiff ℝ 1 γ)
    {N : Set (E (m + 1))} (hN : IsOpen N) (hNz : ∀ x ∈ N, D.ρ x = 0 ↔ x k = γ (rem k x)) :
    D.surface.restrict N = Measure.map (graphMap k γ)
      ((volume.withDensity fun y => ENNReal.ofReal (√(1 + ‖fderiv ℝ γ y‖ ^ 2))).restrict
        (graphMap k γ ⁻¹' (N ∩ frontier D.carrier))) := by
  have hG : Continuous (graphMap k γ) :=
    (ins k).continuous.comp (continuous_id.prodMk hγ.continuous)
  have hm : MeasurableSet (N ∩ frontier D.carrier) :=
    hN.measurableSet.inter isClosed_frontier.measurableSet
  have hr : ∀ x ∈ N ∩ frontier D.carrier, graphMap k γ (rem k x) = x := fun x hx => by
    rw [graphMap_eq, ← (hNz x hx.1).1 (frontier_subset D hx.2), ins_rem]
  ext B hB
  rw [Measure.map_apply hG.measurable hB, Measure.restrict_apply (hG.measurable hB),
    Measure.restrict_apply hB, withDensity_apply _ ((hG.measurable hB).inter (hG.measurable hm)),
    ← graph_area k isOpen_univ hγ.contDiffOn ((hG.measurable hB).inter (hG.measurable hm))
      (subset_univ _), surface_eq, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hB.inter hN.measurableSet)]
  congr 2
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨rem k x, ⟨by rw [mem_preimage, hr x ⟨h2, h3⟩]; exact h1,
      by rw [mem_preimage, hr x ⟨h2, h3⟩]; exact ⟨h2, h3⟩⟩, hr x ⟨h2, h3⟩⟩
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩

private theorem half_line {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) : ∫ t in {t | σ * t < 0}, deriv h t = σ * h 0 := by
  rcases hσ with rfl | rfl
  · have : {t : ℝ | 1 * t < 0} = Iio 0 := by ext t; simp
    rw [this, ← integral_Iic_eq_integral_Iio, hc.integral_Iic_deriv_eq hh, one_mul]
  · have : {t : ℝ | -1 * t < 0} = Ioi 0 := by ext t; simp
    rw [this, hc.integral_Ioi_deriv_eq hh]
    ring

private theorem local_gg {x₀ : E (m + 1)} (hx₀ : D.ρ x₀ = 0) :
    ∃ N : Set (E (m + 1)), IsOpen N ∧ x₀ ∈ N ∧ D.surface N < ⊤ ∧
      ∀ f : E (m + 1) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ N →
        ∀ i, ∫ x in D.carrier, partialDeriv i f x = ∫ x, f x * D.normal x i ∂D.surface := by
  have hρ : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  obtain ⟨k, γ, N, V, σ, hγ, hN, hxN, hV, hVb, hσ, hNV, hz, hp, hs⟩ :=
    local_graph hρ hx₀ (D.fderiv_ne_zero x₀ hx₀)
  have hG : Continuous (graphMap k γ) :=
    (ins k).continuous.comp (continuous_id.prodMk hγ.continuous)
  have hJ : Continuous fun y => √(1 + ‖fderiv ℝ γ y‖ ^ 2) :=
    ((continuous_const.add ((hγ.continuous_fderiv (by simp)).norm.pow 2))).sqrt
  have hm : MeasurableSet (N ∩ frontier D.carrier) :=
    hN.measurableSet.inter isClosed_frontier.measurableSet
  have hR := surface_restrict D hγ hN fun x hx => (hs x hx).2
  have hAV : graphMap k γ ⁻¹' (N ∩ frontier D.carrier) ⊆ V := fun y hy => by
    have := hNV _ hy.1
    rwa [graphMap_eq, rem_ins] at this
  refine ⟨N, hN, hxN, ?_, fun f hf hc hfN i => ?_⟩
  · have h1 : D.surface N = (D.surface.restrict N) univ := by simp
    obtain ⟨r, hr⟩ := hVb.subset_closedBall (0 : E m)
    rw [h1, hR, Measure.map_apply hG.measurable .univ, preimage_univ, Measure.restrict_apply .univ,
      univ_inter, withDensity_apply _ (hG.measurable hm)]
    have h2 : IntegrableOn (fun y => √(1 + ‖fderiv ℝ γ y‖ ^ 2)) (closedBall (0 : E m) r) :=
      hJ.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact (lintegral_mono_set (hAV.trans hr)).trans_lt h2.lintegral_lt_top
  have hf0 : ∀ x, x ∉ N → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hfN h)
  have hd0 : ∀ x, x ∉ N → partialDeriv i f x = 0 := fun x hx => by
    have h : x ∉ tsupport (fderiv ℝ f) := fun h => hx (hfN (tsupport_fderiv_subset ℝ h))
    rw [partialDeriv, image_eq_zero_of_notMem_tsupport h]; rfl
  -- the volume side
  have hZ : MeasurableSet {t : ℝ | σ * t < 0} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hS : MeasurableSet {x : E (m + 1) | x k - γ (rem k x) ∈ {t : ℝ | σ * t < 0}} := by
    have : Continuous fun x : E (m + 1) => x k - γ (rem k x) :=
      Continuous.sub (by fun_prop) (hγ.continuous.comp (rem k).continuous)
    exact this.measurable hZ
  have hvol : ∫ x in D.carrier, partialDeriv i f x =
      ∫ x in {x | x k - γ (rem k x) ∈ {t : ℝ | σ * t < 0}}, partialDeriv i f x := by
    rw [← integral_indicator D.isOpen.measurableSet, ← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ N
    · have h1 : x ∈ D.carrier ↔ x ∈ {x | x k - γ (rem k x) ∈ {t : ℝ | σ * t < 0}} := by
        rw [D.carrier_eq]; exact (hs x hx).1
      by_cases h2 : x ∈ D.carrier
      · simp only [indicator_of_mem h2, indicator_of_mem (h1.1 h2)]
      · simp only [indicator_of_notMem h2, indicator_of_notMem fun h => h2 (h1.2 h)]
    · simp only [indicator, hd0 x hx, ite_self]
  -- the density on the graph
  let τ : E m → ℝ := fun y => √(1 + ‖fderiv ℝ γ y‖ ^ 2) * D.normal (graphMap k γ y) i
  have hνm : Measurable fun x => D.normal x i := by
    have hg : Continuous (gradient D.ρ) :=
      (InnerProductSpace.toDual ℝ (E (m + 1))).symm.continuous.comp
        (hρ.continuous_fderiv (by simp))
    have : Measurable (D.normal) := hg.norm.measurable.inv.smul hg.measurable
    exact (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp this)
  have hsurf : ∫ x, f x * D.normal x i ∂D.surface =
      ∫ y in graphMap k γ ⁻¹' (N ∩ frontier D.carrier), τ y * f (graphMap k γ y) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := N) fun x hx => by
      rw [hf0 x hx, zero_mul], hR, integral_map (f := fun x => f x * D.normal x i) hG.aemeasurable
        (hf.continuous.measurable.mul hνm).aestronglyMeasurable,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hJ.measurable.ennreal_ofReal
        (by simp) _ (hG.measurable hm)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [τ, smul_eq_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    ring
  have hf0' : ∀ y, y ∉ graphMap k γ ⁻¹' (N ∩ frontier D.carrier) → f (graphMap k γ y) = 0 := by
    intro y hy
    refine hf0 _ fun h => hy ⟨h, mem_frontier D ?_⟩
    rw [(hs _ h).2, graphMap_eq, rem_ins, ins_self]
  have hfin {g : E m → ℝ} (hg : ∀ y ∈ graphMap k γ ⁻¹' (N ∩ frontier D.carrier), τ y = g y) :
      ∫ x, f x * D.normal x i ∂D.surface = ∫ y, g y * f (graphMap k γ y) := by
    refine hsurf.trans ((setIntegral_congr_fun (hG.measurable hm) fun y hy => ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hf0' y hy, mul_zero]))
    exact congrArg (· * f (graphMap k γ y)) (hg y hy)
  have hnor := fun y (hy : y ∈ graphMap k γ ⁻¹' (N ∩ frontier D.carrier)) =>
    normal_graph D hγ hV hσ hz (hAV hy) (hp _ hy.1)
  rw [hvol]
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k i
  · rw [graph_normal hγ hf hc hZ (half_line hσ), hfin (g := fun _ => σ) fun y hy => (hnor y hy).1]
  · rw [graph_tangent hγ hf hc hZ (half_line hσ) j, hfin
      (g := fun y => -(σ * fderiv ℝ γ y (EuclideanSpace.single j 1))) fun y hy => (hnor y hy).2 j]

/-! ### The global formula -/

private theorem surface_ae : ∀ᵐ x ∂D.surface, x ∈ frontier D.carrier := by
  rw [surface_eq]
  exact Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _

private theorem local_all {x₀ : E (m + 1)} (hx₀ : x₀ ∈ closure D.carrier) :
    ∃ N : Set (E (m + 1)), IsOpen N ∧ x₀ ∈ N ∧
      ∀ f : E (m + 1) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ N →
        ∀ i, ∫ x in D.carrier, partialDeriv i f x = ∫ x, f x * D.normal x i ∂D.surface := by
  by_cases h : x₀ ∈ D.carrier
  · refine ⟨D.carrier, D.isOpen, h, fun f hf hc hfN i => ?_⟩
    have h1 : ∫ x, f x * D.normal x i ∂D.surface = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [surface_ae D] with x hx
      rw [D.isOpen.frontier_eq] at hx
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx.2 (hfN h'), zero_mul, Pi.zero_apply]
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · exact integral_fderiv_zero hf hc _
    · have h : x ∉ tsupport (fderiv ℝ f) := fun h => hx (hfN (tsupport_fderiv_subset ℝ h))
      rw [partialDeriv, image_eq_zero_of_notMem_tsupport h]; rfl
  · have h1 : x₀ ∈ frontier D.carrier := by rw [D.isOpen.frontier_eq]; exact ⟨hx₀, h⟩
    obtain ⟨N, hN, hx, -, hf⟩ := local_gg D (frontier_subset D h1)
    exact ⟨N, hN, hx, hf⟩

private theorem finite_surface : IsFiniteMeasure D.surface := by
  refine ⟨?_⟩
  have hc : IsCompact (frontier D.carrier) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (D.isBounded.closure.subset frontier_subset_closure)
  have h1 : D.surface univ = D.surface (frontier D.carrier) := by
    refine measure_congr ?_
    filter_upwards [surface_ae D] with x hx
    exact ⟨fun _ => hx, fun _ => mem_univ x⟩
  rw [h1]
  refine hc.measure_lt_top_of_nhdsWithin fun x hx => ?_
  obtain ⟨N, hN, hxN, hfin, -⟩ := local_gg D (frontier_subset D hx)
  exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN), hfin⟩

private theorem normal_measurable (i : Fin (m + 1)) : Measurable fun x => D.normal x i := by
  have hρ : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  have hg : Continuous (gradient D.ρ) :=
    (InnerProductSpace.toDual ℝ (E (m + 1))).symm.continuous.comp
      (hρ.continuous_fderiv (by simp))
  have : Measurable (D.normal) := hg.norm.measurable.inv.smul hg.measurable
  exact (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp this)

private theorem normal_le (x : E (m + 1)) (i : Fin (m + 1)) : |D.normal x i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (D.normal x) i).trans ?_
  rw [C2Domain.normal, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

private theorem flux_integrable {f : E (m + 1) → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (i : Fin (m + 1)) :
    Integrable (fun x => f x * D.normal x i) D.surface := by
  have := finite_surface D
  exact (hf.integrable_of_hasCompactSupport hc).mul_bdd (c := 1)
    (normal_measurable D i).aestronglyMeasurable (Eventually.of_forall fun x => normal_le D x i)

private theorem partial_integrable {f : E (m + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (i : Fin (m + 1)) (S : Set (E (m + 1))) :
    Integrable (partialDeriv i f) (volume.restrict S) := fderiv_integrable hf hc _

open scoped Manifold in
private theorem scalar_gg {f : E (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin (m + 1)) :
    ∫ x in D.carrier, partialDeriv i f x = ∫ x, f x * D.normal x i ∂D.surface := by
  choose! N hN hxN hNf using fun x (hx : x ∈ closure D.carrier) => local_all D hx
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover N fun x hx => (hN x hx).mem_nhds (hxN x hx)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E (m + 1))
    (isClosed_closure (s := D.carrier)) (fun x : t => N x) (fun x => hN x (ht x x.2))
    (by simpa only [iUnion_subtype] using hcov)
  have hχs (l : t) : ContDiff ℝ 1 (fun x => χ l x * f x) :=
    ((χ l).contMDiff.contDiff.of_le (by simp)).mul hf
  have hχc (l : t) : HasCompactSupport (fun x => χ l x * f x) := hc.mul_left
  have hχN (l : t) : tsupport (fun x => χ l x * f x) ⊆ N l :=
    (tsupport_mul_subset_left).trans (hχ l)
  have h1 : ∀ x ∈ closure D.carrier, ∑ l, χ l x * f x = f x := fun x hx => by
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, χ.sum_eq_one hx, one_mul]
  have h2 : ∫ x in D.carrier, partialDeriv i f x =
      ∫ x in D.carrier, ∑ l, partialDeriv i (fun x => χ l x * f x) x := by
    refine setIntegral_congr_fun D.isOpen.measurableSet fun x hx => ?_
    have h3 : f =ᶠ[𝓝 x] fun x => ∑ l, χ l x * f x := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      exact (h1 y (subset_closure hy)).symm
    simp only [partialDeriv]
    rw [h3.fderiv_eq, fderiv_fun_sum fun l _ => (hχs l).differentiable (by simp) x]
    simp
  have h3 : ∫ x, f x * D.normal x i ∂D.surface =
      ∫ x, ∑ l, χ l x * f x * D.normal x i ∂D.surface := by
    refine integral_congr_ae ?_
    filter_upwards [surface_ae D] with x hx
    rw [← Finset.sum_mul, h1 x (frontier_subset_closure hx)]
  rw [h2, h3, integral_finsetSum _ fun l _ => partial_integrable (hχs l) (hχc l) i _,
    integral_finsetSum _ fun l _ => flux_integrable D (hχs l).continuous (hχc l) i]
  exact Finset.sum_congr rfl fun l _ => hNf l (ht l l.2) _ (hχs l) (hχc l) (hχN l) i

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.GG

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

variable {d : ℕ}

/-- The surface measure of a `C²` domain is finite. -/
private theorem surface_finite (D : C2Domain d) (hd : 2 ≤ d) : IsFiniteMeasure D.surface := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact GG.finite_surface D

/-- Gauss–Green formula on a `C²` domain. -/
private theorem gauss_green (D : C2Domain d) (hd : 2 ≤ d) (F : Fin d → E d → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) (hc : ∀ i, HasCompactSupport (F i)) :
    ∫ x in D.carrier, ∑ i, partialDeriv i (F i) x =
      ∫ x, ∑ i, F i x * D.normal x i ∂D.surface := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [integral_finsetSum _ fun i _ => GG.partial_integrable (hF i) (hc i) i _,
    integral_finsetSum _ fun i _ => GG.flux_integrable D (hF i).continuous (hc i) i]
  exact Finset.sum_congr rfl fun i _ => GG.scalar_gg D (hF i) (hc i) i

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Trace

private theorem inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

private theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp hf hf]
  simp only [pow_two]

private theorem int_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

private theorem mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    MemLp (fun x => f x * g x) 2 μ :=
  hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hg) (.of_forall fun x => by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

private theorem pair_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ℕ → α → ℝ}
    {f g : α → ℝ} (hu : ∀ n, MemLp (u n) 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (u n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).2 h
  have h2 := h1.inner (tendsto_const_nhds (x := hg.toLp g)) (𝕜 := ℝ)
  simpa only [inner_toLp] using h2

private theorem test_memLp {η : E d → ℝ} (h : IsTestFunctionOn univ η) (p : ℝ≥0∞)
    (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] : MemLp η p μ :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

private theorem cont_partial {η : E d → ℝ} (h : ContDiff ℝ 1 η) (i : Fin d) :
    Continuous (partialDeriv i η) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_memLp {η : E d → ℝ} (h : IsTestFunctionOn univ η) (i : Fin d) (p : ℝ≥0∞)
    (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] : MemLp (partialDeriv i η) p μ :=
  (cont_partial (h.1.of_le (by simp)) i).memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ _)

private theorem grad_apply (ρ : E d → ℝ) (x : E d) (i : Fin d) :
    gradient ρ x i = partialDeriv i ρ x := by
  have h1 : inner ℝ (gradient ρ x) (EuclideanSpace.single i (1 : ℝ)) = partialDeriv i ρ x := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, partialDeriv]
  rw [← h1, EuclideanSpace.inner_single_right]
  simp

private theorem frontier_sub (D : C2Domain d) {x : E d} (hx : x ∈ frontier D.carrier) :
    D.ρ x = 0 := by
  have hc := D.contDiff_ρ.continuous
  have h1 : frontier D.carrier ⊆ {x | D.ρ x = 0} := by
    rw [D.carrier_eq]
    exact frontier_lt_subset_eq hc continuous_const
  exact h1 hx

private theorem grad_ne (D : C2Domain d) {x : E d} (hx : x ∈ frontier D.carrier) :
    gradient D.ρ x ≠ 0 := by
  intro h
  refine D.fderiv_ne_zero x (frontier_sub D hx) ?_
  have : (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ D.ρ x) = 0 := h
  simpa using this

private theorem ae_frontier (D : C2Domain d) : ∀ᵐ x ∂D.surface, x ∈ frontier D.carrier := by
  unfold C2Domain.surface
  exact Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _

private theorem compact_frontier (D : C2Domain d) : IsCompact (frontier D.carrier) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (D.isBounded.closure.subset frontier_subset_closure)

private theorem normal_mul (D : C2Domain d) (x : E d) (i : Fin d) :
    D.normal x i = ‖gradient D.ρ x‖⁻¹ * partialDeriv i D.ρ x := by
  rw [C2Domain.normal, PiLp.smul_apply, smul_eq_mul,
    grad_apply]

private theorem partial_mul {f g : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) : partialDeriv i (fun y => f y * g y) x =
      f x * partialDeriv i g x + partialDeriv i f x * g x := by
  simp only [partialDeriv]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem partial_sub {f g : E d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin d) : partialDeriv i (f - g) =
      partialDeriv i f - partialDeriv i g := by
  funext x
  simp only [partialDeriv, Pi.sub_apply]
  rw [fderiv_sub (hf x) (hg x)]
  simp

end Trace

open Trace

/-- Trace inequality for test functions. -/
private theorem trace_bound' (D : C2Domain d) (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : E d → ℝ,
    IsTestFunctionOn univ η → ∫ x, η x ^ 2 ∂D.surface ≤
      C * ((∫ x in D.carrier, η x ^ 2) + ∑ i, ∫ x in D.carrier, partialDeriv i η x ^ 2) := by
  have hfin := surface_finite D hd
  have hρ := D.contDiff_ρ
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  have hp (i : Fin d) : ContDiff ℝ 1 (partialDeriv i D.ρ) :=
    (hρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgc : Continuous (gradient D.ρ) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hρ.continuous_fderiv (by simp))
  -- a positive lower bound for the gradient on the boundary
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ frontier D.carrier, c ≤ ‖gradient D.ρ x‖ := by
    rcases (frontier D.carrier).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hm⟩ := (compact_frontier D).exists_isMinOn h hgc.norm.continuousOn
      exact ⟨_, norm_pos_iff.2 (grad_ne D hx), fun y hy => hm hy⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ closure D.carrier, ∀ i, |partialDeriv i D.ρ x| ≤ M ∧
      |partialDeriv i (partialDeriv i D.ρ) x| ≤ M := by
    choose A hA using fun i => hK.exists_bound_of_continuousOn (hp i).continuous.continuousOn
    choose B hB using fun i => hK.exists_bound_of_continuousOn
      (cont_partial (hp i) i).continuousOn
    refine ⟨∑ i, (|A i| + |B i|), fun x hx i => ⟨?_, ?_⟩⟩
    · refine ((hA i x hx).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (abs_nonneg (B i))))).trans ?_
      exact Finset.single_le_sum (f := fun i => |A i| + |B i|) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    · refine ((hB i x hx).trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (abs_nonneg (A i))))).trans ?_
      exact Finset.single_le_sum (f := fun i => |A i| + |B i|) (fun _ _ => by positivity)
        (Finset.mem_univ i)
  refine ⟨c⁻¹ * (|M| * (2 * d + 1)), by positivity, fun η hη => ?_⟩
  have hη1 : ContDiff ℝ 1 η := hη.1.of_le (by simp)
  have hηd : Differentiable ℝ η := hη1.differentiable (by simp)
  let F (i : Fin d) (x : E d) : ℝ := η x * (η x * partialDeriv i D.ρ x)
  have hF i : ContDiff ℝ 1 (F i) := hη1.mul (hη1.mul (hp i))
  have hG := gauss_green D hd F hF fun i => hη.2.1.mul_right
  -- the boundary term
  have hb : c * ∫ x, η x ^ 2 ∂D.surface ≤ ∫ x, ∑ i, F i x * D.normal x i ∂D.surface := by
    rw [← integral_const_mul]
    have hcs x (hx : x ∈ frontier D.carrier) :
        ∑ i, F i x * D.normal x i = η x ^ 2 * ‖gradient D.ρ x‖ := by
      have h0 := norm_ne_zero_iff.2 (grad_ne D hx)
      have hs : ∑ i, partialDeriv i D.ρ x ^ 2 = ‖gradient D.ρ x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by
          rw [grad_apply]
      calc ∑ i, F i x * D.normal x i
          = η x ^ 2 * ‖gradient D.ρ x‖⁻¹ * ∑ i, partialDeriv i D.ρ x ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [normal_mul]
            simp only [F]
            ring
        _ = _ := by rw [hs, pow_two ‖gradient D.ρ x‖, mul_assoc, inv_mul_cancel_left₀ h0]
    refine integral_mono_ae ((test_memLp hη 2 _).integrable_sq.const_mul c) ?_ ?_
    · refine Integrable.congr (f := fun x => η x ^ 2 * ‖gradient D.ρ x‖) ?_
        ((ae_frontier D).mono fun x hx => (hcs x hx).symm)
      have h2 : HasCompactSupport fun x => η x ^ 2 * ‖gradient D.ρ x‖ := by
        refine hη.2.1.mono fun x hx h0 => hx ?_
        simp only [h0]
        ring
      exact ((hη.1.continuous.pow 2).mul hgc.norm).integrable_of_hasCompactSupport h2
    · filter_upwards [ae_frontier D] with x hx
      rw [hcs x hx, mul_comm]
      exact mul_le_mul_of_nonneg_left (hcb x hx) (sq_nonneg _)
  -- the volume term
  have hη2 : MemLp η 2 (volume.restrict D.carrier) := test_memLp hη 2 _
  have hDη i : MemLp (partialDeriv i η) 2 (volume.restrict D.carrier) := partial_memLp hη i 2 _
  have hv : ∫ x in D.carrier, ∑ i, partialDeriv i (F i) x ≤
      |M| * (2 * d + 1) * ((∫ x in D.carrier, η x ^ 2) +
        ∑ i, ∫ x in D.carrier, partialDeriv i η x ^ 2) := by
    have hsum : Integrable (fun x => ∑ i, partialDeriv i η x ^ 2) (volume.restrict D.carrier) :=
      integrable_finsetSum _ fun i _ => (hDη i).integrable_sq
    have hR : (∫ x in D.carrier, η x ^ 2) + ∑ i, ∫ x in D.carrier, partialDeriv i η x ^ 2 =
        ∫ x in D.carrier, (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2) := by
      rw [integral_add hη2.integrable_sq hsum,
        integral_finsetSum _ fun i _ => (hDη i).integrable_sq]
    rw [hR, ← integral_const_mul]
    refine integral_mono_ae ?_ ((hη2.integrable_sq.add hsum).const_mul _) ?_
    · refine integrable_finsetSum _ fun i _ => ?_
      exact ((cont_partial (hF i) i).integrable_of_hasCompactSupport
        ((HasCompactSupport.mul_right hη.2.1).fderiv_apply ℝ _)).restrict
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have hxc := subset_closure hx
      have hMa : M ≤ |M| := le_abs_self M
      have h1 i : partialDeriv i (F i) x ≤ |M| * (2 * η x ^ 2 + partialDeriv i η x ^ 2) := by
        have e : partialDeriv i (F i) x = 2 * (η x * partialDeriv i η x) * partialDeriv i D.ρ x +
            η x ^ 2 * partialDeriv i (partialDeriv i D.ρ) x := by
          simp only [F]
          rw [partial_mul (g := fun x => η x * partialDeriv i D.ρ x) (hηd x)
            ((hηd x).fun_mul ((hp i).differentiable (by simp) x)),
            partial_mul (hηd x) ((hp i).differentiable (by simp) x)]
          ring
        rw [e]
        obtain ⟨b1, b2⟩ := hM x hxc i
        have h3 : 2 * (η x * partialDeriv i η x) * partialDeriv i D.ρ x ≤
            |M| * (η x ^ 2 + partialDeriv i η x ^ 2) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm |M|]
          refine mul_le_mul ?_ (b1.trans hMa) (abs_nonneg _) (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (η x + partialDeriv i η x),
            sq_nonneg (η x - partialDeriv i η x)]
        have h4 : η x ^ 2 * partialDeriv i (partialDeriv i D.ρ) x ≤ |M| * η x ^ 2 := by
          rw [mul_comm |M|]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (b2.trans hMa)) (sq_nonneg _)
        linarith
      calc ∑ i, partialDeriv i (F i) x
          ≤ ∑ i, |M| * (2 * η x ^ 2 + partialDeriv i η x ^ 2) := Finset.sum_le_sum fun i _ => h1 i
        _ = |M| * (2 * d * η x ^ 2 + ∑ i, partialDeriv i η x ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ |M| * ((2 * d + 1) * (η x ^ 2 + ∑ i, partialDeriv i η x ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
            have hs0 : 0 ≤ ∑ i, partialDeriv i η x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
            have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            nlinarith [sq_nonneg (η x), mul_nonneg hd0 hs0]
        _ = _ := by ring
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm _ c]
  exact (hb.trans hG.symm.le).trans hv

/-- Trace inequality for test functions. -/
private theorem trace_bound (D : C2Domain d) (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : E d → ℝ,
    IsTestFunctionOn univ η → ∫ x, η x ^ 2 ∂D.surface ≤
      C * (∫ x in D.carrier, η x ^ 2 + ∑ i, ∫ x in D.carrier, partialDeriv i η x ^ 2) := by
  obtain ⟨C, hC, h⟩ := trace_bound' D hd
  have hfin : IsFiniteMeasure (volume.restrict D.carrier) :=
    ⟨by simpa using D.isBounded.measure_lt_top (μ := volume)⟩
  let v : ℝ := (volume.restrict D.carrier).real univ
  have hv : 0 < v := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [Measure.restrict_apply_univ]
    exact (D.isOpen.measure_pos volume D.isConnected.nonempty).ne'
  refine ⟨C * (1 + v⁻¹), by positivity, fun η hη => (h η hη).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [integral_add (test_memLp hη 2 _).integrable_sq (integrable_const _), integral_const,
    smul_eq_mul]
  set A := ∫ x in D.carrier, η x ^ 2
  set B := ∑ i, ∫ x in D.carrier, partialDeriv i η x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have e : (1 + v⁻¹) * (A + v * B) = A + B + v⁻¹ * A + v * B := by field_simp; ring
  change A + B ≤ (1 + v⁻¹) * (A + v * B)
  rw [e]
  have : 0 ≤ v⁻¹ * A := by positivity
  have : 0 ≤ v * B := by positivity
  linarith

/-- A function that satisfies the Gauss–Green formula is the limit of the boundary values. -/
private theorem trace_tendsto (D : C2Domain d) (hd : 2 ≤ d) {f : E d → ℝ} {Df : Fin d → E d → ℝ}
    {b : E d → ℝ} (hf : IsH1 D.carrier f Df) (hb : MemLp b 2 D.surface)
    (hG : ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
      ∫ x in D.carrier, (f x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Df i x * Φ i x) =
        ∫ x, b x * ∑ i, Φ i x * D.normal x i ∂D.surface)
    {η : ℕ → E d → ℝ} (hη : ∀ n, IsTestFunctionOn univ (η n))
    (h0 : Tendsto (fun n => eLpNorm (η n - f) 2 (volume.restrict D.carrier)) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (η n) - Df i) 2
      (volume.restrict D.carrier)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (η n - b) 2 D.surface) atTop (𝓝 0) := by
  have hfin := surface_finite D hd
  obtain ⟨C, hC, htr⟩ := trace_bound' D hd
  have hS n : MemLp (η n) 2 D.surface := test_memLp (hη n) 2 _
  have hO n : MemLp (η n) 2 (volume.restrict D.carrier) := test_memLp (hη n) 2 _
  have hP i n : MemLp (partialDeriv i (η n)) 2 (volume.restrict D.carrier) :=
    partial_memLp (hη n) i 2 _
  have hdf n : Differentiable ℝ (η n) := (hη n).1.differentiable (by simp)
  let F n := (hS n).toLp (η n)
  let H n := (hO n).toLp (η n)
  let G i n := (hP i n).toLp (partialDeriv i (η n))
  have hHc : CauchySeq H := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hO f hf.1).2 h0).cauchySeq
  have hGc i : CauchySeq (G i) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hP i) (Df i) (hf.2 i).1).2 (h1 i)).cauchySeq
  have hdist (n m : ℕ) : dist (F n) (F m) ^ 2 ≤
      C * (dist (H n) (H m) ^ 2 + ∑ i, dist (G i n) (G i m) ^ 2) := by
    have ht : IsTestFunctionOn univ (η n - η m) :=
      ⟨(hη n).1.sub (hη m).1, (hη n).2.1.sub (hη m).2.1, subset_univ _⟩
    have := htr _ ht
    simp only [partial_sub (hdf n) (hdf m)] at this
    simp only [dist_eq_norm, F, H, G, ← MemLp.toLp_sub, norm_toLp_sq]
    exact this
  have hFc : CauchySeq F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hHc ⊢
    have h2 i := cauchySeq_iff_tendsto_dist_atTop_0.1 (hGc i)
    have h3 : Tendsto (fun p : ℕ × ℕ => C * (dist (H p.1) (H p.2) ^ 2 +
        ∑ i, dist (G i p.1) (G i p.2) ^ 2)) atTop (𝓝 0) := by
      have := ((hHc.pow 2).add (tendsto_finsetSum Finset.univ fun i _ => (h2 i).pow 2)).const_mul C
      simpa using this
    have h4 := (squeeze_zero (fun p => sq_nonneg _) (fun p : ℕ × ℕ => hdist p.1 p.2) h3).sqrt
    simpa [Real.sqrt_sq dist_nonneg] using h4
  obtain ⟨τ, hτ⟩ := cauchySeq_tendsto_of_complete hFc
  have hτm : MemLp τ 2 D.surface := Lp.memLp τ
  have hτ' : Tendsto (fun n => eLpNorm (η n - (τ : E d → ℝ)) 2 D.surface) atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hS τ hτm).1 ?_
    rw [Lp.toLp_coeFn]
    exact hτ
  -- the normal is bounded and measurable
  have hνm i : AEStronglyMeasurable (fun x => D.normal x i) D.surface := by
    have hgc : Continuous (gradient D.ρ) := (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (D.contDiff_ρ.continuous_fderiv (by simp))
    have hm : Measurable D.normal := hgc.norm.measurable.inv.smul hgc.measurable
    exact ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.measurable.comp hm).aestronglyMeasurable
  have hνb x i : ‖D.normal x i‖ ≤ 1 := by
    refine (PiLp.norm_apply_le (D.normal x) i).trans ?_
    rw [C2Domain.normal, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have key i : ∀ φ, IsTestFunctionOn univ φ →
      ∫ x, τ x * (φ x * D.normal x i) ∂D.surface = ∫ x, b x * (φ x * D.normal x i) ∂D.surface := by
    intro φ hφ
    have hφν : MemLp (fun x => φ x * D.normal x i) 2 D.surface :=
      mul_bdd (test_memLp hφ 2 _) (hνm i) (hνb · i)
    have hl := pair_tendsto hS hτm hφν hτ'
    -- the same limit through the volume integrals
    let Φ (j : Fin d) : E d → ℝ := if j = i then φ else 0
    have hΦ j : IsTestFunctionOn univ (Φ j) := by
      by_cases h : j = i
      · simpa [Φ, h] using hφ
      · simp only [Φ, h, ite_false]
        exact ⟨contDiff_const, HasCompactSupport.zero, subset_univ _⟩
    have e1 (x : E d) : ∑ j, Φ j x * D.normal x j = φ x * D.normal x i := by
      rw [Finset.sum_eq_single i]
      · simp [Φ]
      · intro j _ hj
        simp [Φ, hj]
      · simp
    have e2 (x : E d) : ∑ j, partialDeriv j (Φ j) x = partialDeriv i φ x := by
      rw [Finset.sum_eq_single i]
      · simp [Φ]
      · intro j _ hj
        simp only [Φ, hj, ite_false, partialDeriv]
        rw [show (0 : E d → ℝ) = fun _ => 0 from rfl]
        simp
      · simp
    have e3 (g : Fin d → E d → ℝ) (x : E d) : ∑ j, g j x * Φ j x = g i x * φ x := by
      rw [Finset.sum_eq_single i]
      · simp [Φ]
      · intro j _ hj
        simp [Φ, hj]
      · simp
    have hφ2 : MemLp φ 2 (volume.restrict D.carrier) := test_memLp hφ 2 _
    have hφD : MemLp (partialDeriv i φ) 2 (volume.restrict D.carrier) := partial_memLp hφ i 2 _
    have hn n : ∫ x, η n x * (φ x * D.normal x i) ∂D.surface =
        (∫ x in D.carrier, η n x * partialDeriv i φ x) +
          ∫ x in D.carrier, partialDeriv i (η n) x * φ x := by
      have h5 := gauss_green D hd (fun j x => η n x * Φ j x)
        (fun j => ((hη n).1.mul (hΦ j).1).of_le (by simp)) (fun j => (hη n).2.1.mul_right)
      rw [← integral_add (int_mul (hO n) hφD) (int_mul (hP i n) hφ2)]
      have h6 (x : E d) : ∑ j, partialDeriv j (fun x => η n x * Φ j x) x =
          η n x * partialDeriv i φ x + partialDeriv i (η n) x * φ x := by
        simp only [partial_mul (hdf n x) ((hΦ _).1.differentiable (by simp) x),
          Finset.sum_add_distrib, ← Finset.mul_sum, e2, e3 (fun j => partialDeriv j (η n))]
      simp only [h6] at h5
      rw [h5]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [mul_assoc, ← Finset.mul_sum, e1]
    have hr := (pair_tendsto hO hf.1 hφD h0).add (pair_tendsto (hP i) (hf.2 i).1 hφ2 (h1 i))
    have h7 := tendsto_nhds_unique hl (hr.congr fun n => (hn n).symm)
    rw [h7]
    have h8 := hG Φ hΦ
    simp only [e1, e2, e3] at h8
    rw [← h8, integral_add (int_mul hf.1 hφD) (int_mul (hf.2 i).1 hφ2)]
  have hz i : ∀ᵐ x ∂D.surface, τ x * D.normal x i = b x * D.normal x i := by
    have m1 : MemLp (fun x => τ x * D.normal x i) 2 D.surface := mul_bdd hτm (hνm i) (hνb · i)
    have m2 : MemLp (fun x => b x * D.normal x i) 2 D.surface := mul_bdd hb (hνm i) (hνb · i)
    refine ae_eq_of_integral_contDiff_smul_eq (m1.locallyIntegrable (by norm_num))
      (m2.locallyIntegrable (by norm_num)) fun φ hs hc => ?_
    have := key i φ ⟨hs, hc, subset_univ _⟩
    simp only [smul_eq_mul]
    convert this using 2 <;> · funext x; ring
  have hτb : τ =ᵐ[D.surface] b := by
    filter_upwards [ae_frontier D, ae_all_iff.2 hz] with x hx h
    have hn0 : D.normal x ≠ 0 := smul_ne_zero
      (inv_ne_zero (norm_ne_zero_iff.2 (grad_ne D hx))) (grad_ne D hx)
    obtain ⟨i, hi⟩ : ∃ i, D.normal x i ≠ 0 := by
      by_contra! hc
      exact hn0 (PiLp.ext hc)
    exact mul_right_cancel₀ hi (h i)
  refine hτ'.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hτb] with x hx
  simp [hx]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

private theorem cyl_measure (Ω : Set (E d)) (T : ℝ) : (volume : Measure (ℝ × E d)).restrict
    (cylinder T Ω) = (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω) := by
  rw [Measure.prod_restrict]; rfl

namespace Lift

/-- The square of the `L²` norm of a vector-valued function as an integral. -/
private theorem sq_eLp {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {μ : Measure α}
    {f : α → G} (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

/-- Riesz representation of a functional that is bounded through a map into a Hilbert space. -/
private theorem riesz {X H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : X →ₗ[ℝ] H) (l : X →ₗ[ℝ] ℝ) {C : ℝ}
    (h : ∀ x, |l x| ≤ C * ‖ι x‖) : ∃ w : H, ∀ x, l x = inner ℝ w (ι x) := by
  have hk : LinearMap.ker ι ≤ LinearMap.ker l := fun x hx => by
    have h1 := h x
    rw [LinearMap.mem_ker.1 hx, norm_zero, mul_zero] at h1
    exact LinearMap.mem_ker.2 (abs_nonpos_iff.1 h1)
  let l' : LinearMap.range ι →ₗ[ℝ] ℝ :=
    ((LinearMap.ker ι).liftQ l hk).comp ι.quotKerEquivRange.symm.toLinearMap
  have hl' : ∀ x, l' ⟨ι x, x, rfl⟩ = l x := fun x => by
    have : ι.quotKerEquivRange.symm ⟨ι x, x, rfl⟩ = (LinearMap.ker ι).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp [l', this]
  let L : LinearMap.range ι →L[ℝ] ℝ := l'.mkContinuous C (by
    rintro ⟨_, x, rfl⟩
    rw [hl']
    exact h x)
  obtain ⟨F, hF, -⟩ := exists_extension_norm_eq (LinearMap.range ι) L
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((hF ⟨ι x, x, rfl⟩).trans (hl' x)).symm

private theorem cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, u x * v x ∂μ| ≤ (eLpNorm u 2 μ).toReal * (eLpNorm v 2 μ).toReal := by
  have h1 : inner ℝ (hv.toLp v) (hu.toLp u) = ∫ x, u x * v x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x a b
    change (hu.toLp u) x * (hv.toLp v) x = _
    rw [a, b]
  rw [← h1, ← Lp.norm_toLp u hu, ← Lp.norm_toLp v hv, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- Smooth functions with compact support in an open subset of space-time. -/
private def Tst (U : Set (ℝ × E d)) : Submodule ℝ (ℝ × E d → ℝ) where
  carrier := {ψ | ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    (tsupport_add a b).trans (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' c a ha := ⟨contDiff_const.smul ha.1, ha.2.1.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) a).trans ha.2.2⟩

/-- Partial derivative in space. -/
private noncomputable def sd (k : Fin d) (ψ : ℝ × E d → ℝ) (y : ℝ × E d) : ℝ :=
  fderiv ℝ ψ y (0, EuclideanSpace.single k 1)

private theorem slice {Ω : Set (E d)} {T : ℝ} {ψ : ℝ × E d → ℝ} (hψ : ψ ∈ Tst (cylinder T Ω))
    (t : ℝ) : IsTestFunctionOn Ω (fun x => ψ (t, x)) ∧
      ∀ k x, partialDeriv k (fun x => ψ (t, x)) x = sd k ψ (t, x) := by
  have hc : Continuous fun x : E d => (t, x) := by fun_prop
  have hsub : tsupport (fun x => ψ (t, x)) ⊆ (fun x : E d => (t, x)) ⁻¹' tsupport ψ :=
    closure_minimal (fun x hx => subset_tsupport ψ hx) ((isClosed_tsupport ψ).preimage hc)
  refine ⟨⟨hψ.1.comp (contDiff_prodMk_right t), ?_, fun x hx => (hψ.2.2 (hsub hx)).2⟩,
    fun k x => ?_⟩
  · exact (hψ.2.1.isCompact.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
      fun x hx => ⟨(t, x), hsub hx, rfl⟩
  · have h1 := (hψ.1.differentiable (by simp)).differentiableAt (x := (t, x)) |>.hasFDerivAt
    have h2 := h1.comp x (hasFDerivAt_prodMk_right t x)
    have h3 : fderiv ℝ (fun x => ψ (t, x)) x = (fderiv ℝ ψ (t, x)).comp (.inr ℝ ℝ (E d)) :=
      h2.fderiv
    rw [partialDeriv, h3]
    simp [sd]

private theorem tst_memLp {U : Set (ℝ × E d)} {ψ : ℝ × E d → ℝ} (hψ : ψ ∈ Tst U)
    (μ : Measure (ℝ × E d)) [IsFiniteMeasureOnCompacts μ] : MemLp ψ 2 μ :=
  hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1

private theorem sd_memLp {U : Set (ℝ × E d)} {ψ : ℝ × E d → ℝ} (hψ : ψ ∈ Tst U) (k : Fin d)
    (μ : Measure (ℝ × E d)) [IsFiniteMeasureOnCompacts μ] : MemLp (sd k ψ) 2 μ :=
  ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hψ.2.1.fderiv_apply (𝕜 := ℝ) _)

private theorem prod_tst {Ω : Set (E d)} {T : ℝ} {θ : ℝ → ℝ} {η : E d → ℝ}
    (h1 : ContDiff ℝ ∞ θ) (h2 : HasCompactSupport θ) (h3 : tsupport θ ⊆ Ioo 0 T)
    (hη : IsTestFunctionOn Ω η) : (fun y : ℝ × E d => θ y.1 * η y.2) ∈ Tst (cylinder T Ω) ∧
      ∀ k y, sd k (fun y : ℝ × E d => θ y.1 * η y.2) y = θ y.1 * partialDeriv k η y.2 := by
  have hsub : tsupport (fun y : ℝ × E d => θ y.1 * η y.2) ⊆ tsupport θ ×ˢ tsupport η := by
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport θ).prod (isClosed_tsupport η))
    exact ⟨subset_tsupport θ (left_ne_zero_of_mul hy), subset_tsupport η (right_ne_zero_of_mul hy)⟩
  have hs : ContDiff ℝ ∞ (fun y : ℝ × E d => θ y.1 * η y.2) :=
    (h1.comp contDiff_fst).mul (hη.1.comp contDiff_snd)
  have hm : (fun y : ℝ × E d => θ y.1 * η y.2) ∈ Tst (cylinder T Ω) :=
    ⟨hs, (h2.isCompact.prod hη.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (prod_mono h3 hη.2.2)⟩
  refine ⟨hm, fun k y => ?_⟩
  rw [← (slice hm y.1).2 k y.2, partialDeriv, partialDeriv]
  have := ((hη.1.differentiable (by simp)) y.2).hasFDerivAt.const_mul (θ y.1)
  rw [this.fderiv]
  simp

end Lift

open Lift

/-- The slice norm of a function in `L²(Q)`. -/
private theorem slice_nrm (D : C2Domain d) (T : ℝ) {f : ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier))) :
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (f t) 2 (volume.restrict D.carrier)) ∧
    MemLp (fun t => nrm D.carrier (f t)) 2 (volume.restrict (Ioo 0 T)) ∧
    eLpNorm (fun t => nrm D.carrier (f t)) 2 (volume.restrict (Ioo 0 T)) = D.l2Q T f := by
  have hm := hf.aestronglyMeasurable
  have hsq := sq_eLp hm
  have hfin := hf.eLpNorm_lt_top
  rw [cyl_measure] at hm
  have hms : AEMeasurable (fun y : ℝ × E d => ‖Function.uncurry f y‖ₑ ^ 2)
    ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)) := hm.eNorm.pow_const 2
  rw [cyl_measure, lintegral_prod _ hms] at hsq
  have hN := hms.lintegral_prod_right'
  have hslice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      eLpNorm (f t) 2 (volume.restrict D.carrier) ^ 2 =
        ∫⁻ x in D.carrier, ‖Function.uncurry f (t, x)‖ₑ ^ 2 := by
    filter_upwards [hm.prodMk_left] with t ht using sq_eLp ht
  have hlt : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      eLpNorm (f t) 2 (volume.restrict D.carrier) < ⊤ := by
    have h1 : ∫⁻ t in Ioo 0 T, ∫⁻ x in D.carrier, ‖Function.uncurry f (t, x)‖ₑ ^ 2 ≠ ⊤ := by
      rw [← hsq, ← cyl_measure]; exact ENNReal.pow_ne_top hfin.ne
    filter_upwards [hslice, ae_lt_top' hN h1] with t h2 h3
    rw [← h2] at h3
    exact (ENNReal.pow_lt_top_iff.1 h3).resolve_right two_ne_zero
  have hmeas : AEStronglyMeasurable (fun t => nrm D.carrier (f t)) (volume.restrict (Ioo 0 T)) := by
    refine AEMeasurable.aestronglyMeasurable ?_
    refine ((hN.pow_const (1 / 2 : ℝ)).ennreal_toReal).congr ?_
    filter_upwards [hslice] with t ht
    rw [nrm]
    congr 1
    rw [← ht, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have heq : eLpNorm (fun t => nrm D.carrier (f t)) 2 (volume.restrict (Ioo 0 T)) =
      D.l2Q T f := by
    have h2 : eLpNorm (fun t => nrm D.carrier (f t)) 2 (volume.restrict (Ioo 0 T)) ^ 2 =
        D.l2Q T f ^ 2 := by
      rw [sq_eLp hmeas, C2Domain.l2Q, cyl_measure, hsq]
      refine lintegral_congr_ae ?_
      filter_upwards [hslice, hlt] with t h2 h3
      rw [← h2, nrm, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h3.ne]
    exact le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2.le)
      ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2.ge)
  exact ⟨hlt, by rw [MemLp, heq]; exact hfin, heq⟩

/-- A slice bound that is square integrable in time bounds the norm in `L²(Q)`. -/
private theorem l2Q_le_of_slice (D : C2Domain d) (T : ℝ) {f : ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier))) {m : ℝ → ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (f t) ≤ m t) :
    D.l2Q T f ≤ eLpNorm m 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨-, h2, h3⟩ := slice_nrm D T hf
  rw [← h3]
  refine eLpNorm_mono_ae_real h2.aestronglyMeasurable ?_
  filter_upwards [h] with t ht
  have h0 : 0 ≤ nrm D.carrier (f t) := ENNReal.toReal_nonneg
  rwa [Real.norm_of_nonneg h0]

private theorem linftyL2_le_iff (D : C2Domain d) (T : ℝ) {f : ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier))) {C : ℝ}
    (hC : 0 ≤ C) : D.linftyL2 T f ≤ ENNReal.ofReal C ↔
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (f t) ≤ C := by
  have h1 := (slice_nrm D T hf).1
  constructor
  · intro h
    filter_upwards [h1, ENNReal.ae_le_essSup (μ := volume.restrict (Ioo 0 T))
      (fun t => eLpNorm (f t) 2 (volume.restrict D.carrier))] with t h2 h3
    exact ENNReal.toReal_le_of_le_ofReal hC (h3.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h1, h] with t h2 h3
    exact (ENNReal.le_ofReal_iff_toReal_le h2.eLpNorm_ne_top hC).2 h3

private theorem l2Q_le_of_linftyL2 (D : C2Domain d) (T : ℝ) {f : ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier))) {C : ℝ}
    (hC : 0 ≤ C) (h : D.linftyL2 T f ≤ ENNReal.ofReal C) :
    D.l2Q T f ≤ ENNReal.ofReal (√T * C) := by
  refine (l2Q_le_of_slice D T hf ((linftyL2_le_iff D T hf hC).1 h)).trans ?_
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [sq_eLp aestronglyMeasurable_const, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, Real.eNorm_of_nonneg hC, ← ENNReal.ofReal_pow hC,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity), mul_pow]
  rcases le_total 0 T with hT | hT
  · rw [Real.sq_sqrt hT, mul_comm]
  · rw [Real.sqrt_eq_zero_of_nonpos hT, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hT)]
    exact zero_le

/-- Slicewise weak derivatives with a square integrable bound have a jointly measurable version. -/
private theorem lift_deriv (D : C2Domain d) (T : ℝ) {f : ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier))) (k : Fin d)
    {m : ℝ → ℝ} (hm : MemLp m 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ g : E d → ℝ,
      MemLp g 2 (volume.restrict D.carrier) ∧ IsWeakPartialDerivOn D.carrier k (f t) g ∧
        nrm D.carrier g ≤ m t) :
    ∃ g : ℝ → E d → ℝ, D.IsSliceDeriv T k f g ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (g t) ≤ m t := by
  classical
  let Q := volume.restrict (cylinder T D.carrier)
  let F := Function.uncurry f
  -- integrals over the cylinder are iterated
  have fub {u v : ℝ × E d → ℝ} (hu : MemLp u 2 Q) (hv : MemLp v 2 Q) :
      Integrable (fun t => ∫ x in D.carrier, u (t, x) * v (t, x)) (volume.restrict (Ioo 0 T)) ∧
      ∫ y, u y * v y ∂Q = ∫ t in Ioo 0 T, ∫ x in D.carrier, u (t, x) * v (t, x) := by
    have hi : Integrable (fun y => u y * v y) Q := hu.integrable_mul hv
    simp only [Q, cyl_measure] at hi ⊢
    exact ⟨hi.integral_prod_left, integral_prod _ hi⟩
  let ι : Tst (cylinder T D.carrier) →ₗ[ℝ] Lp ℝ 2 Q :=
    { toFun := fun ψ => (tst_memLp ψ.2 Q).toLp _
      map_add' := fun a b => MemLp.toLp_add _ _
      map_smul' := fun c a => MemLp.toLp_const_smul c _ }
  let l : Tst (cylinder T D.carrier) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => -∫ y, F y * sd k ψ.1 y ∂Q
      map_add' := fun a b => by
        rw [← neg_add, ← integral_add (f := fun y => F y * sd k a.1 y)
          (g := fun y => F y * sd k b.1 y) (hf.integrable_mul (sd_memLp a.2 k Q))
          (hf.integrable_mul (sd_memLp b.2 k Q))]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have ha := (a.2.1.differentiable (by simp)) y
        have hb := (b.2.1.differentiable (by simp)) y
        change F y * sd k (a.1 + b.1) y = F y * sd k a.1 y + F y * sd k b.1 y
        rw [sd, fderiv_add ha hb]
        simp only [sd, _root_.add_apply]
        ring
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_eq_mul, mul_neg, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have ha := (a.2.1.differentiable (by simp)) y
        change F y * sd k (c • a.1) y = c * (F y * sd k a.1 y)
        rw [sd, fderiv_const_smul ha]
        simp only [sd, _root_.smul_apply, smul_eq_mul]
        ring }
  have hbd : ∀ ψ, |l ψ| ≤ (eLpNorm m 2 (volume.restrict (Ioo 0 T))).toReal * ‖ι ψ‖ := by
    intro ψ
    have hψ2 : MemLp ψ.1 2 Q := tst_memLp ψ.2 Q
    obtain ⟨-, hn2, hn3⟩ := slice_nrm D T (f := fun t x => ψ.1 (t, x)) hψ2
    have hn4 : ‖ι ψ‖ = (eLpNorm (fun t => nrm D.carrier fun x => ψ.1 (t, x)) 2
        (volume.restrict (Ioo 0 T))).toReal := by
      rw [hn3]; exact Lp.norm_toLp _ hψ2
    have h1 : |l ψ| ≤ ∫ t in Ioo 0 T, m t * nrm D.carrier (fun x => ψ.1 (t, x)) := by
      change |-∫ y, F y * sd k ψ.1 y ∂Q| ≤ _
      rw [abs_neg, (fub hf (sd_memLp ψ.2 k Q)).2]
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae
        (fub hf (sd_memLp ψ.2 k Q)).1.abs (hm.integrable_mul hn2) ?_)
      filter_upwards [h] with t ht
      obtain ⟨g, hg, hw, hgm⟩ := ht
      obtain ⟨hs, hp⟩ := slice ψ.2 t
      have h3 : ∫ x in D.carrier, F (t, x) * sd k ψ.1 (t, x) =
          -∫ x in D.carrier, g x * ψ.1 (t, x) := by
        rw [← hw _ hs]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [hp]; rfl)
      rw [h3, abs_neg]
      refine (abs_integral_mul_le hg
        (hs.1.continuous.memLp_of_hasCompactSupport hs.2.1)).trans ?_
      exact mul_le_mul_of_nonneg_right hgm ENNReal.toReal_nonneg
    refine h1.trans ?_
    rw [hn4]
    exact (le_abs_self _).trans (cs hm hn2)
  obtain ⟨w, hw⟩ := riesz ι l hbd
  have hw2 : MemLp w 2 Q := Lp.memLp w
  have hwl : ∀ ψ : Tst (cylinder T D.carrier),
      ∫ y, w y * ψ.1 y ∂Q = -∫ y, F y * sd k ψ.1 y ∂Q := fun ψ => by
    refine Eq.trans ?_ (hw ψ).symm
    rw [real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(tst_memLp ψ.2 Q).coeFn_toLp] with y hy
    change _ = w y * (MemLp.toLp ψ.1 (tst_memLp ψ.2 Q)) y
    rw [hy]
  have hν : IsFiniteMeasure (volume.restrict D.carrier) :=
    ⟨by simpa using D.isBounded.measure_lt_top (μ := volume)⟩
  have hQ : IsFiniteMeasure Q := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    simp only [Q, cyl_measure]; infer_instance
  have hsnd : ∀ v : E d → ℝ, Continuous v → HasCompactSupport v →
      MemLp (fun y : ℝ × E d => v y.2) 2 Q := fun v hv hvc => by
    obtain ⟨C, hC⟩ := hvc.exists_bound_of_continuous hv
    exact MemLp.of_bound (hv.comp continuous_snd).aestronglyMeasurable C
      (ae_of_all _ fun y => hC y.2)
  have hD : ∀ η, IsTestFunctionOn D.carrier η → Continuous (partialDeriv k η) ∧
      HasCompactSupport (partialDeriv k η) := fun η hη =>
    ⟨(hη.1.continuous_fderiv (by simp)).clm_apply continuous_const,
      hη.2.1.fderiv_apply (𝕜 := ℝ) _⟩
  -- the slices satisfy the weak identity, test function by test function
  have hone : ∀ η, IsTestFunctionOn D.carrier η → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in D.carrier, w (t, x) * η x) + ∫ x in D.carrier, f t x * partialDeriv k η x = 0 := by
    intro η hη
    have hη2 := hsnd η hη.1.continuous hη.2.1
    have hη3 := hsnd _ (hD η hη).1 (hD η hη).2
    have i1 := (fub hw2 hη2).1
    have i2 := (fub hf hη3).1
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (i1.add i2)) fun θ h1 h2 h3 => ?_
    obtain ⟨hm1, hm2⟩ := prod_tst h1 h2 h3 hη
    have e0 := hwl ⟨_, hm1⟩
    simp only [hm2] at e0
    have hψ := tst_memLp hm1 Q
    have hψ' : MemLp (fun y : ℝ × E d => θ y.1 * partialDeriv k η y.2) 2 Q := by
      rw [← funext (hm2 k)]; exact sd_memLp hm1 k Q
    rw [(fub hw2 hψ).2, (fub hf hψ').2] at e0
    have hθ : ∀ t ∉ Ioo 0 T, θ t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h' => ht (h3 h')
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)
      fun t ht => by rw [hθ t ht, zero_smul]]
    have e1 : ∀ (u v : E d → ℝ) (t : ℝ), ∫ x in D.carrier, u x * (θ t * v x) =
        θ t * ∫ x in D.carrier, u x * v x := fun u v t => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have j1 := (fub hw2 hψ).1
    have j2 := (fub hf hψ').1
    simp only [e1] at e0 j1 j2
    simp only [smul_eq_mul, mul_add]
    exact (integral_add j1 j2).trans (by rw [e0]; exact neg_add_cancel _)
  -- a countable family of tests that is dense among the tests
  let e : {η : E d → ℝ // IsTestFunctionOn D.carrier η} → Lp ℝ 2 (volume.restrict D.carrier) :=
    fun η => (η.2.1.continuous.memLp_of_hasCompactSupport η.2.2.1).toLp _
  have h2fact : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense (range e)
  have hall : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ s ∈ S,
      (∫ x in D.carrier, w (t, x) * s.2.choose.1 x) +
        ∫ x in D.carrier, f t x * partialDeriv k s.2.choose.1 x = 0 :=
    (ae_ball_iff hS).2 fun s _ => hone _ s.2.choose.2
  have hslices : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IsWeakPartialDerivOn D.carrier k (f t) (fun x => w (t, x)) ∧
        nrm D.carrier (fun x => w (t, x)) ≤ m t := by
    filter_upwards [hall, h, (slice_nrm D T (f := fun t x => w (t, x)) hw2).1] with t h1 h2 h3
    obtain ⟨g, hg, hgw, hgm⟩ := h2
    have hin : ∀ η : {η : E d → ℝ // IsTestFunctionOn D.carrier η},
        inner ℝ (e η) (h3.toLp _ - hg.toLp _) =
          (∫ x in D.carrier, w (t, x) * η.1 x) - ∫ x in D.carrier, g x * η.1 x := fun η => by
      have key : ∀ {v : E d → ℝ} (hv : MemLp v 2 (volume.restrict D.carrier)),
          inner ℝ (e η) (hv.toLp _) = ∫ x in D.carrier, v x * η.1 x := fun {v} hv => by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hv.coeFn_toLp,
          (η.2.1.continuous.memLp_of_hasCompactSupport η.2.2.1).coeFn_toLp] with x a b
        change (hv.toLp _) x * (e η) x = _
        rw [a, b]
      rw [inner_sub_right, key, key]
    have hz : ∀ s : range e, inner ℝ s.1 (h3.toLp _ - hg.toLp _) = 0 := by
      have hc : Continuous fun s : range e => inner ℝ s.1 (h3.toLp _ - hg.toLp _) :=
        continuous_subtype_val.inner continuous_const
      refine fun s => congrFun (hc.ext_on hSd continuous_const (g := fun _ => (0 : ℝ))
        fun s hs => ?_) s
      have h4 := h1 s hs
      rw [hgw _ s.2.choose.2] at h4
      have h5 := hin s.2.choose
      rw [s.2.choose_spec] at h5
      refine h5.trans ?_
      linarith
    have hw3 : IsWeakPartialDerivOn D.carrier k (f t) (fun x => w (t, x)) := fun η hη => by
      have h4 := hin ⟨η, hη⟩
      rw [hz ⟨_, ⟨η, hη⟩, rfl⟩] at h4
      rw [hgw η hη]
      linarith
    refine ⟨hw3, le_trans (le_of_eq ?_) hgm⟩
    rw [nrm, nrm, eLpNorm_congr_ae (weak_unique D.isOpen h3 hg hw3 hgw)]
  exact ⟨fun t x => w (t, x), ⟨hf, hw2, hslices.mono fun _ h => h.1⟩,
    hslices.mono fun _ h => h.2⟩

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Chart

/-- A nonzero functional on `ℝᵈ` does not vanish on every basis vector. -/
private theorem exists_coord {L : E d →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ k, L (EuclideanSpace.single k 1) ≠ 0 := by
  by_contra! h
  refine hL (ContinuousLinearMap.ext fun x => ?_)
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  rw [hx]
  simp [h]

/-- The map that replaces the coordinate `x_k` by `ρ(x)`. -/
private noncomputable def straight (k : Fin d) (ρ : E d → ℝ) (x : E d) : E d :=
  x + (ρ x - x k) • EuclideanSpace.single k 1

private theorem straight_coord (k : Fin d) (ρ : E d → ℝ) (x : E d) : straight k ρ x k = ρ x := by
  simp [straight]

private theorem straight_smooth (k : Fin d) {ρ : E d → ℝ} (hρ : ContDiff ℝ 2 ρ) :
    ContDiff ℝ 2 (straight k ρ) :=
  contDiff_id.add ((hρ.sub (EuclideanSpace.proj k : E d →L[ℝ] ℝ).contDiff).smul contDiff_const)

/-- The derivative of the straightening map is invertible when `∂_k ρ ≠ 0`. -/
private theorem straight_deriv (k : Fin d) {ρ : E d → ℝ} (hρ : ContDiff ℝ 2 ρ) {x₀ : E d}
    (hk : fderiv ℝ ρ x₀ (EuclideanSpace.single k 1) ≠ 0) :
    ∃ A : E d ≃L[ℝ] E d, HasFDerivAt (straight k ρ) (A : E d →L[ℝ] E d) x₀ := by
  let L : E d →L[ℝ] E d := ContinuousLinearMap.id ℝ (E d) +
    (fderiv ℝ ρ x₀ - EuclideanSpace.proj k).smulRight (EuclideanSpace.single k 1)
  have hL : HasFDerivAt (straight k ρ) L x₀ :=
    (hasFDerivAt_id x₀).add ((((hρ.differentiable (by simp)) x₀).hasFDerivAt.sub
      (EuclideanSpace.proj k : E d →L[ℝ] ℝ).hasFDerivAt).smul_const _)
  have happ v : L v = v + (fderiv ℝ ρ x₀ v - v k) • EuclideanSpace.single k 1 := by simp [L]
  have hinj : Function.Injective (L : E d →ₗ[ℝ] E d) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    replace hv : v + (fderiv ℝ ρ x₀ v - v k) • EuclideanSpace.single k 1 = 0 := by
      rw [← happ]; exact hv
    have h1 : fderiv ℝ ρ x₀ v = 0 := by simpa using congrArg (fun y : E d => y k) hv
    rw [h1, zero_sub, neg_smul, add_neg_eq_zero] at hv
    have h2 : v k = 0 := by
      rw [hv, map_smul, smul_eq_mul] at h1
      simpa using (mul_eq_zero.1 h1).resolve_right hk
    rw [hv, h2, zero_smul]
  let A := (LinearEquiv.ofInjectiveEndo (L : E d →ₗ[ℝ] E d) hinj).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  have hA : (A : E d →L[ℝ] E d) = L := by ext v i; rfl
  rw [hA]
  exact hL

/-- A map with invertible derivative is a `C²` diffeomorphism near a point. -/
private theorem exists_local {G : E d → E d} (hG : ContDiff ℝ 2 G) {x₀ : E d} {A : E d ≃L[ℝ] E d}
    (hA : HasFDerivAt G (A : E d →L[ℝ] E d) x₀) :
    ∃ Φ : OpenPartialHomeomorph (E d) (E d), (Φ : E d → E d) = G ∧ x₀ ∈ Φ.source ∧
      ContDiffOn ℝ 2 Φ.symm Φ.target := by
  let Φ := hG.contDiffAt.toOpenPartialHomeomorph G hA (by simp)
  have hΦ : (Φ : E d → E d) = G := rfl
  have hx : x₀ ∈ Φ.source := hG.contDiffAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hinv : ContDiffAt ℝ 2 Φ.symm (G x₀) := hG.contDiffAt.to_localInverse hA (by simp)
  obtain ⟨W, hW, hWo, hWx⟩ := _root_.eventually_nhds_iff.1 (hinv.eventually (by simp))
  have ho : IsOpen (G ⁻¹' W) := hWo.preimage hG.continuous
  refine ⟨Φ.restrOpen _ ho, by simpa using hΦ, ?_, ?_⟩
  · rw [Φ.restrOpen_source]
    exact ⟨hx, hWx⟩
  · intro y hy
    have h2 : y ∈ Φ.target ∩ Φ.symm ⁻¹' (G ⁻¹' W) := by simpa using hy
    have h3 : G (Φ.symm y) = y := Φ.right_inv h2.1
    have h4 : y ∈ W := by simpa only [mem_preimage, h3] using h2.2
    exact (hW y h4).contDiffWithinAt

end Chart

/-- Near every point of its closure, a `C²` domain has a `C²` chart onto a half-space. -/
private theorem exists_chart (D : C2Domain d) (hd : 0 < d) {x₀ : E d} (hx : x₀ ∈ closure D.carrier)
    :
    ∃ (k : Fin d) (Φ : OpenPartialHomeomorph (E d) (E d)), IsChart D.carrier k Φ ∧
      x₀ ∈ Φ.source := by
  have hle : D.ρ x₀ ≤ 0 := by
    have hcl : IsClosed {x | D.ρ x ≤ 0} := isClosed_le D.contDiff_ρ.continuous continuous_const
    refine closure_minimal (fun x hx => ?_) hcl hx
    rw [D.carrier_eq] at hx
    exact (show D.ρ x < 0 from hx).le
  rcases hle.lt_or_eq with h | h
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 D.isOpen x₀ (by rw [D.carrier_eq]; exact h)
    let k : Fin d := ⟨0, hd⟩
    let c : E d := -(|x₀ k| + r) • EuclideanSpace.single k 1
    let Φ := (Homeomorph.addRight c).toOpenPartialHomeomorph.restrOpen (ball x₀ r) isOpen_ball
    have hs : Φ.source = ball x₀ r := by simp [Φ]
    refine ⟨k, Φ, ⟨?_, ?_, fun x hx => ?_⟩, by rw [hs]; exact mem_ball_self hr⟩
    · exact (contDiff_id.add contDiff_const).contDiffOn
    · exact (contDiff_id.add contDiff_const).contDiffOn
    · rw [hs] at hx
      refine iff_of_true (hb hx) ?_
      have h1 : |x k - x₀ k| < r := by
        have h2 : ‖(x - x₀) k‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le _ _
        exact lt_of_le_of_lt (by simpa using h2) (by simpa [dist_eq_norm] using hx)
      have h3 : Φ x k = x k - (|x₀ k| + r) := by
        change (x + c) k = _
        simp [c]
        ring
      change Φ x k < 0
      rw [h3]
      linarith [(abs_lt.1 h1).2, le_abs_self (x₀ k)]
  · obtain ⟨k, hk⟩ := Chart.exists_coord (D.fderiv_ne_zero x₀ h)
    obtain ⟨A, hA⟩ := Chart.straight_deriv k D.contDiff_ρ hk
    have hG := Chart.straight_smooth k D.contDiff_ρ
    obtain ⟨Φ, hΦ, h1, h2⟩ := Chart.exists_local hG hA
    refine ⟨k, Φ, ⟨by rw [hΦ]; exact hG.contDiffOn, h2, fun x _ => ?_⟩, h1⟩
    rw [hΦ, D.carrier_eq]
    change D.ρ x < 0 ↔ Chart.straight k D.ρ x k < 0
    rw [Chart.straight_coord]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open MathlibExt.Analysis.PDE.WeakMollification
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
  (testFunction_partitionOfUnity)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Dens

/-- At every point of the closure there is an open set of displacements that point into `Ω`. -/
private theorem inward (D : C2Domain d) {b : E d} (hb : b ∈ closure D.carrier) :
    ∃ r > 0, ∃ a : E d, ∃ δ > 0, ∀ x ∈ D.carrier ∩ ball b r, ∀ w ∈ ball a δ,
      ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ D.carrier := by
  have hle : D.ρ b ≤ 0 := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_le D.contDiff_ρ.continuous continuous_const) hb
    rw [D.carrier_eq] at hx
    exact (show D.ρ x < 0 from hx).le
  rcases hle.lt_or_eq with h | h
  · obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 D.isOpen b (by rw [D.carrier_eq]; exact h)
    refine ⟨r / 2, by positivity, 0, r / 2, by positivity, fun x hx w hw t ht => hB ?_⟩
    have h1 : ‖x - b‖ < r / 2 := by simpa [dist_eq_norm] using hx.2
    have h2 : ‖w‖ < r / 2 := by simpa using hw
    have h3 : ‖t • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    linarith [norm_add_le (x - b) (t • w)]
  · obtain ⟨v₀, hv₀⟩ : ∃ v, fderiv ℝ D.ρ b v ≠ 0 := by
      by_contra! h'
      exact D.fderiv_ne_zero b h (ContinuousLinearMap.ext h')
    set L := fderiv ℝ D.ρ b with hL
    let v : E d := (-(L v₀)⁻¹) • v₀
    have hv : L v = -1 := by simp [v, hv₀]
    let ε : ℝ := 1 / (4 * (‖v‖ + 1))
    let κ : ℝ := min 1 (1 / (4 * (‖L‖ + 1)))
    have hε : 0 < ε := by positivity
    have hκ : 0 < κ := by positivity
    have hst : HasStrictFDerivAt D.ρ L b :=
      D.contDiff_ρ.contDiffAt.hasStrictFDerivAt
        (D.contDiff_ρ.differentiable two_ne_zero b).hasFDerivAt two_ne_zero
    obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1
      (hst.isLittleO.def (c := ε) hε)
    let s : ℝ := r / (2 * (‖v‖ + 1))
    have hs : 0 < s := by positivity
    refine ⟨r / 2, by positivity, s • v, s * κ, by positivity, fun x hx w hw t ht => ?_⟩
    have h1 : ‖x - b‖ < r / 2 := by simpa [dist_eq_norm] using hx.2
    have h2 : ‖w - s • v‖ < s * κ := by simpa [dist_eq_norm] using hw
    have hκ1 : κ ≤ 1 := min_le_left _ _
    have h3 : ‖w‖ ≤ s * (‖v‖ + 1) := by
      have h4 : ‖w‖ ≤ ‖w - s • v‖ + ‖s • v‖ := by simpa using norm_add_le (w - s • v) (s • v)
      rw [norm_smul, Real.norm_of_nonneg hs.le] at h4
      nlinarith
    have h4 : s * (‖v‖ + 1) = r / 2 := by simp only [s]; field_simp
    have h5 : ‖t • w‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h4 ▸ h3)
    have h6 : (x + t • w, x) ∈ ball (b, b) r := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, add_sub_right_comm]
      exact ⟨by linarith [norm_add_le (x - b) (t • w)], by linarith⟩
    have h7 := hB _ h6
    simp only [add_sub_cancel_left] at h7
    have h8 : L w ≤ -s + s / 4 := by
      have h9 : L w = L (w - s • v) - s := by rw [map_sub, map_smul, hv]; simp
      have h10 : L (w - s • v) ≤ ‖L‖ * (s * κ) :=
        ((le_abs_self _).trans (L.le_opNorm _)).trans
          (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _))
      have h11 : ‖L‖ * κ ≤ 1 / 4 := by
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg L)).trans ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    have h12 : ε * ‖w‖ ≤ s / 4 := by
      refine (mul_le_mul_of_nonneg_left h3 hε.le).trans (le_of_eq ?_)
      simp only [ε]
      field_simp
    have h13 : D.ρ (x + t • w) - D.ρ x - t * L w ≤ t * (ε * ‖w‖) := by
      have h14 := (le_abs_self _).trans h7
      rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.1.le] at h14
      linarith
    have h15 : D.ρ x < 0 := by have := hx.1; rwa [D.carrier_eq] at this
    rw [D.carrier_eq]
    change D.ρ (x + t • w) < 0
    nlinarith [ht.1, mul_le_mul_of_nonneg_left h8 ht.1.le,
      mul_le_mul_of_nonneg_left h12 ht.1.le, mul_pos ht.1 hs]

/-- Where the kernel only samples `Ω`, the derivative of the mollification is the mollification
of the weak derivative. -/
private theorem deriv_mollify {Ω : Set (E d)} (hΩ : IsOpen Ω) {f g K : E d → ℝ} {i : Fin d}
    (hf : MemLp f 2 (volume.restrict Ω)) (hw : IsWeakPartialDerivOn Ω i f g)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) {x : E d}
    (hs : tsupport (fun y => K (x - y)) ⊆ Ω) :
    partialDeriv i (Ω.indicator f ⋆[lsmul ℝ ℝ] K) x = (Ω.indicator g ⋆[lsmul ℝ ℝ] K) x := by
  have hloc : LocallyIntegrable (Ω.indicator f) volume :=
    ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hf).locallyIntegrable
      (by norm_num)
  have h1 := hc.hasFDerivAt_convolution_right (L := lsmul ℝ ℝ) hloc (hK.of_le (by simp)) x
  have hex : ConvolutionExistsAt (Ω.indicator f) (fderiv ℝ K) x
      ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (E d)) volume :=
    (hc.fderiv (𝕜 := ℝ)).convolutionExists_right _ hloc (hK.continuous_fderiv (by simp)) x
  rw [partialDeriv, h1.fderiv, convolution, ContinuousLinearMap.integral_apply hex]
  have h2 := hw (fun y => K (x - y)) ⟨hK.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft x), hs⟩
  have h3 (y : E d) : partialDeriv i (fun y => K (x - y)) y = -partialDeriv i K (x - y) := by
    have h4 : HasFDerivAt (fun y => K (x - y))
        ((fderiv ℝ K (x - y)).comp (-ContinuousLinearMap.id ℝ (E d))) y :=
      ((hK.differentiable (by simp)) (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simp [partialDeriv, h4.fderiv]
  simp only [h3, mul_neg, integral_neg, neg_inj] at h2
  have h5 (u B : E d → ℝ) : ∫ y, Ω.indicator u y * B (x - y) = ∫ y in Ω, u y * B (x - y) := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω <;> simp [hy]
  rw [convolution_lsmul]
  simp only [smul_eq_mul, h5, ← h2]
  rw [← h5 f (partialDeriv i K)]
  rfl

private theorem partial_mul {a b : E d → ℝ} {x : E d} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (i : Fin d) :
    partialDeriv i (fun y => a y * b y) x =
      partialDeriv i a x * b x + a x * partialDeriv i b x := by
  simp only [partialDeriv]
  rw [show (fun y => a y * b y) = a * b from rfl, fderiv_mul ha hb]
  simp
  ring

end Dens

/-- Restrictions of test functions are dense in `H¹(Ω)`. -/
private theorem density (D : C2Domain d) (_hd : 0 < d) {f : E d → ℝ} {Df : Fin d → E d → ℝ}
    (h : IsH1 D.carrier f Df) : ∃ η : ℕ → E d → ℝ, (∀ n, IsTestFunctionOn univ (η n)) ∧
      Tendsto (fun n => eLpNorm (η n - f) 2 (volume.restrict D.carrier)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (η n) - Df i) 2 (volume.restrict D.carrier))
        atTop (𝓝 0) := by
  classical
  let Ω := D.carrier
  have hΩ : IsOpen Ω := D.isOpen
  have hcpt : IsCompact (closure Ω) := D.isBounded.isCompact_closure
  choose r hr a δ hδ hin using fun b : closure Ω => Dens.inward D b.2
  obtain ⟨I, hI⟩ := hcpt.elim_finite_subcover (fun b : closure Ω => ball (b : E d) (r b))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  obtain ⟨χ, -, hχs, hχ1⟩ :=
    testFunction_partitionOfUnity
      (ι := I) hcpt (U := fun b => ⟨ball (b : E d) (r b), isOpen_ball⟩)
      (fun x hx => by
        obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hI hx)
        exact mem_iUnion.2 ⟨⟨b, hb⟩, hxb⟩)
  choose ψ hψ hψc hψn hψm hψs using fun b : closure Ω => unit_mass_in_ball (a b) (hδ b)
  let e : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  let S (u : E d → ℝ) (b : closure Ω) (n : ℕ) : E d → ℝ :=
    Ω.indicator u ⋆[lsmul ℝ ℝ] inward_kernel (ψ b) (e n)
  have hK b n := inward_kernel_properties (hψ b) (hψc b) (hψn b) (hψm b) (scale_sequence.1 n).1
  have hglob {u : E d → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) : MemLp (Ω.indicator u) 2 :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hu
  have hSs {u : E d → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) b n : ContDiff ℝ ∞ (S u b n) :=
    (hK b n).2.1.contDiff_convolution_right _ ((hglob hu).locallyIntegrable (by norm_num))
      (hK b n).1
  have hSl {u : E d → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) b :
      Tendsto (fun n => eLpNorm (S u b n - u) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have h1 := (smooth_tendsto (by norm_num) (by norm_num) (hglob hu) (hψ b) (hψc b) (hψn b)
      (hψm b) (hψs b)).comp scale_sequence.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_congr_ae ?_).le.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp [S, e, hx]
  have hχd (b : I) i : Continuous (partialDeriv i (χ b)) :=
    ((χ b).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχB (b : I) i : ∃ C, ∀ x, ‖partialDeriv i (χ b) x‖ ≤ C :=
    (hχd b i).bounded_above_of_compact_support ((χ b).hasCompactSupport.fderiv_apply ℝ _)
  have hχB' (b : I) : ∃ C, ∀ x, ‖χ b x‖ ≤ C :=
    (χ b).contDiff.continuous.bounded_above_of_compact_support (χ b).hasCompactSupport
  -- products with bounded factors keep the convergence
  have hbd {c : E d → ℝ} (hc : Continuous c) (hcB : ∃ C, ∀ x, ‖c x‖ ≤ C) {u : ℕ → E d → ℝ}
      (hu : ∀ n, AEStronglyMeasurable (u n) (volume.restrict Ω))
      (hl : Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (fun x => c x * u n x) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hcB
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hl (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hc.aestronglyMeasurable.mul (hu n))
        (.of_forall fun x => ?_) 2
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hSm {u : E d → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) b n :
      AEStronglyMeasurable (S u b n - u) (volume.restrict Ω) :=
    (hSs hu b n).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable
  have hsum {u : I → ℕ → E d → ℝ}
      (hu : ∀ b, Tendsto (fun n => eLpNorm (u b n) 2 (volume.restrict Ω)) atTop (𝓝 0))
      (hm : ∀ b n, AEStronglyMeasurable (u b n) (volume.restrict Ω)) :
      Tendsto (fun n => eLpNorm (∑ b, u b n) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun b _ => hu b
    rw [Finset.sum_const_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => eLpNorm_sum_le (by norm_num)
  refine ⟨fun n x => ∑ b : I, χ b x * S f b n x, fun n => ⟨?_, ?_, subset_univ _⟩, ?_, fun i => ?_⟩
  · exact ContDiff.sum fun b _ => (χ b).contDiff.mul (hSs h.1 b n)
  · refine HasCompactSupport.intro (K := ⋃ b : I, tsupport (χ b))
      (isCompact_iUnion fun b => (χ b).hasCompactSupport) fun x hx => ?_
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h' => hx (mem_iUnion.2 ⟨b, h'⟩), zero_mul]
  · refine (hsum (u := fun b n x => χ b x * (S f b n - f) x)
      (fun b => hbd (χ b).contDiff.continuous (hχB' b) (hSm h.1 b) (hSl h.1 b)) fun b n =>
        (χ b).contDiff.continuous.aestronglyMeasurable.mul (hSm h.1 b n)).congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp only [Finset.sum_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hχ1 x (subset_closure hx), one_mul]
  · have hdf := (h.2 i).1
    refine (hsum (u := fun b n x => partialDeriv i (χ b) x * (S f b n - f) x +
        χ b x * (S (Df i) b n - Df i) x) (fun b => ?_) fun b n =>
          ((hχd b i).aestronglyMeasurable.mul (hSm h.1 b n)).add
            ((χ b).contDiff.continuous.aestronglyMeasurable.mul (hSm hdf b n))).congr fun n => ?_
    · have h1 := (hbd (hχd b i) (hχB b i) (hSm h.1 b) (hSl h.1 b)).add
        (hbd (χ b).contDiff.continuous (hχB' b) (hSm hdf b) (hSl hdf b))
      rw [add_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun n => eLpNorm_add_le (by norm_num)
    · refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      have h1 : partialDeriv i (fun y => ∑ b : I, χ b y * S f b n y) x =
          ∑ b : I, (partialDeriv i (χ b) x * S f b n x + χ b x * S (Df i) b n x) := by
        have h0 (b : I) : DifferentiableAt ℝ (fun y => χ b y * S f b n y) x :=
          ((χ b).contDiff.differentiable (by simp) x).mul
            ((hSs h.1 b n).differentiable (by simp) x)
        rw [partialDeriv, fderiv_fun_sum fun b _ => h0 b, _root_.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine (Dens.partial_mul ((χ b).contDiff.differentiable (by simp) x)
          ((hSs h.1 b n).differentiable (by simp) x) i).trans ?_
        by_cases hxb : x ∈ ball (b : E d) (r b)
        · rw [Dens.deriv_mollify hΩ h.1 (h.2 i).2 (hK b n).1 (hK b n).2.1
            (inward_kernel_supported (scale_sequence.1 n).1 (fun w hw => hin b x ⟨hx, hxb⟩ w hw _
              ⟨(scale_sequence.1 n).1, (scale_sequence.1 n).2.trans (by norm_num)⟩) (hψs b))]
        · rw [image_eq_zero_of_notMem_tsupport fun h' => hxb (hχs b h'), zero_mul, zero_mul]
      have h2 : ∑ b : I, partialDeriv i (χ b) x = 0 := by
        have h3 : (fun y => ∑ b : I, χ b y) =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [hΩ.mem_nhds hx] with y hy using hχ1 y (subset_closure hy)
        have h4 := h3.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_fun_sum fun b _ => (χ b).contDiff.differentiable (by simp) x] at h4
        simpa [partialDeriv] using congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ))) h4
      rw [Pi.sub_apply, h1]
      simp only [Finset.sum_apply, Pi.sub_apply, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hχ1 x (subset_closure hx), one_mul, h2]
      ring

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace SigmaT

private theorem inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

private theorem norm_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = √(∫ x, f x ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, inner_toLp hf hf]
  simp only [pow_two]

/-- Cauchy–Schwarz inequality. -/
private theorem cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  rw [← inner_toLp hf hg, ← norm_toLp hf, ← norm_toLp hg]
  exact abs_real_inner_le_norm _ _

private theorem slice_memLp {μ : Measure ℝ} {ν : Measure (E d)} [SFinite ν] [SFinite μ]
    {f : ℝ → E d → ℝ} (hf : MemLp (Function.uncurry f) 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (f t) 2 ν := by
  filter_upwards [hf.integrable_sq.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with t h1 h2
  exact (memLp_two_iff_integrable_sq h2).2 h1

/-- Integration by parts in time against a primitive in time. -/
private theorem swap {ν : Measure (E d)} [IsFiniteMeasure ν] {T : ℝ} {G : ℝ → E d → ℝ}
    (hG : Integrable (Function.uncurry G) ((volume.restrict (Ioo 0 T)).prod ν)) {q : ℝ × E d → ℝ}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (hs : tsupport q ⊆ Ioo 0 T ×ˢ univ) :
    Integrable (fun t => ∫ τ in Ioc 0 t, ∫ x, G τ x * fderiv ℝ q (t, x) (1, 0) ∂ν)
        (volume.restrict (Ioo 0 T)) ∧
      ∫ t in Ioo 0 T, ∫ τ in Ioc 0 t, ∫ x, G τ x * fderiv ℝ q (t, x) (1, 0) ∂ν =
        -∫ y, G y.1 y.2 * q y ∂((volume.restrict (Ioo 0 T)).prod ν) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let π := μ.prod ν
  let q' (y : ℝ × E d) : ℝ := fderiv ℝ q y (1, 0)
  have hq' : Continuous q' := (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hc.fderiv_apply ℝ ((1 : ℝ), (0 : E d))).exists_bound_of_continuous hq'
  let H (t : ℝ) (y : ℝ × E d) : ℝ :=
    {p : ℝ × (ℝ × E d) | p.2.1 ≤ p.1}.indicator (fun p => q' (p.1, p.2.2)) (t, y) * G y.1 y.2
  have hset : MeasurableSet {p : ℝ × (ℝ × E d) | p.2.1 ≤ p.1} :=
    measurableSet_le measurable_snd.fst measurable_fst
  have hind : Measurable ({p : ℝ × (ℝ × E d) | p.2.1 ≤ p.1}.indicator
      fun p => q' (p.1, p.2.2)) :=
    (hq'.measurable.comp (measurable_fst.prodMk measurable_snd.snd)).indicator hset
  have hindb p : ‖{p : ℝ × (ℝ × E d) | p.2.1 ≤ p.1}.indicator (fun p => q' (p.1, p.2.2)) p‖ ≤ M :=
    (norm_indicator_le_norm_self _ _).trans (hM _)
  have hHi : Integrable (Function.uncurry H) (μ.prod π) :=
    (hG.comp_snd μ).bdd_mul (c := M) hind.aestronglyMeasurable (.of_forall hindb)
  have hHt t : Integrable (H t) π :=
    hG.bdd_mul (c := M) (hind.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun y => hindb (t, y))
  have hin : ∀ᵐ t ∂μ, ∫ y, H t y ∂π =
      ∫ τ in Ioc 0 t, ∫ x, G τ x * fderiv ℝ q (t, x) (1, 0) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [integral_prod _ (hHt t)]
    have h1 τ : ∫ x, H t (τ, x) ∂ν =
        (Iic t).indicator (fun τ => ∫ x, G τ x * fderiv ℝ q (t, x) (1, 0) ∂ν) τ := by
      by_cases h : τ ≤ t
      · rw [indicator_of_mem (mem_Iic.2 h)]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [H]
        rw [indicator_of_mem (by exact h), mul_comm]
      · rw [indicator_of_notMem (by simpa using h)]
        have h2 x : H t (τ, x) = 0 := by
          simp only [H]
          rw [indicator_of_notMem (by simpa using h), zero_mul]
        simp [h2]
    simp only [h1, μ]
    rw [setIntegral_indicator measurableSet_Iic]
    congr 2
    ext τ
    simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt ht.2⟩, h.2⟩⟩
  refine ⟨hHi.integral_prod_left.congr hin, ?_⟩
  rw [← integral_congr_ae hin, integral_integral_swap hHi, ← integral_neg]
  refine integral_congr_ae ?_
  have hy : ∀ᵐ y ∂π, y.1 ∈ Ioo 0 T :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
      (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hy] with y hy
  simp only [H]
  rw [integral_mul_const]
  have h1 : ∫ t, {p : ℝ × (ℝ × E d) | p.2.1 ≤ p.1}.indicator (fun p => q' (p.1, p.2.2)) (t, y) ∂μ =
      ∫ t in Ioc y.1 T, q' (t, y.2) := by
    have h2 t : {p : ℝ × (ℝ × E d) | p.2.1 ≤ p.1}.indicator (fun p => q' (p.1, p.2.2)) (t, y) =
        (Ici y.1).indicator (fun t => q' (t, y.2)) t := by
      by_cases h : y.1 ≤ t
      · rw [indicator_of_mem (mem_Ici.2 h), indicator_of_mem (by exact h)]
      · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h)]
    simp only [h2, μ]
    rw [setIntegral_indicator measurableSet_Ici, ← integral_Ico_eq_integral_Ioc]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hy.1.trans_le h.1, h.2⟩, h.1⟩⟩
  have hd t : HasDerivAt (fun t => q (t, y.2)) (q' (t, y.2)) t := by
    have h3 := (hq.differentiable (by simp) (t, y.2)).hasFDerivAt
    exact h3.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y.2))
  have h4 : ∫ t in Ioc y.1 T, q' (t, y.2) = q (T, y.2) - q (y.1, y.2) := by
    rw [← intervalIntegral.integral_of_le hy.2.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hq'.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have h5 : q (T, y.2) = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl T (hs h).1.2
  rw [h1, h4, h5]
  ring

/-- A test function that vanishes near the ends of `(0, T)` has a time derivative of mean zero. -/
private theorem initial {ν : Measure (E d)} [IsFiniteMeasure ν] {T : ℝ} (hT : 0 < T)
    {g : E d → ℝ} (hg : Integrable g ν) {q : ℝ × E d → ℝ}
    (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q) (hs : tsupport q ⊆ Ioo 0 T ×ˢ univ) :
    Integrable (fun t => ∫ x, g x * fderiv ℝ q (t, x) (1, 0) ∂ν) (volume.restrict (Ioo 0 T)) ∧
    ∫ t in Ioo 0 T, ∫ x, g x * fderiv ℝ q (t, x) (1, 0) ∂ν = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let q' (y : ℝ × E d) : ℝ := fderiv ℝ q y (1, 0)
  have hq' : Continuous q' := (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hc.fderiv_apply ℝ ((1 : ℝ), (0 : E d))).exists_bound_of_continuous hq'
  have hi : Integrable (Function.uncurry fun t x => g x * q' (t, x)) (μ.prod ν) :=
    (hg.comp_snd μ).mul_bdd (c := M) hq'.aestronglyMeasurable (.of_forall hM)
  refine ⟨hi.integral_prod_left, ?_⟩
  change ∫ t, ∫ x, g x * q' (t, x) ∂ν ∂μ = 0
  rw [integral_integral_swap hi]
  have h0 x : ∫ t, g x * q' (t, x) ∂μ = 0 := by
    have hd t : HasDerivAt (fun t => q (t, x)) (q' (t, x)) t :=
      (hq.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((hq'.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
      image_eq_zero_of_notMem_tsupport (f := q) (x := (T, x)) fun h => lt_irrefl T (hs h).1.2,
      image_eq_zero_of_notMem_tsupport (f := q) (x := (0, x)) fun h => lt_irrefl 0 (hs h).1.1]
    simp
  simp [h0]

/-- Trace inequality for a function with a Gauss–Green trace. -/
private theorem trace_sq (D : C2Domain d) (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ η : E d → ℝ, IsTestFunctionOn univ η → ∫ x, η x ^ 2 ∂D.surface ≤
      C * ((∫ x in D.carrier, η x ^ 2) + ∑ i, ∫ x in D.carrier, partialDeriv i η x ^ 2)) ∧
    ∀ (f : E d → ℝ) (Df : Fin d → E d → ℝ) (b : E d → ℝ), IsH1 D.carrier f Df →
      MemLp b 2 D.surface → (∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
        ∫ x in D.carrier, (f x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Df i x * Φ i x) =
          ∫ x, b x * ∑ i, Φ i x * D.normal x i ∂D.surface) →
      ∫ x, b x ^ 2 ∂D.surface ≤
        C * ((∫ x in D.carrier, f x ^ 2) + ∑ i, ∫ x in D.carrier, Df i x ^ 2) := by
  have hfin := surface_finite D hd
  obtain ⟨C, hC, h⟩ := trace_bound' D hd
  refine ⟨C, hC, h, fun f Df b hf hb hG => ?_⟩
  obtain ⟨η, hη, h0, h1⟩ := density D (by omega) hf
  have h2 := trace_tendsto D hd hf hb hG hη h0 h1
  have hm n (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] : MemLp (η n) 2 μ :=
    (hη n).1.continuous.memLp_of_hasCompactSupport (hη n).2.1
  have hDm i n (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] :
      MemLp (partialDeriv i (η n)) 2 μ :=
    (((hη n).1.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport ((hη n).2.1.fderiv_apply ℝ _)
  have lim {μ : Measure (E d)} {u : ℕ → E d → ℝ} {g : E d → ℝ} (hu : ∀ n, MemLp (u n) 2 μ)
      (hg : MemLp g 2 μ) (h : Tendsto (fun n => eLpNorm (u n - g) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
    have h3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu g hg).2 h
    simpa only [inner_toLp, ← pow_two] using h3.inner (𝕜 := ℝ) h3
  exact le_of_tendsto_of_tendsto' (lim (fun n => hm n _) hb h2)
    (((lim (fun n => hm n _) hf.1 h0).add (tendsto_finsetSum Finset.univ fun i _ =>
      lim (fun n => hDm i n _) (hf.2 i).1 (h1 i))).const_mul C) fun n => h _ (hη n)

/-- Uniform square bound of a bounded function on a finite measure space. -/
private theorem sq_le_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (h : ∀ᵐ x ∂μ, |f x| ≤ C) :
    MemLp f 2 μ ∧ ∫ x, f x ^ 2 ∂μ ≤ μ.real univ * C ^ 2 := by
  have hm : MemLp f 2 μ := MemLp.of_bound hf C (by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hm, ?_⟩
  have h1 := integral_mono_ae hm.integrable_sq (integrable_const (C ^ 2)) (h.mono fun x hx => by
    simp only
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  simpa using h1

private theorem sq_of_l2Q (D : C2Domain d) {T K : ℝ} {f : ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod
      (volume.restrict D.carrier))) (h : D.l2Q T f ≤ ENNReal.ofReal K) :
    ∫ y, f y.1 y.2 ^ 2 ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)) ≤
      |K| ^ 2 := by
  have h1 : ‖hf.toLp _‖ ≤ |K| := by
    rw [Lp.norm_toLp]
    rw [C2Domain.l2Q, cyl_measure] at h
    exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg K)
      (h.trans (ENNReal.ofReal_le_ofReal (le_abs_self K)))
  rw [norm_toLp hf] at h1
  exact (Real.sqrt_le_left (abs_nonneg K)).1 h1

/-- Slices of a smooth function with compact support in space and time. -/
private theorem slice_test {ψ : ℝ × E d → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (t : ℝ) : IsTestFunctionOn univ fun x => ψ (t, x) :=
  ⟨h.comp (contDiff_const.prodMk contDiff_id), hc.comp_isClosedEmbedding
    ⟨isEmbedding_prodMkRight t, by
      have : range (Prod.mk t : E d → ℝ × E d) = {t} ×ˢ univ := by
        ext y
        simp [Prod.ext_iff, eq_comm]
      rw [this]
      exact isClosed_singleton.prod isClosed_univ⟩, subset_univ _⟩

private theorem slice_partial {ψ : ℝ × E d → ℝ} (h : ContDiff ℝ ∞ ψ) (t : ℝ) (x : E d)
    (i : Fin d) : partialDeriv i (fun x => ψ (t, x)) x =
      fderiv ℝ ψ (t, x) (0, EuclideanSpace.single i 1) := by
  have h1 : HasFDerivAt (fun x => ψ (t, x)) _ x :=
    (h.differentiable (by simp) (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [partialDeriv, h1.fderiv]
  simp

private theorem swap_deriv {ψ : ℝ × E d → ℝ} (h : ContDiff ℝ ∞ ψ) (y v w : ℝ × E d) :
    fderiv ℝ (fun y => fderiv ℝ ψ y v) y w = fderiv ℝ (fun y => fderiv ℝ ψ y w) y v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const w)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

/-- The weak equation of the lactate, tested with a function of space and time. -/
private theorem identity (P : Model d) (hP : P.Hypotheses) {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)}
    {s : State d} (hs : P.IsWeakSolution χ s) [IsFiniteMeasure P.dom.surface]
    [IsFiniteMeasure (volume.restrict P.dom.carrier)]
    {k B : ℝ → E d → ℝ} (hk : MemLp (Function.uncurry k) 2 ((volume.restrict (Ioo 0 P.T)).prod
      (volume.restrict P.dom.carrier)))
    (hkd : k = fun t x => P.uptake (s.φ t x) (s.σ t x) (s.z t x) -
      χ.2 t x * P.S (s.φ t x) (s.z t x))
    (hB : MemLp (Function.uncurry B) 2 ((volume.restrict (Ioo 0 P.T)).prod P.dom.surface))
    (hBd : B = fun t x => s.σb t x - P.σΓ t x)
    {ψ : ℝ × E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsup : tsupport ψ ⊆ Ioo 0 P.T ×ˢ univ) :
    ∫ y, s.σ y.1 y.2 * fderiv ℝ ψ y (1, 0) ∂((volume.restrict (Ioo 0 P.T)).prod
      (volume.restrict P.dom.carrier)) =
      ∑ i, (∫ y, s.Dσ i y.1 y.2 * fderiv ℝ ψ y (0, EuclideanSpace.single i 1)
        ∂((volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.dom.carrier))) +
      (∫ y, k y.1 y.2 * ψ y ∂((volume.restrict (Ioo 0 P.T)).prod
        (volume.restrict P.dom.carrier))) +
      ∫ y, B y.1 y.2 * ψ y ∂((volume.restrict (Ioo 0 P.T)).prod P.dom.surface) := by
  set T := P.T
  set μ : Measure ℝ := volume.restrict (Ioo 0 T) with hμd
  set ν : Measure (E d) := volume.restrict P.dom.carrier with hνd
  set S := P.dom.surface
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hDσ i : MemLp (Function.uncurry (s.Dσ i)) 2 (μ.prod ν) := by
    have := (hs.σ_grad i).2.1
    rwa [cyl_measure] at this
  have hd0 : 0 < d := by rcases hP.dim with h | h <;> omega
  have hσ : MemLp (Function.uncurry s.σ) 2 (μ.prod ν) := by
    have := (hs.σ_grad ⟨0, hd0⟩).1
    rwa [cyl_measure] at this
  let e (i : Fin d) : ℝ × E d := (0, EuclideanSpace.single i 1)
  let q (i : Fin d) (y : ℝ × E d) : ℝ := fderiv ℝ ψ y (e i)
  let ψt (y : ℝ × E d) : ℝ := fderiv ℝ ψ y (1, 0)
  have hψ' v : ContDiff ℝ ∞ fun y => fderiv ℝ ψ y v :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcv v : HasCompactSupport fun y => fderiv ℝ ψ y v := hc.fderiv_apply ℝ v
  have hsv v : tsupport (fun y => fderiv ℝ ψ y v) ⊆ Ioo 0 T ×ˢ univ := by
    refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans hsup
    intro y hy
    by_contra h
    refine hy ?_
    change fderiv ℝ ψ y v = 0
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h, zero_apply]
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hψt t : IsTestFunctionOn univ fun x => ψt (t, x) := slice_test (hψ' _) (hcv _) t
  -- the parts of the equation
  have a1 i := swap ((hDσ i).integrable (by norm_num)) ((hψ' (e i)).of_le h1) (hcv _) (hsv _)
  have a2 := swap (hk.integrable (by norm_num)) (hψ.of_le h1) hc hsup
  have a3 := swap (hB.integrable (by norm_num)) (hψ.of_le h1) hc hsup
  have a0 := initial (ν := ν) hP.T_pos (hP.σ₀_memLp.integrable (by norm_num)) (hψ.of_le h1) hc hsup
  have hEq : ∀ t ∈ Ioo 0 T, ∫ x, s.σ t x * ψt (t, x) ∂ν = (∫ x, P.σ₀ x * ψt (t, x) ∂ν) -
      ((∑ i, ∫ τ in Ioc 0 t, ∫ x, s.Dσ i τ x * fderiv ℝ (q i) (t, x) (1, 0) ∂ν) +
        (∫ τ in Ioc 0 t, ∫ x, k τ x * ψt (t, x) ∂ν) +
        ∫ τ in Ioc 0 t, ∫ x, B τ x * ψt (t, x) ∂S) := by
    intro t ht
    have h0 := hs.σ_eq t ⟨ht.1.le, ht.2.le⟩ _ (hψt t)
    have hle : volume.restrict (Ioc 0 t) ≤ μ := Measure.restrict_mono
      (fun τ (hτ : τ ∈ Ioc 0 t) => (⟨hτ.1, hτ.2.trans_lt ht.2⟩ : τ ∈ Ioo 0 T)) le_rfl
    have hbd {ν' : Measure (E d)} [IsFiniteMeasure ν'] {G : ℝ → E d → ℝ}
        (hG : MemLp (Function.uncurry G) 2 (μ.prod ν')) {p : E d → ℝ} (hp : MemLp p 2 ν') :
        Integrable (fun τ => ∫ x, G τ x * p x ∂ν') (volume.restrict (Ioc 0 t)) := by
      have h2 : MemLp (fun y : ℝ × E d => p y.2) 2 (μ.prod ν') := hp.comp_snd μ
      exact (Trace.int_mul hG h2).integral_prod_left.mono_measure hle
    have hte {ν' : Measure (E d)} [IsFiniteMeasure ν'] {p : E d → ℝ}
        (hp : IsTestFunctionOn univ p) : MemLp p 2 ν' :=
      hp.1.continuous.memLp_of_hasCompactSupport hp.2.1
    have hDe i {ν' : Measure (E d)} [IsFiniteMeasure ν'] :
        MemLp (fun x => fderiv ℝ (q i) (t, x) (1, 0)) 2 ν' :=
      hte (slice_test (((hψ' (e i)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
        ((hcv _).fderiv_apply ℝ _) t)
    have hsplit : ∫ τ in Ioc 0 t, ((∫ x in P.dom.carrier, (∑ i, s.Dσ i τ x *
          partialDeriv i (fun x => ψt (t, x)) x + P.uptake (s.φ τ x) (s.σ τ x) (s.z τ x) *
            ψt (t, x) - χ.2 τ x * P.S (s.φ τ x) (s.z τ x) * ψt (t, x))) +
          ∫ x, (s.σb τ x - P.σΓ τ x) * ψt (t, x) ∂P.dom.surface) =
        (∑ i, ∫ τ in Ioc 0 t, ∫ x, s.Dσ i τ x * fderiv ℝ (q i) (t, x) (1, 0) ∂ν) +
        (∫ τ in Ioc 0 t, ∫ x, k τ x * ψt (t, x) ∂ν) +
        ∫ τ in Ioc 0 t, ∫ x, B τ x * ψt (t, x) ∂S := by
      have s1 : Integrable (fun τ => ∑ i, ∫ x, s.Dσ i τ x * fderiv ℝ (q i) (t, x) (1, 0) ∂ν)
          (volume.restrict (Ioc 0 t)) := integrable_finsetSum _ fun i _ => hbd (hDσ i) (hDe i)
      have s2 := hbd hk (hte (hψt t))
      have s3 := hbd hB (hte (hψt t))
      have s12 : Integrable (fun τ => (∑ i, ∫ x, s.Dσ i τ x * fderiv ℝ (q i) (t, x) (1, 0) ∂ν) +
          ∫ x, k τ x * ψt (t, x) ∂ν) (volume.restrict (Ioc 0 t)) := s1.add s2
      rw [← integral_finsetSum _ fun i _ => hbd (hDσ i) (hDe i), ← integral_add s1 s2,
        ← integral_add s12 s3]
      refine integral_congr_ae ?_
      have hae := ae_mono hle
      filter_upwards [hae (ae_all_iff.2 fun i => slice_memLp (hDσ i)), hae (slice_memLp hk)]
        with τ g1 g2
      rw [hBd]
      congr 1
      rw [← integral_finsetSum _ fun i _ => Trace.int_mul (g1 i) (hDe i),
        ← integral_add (integrable_finsetSum _ fun i _ => Trace.int_mul (g1 i) (hDe i))
          (Trace.int_mul g2 (hte (hψt t)))]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hkd]
      have h3 i : partialDeriv i (fun x => ψt (t, x)) x = fderiv ℝ (q i) (t, x) (1, 0) := by
        rw [slice_partial (hψ' _)]
        exact swap_deriv hψ (t, x) _ _
      simp only [h3]
      ring
    rw [hsplit] at h0
    linarith
  have hψt2 : MemLp ψt 2 (μ.prod ν) :=
    (hψ' _).continuous.memLp_of_hasCompactSupport (hcv _)
  have i0 : Integrable (fun y : ℝ × E d => s.σ y.1 y.2 * ψt y) (μ.prod ν) := Trace.int_mul hσ hψt2
  refine (integral_prod _ i0).trans ?_
  have h2 : ∫ t, ∫ x, s.σ t x * ψt (t, x) ∂ν ∂μ = _ :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hEq)
  refine h2.trans ?_
  have i1 := integrable_finsetSum Finset.univ fun i _ => (a1 i).1
  have i2 : Integrable (fun t => (∑ i, ∫ τ in Ioc 0 t, ∫ x,
      s.Dσ i τ x * fderiv ℝ (q i) (t, x) (1, 0) ∂ν) +
        ∫ τ in Ioc 0 t, ∫ x, k τ x * ψt (t, x) ∂ν) μ :=
    i1.add a2.1
  have i3 : Integrable (fun t => (∑ i, ∫ τ in Ioc 0 t, ∫ x,
      s.Dσ i τ x * fderiv ℝ (q i) (t, x) (1, 0) ∂ν) + (∫ τ in Ioc 0 t, ∫ x,
        k τ x * ψt (t, x) ∂ν) + ∫ τ in Ioc 0 t, ∫ x, B τ x * ψt (t, x) ∂S) μ := i2.add a3.1
  rw [integral_sub a0.1 i3, a0.2, integral_add i2 a3.1, integral_add i1 a2.1,
    integral_finsetSum _ fun i _ => (a1 i).1, a2.2, a3.2]
  simp only [(a1 _).2, Finset.sum_neg_distrib]
  ring

end SigmaT

open SigmaT

/-- The bound for the time derivative of the lactate in the dual of `H¹`. -/
private theorem sigma_dt (P : Model d) (hP : P.Hypotheses) (R K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.ControlBound R χ →
      P.IsWeakSolution χ s →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), s.σ y.1 y.2 ≤ K) →
      (∀ i, P.dom.l2Q P.T (s.Dσ i) ≤ ENNReal.ofReal K) →
      ∀ ψ : ℝ × E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo 0 P.T ×ˢ univ →
        |∫ y in cylinder P.T P.dom.carrier, s.σ y.1 y.2 * fderiv ℝ ψ y (1, 0)| ≤
          C * Real.sqrt (∫ y in cylinder P.T P.dom.carrier,
            (ψ y ^ 2 + ∑ i, fderiv ℝ ψ y (0, EuclideanSpace.single i 1) ^ 2)) := by
  have hd : 2 ≤ d := by rcases hP.dim with h | h <;> omega
  have hS := surface_finite P.dom hd
  have hν : IsFiniteMeasure (volume.restrict P.dom.carrier) :=
    ⟨by simpa using P.dom.isBounded.measure_lt_top (μ := volume)⟩
  have hμ : IsFiniteMeasure (volume.restrict (Ioo 0 P.T)) := ⟨by simp⟩
  obtain ⟨A, hA, htest, htr⟩ := trace_sq P.dom hd
  obtain ⟨c₁, hc₁⟩ := hP.k₁_bounds
  obtain ⟨c₂, c₃, hc₂, hk₂⟩ := hP.k₂_bounds
  obtain ⟨c₄, hc₄⟩ := hP.S_bounds
  simp only [cyl_measure]
  set μ : Measure ℝ := volume.restrict (Ioo 0 P.T) with hμd
  set ν : Measure (E d) := volume.restrict P.dom.carrier with hνd
  let π := μ.prod ν
  let πS := μ.prod P.dom.surface
  let Bk : ℝ := π.real univ * (|c₁| + |R| * |c₄|) ^ 2
  let Bb : ℝ := A * (π.real univ * |K| ^ 2 + ∑ _i : Fin d, |K| ^ 2)
  let BΓ : ℝ := πS.real univ * P.M₀ ^ 2
  refine ⟨d * |K| + √Bk + (√Bb + √BΓ) * √A, by positivity,
    fun χ s hχ hs hσK hDσK ψ hψ hc hsup => ?_⟩
  have hd0 : 0 < d := by omega
  have hσ : MemLp (Function.uncurry s.σ) 2 π := by
    have := (hs.σ_grad ⟨0, hd0⟩).1
    rwa [cyl_measure] at this
  have hφ : MemLp (Function.uncurry s.φ) 2 π := by
    have := (hs.φ_grad ⟨0, hd0⟩).1
    rwa [cyl_measure] at this
  have hz : MemLp (Function.uncurry s.z) 2 π := by
    have := (hs.z_grad ⟨0, hd0⟩).1
    rwa [cyl_measure] at this
  have hDσ i : MemLp (Function.uncurry (s.Dσ i)) 2 π := by
    have := (hs.σ_grad i).2.1
    rwa [cyl_measure] at this
  have hσ0 : ∀ᵐ y ∂π, 0 ≤ s.σ y.1 y.2 := by
    obtain ⟨M, hM⟩ := hs.σ_bounds
    rw [cyl_measure] at hM
    exact hM.mono fun y hy => hy.1
  obtain ⟨-, hχm, hχb⟩ := hχ
  rw [cyl_measure] at hχm hχb
  -- the zeroth order term
  let k (t : ℝ) (x : E d) : ℝ := P.uptake (s.φ t x) (s.σ t x) (s.z t x) -
    χ.2 t x * P.S (s.φ t x) (s.z t x)
  have hφz := hφ.aestronglyMeasurable.prodMk hz.aestronglyMeasurable
  have hkm : AEStronglyMeasurable (Function.uncurry k) π := by
    have m1 := hP.k₁_contDiff.continuous.comp_aestronglyMeasurable hφz
    have m2 := hP.k₂_contDiff.continuous.comp_aestronglyMeasurable hφz
    have m3 := hP.S_contDiff.continuous.comp_aestronglyMeasurable hφz
    exact ((m1.mul hσ.aestronglyMeasurable).div₀ (m2.add hσ.aestronglyMeasurable)).sub
      (hχm.mul m3)
  have hkb : ∀ᵐ y ∂π, |Function.uncurry k y| ≤ |c₁| + |R| * |c₄| := by
    filter_upwards [hσ0, hχb] with y h1 h2
    have h3 := P.uptake_mem_Icc (hc₁ (s.φ y.1 y.2) (s.z y.1 y.2)).1
      (hc₁ (s.φ y.1 y.2) (s.z y.1 y.2)).2 (hc₂.trans_le (hk₂ (s.φ y.1 y.2) (s.z y.1 y.2)).1) h1
    have h4 := hc₄ (s.φ y.1 y.2) (s.z y.1 y.2)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg h3.1]; exact h3.2.trans (le_abs_self _)
    · rw [abs_mul]
      refine mul_le_mul (h2.2.trans (le_abs_self _)) ?_ (abs_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg h4.1]; exact h4.2.trans (le_abs_self _)
  obtain ⟨hk2, hkB⟩ := sq_le_of_bdd hkm hkb
  -- the boundary term
  have hσb : MemLp (Function.uncurry s.σb) 2 πS := hs.σb_memLp
  have hσΓ : MemLp (Function.uncurry P.σΓ) 2 πS := hP.σΓ_memLp
  have hB : MemLp (Function.uncurry fun t x => s.σb t x - P.σΓ t x) 2 πS := hσb.sub hσΓ
  have hΓ2 : ∫ y, P.σΓ y.1 y.2 ^ 2 ∂πS ≤ BΓ :=
    (sq_le_of_bdd hσΓ.aestronglyMeasurable (hP.σΓ_bounds.mono fun y hy => by
      simp only [Function.uncurry]; rw [abs_of_nonneg hy.1]; exact hy.2)).2
  have hσ2 : ∫ y, s.σ y.1 y.2 ^ 2 ∂π ≤ π.real univ * |K| ^ 2 := by
    refine (sq_le_of_bdd hσ.aestronglyMeasurable ?_).2
    filter_upwards [hσ0, hσK] with y h1 h2
    simp only [Function.uncurry]
    rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)
  have hDσ2 i : ∫ y, s.Dσ i y.1 y.2 ^ 2 ∂π ≤ |K| ^ 2 := sq_of_l2Q P.dom (hDσ i) (hDσK i)
  have hb2 : ∫ y, s.σb y.1 y.2 ^ 2 ∂πS ≤ Bb := by
    have i0 : Integrable (fun y : ℝ × E d => s.σ y.1 y.2 ^ 2) π := hσ.integrable_sq
    have i1 i : Integrable (fun y : ℝ × E d => s.Dσ i y.1 y.2 ^ 2) π := (hDσ i).integrable_sq
    have ib : Integrable (fun y : ℝ × E d => s.σb y.1 y.2 ^ 2) πS := hσb.integrable_sq
    have h1 : ∫ t, ∫ x, s.σb t x ^ 2 ∂P.dom.surface ∂μ ≤
        ∫ t, A * ((∫ x, s.σ t x ^ 2 ∂ν) + ∑ i, ∫ x, s.Dσ i t x ^ 2 ∂ν) ∂μ := by
      refine integral_mono_ae ib.integral_prod_left ((i0.integral_prod_left.add
        (integrable_finsetSum _ fun i _ => (i1 i).integral_prod_left)).const_mul A) ?_
      filter_upwards [hs.σb_trace, slice_memLp hσ, ae_all_iff.2 fun i => slice_memLp (hDσ i),
        slice_memLp hσb, ae_all_iff.2 fun i => (hs.σ_grad i).2.2] with t g1 g2 g3 g4 g5
      exact htr _ _ _ ⟨g2, fun i => ⟨g3 i, g5 i⟩⟩ g4 g1
    rw [integral_const_mul, integral_add i0.integral_prod_left
      (integrable_finsetSum _ fun i _ => (i1 i).integral_prod_left),
      integral_finsetSum _ fun i _ => (i1 i).integral_prod_left, ← integral_prod _ i0,
      ← integral_prod _ ib] at h1
    simp only [← integral_prod _ (i1 _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add hσ2 (Finset.sum_le_sum fun i _ => hDσ2 i)) hA)
  -- norms of the test function
  have hψ' v : ContDiff ℝ ∞ fun y => fderiv ℝ ψ y v :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hψ2 (ν' : Measure (E d)) [IsFiniteMeasure ν'] : MemLp ψ 2 (μ.prod ν') :=
    hψ.continuous.memLp_of_hasCompactSupport hc
  have hq2 i : MemLp (fun y => fderiv ℝ ψ y (0, EuclideanSpace.single i 1)) 2 π :=
    (hψ' _).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  set N2 := ∫ y, (ψ y ^ 2 + ∑ i, fderiv ℝ ψ y (0, EuclideanSpace.single i 1) ^ 2) ∂π with hN2
  have hN : N2 = (∫ y, ψ y ^ 2 ∂π) +
      ∑ i, ∫ y, fderiv ℝ ψ y (0, EuclideanSpace.single i 1) ^ 2 ∂π := by
    rw [hN2, integral_add (hψ2 ν).integrable_sq
      (integrable_finsetSum _ fun i _ => (hq2 i).integrable_sq),
      integral_finsetSum _ fun i _ => (hq2 i).integrable_sq]
  have p0 : 0 ≤ ∫ y, ψ y ^ 2 ∂π := integral_nonneg fun y => sq_nonneg _
  have p1 i : 0 ≤ ∫ y, fderiv ℝ ψ y (0, EuclideanSpace.single i 1) ^ 2 ∂π :=
    integral_nonneg fun y => sq_nonneg _
  have hN0 : ∫ y, ψ y ^ 2 ∂π ≤ N2 := by
    rw [hN]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => p1 i)
  have hN1 i : ∫ y, fderiv ℝ ψ y (0, EuclideanSpace.single i 1) ^ 2 ∂π ≤ N2 := by
    rw [hN]
    exact (Finset.single_le_sum (fun i _ => p1 i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left p0)
  have hNS : ∫ y, ψ y ^ 2 ∂πS ≤ A * N2 := by
    have i0 := (hψ2 P.dom.surface).integrable_sq
    have i1 := (hψ2 ν).integrable_sq
    have i2 i := (hq2 i).integrable_sq
    have h1 : ∫ t, ∫ x, ψ (t, x) ^ 2 ∂P.dom.surface ∂μ ≤ ∫ t, A * ((∫ x, ψ (t, x) ^ 2 ∂ν) +
        ∑ i, ∫ x, fderiv ℝ ψ (t, x) (0, EuclideanSpace.single i 1) ^ 2 ∂ν) ∂μ := by
      refine integral_mono i0.integral_prod_left ((i1.integral_prod_left.add
        (integrable_finsetSum _ fun i _ => (i2 i).integral_prod_left)).const_mul A) fun t => ?_
      have h2 := htest _ (slice_test hψ hc t)
      simpa only [slice_partial hψ] using h2
    rw [integral_const_mul, integral_add i1.integral_prod_left
      (integrable_finsetSum _ fun i _ => (i2 i).integral_prod_left),
      integral_finsetSum _ fun i _ => (i2 i).integral_prod_left, ← integral_prod _ i1,
      ← integral_prod _ i0] at h1
    simp only [← integral_prod _ (i2 _)] at h1
    rwa [hN]
  -- the estimate
  rw [identity P hP hs hk2 rfl hB rfl hψ hc hsup]
  have t1 : |∑ i, ∫ y, s.Dσ i y.1 y.2 * fderiv ℝ ψ y (0, EuclideanSpace.single i 1) ∂π| ≤
      d * |K| * √N2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin d, |K| * √N2 := by
          refine Finset.sum_le_sum fun i _ => (cs (hDσ i) (hq2 i)).trans ?_
          refine mul_le_mul ?_ (Real.sqrt_le_sqrt (hN1 i)) (Real.sqrt_nonneg _) (abs_nonneg _)
          exact (Real.sqrt_le_left (abs_nonneg K)).2 (hDσ2 i)
      _ = _ := by simp [mul_assoc]
  have t2 : |∫ y, k y.1 y.2 * ψ y ∂π| ≤ √Bk * √N2 :=
    (cs hk2 (hψ2 ν)).trans (mul_le_mul (Real.sqrt_le_sqrt hkB) (Real.sqrt_le_sqrt hN0)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsN : √(∫ y, ψ y ^ 2 ∂πS) ≤ √A * √N2 := by
    rw [← Real.sqrt_mul hA]; exact Real.sqrt_le_sqrt hNS
  have t3 : |∫ y, (s.σb y.1 y.2 - P.σΓ y.1 y.2) * ψ y ∂πS| ≤ (√Bb + √BΓ) * √A * √N2 := by
    simp only [sub_mul]
    have j1 : Integrable (fun y : ℝ × E d => s.σb y.1 y.2 * ψ y) πS := Trace.int_mul hσb (hψ2 _)
    have j2 : Integrable (fun y : ℝ × E d => P.σΓ y.1 y.2 * ψ y) πS := Trace.int_mul hσΓ (hψ2 _)
    rw [integral_sub j1 j2]
    refine (abs_sub _ _).trans ?_
    rw [mul_assoc, add_mul]
    exact add_le_add
      ((cs hσb (hψ2 _)).trans (mul_le_mul (Real.sqrt_le_sqrt hb2) hsN (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)))
      ((cs hσΓ (hψ2 _)).trans (mul_le_mul (Real.sqrt_le_sqrt hΓ2) hsN (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
    t3).trans (le_of_eq ?_))
  ring

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma
variable {d : ℕ} {ν : Measure (E d)} [IsFiniteMeasure ν] {T : ℝ}

private noncomputable def shift (r : ℝ) : C(ℝ × E d, ℝ × E d) :=
  ⟨fun p => (p.1 - r, p.2), by fun_prop⟩

omit [IsFiniteMeasure ν] in
private theorem shift_mp [SFinite ν] (r : ℝ) :
    MeasurePreserving (shift r) (volume.prod ν) (volume.prod ν) :=
  (measurePreserving_sub_right volume r).prod (MeasurePreserving.id ν)

private theorem shift_continuous : Continuous (shift : ℝ → C(ℝ × E d, ℝ × E d)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : ℝ × (ℝ × E d) => (q.2.1 - q.1, q.2.2)
  fun_prop

/-- Pairing with a shifted function is continuous in the shift. -/
private theorem pairing_continuous {L W : ℝ × E d → ℝ} (hL : MemLp L 2 (volume.prod ν))
    (hW : MemLp W 2 (volume.prod ν)) :
    Continuous fun r : ℝ => ∫ p, L (p.1 - r, p.2) * W p ∂(volume.prod ν) := by
  have h1 : Continuous fun r : ℝ =>
      Lp.compMeasurePreserving (shift r) (shift_mp (ν := ν) r) (hL.toLp L) :=
    continuous_const.compMeasurePreservingLp shift_continuous _ (by simp)
  have h2 : Continuous fun r : ℝ => inner ℝ (hW.toLp W)
      (Lp.compMeasurePreserving (shift r) (shift_mp (ν := ν) r) (hL.toLp L)) :=
    continuous_const.inner h1
  refine h2.congr fun r => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hW.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hL.toLp L) (shift_mp (ν := ν) r),
    (shift_mp (ν := ν) r).quasiMeasurePreserving.ae_eq_comp hL.coeFn_toLp] with p h3 h4 h5
  rw [h3, h4, h5]
  simp [shift]

private theorem steklov_strong {L W : ℝ × E d → ℝ} (hL : MemLp L 2 (volume.prod ν))
    (hW : MemLp W 2 (volume.prod ν)) (hLm : StronglyMeasurable L) (hWm : StronglyMeasurable W)
    (hL0 : ∀ τ x, τ ≤ 0 → L (τ, x) = 0) :
    (∀ h : ℝ, 0 < h → Integrable fun t =>
      ∫ τ in Ioc (max 0 (t - h)) t, ∫ x, L (τ, x) * W (t, x) ∂ν) ∧
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t, ∫ τ in Ioc (max 0 (t - h)) t, ∫ x, L (τ, x) * W (t, x) ∂ν)
      (𝓝[>] 0) (𝓝 (∫ t, ∫ x, L (t, x) * W (t, x) ∂ν)) := by
  let F (q : ℝ × (ℝ × E d)) : ℝ := L (q.2.1 - q.1, q.2.2) * W q.2
  let a (r t : ℝ) : ℝ := ∫ x, L (t - r, x) * W (t, x) ∂ν
  let φ (r : ℝ) : ℝ := ∫ p, L (p.1 - r, p.2) * W p ∂(volume.prod ν)
  have hφ : Continuous φ := pairing_continuous hL hW
  have hLs (r : ℝ) : MemLp (fun p : ℝ × E d => L (p.1 - r, p.2)) 2 (volume.prod ν) :=
    hL.comp_measurePreserving (shift_mp (ν := ν) r)
  have hI (r : ℝ) : Integrable (fun p : ℝ × E d => L (p.1 - r, p.2) * W p) (volume.prod ν) :=
    (hLs r).integrable_mul hW
  have hφa (r : ℝ) : φ r = ∫ t, a r t := integral_prod _ (hI r)
  have hnorm : Continuous fun r : ℝ => ∫ p, |L (p.1 - r, p.2)| * |W p| ∂(volume.prod ν) :=
    pairing_continuous (L := fun p => |L p|) (W := fun p => |W p|) hL.norm hW.norm
  have ham : StronglyMeasurable (Function.uncurry a) := by
    have : StronglyMeasurable fun q : (ℝ × ℝ) × E d => L (q.1.2 - q.1.1, q.2) * W (q.1.2, q.2) :=
      (hLm.comp_measurable (by fun_prop)).mul (hWm.comp_measurable (by fun_prop))
    exact this.integral_prod_right'
  have haI (h : ℝ) : Integrable (Function.uncurry a) ((volume.restrict (Ioc 0 h)).prod volume) := by
    refine (integrable_prod_iff ham.aestronglyMeasurable).2
      ⟨.of_forall fun r => (hI r).integral_prod_left, ?_⟩
    have hb : IntegrableOn (fun r : ℝ => ∫ p, |L (p.1 - r, p.2)| * |W p| ∂(volume.prod ν))
        (Ioc 0 h) := (hnorm.integrableOn_Icc (a := 0) (b := h)).mono_set Ioc_subset_Icc_self
    refine Integrable.mono' hb ham.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hII : Integrable (fun p : ℝ × E d => |L (p.1 - r, p.2)| * |W p|) (volume.prod ν) :=
      (hLs r).norm.integrable_mul hW.norm
    rw [integral_prod _ hII]
    refine integral_mono (hI r).integral_prod_left.norm hII.integral_prod_left fun t => ?_
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp
  -- the inner substitution
  have hsub (h : ℝ) (hh : 0 < h) (t : ℝ) : ∫ r in Ioc 0 h, a r t =
      ∫ τ in Ioc (max 0 (t - h)) t, ∫ x, L (τ, x) * W (t, x) ∂ν := by
    let c (τ : ℝ) : ℝ := ∫ x, L (τ, x) * W (t, x) ∂ν
    have hc0 (τ : ℝ) (hτ : τ ≤ 0) : c τ = 0 := by simp [c, hL0 τ _ hτ]
    have e1 : ∫ r in Ioc 0 h, a r t = ∫ τ in Ioc (t - h) t, c τ := by
      rw [← intervalIntegral.integral_of_le hh.le, ← intervalIntegral.integral_of_le (by linarith)]
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := h) c t
      rw [sub_zero] at this
      exact this
    rw [e1]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left (le_max_right _ _)) fun τ hτ => hc0 τ ?_
    by_contra h0
    exact hτ.2 ⟨max_lt (not_le.1 h0) hτ.1.1, hτ.1.2⟩
  have hswap (h : ℝ) (hh : 0 < h) : ∫ r in Ioc 0 h, φ r =
      ∫ t, ∫ τ in Ioc (max 0 (t - h)) t, ∫ x, L (τ, x) * W (t, x) ∂ν := by
    simp only [hφa, ← hsub h hh]
    exact integral_integral_swap (haI h)
  refine ⟨fun h hh => ?_, ?_⟩
  · simp only [← hsub h hh]
    exact (haI h).integral_prod_right
  · have hd : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, φ r) (φ 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
        (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
    have h1 := hd.tendsto_slope_zero_right
    simp only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul] at h1
    have h2 : φ 0 = ∫ t, ∫ x, L (t, x) * W (t, x) ∂ν := by simp [hφa, a]
    rw [← h2]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [intervalIntegral.integral_of_le (le_of_lt hh), hswap h hh]

/-- Steklov averages of the pairing of two functions in `L²((0, T) × X)`. -/
private theorem steklov {L W : ℝ → E d → ℝ}
    (hL : MemLp (Function.uncurry L) 2 ((volume.restrict (Ioo 0 T)).prod ν))
    (hW : MemLp (Function.uncurry W) 2 ((volume.restrict (Ioo 0 T)).prod ν)) {b : ℝ}
    (hb : b ∈ Ioo 0 T) :
    (∀ h : ℝ, 0 < h → IntegrableOn (fun t =>
      ∫ τ in Ioc (max 0 (t - h)) t, ∫ x, L τ x * W t x ∂ν) (Ioc 0 b)) ∧
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t in Ioc 0 b, ∫ τ in Ioc (max 0 (t - h)) t,
      ∫ x, L τ x * W t x ∂ν) (𝓝[>] 0) (𝓝 (∫ t in Ioc 0 b, ∫ x, L t x * W t x ∂ν)) := by
  classical
  obtain ⟨L', hLm, hLe⟩ := hL.aestronglyMeasurable
  obtain ⟨W', hWm, hWe⟩ := hW.aestronglyMeasurable
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set (E d))) := measurableSet_Ioo.prod .univ
  have hSb : MeasurableSet (Ioc 0 b ×ˢ (univ : Set (E d))) := measurableSet_Ioc.prod .univ
  have hr : (volume.restrict (Ioo 0 T)).prod ν =
      ((volume : Measure ℝ).prod ν).restrict (Ioo 0 T ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hbT : Ioc 0 b ⊆ Ioo 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  let L1 := (Ioo 0 T ×ˢ (univ : Set (E d))).indicator L'
  let W1 := (Ioc 0 b ×ˢ (univ : Set (E d))).indicator W'
  have h1 : MemLp L1 2 ((volume : Measure ℝ).prod ν) := by
    rw [memLp_indicator_iff_restrict hSm.nullMeasurableSet, ← hr]
    exact (memLp_congr_ae hLe).1 hL
  have h2 : MemLp W1 2 ((volume : Measure ℝ).prod ν) := by
    rw [memLp_indicator_iff_restrict hSb.nullMeasurableSet]
    have := (memLp_congr_ae hWe).1 hW
    rw [hr] at this
    exact this.mono_measure (Measure.restrict_mono (prod_mono hbT le_rfl) le_rfl)
  obtain ⟨h3, h4⟩ := steklov_strong h1 h2 (hLm.indicator hSm) (hWm.indicator hSb)
    (fun τ x hτ => indicator_of_notMem
      (fun h : (τ, x) ∈ Ioo 0 T ×ˢ (univ : Set (E d)) => absurd h.1.1 (not_lt.2 hτ)) _)
  -- agreement of the integrands
  have hLe' : ∀ᵐ τ, τ ∈ Ioo 0 T → ∀ᵐ x ∂ν, L τ x = L' (τ, x) :=
    (ae_restrict_iff' measurableSet_Ioo).1 (Measure.ae_ae_of_ae_prod hLe)
  have hWe' : ∀ᵐ t, t ∈ Ioo 0 T → ∀ᵐ x ∂ν, W t x = W' (t, x) :=
    (ae_restrict_iff' measurableSet_Ioo).1 (Measure.ae_ae_of_ae_prod hWe)
  have hW0 (t : ℝ) (ht : t ∉ Ioc 0 b) (x : E d) : W1 (t, x) = 0 :=
    indicator_of_notMem (fun h : (t, x) ∈ Ioc 0 b ×ˢ (univ : Set (E d)) => ht h.1) _
  have key {t : ℝ} (ht : t ∈ Ioc 0 b) (hWt : ∀ᵐ x ∂ν, W t x = W' (t, x)) {τ : ℝ}
      (hτ : τ ∈ Ioo 0 T) (hLt : ∀ᵐ x ∂ν, L τ x = L' (τ, x)) :
      ∫ x, L1 (τ, x) * W1 (t, x) ∂ν = ∫ x, L τ x * W t x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hWt, hLt] with x e1 e2
    rw [e1, e2]
    simp only [L1, W1]
    rw [indicator_of_mem (show (τ, x) ∈ Ioo 0 T ×ˢ (univ : Set (E d)) from ⟨hτ, trivial⟩),
      indicator_of_mem (show (t, x) ∈ Ioc 0 b ×ˢ (univ : Set (E d)) from ⟨ht, trivial⟩)]
  have e1 (h : ℝ) : (fun t => ∫ τ in Ioc (max 0 (t - h)) t, ∫ x, L1 (τ, x) * W1 (t, x) ∂ν)
      =ᵐ[volume] (Ioc 0 b).indicator
        fun t => ∫ τ in Ioc (max 0 (t - h)) t, ∫ x, L τ x * W t x ∂ν := by
    filter_upwards [hWe'] with t hWt
    by_cases ht : t ∈ Ioc 0 b
    · rw [indicator_of_mem ht]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hLe'] with τ hLt hτ
      have hτ' : τ ∈ Ioo 0 T := hbT ⟨(le_max_left _ _).trans_lt hτ.1, hτ.2.trans ht.2⟩
      exact key ht (hWt (hbT ht)) hτ' (hLt hτ')
    · rw [indicator_of_notMem ht]
      simp [hW0 t ht]
  have e2 : (fun t => ∫ x, L1 (t, x) * W1 (t, x) ∂ν) =ᵐ[volume]
      (Ioc 0 b).indicator fun t => ∫ x, L t x * W t x ∂ν := by
    filter_upwards [hWe', hLe'] with t hWt hLt
    by_cases ht : t ∈ Ioc 0 b
    · rw [indicator_of_mem ht]
      exact key ht (hWt (hbT ht)) (hbT ht) (hLt (hbT ht))
    · rw [indicator_of_notMem ht]
      simp [hW0 t ht]
  refine ⟨fun h hh => (integrable_indicator_iff measurableSet_Ioc).1 ((h3 h hh).congr (e1 h)), ?_⟩
  rw [integral_congr_ae e2, integral_indicator measurableSet_Ioc] at h4
  refine h4.congr fun h => ?_
  rw [integral_congr_ae (e1 h), integral_indicator measurableSet_Ioc]

/-- Integration in time of an inequality for all backward increments. -/
private theorem increments {J : ℝ → ℝ} (hJ : IntegrableOn J (Ioo 0 T)) {J₀ : ℝ}
    (hJ0 : ∀ t ≤ 0, J t = J₀) {A : ℝ → ℝ → ℝ}
    (hA : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ s ≤ t, J t - J s ≤ -∫ τ in Ioc (max 0 s) t, A τ t)
    {b I : ℝ} (hb : b ∈ Ioo 0 T)
    (hd : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, J t) (J b) b)
    (h1 : ∀ h : ℝ, 0 < h → IntegrableOn (fun t => ∫ τ in Ioc (max 0 (t - h)) t, A τ t) (Ioc 0 b))
    (h2 : Tendsto (fun h : ℝ => h⁻¹ * ∫ t in Ioc 0 b, ∫ τ in Ioc (max 0 (t - h)) t, A τ t)
      (𝓝[>] 0) (𝓝 I)) :
    J b - J₀ ≤ -I := by
  have hbT : Ioc 0 b ⊆ Ioo 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hJi (x : ℝ) (hx : x ≤ b) : IntervalIntegrable J volume 0 x := by
    rcases le_total 0 x with h0 | h0
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0]
      exact hJ.mono_set ((Ioc_subset_Ioc_right hx).trans hbT)
    · refine (intervalIntegrable_const (c := J₀)).congr ?_
      intro t ht
      rw [uIoc_of_ge h0] at ht
      exact (hJ0 t ht.2).symm
  have hs := hd.tendsto_slope_zero_left
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
    have := tendsto_neg_nhdsGT (a := (0 : ℝ))
    simpa using this
  have hs' := hs.comp hneg
  have hlim : Tendsto (fun h : ℝ => h⁻¹ * (∫ t in Ioc 0 b, (J t - J (t - h)))) (𝓝[>] 0)
      (𝓝 (J b - J₀)) := by
    have : Tendsto (fun h : ℝ => ((fun h => (-h)) h)⁻¹ •
        ((∫ t in (0 : ℝ)..(b + -h), J t) - ∫ t in (0 : ℝ)..b, J t) - J₀) (𝓝[>] 0)
        (𝓝 (J b - J₀)) := hs'.sub_const J₀
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have e1 : ∫ t in Ioc 0 b, (J t - J (t - h)) =
        (∫ t in (0 : ℝ)..b, J t) - ∫ t in (0 - h)..(b - h), J t := by
      rw [← intervalIntegral.integral_of_le hb.1.le, intervalIntegral.integral_sub (hJi b le_rfl),
        intervalIntegral.integral_comp_sub_right]
      have := ((hJi (0 - h) (by linarith [hb.1])).symm.trans (hJi (b - h) (by linarith)))
      simpa using this.comp_sub_right h
    have e2 : ∫ t in (0 - h)..(b - h), J t =
        (∫ t in (0 : ℝ)..(b - h), J t) + h * J₀ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hJi (0 - h) (by linarith [hb.1])).symm (hJi (b - h) (by linarith))]
      have : ∫ t in (0 - h)..0, J t = ∫ _ in (0 - h)..0, J₀ := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by linarith)] at ht
        exact hJ0 t ht.2
      rw [this, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e1, e2]
    simp only [← sub_eq_add_neg, smul_eq_mul]
    field_simp
    ring
  refine le_of_tendsto_of_tendsto hlim h2.neg ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  rw [← mul_neg, ← integral_neg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hh'.le)
  refine setIntegral_mono_ae_restrict ?_ (h1 h hh').neg ?_
  · have h3 := ((hJi (0 - h) (by linarith [hb.1])).symm.trans (hJi (b - h) (by linarith)))
    have h4 := h3.comp_sub_right h
    rw [sub_add_cancel, sub_add_cancel] at h4
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).1
      ((hJi b le_rfl).sub h4))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hbT hA] with t ht
    exact ht (t - h) (by linarith)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma
variable {d : ℕ}

private theorem l2_pair {α : Type*} [MeasurableSpace α] {m : Measure α} {f q : α → ℝ}
    {p : ℕ → α → ℝ}
    (hf : MemLp f 2 m) (hp : ∀ n, MemLp (p n) 2 m) (hq : MemLp q 2 m)
    (h : Tendsto (fun n => eLpNorm (p n - q) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x * p n x ∂m) atTop (𝓝 (∫ x, f x * q x ∂m)) := by
  have h1 : Tendsto (fun n => (hp n).toLp (p n)) atTop (𝓝 (hq.toLp q)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p hp q hq).2 h
  have h2 : Tendsto (fun n => inner ℝ ((hp n).toLp (p n)) (hf.toLp f)) atTop
      (𝓝 (inner ℝ (hq.toLp q) (hf.toLp f))) := h1.inner tendsto_const_nhds
  have e {r : α → ℝ} (hr : MemLp r 2 m) :
      inner ℝ (hr.toLp r) (hf.toLp f) = ∫ x, f x * r x ∂m := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr.coeFn_toLp, hf.coeFn_toLp] with x e1 e2
    rw [e1, e2]
    simp
  simpa only [e] using h2

variable {ν : Measure (E d)} [IsFiniteMeasure ν] {T : ℝ}

/-- Pairing with a fixed function is integrable in time. -/
private theorem pair_int {L : ℝ → E d → ℝ}
    (hL : MemLp (Function.uncurry L) 2 ((volume.restrict (Ioo 0 T)).prod ν)) {q : E d → ℝ}
    (hq : MemLp q 2 ν) : IntegrableOn (fun τ => ∫ x, L τ x * q x ∂ν) (Ioo 0 T) :=
  (hL.integrable_mul (hq.comp_snd (volume.restrict (Ioo 0 T)))).integral_prod_left

private theorem pair_lim {L : ℝ → E d → ℝ}
    (hL : MemLp (Function.uncurry L) 2 ((volume.restrict (Ioo 0 T)).prod ν)) {q : E d → ℝ}
    {p : ℕ → E d → ℝ} (hp : ∀ n, MemLp (p n) 2 ν) (hq : MemLp q 2 ν)
    (h : Tendsto (fun n => eLpNorm (p n - q) 2 ν) atTop (𝓝 0)) {I : Set ℝ} (hI : I ⊆ Ioo 0 T) :
    Tendsto (fun n => ∫ τ in I, ∫ x, L τ x * p n x ∂ν) atTop
      (𝓝 (∫ τ in I, ∫ x, L τ x * q x ∂ν)) := by
  have hle : (volume.restrict I).prod ν ≤ (volume.restrict (Ioo 0 T)).prod ν :=
    Measure.prod_mono (Measure.restrict_mono hI le_rfl) le_rfl
  have hL' := hL.mono_measure hle
  have hfin : IsFiniteMeasure (volume.restrict I) :=
    ⟨by simpa using (measure_mono hI).trans_lt (by simp)⟩
  have e {r : E d → ℝ} (hr : MemLp r 2 ν) : ∫ τ in I, ∫ x, L τ x * r x ∂ν =
      ∫ z, Function.uncurry L z * r z.2 ∂((volume.restrict I).prod ν) :=
    (integral_prod _ (hL'.integrable_mul (hr.comp_snd (volume.restrict I)))).symm
  simp only [e hq, e (hp _)]
  refine l2_pair hL' (fun n => (hp n).comp_snd _) (hq.comp_snd _) ?_
  have e2 (n : ℕ) : eLpNorm ((fun z : ℝ × E d => p n z.2) - fun z => q z.2) 2
      ((volume.restrict I).prod ν) =
      ((volume.restrict I) univ) ^ (1 / 2 : ℝ) * eLpNorm (p n - q) 2 ν := by
    have h1 : AEStronglyMeasurable (p n - q) (Measure.map Prod.snd ((volume.restrict I).prod ν)) :=
      by rw [Measure.map_snd_prod]; exact ((hp n).sub hq).aestronglyMeasurable.smul_measure _
    have h2 := eLpNorm_map_measure (p := 2) h1 measurable_snd.aemeasurable
    rw [Measure.map_snd_prod, eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _
      ((hp n).sub hq).aestronglyMeasurable] at h2
    have h3 : (p n - q) ∘ Prod.snd = (fun z : ℝ × E d => p n z.2) - fun z => q z.2 := rfl
    rw [← h3, ← h2]
    simp
  have h3 : Tendsto (fun n => ((volume.restrict I) univ) ^ (1 / 2 : ℝ) * eLpNorm (p n - q) 2 ν)
      atTop (𝓝 (((volume.restrict I) univ) ^ (1 / 2 : ℝ) * 0)) :=
    ENNReal.Tendsto.const_mul h (.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (measure_ne_top _ _)))
  rw [mul_zero] at h3
  exact h3.congr fun n => (e2 n).symm

/-- A pairing whose Steklov averages converge. -/
private def Stek (T : ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IntegrableOn (fun τ => A τ t) (Ioo 0 T)) ∧
  IntegrableOn (fun t => A t t) (Ioo 0 T) ∧ ∀ b ∈ Ioo 0 T,
    (∀ h : ℝ, 0 < h → IntegrableOn (fun t => ∫ τ in Ioc (max 0 (t - h)) t, A τ t) (Ioc 0 b)) ∧
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t in Ioc 0 b, ∫ τ in Ioc (max 0 (t - h)) t, A τ t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc 0 b, A t t))

private theorem Stek.zero : Stek T fun _ _ => 0 := by simp [Stek]

private theorem Stek.add {A B : ℝ → ℝ → ℝ} (hA : Stek T A) (hB : Stek T B) :
    Stek T fun τ t => A τ t + B τ t := by
  refine ⟨?_, hA.2.1.add hB.2.1, fun b hb => ?_⟩
  · filter_upwards [hA.1, hB.1] with t h1 h2 using h1.add h2
  have hbT : Ioc 0 b ⊆ Ioo 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  obtain ⟨h1, h2⟩ := hA.2.2 b hb
  obtain ⟨h3, h4⟩ := hB.2.2 b hb
  have e (h : ℝ) : (fun t => ∫ τ in Ioc (max 0 (t - h)) t, (A τ t + B τ t))
      =ᵐ[volume.restrict (Ioc 0 b)] fun t => (∫ τ in Ioc (max 0 (t - h)) t, A τ t) +
        ∫ τ in Ioc (max 0 (t - h)) t, B τ t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hbT hA.1,
      ae_restrict_of_ae_restrict_of_subset hbT hB.1, ae_restrict_mem measurableSet_Ioc]
      with t k1 k2 k3
    have hs : Ioc (max 0 (t - h)) t ⊆ Ioo 0 T :=
      (Ioc_subset_Ioc (le_max_left _ _) k3.2).trans hbT
    exact integral_add (k1.mono_set hs) (k2.mono_set hs)
  refine ⟨fun h hh => ((h1 h hh).add (h3 h hh)).congr (e h).symm, ?_⟩
  rw [integral_add (hA.2.1.mono_set hbT) (hB.2.1.mono_set hbT)]
  refine (h2.add h4).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [integral_congr_ae (e h), integral_add (h1 h hh) (h3 h hh), mul_add]

private theorem Stek.sum {ι : Type*} (s : Finset ι) {A : ι → ℝ → ℝ → ℝ} (h : ∀ i ∈ s, Stek T (A i))
    :
    Stek T fun τ t => ∑ i ∈ s, A i τ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Stek.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem Stek.pair {L W : ℝ → E d → ℝ}
    (hL : MemLp (Function.uncurry L) 2 ((volume.restrict (Ioo 0 T)).prod ν))
    (hW : MemLp (Function.uncurry W) 2 ((volume.restrict (Ioo 0 T)).prod ν)) :
    Stek T fun τ t => ∫ x, L τ x * W t x ∂ν := by
  refine ⟨?_, (hL.integrable_mul hW).integral_prod_left, fun b hb => steklov hL hW hb⟩
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Integrable (fun x => W t x ^ 2) ν :=
    hW.integrable_sq.prod_right_ae
  filter_upwards [h1, hW.aestronglyMeasurable.prodMk_left] with t h2 h3
  exact pair_int hL ((memLp_two_iff_integrable_sq h3).2 h2)

omit [IsFiniteMeasure ν] in
/-- Dominated convergence in `L²`. -/
private theorem dom_L2 {f : ℕ → E d → ℝ} {F : E d → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) ν)
    (hF : MemLp F 2 ν) (h : ∀ n x, |f n x| ≤ |F x|)
    (h0 : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂ν) atTop (𝓝 (∫⁻ _, 0 ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖F x‖ₑ ^ 2)
      (fun n => (hf n).eNorm.pow_const 2) (fun n => .of_forall fun x => ?_) ?_ ?_
    · exact pow_le_pow_left' (eNorm_le_iff_norm_le.2 (h n x)) 2
    · have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hF.aestronglyMeasurable
      simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at this
      rw [← this]
      exact ENNReal.pow_ne_top hF.eLpNorm_ne_top
    · filter_upwards [h0] with x hx
      have := (ENNReal.continuous_pow 2).tendsto _ |>.comp (hx.eNorm)
      simpa [Function.comp_def] using this
  rw [lintegral_zero] at h1
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞) |>.comp h1
  simp only [ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at h2
  refine h2.congr fun n => ?_
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (hf n)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at this
  rw [Function.comp_apply, ← this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

private theorem partialDeriv_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {η : E d → ℝ}
    (hη : ContDiff ℝ ∞ η) (i : Fin d) (x : E d) :
    partialDeriv i (fun x => g (η x)) x = deriv g (η x) * partialDeriv i η x := by
  have h1 := ((hg.differentiable (by simp)) (η x)).hasDerivAt.comp_hasFDerivAt x
    ((hη.differentiable (by simp)) x).hasFDerivAt
  simp only [partialDeriv]
  rw [show (fun x => g (η x)) = g ∘ η from rfl, h1.fderiv]
  simp

private theorem test_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) {η : E d → ℝ}
    (hη : IsTestFunctionOn univ η) : IsTestFunctionOn univ fun x => g (η x) :=
  ⟨hg.comp hη.1, hη.2.1.comp_left hg0, subset_univ _⟩

private theorem test_memLp {η : E d → ℝ} (hη : IsTestFunctionOn univ η) : MemLp η 2 ν :=
  (hη.1.continuous.memLp_top_of_hasCompactSupport hη.2.1 ν).mono_exponent le_top

private theorem testD_memLp {η : E d → ℝ} (hη : IsTestFunctionOn univ η) (i : Fin d) :
    MemLp (partialDeriv i η) 2 ν := by
  have h1 : Continuous (partialDeriv i η) :=
    (hη.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (h1.memLp_top_of_hasCompactSupport (hη.2.1.fderiv_apply ℝ _) ν).mono_exponent le_top

omit [IsFiniteMeasure ν] in
private theorem lip_lim {g : ℝ → ℝ} {C : ℝ≥0} (hC : LipschitzWith C g) {p : ℕ → E d → ℝ}
    {f : E d → ℝ}
    (hp : ∀ n, AEStronglyMeasurable (p n) ν) (hf : AEStronglyMeasurable f ν)
    (h : Tendsto (fun n => eLpNorm (p n - f) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => g (p n x)) - fun x => g (f x)) 2 ν) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (p n - f) 2 ν) atTop (𝓝 (C * 0)) :=
    ENNReal.Tendsto.const_mul h (.inr (by simp))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    ((hC.continuous.comp_aestronglyMeasurable (hp n)).sub
      (hC.continuous.comp_aestronglyMeasurable hf)) (.of_forall fun x => ?_) 2
  have := hC.dist_le_mul (p n x) (f x)
  rw [Real.dist_eq, Real.dist_eq] at this
  rw [← NNReal.coe_le_coe]
  simpa using this

/-- Test functions that approximate `g ∘ f`, its gradient and its trace. -/
private theorem comp_approx (D : C2Domain d) (hd : 2 ≤ d) {f : E d → ℝ} {Df : Fin d → E d → ℝ}
    {b : E d → ℝ} (hf : IsH1 D.carrier f Df) (hb : MemLp b 2 D.surface)
    (hG : ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
      ∫ x in D.carrier, (f x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Df i x * Φ i x) =
        ∫ x, b x * ∑ i, Φ i x * D.normal x i ∂D.surface)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) {C : ℝ≥0} (hC : ∀ r, ‖deriv g r‖ ≤ C) :
    ∃ η : ℕ → E d → ℝ, (∀ n, IsTestFunctionOn univ (η n)) ∧
      Tendsto (fun n => eLpNorm (η n - fun x => g (f x)) 2 (volume.restrict D.carrier))
        atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (η n) - fun x => deriv g (f x) * Df i x) 2
        (volume.restrict D.carrier)) atTop (𝓝 0)) ∧
      Tendsto (fun n => eLpNorm (η n - fun x => g (b x)) 2 D.surface) atTop (𝓝 0) := by
  obtain ⟨p, hp, h0, h1⟩ := density D (by omega) hf
  have h2 := trace_tendsto D hd hf hb hG hp h0 h1
  obtain ⟨n, hn, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h0).exists_seq_tendsto_ae
  have hlip : LipschitzWith C g := lipschitzWith_of_nnNorm_deriv_le (hg.differentiable (by simp))
    fun r => NNReal.coe_le_coe.1 (hC r)
  have hdc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hpm (k : ℕ) (μ : Measure (E d)) : AEStronglyMeasurable (p k) μ :=
    (hp k).1.continuous.aestronglyMeasurable
  have hsub {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
      Tendsto (fun k => u (n k)) atTop (𝓝 0) := hu.comp hn.tendsto_atTop
  refine ⟨fun k x => g (p (n k) x), fun k => test_comp hg hg0 (hp _), ?_, fun i => ?_, ?_⟩
  · exact lip_lim hlip (fun k => hpm _ _) hf.1.aestronglyMeasurable (hsub h0)
  · have hD := hf.2 i
    have k1 : Tendsto (fun k => (C : ℝ≥0∞) * eLpNorm (partialDeriv i (p (n k)) - Df i) 2
        (volume.restrict D.carrier)) atTop (𝓝 (C * 0)) :=
      ENNReal.Tendsto.const_mul (hsub (h1 i)) (.inr (by simp))
    have hpd (k : ℕ) : Continuous (partialDeriv i (p k)) :=
      ((hp k).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have k2 : Tendsto (fun k => eLpNorm (fun x => (deriv g (p (n k) x) - deriv g (f x)) * Df i x) 2
        (volume.restrict D.carrier)) atTop (𝓝 0) := by
      refine dom_L2 (F := fun x => (2 * C) * Df i x) (fun k => ?_) (hD.1.const_mul _)
        (fun k x => ?_) ?_
      · exact ((hdc.comp_aestronglyMeasurable (hpm _ _)).sub
          (hdc.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)).mul hD.1.aestronglyMeasurable
      · rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have e1 := hC (p (n k) x)
        have e2 := hC (f x)
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * C by positivity)]
        rw [Real.norm_eq_abs] at e1 e2
        exact (abs_sub _ _).trans (by linarith)
      · filter_upwards [hae] with x hx
        have := (((hdc.tendsto (f x)).comp hx).sub_const (deriv g (f x))).mul_const (Df i x)
        simpa using this
    rw [mul_zero] at k1
    have k3 := k1.add k2
    rw [add_zero] at k3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k3 (fun _ => zero_le)
      fun k => ?_
    have e : (partialDeriv i fun x => g (p (n k) x)) - (fun x => deriv g (f x) * Df i x) =
        (fun x => deriv g (p (n k) x) * (partialDeriv i (p (n k)) x - Df i x)) +
          fun x => (deriv g (p (n k) x) - deriv g (f x)) * Df i x := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, partialDeriv_comp hg (hp _).1]
      ring
    rw [e]
    have m1 : AEStronglyMeasurable
        (fun x => deriv g (p (n k) x) * (partialDeriv i (p (n k)) x - Df i x))
        (volume.restrict D.carrier) := (hdc.comp_aestronglyMeasurable (hpm _ _)).mul
      ((hpd _).aestronglyMeasurable.sub hD.1.aestronglyMeasurable)
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add_left ?_ _)
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul m1 (.of_forall fun x => ?_) 2
    rw [nnNorm_mul]
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.1 (hC _)) (by positivity)
  · exact lip_lim hlip (fun k => hpm _ _) hb.aestronglyMeasurable (hsub h2)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma
variable {d : ℕ}

private theorem convex_ineq {g j : ℝ → ℝ} (hm : Monotone g) (hj : ∀ r, HasDerivAt j (g r) r)
    (a b : ℝ) :
    j b - j a ≤ g b * (b - a) := by
  have hc : Continuous j := continuous_iff_continuousAt.2 fun r => (hj r).continuousAt
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope j g h hc.continuousOn fun x _ => hj x
    rw [eq_div_iff (by linarith)] at hc2
    rw [← hc2]
    exact mul_le_mul_of_nonneg_right (hm hc1.2.le) (by linarith)
  · simp
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope j g h hc.continuousOn fun x _ => hj x
    rw [eq_div_iff (by linarith)] at hc2
    have := mul_le_mul_of_nonneg_right (hm hc1.1.le) (show 0 ≤ a - b by linarith)
    linarith

/-- The functional of the weak form is integrable in time and splits into pairings. -/
private theorem pair_form (D : C2Domain d) (hd : 2 ≤ d) {T : ℝ} {Dy : Fin d → ℝ → E d → ℝ}
    {k b : ℝ → E d → ℝ}
    (hDQ : ∀ i, MemLp (Function.uncurry (Dy i)) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)))
    (hk : MemLp (Function.uncurry k) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)))
    (hb : MemLp (Function.uncurry b) 2 ((volume.restrict (Ioo 0 T)).prod D.surface))
    {η : E d → ℝ} (hη : IsTestFunctionOn univ η) :
    IntegrableOn (fun τ => (∫ x in D.carrier, (∑ i, Dy i τ x * partialDeriv i η x + k τ x * η x)) +
      ∫ x, b τ x * η x ∂D.surface) (Ioo 0 T) ∧
    (fun τ => (∫ x in D.carrier, (∑ i, Dy i τ x * partialDeriv i η x + k τ x * η x)) +
      ∫ x, b τ x * η x ∂D.surface) =ᵐ[volume.restrict (Ioo 0 T)] fun τ =>
        ∑ i, (∫ x in D.carrier, Dy i τ x * partialDeriv i η x) +
        (∫ x in D.carrier, k τ x * η x) + ∫ x, b τ x * η x ∂D.surface := by
  have hfΩ : IsFiniteMeasure (volume.restrict D.carrier) :=
    ⟨by simpa using D.isBounded.measure_lt_top (μ := volume)⟩
  have hfS : IsFiniteMeasure D.surface := surface_finite D hd
  have hη2 {μ : Measure (E d)} [IsFiniteMeasure μ] : MemLp η 2 μ := test_memLp hη
  have hη3 (i : Fin d) : MemLp (partialDeriv i η) 2 (volume.restrict D.carrier) :=
    testD_memLp hη i
  have hq : (fun τ => (∫ x in D.carrier, (∑ i, Dy i τ x * partialDeriv i η x + k τ x * η x)) +
      ∫ x, b τ x * η x ∂D.surface) =ᵐ[volume.restrict (Ioo 0 T)] fun τ =>
        ∑ i, (∫ x in D.carrier, Dy i τ x * partialDeriv i η x) +
        (∫ x in D.carrier, k τ x * η x) + ∫ x, b τ x * η x ∂D.surface := by
    have k1 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), ∀ i,
        Integrable (fun x => Dy i τ x * partialDeriv i η x) (volume.restrict D.carrier) :=
      ae_all_iff.2 fun i => ((hDQ i).integrable_mul ((hη3 i).comp_snd _)).prod_right_ae
    have k2 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
        Integrable (fun x => k τ x * η x) (volume.restrict D.carrier) :=
      (hk.integrable_mul (hη2.comp_snd _)).prod_right_ae
    filter_upwards [k1, k2] with τ e1 e2
    rw [integral_add (integrable_finsetSum _ fun i _ => e1 i) e2,
      integral_finsetSum _ fun i _ => e1 i]
  refine ⟨Integrable.congr ?_ hq.symm, hq⟩
  exact ((integrable_finsetSum _ fun i _ => pair_int (hDQ i) (hη3 i)).add
    (pair_int hk hη2)).add (pair_int hb hη2)

/-- The chain rule inequality `∫ j(y(t)) - ∫ j(y₀) ≤ -∫₀ᵗ ⟨ℓ, g(y)⟩` for `j' = g` nondecreasing. -/
private theorem chain_ineq (D : C2Domain d) (hd : 2 ≤ d) {T : ℝ} {y : ℝ → E d → ℝ}
    {y₀ : E d → ℝ} {Dy : Fin d → ℝ → E d → ℝ} {yb k b : ℝ → E d → ℝ}
    (hy : ∀ t ∈ Icc 0 T, MemLp (y t) 2 (volume.restrict D.carrier))
    (hy₀ : MemLp y₀ 2 (volume.restrict D.carrier))
    (hgrad : ∀ i, D.IsSliceDeriv T i y (Dy i))
    (hk : MemLp (Function.uncurry k) 2 (volume.restrict (cylinder T D.carrier)))
    (hb : MemLp (Function.uncurry b) 2 ((volume.restrict (Ioo 0 T)).prod D.surface))
    (hyb : MemLp (Function.uncurry yb) 2 ((volume.restrict (Ioo 0 T)).prod D.surface))
    (htr : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ Φ : Fin d → E d → ℝ,
      (∀ i, IsTestFunctionOn univ (Φ i)) →
      ∫ x in D.carrier, (y t x * ∑ i, partialDeriv i (Φ i) x + ∑ i, Dy i t x * Φ i x) =
        ∫ x, yb t x * ∑ i, Φ i x * D.normal x i ∂D.surface)
    (heq : ∀ t ∈ Icc 0 T, ∀ η : E d → ℝ, IsTestFunctionOn univ η →
      (∫ x in D.carrier, y t x * η x) - (∫ x in D.carrier, y₀ x * η x) +
        ∫ τ in Ioc 0 t, ((∫ x in D.carrier, (∑ i, Dy i τ x * partialDeriv i η x + k τ x * η x)) +
          ∫ x, b τ x * η x ∂D.surface) = 0)
    {g j : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hm : Monotone g) {C : ℝ≥0}
    (hC : ∀ r, ‖deriv g r‖ ≤ C) (hj : ∀ r, HasDerivAt j (g r) r) (hj0 : j 0 = 0) :
    IntegrableOn (fun τ => ∑ i, (∫ x in D.carrier, Dy i τ x * (deriv g (y τ x) * Dy i τ x)) +
      (∫ x in D.carrier, k τ x * g (y τ x)) + ∫ x, b τ x * g (yb τ x) ∂D.surface) (Ioo 0 T) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in D.carrier, j (y t x)) - ∫ x in D.carrier, j (y₀ x) ≤
        -∫ τ in Ioc 0 t, (∑ i, (∫ x in D.carrier, Dy i τ x * (deriv g (y τ x) * Dy i τ x)) +
          (∫ x in D.carrier, k τ x * g (y τ x)) + ∫ x, b τ x * g (yb τ x) ∂D.surface) := by
  have hfΩ : IsFiniteMeasure (volume.restrict D.carrier) :=
    ⟨by simpa using D.isBounded.measure_lt_top (μ := volume)⟩
  have hfS : IsFiniteMeasure D.surface := surface_finite D hd
  have hlip : LipschitzWith C g := lipschitzWith_of_nnNorm_deriv_le (hg.differentiable (by simp))
    fun r => NNReal.coe_le_coe.1 (hC r)
  have hdc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hjc : Continuous j := continuous_iff_continuousAt.2 fun r => (hj r).continuousAt
  have hgr (r : ℝ) : |g r| ≤ C * |r| := by
    have := hlip.dist_le_mul r 0
    simpa [Real.dist_eq, hg0] using this
  have hjr (r : ℝ) : |j r| ≤ C * r ^ 2 := by
    have h1 := convex_ineq hm hj 0 r
    have h2 := convex_ineq hm hj r 0
    rw [hj0, sub_zero, sub_zero] at h1
    rw [hj0, hg0, zero_mul] at h2
    rw [abs_of_nonneg (by linarith)]
    calc j r ≤ |g r| * |r| := h1.trans ((le_abs_self _).trans (abs_mul _ _).le)
      _ ≤ C * |r| * |r| := mul_le_mul_of_nonneg_right (hgr r) (abs_nonneg _)
      _ = C * r ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  have hj2 {μ : Measure (E d)} {f : E d → ℝ} (hf : MemLp f 2 μ) :
      Integrable (fun x => j (f x)) μ :=
    (hf.integrable_sq.const_mul (C : ℝ)).mono'
      (hjc.comp_aestronglyMeasurable hf.aestronglyMeasurable) (.of_forall fun x => hjr _)
  have hg2 {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
      MemLp (fun x => g (f x)) 2 μ :=
    hf.of_le_mul (c := C) (hg.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun x => hgr _)
  rw [cyl_measure] at hk
  have hyQ (i : Fin d) : MemLp (Function.uncurry y) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)) := by
    rw [← cyl_measure]; exact (hgrad i).1
  have hyQ := hyQ ⟨0, by omega⟩
  have hDQ (i : Fin d) : MemLp (Function.uncurry (Dy i)) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)) := by
    rw [← cyl_measure]; exact (hgrad i).2.1
  have hWQ (i : Fin d) : MemLp (Function.uncurry fun t x => deriv g (y t x) * Dy i t x) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)) :=
    (hDQ i).of_le_mul (c := C) ((hdc.comp_aestronglyMeasurable hyQ.aestronglyMeasurable).mul
      (hDQ i).aestronglyMeasurable) (.of_forall fun x => by
        simp only [Function.uncurry]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hgQ : MemLp (Function.uncurry fun t x => g (y t x)) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)) := hg2 hyQ
  have hgb : MemLp (Function.uncurry fun t x => g (yb t x)) 2
      ((volume.restrict (Ioo 0 T)).prod D.surface) := hg2 hyb
  let A (τ t : ℝ) : ℝ := ∑ i, (∫ x in D.carrier, Dy i τ x * (deriv g (y t x) * Dy i t x)) +
    (∫ x in D.carrier, k τ x * g (y t x)) + ∫ x, b τ x * g (yb t x) ∂D.surface
  have hA : Stek T A := ((Stek.sum Finset.univ fun i _ => Stek.pair (hDQ i) (hWQ i)).add
    (Stek.pair hk hgQ)).add (Stek.pair hb hgb)
  refine ⟨hA.2.1, ?_⟩
  -- the values of the functional, extended to negative times
  let Y (t : ℝ) : E d → ℝ := if t ≤ 0 then y₀ else y t
  have hY0 (t : ℝ) (ht : t ≤ 0) : Y t = y₀ := ite_eq_left ht
  have hY1 (t : ℝ) (ht : 0 < t) : Y t = y t := ite_eq_right (not_le.2 ht)
  have hYm (t : ℝ) (ht : t ≤ T) : MemLp (Y t) 2 (volume.restrict D.carrier) := by
    rcases le_or_gt t 0 with h | h
    · rw [hY0 t h]; exact hy₀
    · rw [hY1 t h]; exact hy t ⟨h.le, ht⟩
  let J (t : ℝ) : ℝ := ∫ x in D.carrier, j (Y t x)
  have hJi : IntegrableOn J (Ioo 0 T) := by
    have h1 : Integrable (fun p : ℝ × E d => j (y p.1 p.2))
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)) :=
      (hyQ.integrable_sq.const_mul (C : ℝ)).mono'
        (hjc.comp_aestronglyMeasurable hyQ.aestronglyMeasurable) (.of_forall fun x => hjr _)
    refine h1.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [J, hY1 t ht.1]
  -- the pairings with a fixed function
  let ℓ (w : E d → ℝ) (Dw : Fin d → E d → ℝ) (wb : E d → ℝ) (I : Set ℝ) : ℝ :=
    ∑ i, (∫ τ in I, ∫ x in D.carrier, Dy i τ x * Dw i x) +
      (∫ τ in I, ∫ x in D.carrier, k τ x * w x) + ∫ τ in I, ∫ x, b τ x * wb x ∂D.surface
  have hℓ {w : E d → ℝ} {Dw : Fin d → E d → ℝ} {wb : E d → ℝ}
      (hw : MemLp w 2 (volume.restrict D.carrier))
      (hDw : ∀ i, MemLp (Dw i) 2 (volume.restrict D.carrier)) (hwb : MemLp wb 2 D.surface)
      {I : Set ℝ} (hI : I ⊆ Ioo 0 T) : ∫ τ in I, (∑ i, (∫ x in D.carrier, Dy i τ x * Dw i x) +
        (∫ x in D.carrier, k τ x * w x) + ∫ x, b τ x * wb x ∂D.surface) = ℓ w Dw wb I := by
    have i1 (i : Fin d) := (pair_int (hDQ i) (hDw i)).mono_set hI
    have i2 := (pair_int hk hw).mono_set hI
    have i3 := (pair_int hb hwb).mono_set hI
    have i4 : IntegrableOn (fun τ => ∑ i, ∫ x in D.carrier, Dy i τ x * Dw i x) I :=
      integrable_finsetSum _ fun i _ => i1 i
    have i5 : IntegrableOn (fun τ => ∑ i, (∫ x in D.carrier, Dy i τ x * Dw i x) +
        ∫ x in D.carrier, k τ x * w x) I := i4.add i2
    rw [integral_add i5 i3, integral_add i4 i2, integral_finsetSum _ fun i _ => i1 i]
  -- the equation on `(s, t]`
  have hinc {η : E d → ℝ} (hη : IsTestFunctionOn univ η) {s t : ℝ} (hst : s ≤ t)
      (ht : t ∈ Ioo 0 T) : ∫ x in D.carrier, (y t x - Y s x) * η x =
        -ℓ η (fun i => partialDeriv i η) η (Ioc (max 0 s) t) := by
    let q (τ : ℝ) : ℝ := (∫ x in D.carrier, (∑ i, Dy i τ x * partialDeriv i η x + k τ x * η x)) +
      ∫ x, b τ x * η x ∂D.surface
    have hη2 {μ : Measure (E d)} [IsFiniteMeasure μ] : MemLp η 2 μ := test_memLp hη
    have hη3 (i : Fin d) : MemLp (partialDeriv i η) 2 (volume.restrict D.carrier) :=
      testD_memLp hη i
    obtain ⟨hqi, hq⟩ := pair_form D hd hDQ hk hb hη
    have hs' : max 0 s ≤ t := max_le ht.1.le hst
    have hsub : Ioc 0 t ⊆ Ioo 0 T := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have hsub' : Ioc (max 0 s) t ⊆ Ioo 0 T := (Ioc_subset_Ioc_left (le_max_left _ _)).trans hsub
    have e1 := heq t ⟨ht.1.le, ht.2.le⟩ η hη
    have e2 : (∫ x in D.carrier, Y s x * η x) - (∫ x in D.carrier, y₀ x * η x) +
        ∫ τ in Ioc 0 (max 0 s), q τ = 0 := by
      rcases le_or_gt s 0 with h | h
      · simp [hY0 s h, max_eq_left h]
      · rw [hY1 s h, max_eq_right h.le]
        exact heq s ⟨h.le, hst.trans ht.2.le⟩ η hη
    have e3 : ∫ τ in Ioc 0 t, q τ = (∫ τ in Ioc 0 (max 0 s), q τ) +
        ∫ τ in Ioc (max 0 s) t, q τ := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hqi.mono_set ((Ioc_subset_Ioc_right hs').trans hsub)) (hqi.mono_set hsub'),
        Ioc_union_Ioc_eq_Ioc (le_max_left _ _) hs']
    have e4 : ∫ τ in Ioc (max 0 s) t, q τ =
        ℓ η (fun i => partialDeriv i η) η (Ioc (max 0 s) t) := by
      rw [← hℓ hη2 hη3 hη2 hsub']
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub' hq)
    have i1 : Integrable (fun x => y t x * η x) (volume.restrict D.carrier) :=
      (hy t ⟨ht.1.le, ht.2.le⟩).integrable_mul hη2
    have i2 : Integrable (fun x => Y s x * η x) (volume.restrict D.carrier) :=
      (hYm s (hst.trans ht.2.le)).integrable_mul hη2
    have e5 : ∫ x in D.carrier, (y t x - Y s x) * η x =
        (∫ x in D.carrier, y t x * η x) - ∫ x in D.carrier, Y s x * η x := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (.of_forall fun x => sub_mul _ _ _)
    rw [e5, ← e4]
    change (∫ x in D.carrier, y t x * η x) - (∫ x in D.carrier, y₀ x * η x) +
      ∫ τ in Ioc 0 t, q τ = 0 at e1
    linarith
  -- the increments of the functional
  have hkey : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ s ≤ t,
      J t - J s ≤ -∫ τ in Ioc (max 0 s) t, A τ t := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (yb t) 2 D.surface := by
      filter_upwards [hyb.integrable_sq.prod_right_ae, hyb.aestronglyMeasurable.prodMk_left]
        with t e1 e2 using (memLp_two_iff_integrable_sq e2).2 e1
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i,
        MemLp (Dy i t) 2 (volume.restrict D.carrier) := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [(hDQ i).integrable_sq.prod_right_ae,
        (hDQ i).aestronglyMeasurable.prodMk_left] with t e1 e2
        using (memLp_two_iff_integrable_sq e2).2 e1
    have h3 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i,
        IsWeakPartialDerivOn D.carrier i (y t) (Dy i t) := ae_all_iff.2 fun i => (hgrad i).2.2
    filter_upwards [h1, h2, h3, htr, ae_restrict_mem measurableSet_Ioo]
      with t hbt hDt hwt hGt ht s hst
    have hyt := hy t ⟨ht.1.le, ht.2.le⟩
    have hYs := hYm s (hst.trans ht.2.le)
    obtain ⟨η, hη, l0, l1, l2⟩ := comp_approx D hd (f := y t) (Df := fun i => Dy i t)
      ⟨hyt, fun i => ⟨hDt i, hwt i⟩⟩ hbt hGt hg hg0 hC
    have hsub : Ioc (max 0 s) t ⊆ Ioo 0 T := fun τ hτ =>
      ⟨(le_max_left _ _).trans_lt hτ.1, hτ.2.trans_lt ht.2⟩
    have m1 : MemLp (fun x => g (y t x)) 2 (volume.restrict D.carrier) := hg2 hyt
    have m2 (i : Fin d) : MemLp (fun x => deriv g (y t x) * Dy i t x) 2
        (volume.restrict D.carrier) :=
      (hDt i).of_le_mul (c := C) ((hdc.comp_aestronglyMeasurable hyt.aestronglyMeasurable).mul
        (hDt i).aestronglyMeasurable) (.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    have m3 : MemLp (fun x => g (yb t x)) 2 D.surface := hg2 hbt
    have t1 : Tendsto (fun n => ∫ x in D.carrier, (y t x - Y s x) * η n x) atTop
        (𝓝 (∫ x in D.carrier, (y t x - Y s x) * g (y t x))) :=
      l2_pair (hyt.sub hYs) (fun n => test_memLp (hη n)) m1 l0
    have t2 : Tendsto (fun n => ℓ (η n) (fun i => partialDeriv i (η n)) (η n) (Ioc (max 0 s) t))
        atTop (𝓝 (ℓ (fun x => g (y t x)) (fun i x => deriv g (y t x) * Dy i t x)
          (fun x => g (yb t x)) (Ioc (max 0 s) t))) :=
      ((tendsto_finsetSum _ fun i _ => pair_lim (hDQ i) (fun n => testD_memLp (hη n) i) (m2 i)
        (l1 i) hsub).add (pair_lim hk (fun n => test_memLp (hη n)) m1 l0 hsub)).add
        (pair_lim hb (fun n => test_memLp (hη n)) m3 l2 hsub)
    have t3 := tendsto_nhds_unique t1 (t2.neg.congr fun n => (hinc (hη n) hst ht).symm)
    have t4 : ∫ τ in Ioc (max 0 s) t, A τ t = ℓ (fun x => g (y t x))
        (fun i x => deriv g (y t x) * Dy i t x) (fun x => g (yb t x)) (Ioc (max 0 s) t) :=
      hℓ m1 m2 m3 hsub
    rw [t4, ← t3]
    simp only [J, hY1 t ht.1]
    rw [← integral_sub (hj2 hyt) (hj2 hYs)]
    refine integral_mono ((hj2 hyt).sub (hj2 hYs)) ((hyt.sub hYs).integrable_mul m1) fun x => ?_
    have := convex_ineq hm hj (Y s x) (y t x)
    linarith
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty (not_lt.2 hT)]
  have hJII : IntervalIntegrable J volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hJi
  filter_upwards [ae_restrict_of_ae hJII.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with t h1 ht
  have h2 := h1 (by rw [uIcc_of_le hT.le]; exact ⟨ht.1.le, ht.2.le⟩) 0 left_mem_uIcc
  have h3 := increments hJi (J₀ := ∫ x in D.carrier, j (y₀ x))
    (fun s hs => by simp only [J, hY0 s hs]) hkey ht h2 (hA.2.2 t ht).1 (hA.2.2 t ht).2
  simpa only [J, hY1 t ht.1] using h3

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma
variable {d : ℕ}

/-- A smooth ramp and its primitive. -/
private theorem exists_ramp : ∃ (g j : ℝ → ℝ) (C : ℝ≥0), ContDiff ℝ ∞ g ∧ Monotone g ∧
    (∀ r, ‖deriv g r‖ ≤ C) ∧ (∀ r, HasDerivAt j (g r) r) ∧ (∀ r ≤ 0, g r = 0) ∧
    (∀ r ≤ 0, j r = 0) ∧ (∀ r, 0 < r → 0 < g r) ∧ ∀ r, 0 < r → 0 < j r := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hd (r : ℝ) : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, Real.smoothTransition u)
      (Real.smoothTransition r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
      (Real.smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
      Real.smoothTransition.continuousAt
  refine ⟨Real.smoothTransition, fun x => ∫ u in (0 : ℝ)..x, Real.smoothTransition u, ⟨C, hC0⟩,
    Real.smoothTransition.contDiff, Real.smoothTransition.monotone, fun r => ?_, hd,
    fun r hr => Real.smoothTransition.zero_of_nonpos hr, fun r hr => ?_,
    fun r hr => Real.smoothTransition.pos_of_pos hr, fun r hr => ?_⟩
  · by_cases h : r ∈ Icc (0 : ℝ) 1
    · exact hC r h
    · have h0 : deriv Real.smoothTransition r = 0 := by
        rcases lt_or_ge r 0 with h1 | h1
        · have : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h1] with x hx
              using Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
          rw [this.deriv_eq, deriv_const]
        · have h2 : 1 < r := by
            by_contra h3
            exact h ⟨h1, not_lt.1 h3⟩
          have : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h2] with x hx
              using Real.smoothTransition.one_of_one_le (le_of_lt hx)
          rw [this.deriv_eq, deriv_const]
      rw [h0, norm_zero]
      exact hC0
  · have : ∫ u in (0 : ℝ)..r, Real.smoothTransition u = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_ge hr] at hu
      exact Real.smoothTransition.zero_of_nonpos hu.2
    simpa using this
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (Real.smoothTransition.continuous.intervalIntegrable _ _)
      (fun u hu => Real.smoothTransition.pos_of_pos hu.1) hr

/-- The integral over `Ω` of a derivative of a test function on `Ω` vanishes. -/
private theorem integral_partial_zero {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTestFunctionOn Ω φ)
    (i : Fin d) : ∫ x in Ω, partialDeriv i φ x = 0 := by
  have hz : ∀ x ∉ Ω, partialDeriv i φ x = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx (h.2.2 (tsupport_fderiv_subset ℝ h'))
    simp [partialDeriv, image_eq_zero_of_notMem_tsupport this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hc : Continuous (partialDeriv i φ) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (partialDeriv i φ) volume :=
    hc.integrable_of_hasCompactSupport (h.2.1.fderiv_apply ℝ _)
  have hi' : Integrable φ volume := h.1.continuous.integrable_of_hasCompactSupport h.2.1
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : E d => (1 : ℝ)) (g := φ) (v := EuclideanSpace.single i (1 : ℝ))
    (by simp) (hi.congr (.of_forall fun x => (one_mul _).symm)) (by simpa using hi')
    (fun x _ => differentiableAt_const _) (fun x _ => h.1.differentiable (by simp) x)
  simpa [partialDeriv] using h1

/-- A slicewise almost everywhere bound holds almost everywhere on the cylinder. -/
private theorem ae_le_of_slices (D : C2Domain d) {T M : ℝ} {f : ℝ → E d → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (volume.restrict (cylinder T D.carrier)))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict D.carrier), f t x ≤ M) :
    ∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), f y.1 y.2 ≤ M := by
  rw [cyl_measure] at hf ⊢
  obtain ⟨f', hf', he⟩ := hf
  have h1 : ∀ᵐ y ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)), f' y ≤ M := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hf'.measurable measurable_const)).2 ?_
    filter_upwards [h, Measure.ae_ae_of_ae_prod he] with t e1 e2
    filter_upwards [e1, e2] with x e3 e4
    rw [← e4]
    exact e3
  filter_upwards [h1, he] with y e1 e2
  rw [← e2] at e1
  exact e1

/-- The reaction term of the lactate equation. -/
private noncomputable def react (P : Model d) (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d)
    (t : ℝ) (x : E d) : ℝ :=
  P.uptake (s.φ t x) (s.σ t x) (s.z t x) - χ.2 t x * P.S (s.φ t x) (s.z t x)

private theorem react_memLp (P : Model d) (hP : P.Hypotheses) {R cS : ℝ}
    (hS : ∀ a b, 0 ≤ P.S a b ∧ P.S a b ≤ cS) {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}
    (hχ : P.ControlBound R χ) (hs : P.IsWeakSolution χ s) :
    MemLp (Function.uncurry (react P χ s)) 2 (volume.restrict (cylinder P.T P.dom.carrier)) ∧
    ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
      -(|R| * cS) ≤ react P χ s y.1 y.2 := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  have hfin : IsFiniteMeasure (volume.restrict (cylinder P.T P.dom.carrier)) := by
    have : IsFiniteMeasure (volume.restrict P.dom.carrier) :=
      ⟨by simpa using P.dom.isBounded.measure_lt_top (μ := volume)⟩
    rw [cyl_measure]
    infer_instance
  obtain ⟨c₁, h₁⟩ := hP.k₁_bounds
  obtain ⟨a₂, b₂, ha₂, h₂⟩ := hP.k₂_bounds
  obtain ⟨M, hM⟩ := hs.σ_bounds
  have hφ := (hs.φ_grad ⟨0, hd⟩).1.aestronglyMeasurable.aemeasurable
  have hσ := (hs.σ_grad ⟨0, hd⟩).1.aestronglyMeasurable.aemeasurable
  have hz := (hs.z_grad ⟨0, hd⟩).1.aestronglyMeasurable.aemeasurable
  have hφz := hφ.prodMk hz
  have e1 := hP.k₁_contDiff.continuous.measurable.comp_aemeasurable hφz
  have e2 := hP.k₂_contDiff.continuous.measurable.comp_aemeasurable hφz
  have e3 := hP.S_contDiff.continuous.measurable.comp_aemeasurable hφz
  have hm : AEStronglyMeasurable (Function.uncurry (react P χ s))
      (volume.restrict (cylinder P.T P.dom.carrier)) :=
    (((e1.mul hσ).div (e2.add hσ)).sub (hχ.2.1.aemeasurable.mul e3)).aestronglyMeasurable
  have hb : ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
      -(|R| * cS) ≤ react P χ s y.1 y.2 ∧ react P χ s y.1 y.2 ≤ c₁ + |R| * cS := by
    filter_upwards [hM, hχ.2.2] with y k1 k2
    have k3 := P.uptake_mem_Icc (h₁ (s.φ y.1 y.2) (s.z y.1 y.2)).1
      (h₁ (s.φ y.1 y.2) (s.z y.1 y.2)).2 (ha₂.trans_le (h₂ (s.φ y.1 y.2) (s.z y.1 y.2)).1) k1.1
    have k4 := hS (s.φ y.1 y.2) (s.z y.1 y.2)
    have k5 : |χ.2 y.1 y.2 * P.S (s.φ y.1 y.2) (s.z y.1 y.2)| ≤ |R| * cS := by
      rw [abs_mul, abs_of_nonneg k4.1]
      exact mul_le_mul (k2.2.trans (le_abs_self R)) k4.2 k4.1 (abs_nonneg _)
    rw [abs_le] at k5
    unfold react
    constructor <;> linarith [k3.1, k3.2, k5.1, k5.2]
  refine ⟨MemLp.of_bound hm (|c₁| + |R| * cS) ?_, hb.mono fun y h => h.1⟩
  filter_upwards [hb] with y h
  rw [Real.norm_eq_abs, abs_le]
  have h1 := le_abs_self c₁
  have h2 := abs_nonneg c₁
  constructor <;> simp only [Function.uncurry] <;> linarith [h.1, h.2]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma
variable {d : ℕ}

/-- The lactate stays below `M₀ + |R| S* T`. -/
private theorem sigma_le (P : Model d) (hP : P.Hypotheses) {R cS : ℝ}
    (hS : ∀ a b, 0 ≤ P.S a b ∧ P.S a b ≤ cS) {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}
    (hχ : P.ControlBound R χ) (hs : P.IsWeakSolution χ s) :
    ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
      s.σ y.1 y.2 ≤ P.M₀ + |R| * cS * P.T := by
  have hd : 2 ≤ d := by rcases hP.dim with h | h <;> omega
  have hfΩ : IsFiniteMeasure (volume.restrict P.dom.carrier) :=
    ⟨by simpa using P.dom.isBounded.measure_lt_top (μ := volume)⟩
  have hfS : IsFiniteMeasure P.dom.surface := surface_finite P.dom hd
  have hT := hP.T_pos
  set K := |R| * cS with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) ((hS 0 0).1.trans (hS 0 0).2)
  obtain ⟨g, j, C, hg, hm, hC, hj, hg0, hj0, hgp, hjp⟩ := exists_ramp
  obtain ⟨hr2, hrK⟩ := react_memLp P hP hS hχ hs
  have hσQ := (hs.σ_grad ⟨0, by omega⟩).1
  let m (t : ℝ) : ℝ := P.M₀ + K * t
  have hmc : Continuous m := by fun_prop
  have hmQ {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] :
      MemLp (fun p : ℝ × X => m p.1) 2 ((volume.restrict (Ioo 0 P.T)).prod ν) := by
    refine MemLp.of_bound (hmc.measurable.comp measurable_fst).aestronglyMeasurable
      (P.M₀ + K * P.T) ?_
    have h1 : ∀ᵐ p ∂((volume.restrict (Ioo 0 P.T)).prod ν), p.1 ∈ Ioo 0 P.T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    have h2 := mul_le_mul_of_nonneg_left hp.2.le hK0
    have h3 := mul_nonneg hK0 hp.1.le
    rw [Real.norm_of_nonneg (by simp only [m]; linarith [hP.M₀_pos])]
    simp only [m]
    linarith
  have hσQ' := hσQ
  rw [cyl_measure] at hσQ'
  -- the shifted problem
  have hy (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      MemLp (fun x => s.σ t x - m t) 2 (volume.restrict P.dom.carrier) :=
    (hs.σ_slice t ht).sub (memLp_const _)
  have hgrad (i : Fin d) : P.dom.IsSliceDeriv P.T i (fun t x => s.σ t x - m t) (s.Dσ i) := by
    refine ⟨?_, (hs.σ_grad i).2.1, ?_⟩
    · rw [cyl_measure]
      exact hσQ'.sub hmQ
    · filter_upwards [(hs.σ_grad i).2.2, ae_restrict_mem measurableSet_Ioo] with t ht ht' φ hφ
      have hφ2 : MemLp (partialDeriv i φ) 2 (volume.restrict P.dom.carrier) :=
        testD_memLp ⟨hφ.1, hφ.2.1, subset_univ _⟩ i
      have i1 : Integrable (fun x => s.σ t x * partialDeriv i φ x)
          (volume.restrict P.dom.carrier) :=
        (hs.σ_slice t ⟨ht'.1.le, ht'.2.le⟩).integrable_mul hφ2
      have i2 : Integrable (fun x => m t * partialDeriv i φ x) (volume.restrict P.dom.carrier) :=
        (hφ2.integrable (by norm_num)).const_mul _
      simp only [sub_mul]
      rw [integral_sub i1 i2, integral_const_mul, integral_partial_zero hφ i, mul_zero, sub_zero]
      exact ht φ hφ
  have hk : MemLp (Function.uncurry fun t x => react P χ s t x + K) 2
      (volume.restrict (cylinder P.T P.dom.carrier)) := by
    have hf : IsFiniteMeasure (volume.restrict (cylinder P.T P.dom.carrier)) := by
      rw [cyl_measure]; infer_instance
    exact hr2.add (memLp_const K)
  have hb : MemLp (Function.uncurry fun t x => s.σb t x - P.σΓ t x) 2
      ((volume.restrict (Ioo 0 P.T)).prod P.dom.surface) := hs.σb_memLp.sub hP.σΓ_memLp
  have hyb : MemLp (Function.uncurry fun t x => s.σb t x - m t) 2
      ((volume.restrict (Ioo 0 P.T)).prod P.dom.surface) := hs.σb_memLp.sub hmQ
  have hσbt : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), MemLp (s.σb t) 2 P.dom.surface := by
    filter_upwards [hs.σb_memLp.integrable_sq.prod_right_ae,
      hs.σb_memLp.aestronglyMeasurable.prodMk_left] with t e1 e2
      using (memLp_two_iff_integrable_sq e2).2 e1
  have hDt : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i,
      MemLp (s.Dσ i t) 2 (volume.restrict P.dom.carrier) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := (hs.σ_grad i).2.1
    rw [cyl_measure] at h1
    filter_upwards [h1.integrable_sq.prod_right_ae, h1.aestronglyMeasurable.prodMk_left]
      with t e1 e2 using (memLp_two_iff_integrable_sq e2).2 e1
  have hνc (i : Fin d) : AEStronglyMeasurable (fun x => P.dom.normal x i) P.dom.surface := by
    have h1 : Continuous (gradient P.dom.ρ) :=
      (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
        (P.dom.contDiff_ρ.continuous_fderiv (by simp))
    have h2 : Measurable P.dom.normal := by
      have : P.dom.normal = fun x => ‖gradient P.dom.ρ x‖⁻¹ • gradient P.dom.ρ x := rfl
      rw [this]
      exact h1.norm.measurable.inv.smul h1.measurable
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h2).aestronglyMeasurable
  have hνb (x : E d) (i : Fin d) : ‖P.dom.normal x i‖ ≤ 1 := by
    refine (PiLp.norm_apply_le (P.dom.normal x) i).trans ?_
    rw [C2Domain.normal, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have htr : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ Φ : Fin d → E d → ℝ,
      (∀ i, IsTestFunctionOn univ (Φ i)) →
      ∫ x in P.dom.carrier, ((s.σ t x - m t) * ∑ i, partialDeriv i (Φ i) x +
          ∑ i, s.Dσ i t x * Φ i x) =
        ∫ x, (s.σb t x - m t) * ∑ i, Φ i x * P.dom.normal x i ∂P.dom.surface := by
    filter_upwards [hs.σb_trace, hσbt, hDt, ae_restrict_mem measurableSet_Ioo]
      with t h1 h2 h3 ht Φ hΦ
    have e1 := h1 Φ hΦ
    have e2 := gauss_green P.dom hd Φ (fun i => (hΦ i).1.of_le (by simp)) fun i => (hΦ i).2.1
    have k1 : MemLp (fun x => ∑ i, partialDeriv i (Φ i) x) 2 (volume.restrict P.dom.carrier) :=
      memLp_finsetSum _ fun i _ => testD_memLp (hΦ i) i
    have k2 : MemLp (fun x => ∑ i, Φ i x * P.dom.normal x i) 2 P.dom.surface := by
      refine memLp_finsetSum _ fun i _ => ?_
      refine (test_memLp (ν := P.dom.surface) (hΦ i)).of_le_mul (c := 1)
        ((test_memLp (hΦ i)).aestronglyMeasurable.mul (hνc i)) (.of_forall fun x => ?_)
      rw [norm_mul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hνb x i)
    have i1 : Integrable (fun x => s.σ t x * ∑ i, partialDeriv i (Φ i) x +
        ∑ i, s.Dσ i t x * Φ i x) (volume.restrict P.dom.carrier) :=
      ((hs.σ_slice t ⟨ht.1.le, ht.2.le⟩).integrable_mul k1).add
        (integrable_finsetSum _ fun i _ => (h3 i).integrable_mul (test_memLp (hΦ i)))
    have i2 : Integrable (fun x => m t * ∑ i, partialDeriv i (Φ i) x)
        (volume.restrict P.dom.carrier) := (k1.integrable (by norm_num)).const_mul _
    have i3 : Integrable (fun x => s.σb t x * ∑ i, Φ i x * P.dom.normal x i) P.dom.surface :=
      h2.integrable_mul k2
    have i4 : Integrable (fun x => m t * ∑ i, Φ i x * P.dom.normal x i) P.dom.surface :=
      (k2.integrable (by norm_num)).const_mul _
    have e3 : ∫ x in P.dom.carrier, ((s.σ t x - m t) * ∑ i, partialDeriv i (Φ i) x +
        ∑ i, s.Dσ i t x * Φ i x) = (∫ x in P.dom.carrier,
        (s.σ t x * ∑ i, partialDeriv i (Φ i) x + ∑ i, s.Dσ i t x * Φ i x)) -
          ∫ x in P.dom.carrier, m t * ∑ i, partialDeriv i (Φ i) x := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (.of_forall fun x => by ring)
    rw [e3, e1, integral_const_mul, e2, ← integral_const_mul, ← integral_sub i3 i4]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have hDQ (i : Fin d) : MemLp (Function.uncurry (s.Dσ i)) 2
      ((volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.dom.carrier)) := by
    rw [← cyl_measure]; exact (hs.σ_grad i).2.1
  have hr2' := hr2
  rw [cyl_measure] at hr2'
  have hk' := hk
  rw [cyl_measure] at hk'
  have heq (t : ℝ) (ht : t ∈ Icc 0 P.T) (η : E d → ℝ) (hη : IsTestFunctionOn univ η) :
      (∫ x in P.dom.carrier, (s.σ t x - m t) * η x) -
        (∫ x in P.dom.carrier, (P.σ₀ x - P.M₀) * η x) +
        ∫ τ in Ioc 0 t, ((∫ x in P.dom.carrier, (∑ i, s.Dσ i τ x * partialDeriv i η x +
          (react P χ s τ x + K) * η x)) + ∫ x, (s.σb τ x - P.σΓ τ x) * η x ∂P.dom.surface) =
        0 := by
    have e0 := hs.σ_eq t ht η hη
    have hη2 : MemLp η 2 (volume.restrict P.dom.carrier) := test_memLp hη
    have hη1 : Integrable η (volume.restrict P.dom.carrier) := hη2.integrable (by norm_num)
    obtain ⟨j1, j2⟩ := pair_form P.dom hd hDQ hr2' hb hη
    obtain ⟨-, j3⟩ := pair_form P.dom hd hDQ hk' hb hη
    have hsub : Ioo 0 t ⊆ Ioo 0 P.T := Ioo_subset_Ioo_right ht.2
    have e1 : ∫ τ in Ioc 0 t, ((∫ x in P.dom.carrier, (∑ i, s.Dσ i τ x * partialDeriv i η x +
          (react P χ s τ x + K) * η x)) + ∫ x, (s.σb τ x - P.σΓ τ x) * η x ∂P.dom.surface) =
        (∫ τ in Ioc 0 t, ((∫ x in P.dom.carrier, (∑ i, s.Dσ i τ x * partialDeriv i η x +
          react P χ s τ x * η x)) + ∫ x, (s.σb τ x - P.σΓ τ x) * η x ∂P.dom.surface)) +
          t * (K * ∫ x in P.dom.carrier, η x) := by
      have hc : ∫ _ in Ioo 0 t, (K * ∫ x in P.dom.carrier, η x) =
          t * (K * ∫ x in P.dom.carrier, η x) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le ht.1, sub_zero, smul_eq_mul]
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← hc,
        ← integral_add (j1.mono_set hsub) (integrable_const _)]
      refine integral_congr_ae ?_
      have j4 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 P.T)),
          Integrable (fun x => react P χ s τ x * η x) (volume.restrict P.dom.carrier) :=
        (hr2'.integrable_mul (hη2.comp_snd _)).prod_right_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub j2,
        ae_restrict_of_ae_restrict_of_subset hsub j3,
        ae_restrict_of_ae_restrict_of_subset hsub j4] with τ l1 l2 l3
      rw [l1, l2]
      have l4 : ∫ x in P.dom.carrier, (react P χ s τ x + K) * η x =
          (∫ x in P.dom.carrier, react P χ s τ x * η x) + K * ∫ x in P.dom.carrier, η x := by
        rw [← integral_const_mul, ← integral_add l3 (hη1.const_mul K)]
        exact integral_congr_ae (.of_forall fun x => add_mul _ _ _)
      rw [l4]
      ring
    have e2 : ∫ x in P.dom.carrier, (s.σ t x - m t) * η x =
        (∫ x in P.dom.carrier, s.σ t x * η x) - m t * ∫ x in P.dom.carrier, η x := by
      have i1 : Integrable (fun x => s.σ t x * η x) (volume.restrict P.dom.carrier) :=
        (hs.σ_slice t ht).integrable_mul hη2
      rw [← integral_const_mul, ← integral_sub i1 (hη1.const_mul (m t))]
      exact integral_congr_ae (.of_forall fun x => sub_mul _ _ _)
    have e3 : ∫ x in P.dom.carrier, (P.σ₀ x - P.M₀) * η x =
        (∫ x in P.dom.carrier, P.σ₀ x * η x) - P.M₀ * ∫ x in P.dom.carrier, η x := by
      have i1 : Integrable (fun x => P.σ₀ x * η x) (volume.restrict P.dom.carrier) :=
        hP.σ₀_memLp.integrable_mul hη2
      rw [← integral_const_mul, ← integral_sub i1 (hη1.const_mul P.M₀)]
      exact integral_congr_ae (.of_forall fun x => sub_mul _ _ _)
    have e4 (τ : ℝ) (x : E d) : ∑ i, s.Dσ i τ x * partialDeriv i η x + react P χ s τ x * η x =
        ∑ i, s.Dσ i τ x * partialDeriv i η x +
          P.uptake (s.φ τ x) (s.σ τ x) (s.z τ x) * η x -
          χ.2 τ x * P.S (s.φ τ x) (s.z τ x) * η x := by
      rw [react]; ring
    rw [e1, e2, e3]
    simp only [e4]
    simp only [m]
    linarith [e0]
  obtain ⟨-, hmain⟩ := chain_ineq P.dom hd hy (hP.σ₀_memLp.sub (memLp_const P.M₀)) hgrad hk hb hyb
    htr heq hg (hg0 0 le_rfl) hm hC hj (hj0 0 le_rfl)
  -- signs
  have hg' (r : ℝ) : 0 ≤ deriv g r := hm.deriv_nonneg
  have hgn (r : ℝ) : 0 ≤ g r := by
    rcases le_or_gt r 0 with h | h
    · exact (hg0 r h).ge
    · exact (hgp r h).le
  have hjn (r : ℝ) : 0 ≤ j r := by
    rcases le_or_gt r 0 with h | h
    · exact (hj0 r h).ge
    · exact (hjp r h).le
  have hrK' := hrK
  rw [cyl_measure] at hrK'
  have hsign : ∀ᵐ τ ∂(volume.restrict (Ioo 0 P.T)), 0 ≤
      ∑ i, (∫ x in P.dom.carrier, s.Dσ i τ x * (deriv g (s.σ τ x - m τ) * s.Dσ i τ x)) +
        (∫ x in P.dom.carrier, (react P χ s τ x + K) * g (s.σ τ x - m τ)) +
        ∫ x, (s.σb τ x - P.σΓ τ x) * g (s.σb τ x - m τ) ∂P.dom.surface := by
    filter_upwards [Measure.ae_ae_of_ae_prod hrK', Measure.ae_ae_of_ae_prod hP.σΓ_bounds,
      ae_restrict_mem measurableSet_Ioo] with τ h1 h2 hτ
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun x => ?_) ?_) ?_
    · have := mul_nonneg (hg' (s.σ τ x - m τ)) (mul_self_nonneg (s.Dσ i τ x))
      simp only [Pi.zero_apply]
      linarith
    · refine integral_nonneg_of_ae ?_
      filter_upwards [h1] with x hx
      exact mul_nonneg (by linarith) (hgn _)
    · refine integral_nonneg_of_ae ?_
      filter_upwards [h2] with x hx
      rcases le_or_gt (s.σb τ x - m τ) 0 with h | h
      · simp [hg0 _ h]
      · refine mul_nonneg ?_ (hgn _)
        have := mul_nonneg hK0 hτ.1.le
        simp only [m] at h
        linarith [hx.2]
  have hinit : ∫ x in P.dom.carrier, j (P.σ₀ x - P.M₀) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hP.σ₀_bounds] with x hx using hj0 _ (by linarith [hx.2])
  refine ae_le_of_slices P.dom hσQ.aestronglyMeasurable ?_
  have hjc : Continuous j := continuous_iff_continuousAt.2 fun r => (hj r).continuousAt
  filter_upwards [hmain, ae_restrict_mem measurableSet_Ioo] with t h1 ht
  have hsub : Ioc 0 t ⊆ Ioo 0 P.T := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have h2 : 0 ≤ ∫ τ in Ioc 0 t,
      (∑ i, (∫ x in P.dom.carrier, s.Dσ i τ x * (deriv g (s.σ τ x - m τ) * s.Dσ i τ x)) +
        (∫ x in P.dom.carrier, (react P χ s τ x + K) * g (s.σ τ x - m τ)) +
        ∫ x, (s.σb τ x - P.σΓ τ x) * g (s.σb τ x - m τ) ∂P.dom.surface) :=
    integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hsign)
  have h3 : ∫ x in P.dom.carrier, j (s.σ t x - m t) ≤ 0 := by
    have h4 := h1
    simp only [Pi.sub_apply] at h4
    rw [hinit] at h4
    linarith
  have hyt := hy t ⟨ht.1.le, ht.2.le⟩
  have hji : Integrable (fun x => j (s.σ t x - m t)) (volume.restrict P.dom.carrier) := by
    refine (hyt.integrable_sq.const_mul (C : ℝ)).mono'
      (hjc.comp_aestronglyMeasurable hyt.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hjn _)]
    have k1 := convex_ineq hm hj 0 (s.σ t x - m t)
    rw [hj0 0 le_rfl, sub_zero, sub_zero] at k1
    have k2 : |g (s.σ t x - m t)| ≤ C * |s.σ t x - m t| := by
      have hlip : LipschitzWith C g := lipschitzWith_of_nnNorm_deriv_le
        (hg.differentiable (by simp)) fun r => NNReal.coe_le_coe.1 (hC r)
      simpa [Real.dist_eq, hg0 0 le_rfl] using hlip.dist_le_mul (s.σ t x - m t) 0
    calc j (s.σ t x - m t) ≤ |g (s.σ t x - m t)| * |s.σ t x - m t| :=
          k1.trans ((le_abs_self _).trans (abs_mul _ _).le)
      _ ≤ C * |s.σ t x - m t| * |s.σ t x - m t| := mul_le_mul_of_nonneg_right k2 (abs_nonneg _)
      _ = C * (s.σ t x - m t) ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  have h5 := (integral_eq_zero_iff_of_nonneg (fun x => hjn _) hji).1
    (le_antisymm h3 (integral_nonneg fun x => hjn _))
  filter_upwards [h5] with x hx
  have h6 : s.σ t x - m t ≤ 0 := by
    by_contra h
    exact (hjp _ (not_le.1 h)).ne' hx
  have h7 := mul_le_mul_of_nonneg_left ht.2.le hK0
  simp only [m] at h6
  linarith

/-- An integral bound for almost every end point holds up to the final time. -/
private theorem bound_to_end {T B : ℝ} (hT : 0 < T) {H : ℝ → ℝ} (hHi : IntegrableOn H (Ioo 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∫ τ in (0 : ℝ)..t, H τ ≤ B) :
    ∫ τ in (0 : ℝ)..T, H τ ≤ B := by
  have hHII : IntervalIntegrable H volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hHi
  have hcont : ContinuousOn (fun t => ∫ τ in (0 : ℝ)..t, H τ) (Icc 0 T) := by
    have h0 : IntegrableOn H (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 hHII
    have := intervalIntegral.continuousOn_primitive_interval h0
    rwa [uIcc_of_le hT.le] at this
  by_contra h
  rw [not_le] at h
  have h1 : ∀ᶠ t in 𝓝[<] T, B < ∫ τ in (0 : ℝ)..t, H τ := by
    have h2 := (hcont T ⟨hT.le, le_rfl⟩).eventually (lt_mem_nhds h)
    have h3 : 𝓝[<] T = 𝓝[Ico 0 T] T := (nhdsWithin_Ico_eq_nhdsLT hT).symm
    rw [h3]
    exact h2.filter_mono (nhdsWithin_mono _ Ico_subset_Icc_self)
  obtain ⟨a, ha, ha'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).1 h1
  have ha1 : max a 0 < T := max_lt ha hT
  have hsub : Ioo (max a 0) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (le_max_right _ _)
  have h4 := ae_restrict_of_ae_restrict_of_subset hsub hae
  have h5 : ∀ᵐ _ ∂(volume.restrict (Ioo (max a 0) T)), False := by
    filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with t k1 k2
    exact absurd (ha' ⟨(le_max_left _ _).trans_lt k2.1, k2.2⟩) (not_lt.2 k1)
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at h5
  linarith

/-- The gradient bound for a bounded lactate. -/
private theorem sigma_grad_le (P : Model d) (hP : P.Hypotheses) {R cS M : ℝ} (hM0 : 0 ≤ M)
    (hS : ∀ a b, 0 ≤ P.S a b ∧ P.S a b ≤ cS) {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}
    (hχ : P.ControlBound R χ) (hs : P.IsWeakSolution χ s)
    (hM : ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), s.σ y.1 y.2 ≤ M) (i : Fin d) :
    P.dom.l2Q P.T (s.Dσ i) ≤ ENNReal.ofReal (√((∫ x in P.dom.carrier, P.σ₀ x ^ 2 / 2) +
      P.T * (|R| * cS * M * (volume.restrict P.dom.carrier).real univ +
        P.M₀ ^ 2 * P.dom.surface.real univ))) := by
  have hd : 2 ≤ d := by rcases hP.dim with h | h <;> omega
  have hfΩ : IsFiniteMeasure (volume.restrict P.dom.carrier) :=
    ⟨by simpa using P.dom.isBounded.measure_lt_top (μ := volume)⟩
  have hfS : IsFiniteMeasure P.dom.surface := surface_finite P.dom hd
  have hT := hP.T_pos
  set K := |R| * cS with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) ((hS 0 0).1.trans (hS 0 0).2)
  obtain ⟨hr2, hrK⟩ := react_memLp P hP hS hχ hs
  have hb : MemLp (Function.uncurry fun t x => s.σb t x - P.σΓ t x) 2
      ((volume.restrict (Ioo 0 P.T)).prod P.dom.surface) := hs.σb_memLp.sub hP.σΓ_memLp
  have heq (t : ℝ) (ht : t ∈ Icc 0 P.T) (η : E d → ℝ) (hη : IsTestFunctionOn univ η) :
      (∫ x in P.dom.carrier, s.σ t x * η x) - (∫ x in P.dom.carrier, P.σ₀ x * η x) +
        ∫ τ in Ioc 0 t, ((∫ x in P.dom.carrier, (∑ i, s.Dσ i τ x * partialDeriv i η x +
          react P χ s τ x * η x)) + ∫ x, (s.σb τ x - P.σΓ τ x) * η x ∂P.dom.surface) = 0 := by
    have e4 (τ : ℝ) (x : E d) : ∑ i, s.Dσ i τ x * partialDeriv i η x + react P χ s τ x * η x =
        ∑ i, s.Dσ i τ x * partialDeriv i η x +
          P.uptake (s.φ τ x) (s.σ τ x) (s.z τ x) * η x -
          χ.2 τ x * P.S (s.φ τ x) (s.z τ x) * η x := by
      rw [react]; ring
    simp only [e4]
    exact hs.σ_eq t ht η hη
  have hj (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (id r) r := by
    have := (hasDerivAt_pow 2 r).div_const 2
    simpa using this
  obtain ⟨hGi, hmain⟩ := chain_ineq P.dom hd hs.σ_slice hP.σ₀_memLp hs.σ_grad hr2 hb hs.σb_memLp
    hs.σb_trace heq (g := id) (j := fun x => x ^ 2 / 2) contDiff_id rfl monotone_id (C := 1)
    (fun r => by simp) hj (by simp)
  simp only [deriv_id, one_mul, id] at hGi hmain
  set c₀ := K * M * (volume.restrict P.dom.carrier).real univ + P.M₀ ^ 2 * P.dom.surface.real univ
    with hc₀
  set B := (∫ x in P.dom.carrier, P.σ₀ x ^ 2 / 2) + P.T * c₀ with hB
  have hc00 : 0 ≤ c₀ := by positivity
  let H (τ : ℝ) : ℝ := ∑ i, ∫ x in P.dom.carrier, s.Dσ i τ x * s.Dσ i τ x
  have hDQ (i : Fin d) : MemLp (Function.uncurry (s.Dσ i)) 2
      ((volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.dom.carrier)) := by
    rw [← cyl_measure]; exact (hs.σ_grad i).2.1
  have hHi : IntegrableOn H (Ioo 0 P.T) :=
    integrable_finsetSum _ fun i _ => ((hDQ i).integrable_mul (hDQ i)).integral_prod_left
  obtain ⟨M', hM'⟩ := hs.σ_bounds
  have hrK' := hrK
  have hM1 := hM
  have hM2 := hM'
  have hσQ := (hs.σ_grad ⟨0, by omega⟩).1
  rw [cyl_measure] at hrK' hM1 hM2 hr2 hσQ
  have hlow : ∀ᵐ τ ∂(volume.restrict (Ioo 0 P.T)), H τ - c₀ ≤
      ∑ i, (∫ x in P.dom.carrier, s.Dσ i τ x * s.Dσ i τ x) +
        (∫ x in P.dom.carrier, react P χ s τ x * s.σ τ x) +
        ∫ x, (s.σb τ x - P.σΓ τ x) * s.σb τ x ∂P.dom.surface := by
    filter_upwards [Measure.ae_ae_of_ae_prod hrK', Measure.ae_ae_of_ae_prod hM1,
      Measure.ae_ae_of_ae_prod hM2, Measure.ae_ae_of_ae_prod hP.σΓ_bounds,
      (hr2.integrable_mul hσQ).prod_right_ae, (hb.integrable_mul hs.σb_memLp).prod_right_ae]
      with τ h1 h2 h3 h4 h5 h6
    have k1 : -(K * M * (volume.restrict P.dom.carrier).real univ) ≤
        ∫ x in P.dom.carrier, react P χ s τ x * s.σ τ x := by
      have : ∫ _ in P.dom.carrier, -(K * M) =
          -(K * M * (volume.restrict P.dom.carrier).real univ) := by
        rw [integral_const, smul_eq_mul]; ring
      rw [← this]
      refine integral_mono_ae (integrable_const _) h5 ?_
      filter_upwards [h1, h2, h3] with x l1 l2 l3
      have l4 := mul_le_mul_of_nonneg_right l1 l3.1
      have l5 := mul_le_mul_of_nonneg_left l2 hK0
      simp only [← hK] at l4
      calc -(K * M) ≤ -K * s.σ τ x := by linarith
        _ ≤ _ := l4
    have k2 : -(P.M₀ ^ 2 * P.dom.surface.real univ) ≤
        ∫ x, (s.σb τ x - P.σΓ τ x) * s.σb τ x ∂P.dom.surface := by
      have : ∫ _, -(P.M₀ ^ 2) ∂P.dom.surface = -(P.M₀ ^ 2 * P.dom.surface.real univ) := by
        rw [integral_const, smul_eq_mul]; ring
      rw [← this]
      refine integral_mono_ae (integrable_const _) h6 ?_
      filter_upwards [h4] with x l1
      have l2 : P.σΓ τ x ^ 2 ≤ P.M₀ ^ 2 := pow_le_pow_left₀ l1.1 l1.2 2
      change -(P.M₀ ^ 2) ≤ (s.σb τ x - P.σΓ τ x) * s.σb τ x
      nlinarith [sq_nonneg (s.σb τ x - P.σΓ τ x), sq_nonneg (s.σb τ x), sq_nonneg (P.σΓ τ x)]
    simp only [H, hc₀]
    linarith
  -- the bound on `(0, t]` for almost every `t`
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∫ τ in (0 : ℝ)..t, H τ ≤ B := by
    filter_upwards [hmain, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    have hsub : Ioc 0 t ⊆ Ioo 0 P.T := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have h2 := integral_mono_ae ((hHi.mono_set hsub).sub (integrable_const c₀))
      (hGi.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hlow)
    simp only [Pi.sub_apply] at h2
    rw [integral_sub (hHi.mono_set hsub) (integrable_const c₀), setIntegral_const,
      Real.volume_real_Ioc_of_le ht.1.le, sub_zero, smul_eq_mul] at h2
    have h3 : 0 ≤ ∫ x in P.dom.carrier, s.σ t x ^ 2 / 2 := integral_nonneg fun x => by positivity
    have h4 := mul_le_mul_of_nonneg_right ht.2.le hc00
    rw [intervalIntegral.integral_of_le ht.1.le, hB]
    linarith
  have hfull := bound_to_end hT hHi hae
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ∫ x in P.dom.carrier, P.σ₀ x ^ 2 / 2 := integral_nonneg fun x => by positivity
    have := mul_nonneg hT.le hc00
    rw [hB]
    linarith
  have hint : ∫ p, Function.uncurry (s.Dσ i) p ^ 2
      ∂((volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.dom.carrier)) ≤ B := by
    have e1 := integral_prod _ (hDQ i).integrable_sq
    rw [e1]
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hfull
    refine le_trans (integral_mono (hDQ i).integrable_sq.integral_prod_left hHi fun τ => ?_) hfull
    have := Finset.single_le_sum (f := fun i => ∫ x in P.dom.carrier, s.Dσ i τ x * s.Dσ i τ x)
      (fun i _ => integral_nonneg fun x => mul_self_nonneg _) (Finset.mem_univ i)
    simpa [Function.uncurry, sq] using this
  rw [C2Domain.l2Q, cyl_measure, (hDQ i).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) hint (by norm_num)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Sigma

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

/-- Bounds for the lactate, uniform over the controls. -/
private theorem sigma_bounds (P : Model d) (hP : P.Hypotheses) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.ControlBound R χ →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ χ.2 y.1 y.2) →
      P.IsWeakSolution χ s →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), s.σ y.1 y.2 ≤ C) ∧
      (∀ i, P.dom.l2Q P.T (s.Dσ i) ≤ ENNReal.ofReal C) := by
  obtain ⟨cS, hS⟩ := hP.S_bounds
  have hM0 : 0 ≤ P.M₀ + |R| * cS * P.T := add_nonneg hP.M₀_pos.le
    (mul_nonneg (mul_nonneg (abs_nonneg _) ((hS 0 0).1.trans (hS 0 0).2)) hP.T_pos.le)
  refine ⟨max (P.M₀ + |R| * cS * P.T) (√((∫ x in P.dom.carrier, P.σ₀ x ^ 2 / 2) +
      P.T * (|R| * cS * (P.M₀ + |R| * cS * P.T) * (volume.restrict P.dom.carrier).real univ +
        P.M₀ ^ 2 * P.dom.surface.real univ))), hM0.trans (le_max_left _ _), fun χ s hχ _ hs => ?_⟩
  have h1 := Sigma.sigma_le P hP hS hχ hs
  exact ⟨h1.mono fun y h => h.trans (le_max_left _ _), fun i =>
    (Sigma.sigma_grad_le P hP hM0 hS hχ hs h1 i).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Sob

/-- Change of variables: the norm on an image is bounded by the norm of the pull-back. -/
private theorem cov {F : Type*} [NormedAddCommGroup F] {S : Set (E d)} (hS : MeasurableSet S)
    {f : E d → E d} {f' : E d → E d →L[ℝ] E d} (hf : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hi : InjOn f S) {c : ℝ} (hc : ∀ x ∈ S, |(f' x).det| ≤ c) {p : ℝ≥0} (hp : p ≠ 0)
    {g : E d → F} (hg : AEStronglyMeasurable g (volume.restrict (f '' S)))
    (hgf : AEStronglyMeasurable (fun x => g (f x)) (volume.restrict S)) :
    eLpNorm g p (volume.restrict (f '' S)) ≤
      ENNReal.ofReal c ^ (1 / (p : ℝ)) * eLpNorm (fun x => g (f x)) p (volume.restrict S) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast pos_iff_ne_zero.2 hp
  have h1 : eLpNorm g p (volume.restrict (f '' S)) ^ (p : ℝ) ≤
      ENNReal.ofReal c * eLpNorm (fun x => g (f x)) p (volume.restrict S) ^ (p : ℝ) := by
    rw [eLpNorm_nnreal_pow_eq_lintegral hp hg, eLpNorm_nnreal_pow_eq_lintegral hp hgf,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hf hi,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS fun x hx => ?_
    gcongr
    exact hc x hx
  calc eLpNorm g p (volume.restrict (f '' S))
      = (eLpNorm g p (volume.restrict (f '' S)) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal c * eLpNorm (fun x => g (f x)) p (volume.restrict S) ^ (p : ℝ)) ^
          (1 / (p : ℝ)) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The reflection `y ↦ y - (1 + s) y_k e_k`, which multiplies `y_k` by `-s`. -/
private noncomputable def refl (k : Fin d) (s : ℝ) : E d →L[ℝ] E d :=
  ContinuousLinearMap.id ℝ (E d) -
    (1 + s) • (EuclideanSpace.proj k : E d →L[ℝ] ℝ).smulRight (EuclideanSpace.single k (1 : ℝ))

private theorem refl_apply (k : Fin d) (s : ℝ) (y : E d) :
    refl k s y = y - ((1 + s) * y k) • EuclideanSpace.single k (1 : ℝ) := by
  simp [refl, smul_smul]

private theorem refl_coord (k : Fin d) (s : ℝ) (y : E d) : refl k s y k = -s * y k := by
  rw [refl_apply]
  simp
  ring

private theorem refl_refl (k : Fin d) {s : ℝ} (hs : s ≠ 0) (y : E d) :
    refl k s (refl k s⁻¹ y) = y := by
  rw [refl_apply k s, refl_coord, refl_apply, sub_sub, ← add_smul]
  have : (1 + s⁻¹) * y k + (1 + s) * (-s⁻¹ * y k) = 0 := by field_simp; ring
  rw [this, zero_smul, sub_zero]

private theorem refl_zero (k : Fin d) (s : ℝ) {y : E d} (hy : y k = 0) : refl k s y = y := by
  rw [refl_apply, hy]; simp

private theorem hyper_null (k : Fin d) : volume {y : E d | y k = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure (E d))
    (LinearMap.ker (EuclideanSpace.proj k : E d →L[ℝ] ℝ).toLinearMap) (by
      intro h
      have h1 : EuclideanSpace.single k (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj k : E d →L[ℝ] ℝ).toLinearMap := by rw [h]; trivial
      simp at h1)
  refine (congrArg volume ?_).trans h
  ext y
  simp

private theorem restrict_closed (k : Fin d) :
    (volume : Measure (E d)).restrict {y | y k ≤ 0} = volume.restrict (half k) := by
  refine Measure.restrict_congr_set ?_
  have h : ∀ᵐ y : E d, ¬ y k = 0 := by
    rw [ae_iff]; simpa using hyper_null k
  filter_upwards [h] with y hy
  exact ⟨fun h1 => lt_of_le_of_ne h1 hy, fun h1 => le_of_lt h1⟩

private theorem coord_cont (k : Fin d) : Continuous fun y : E d => y k :=
  (EuclideanSpace.proj k : E d →L[ℝ] ℝ).continuous

/-- Norm of a reflected function on the upper half-space. -/
private theorem refl_bound (k : Fin d) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ≥0,
    ∀ g : E d → E d →L[ℝ] ℝ, Continuous g →
      eLpNorm (fun y => g (refl k s y)) 2 (volume.restrict {y | 0 ≤ y k}) ≤
        C * eLpNorm g 2 (volume.restrict (half k)) := by
  refine ⟨(ENNReal.ofReal |(refl k s⁻¹).det| ^ (1 / ((2 : ℝ≥0) : ℝ))).toNNReal, fun g hg => ?_⟩
  have himg : refl k s⁻¹ '' {y | y k ≤ 0} = {y | 0 ≤ y k} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ofPred_eq, refl_coord]
      have := mul_nonneg (inv_pos.2 hs).le (neg_nonneg.2 hx)
      linarith
    · intro hy
      refine ⟨refl k s y, ?_, ?_⟩
      · rw [mem_ofPred_eq, refl_coord]
        have := mul_nonneg hs.le hy
        linarith
      · simpa using refl_refl k (inv_ne_zero hs.ne') y
  have h := cov (S := {y : E d | y k ≤ 0}) (measurableSet_le (coord_cont k).measurable
    measurable_const) (f := refl k s⁻¹) (f' := fun _ => refl k s⁻¹)
    (fun x _ => (refl k s⁻¹).hasFDerivAt.hasFDerivWithinAt)
    (fun x _ y _ h => by rw [← refl_refl k hs.ne' x, h, refl_refl k hs.ne'])
    (fun _ _ => le_rfl) (p := 2) two_ne_zero (g := fun y => g (refl k s y))
    (hg.comp (refl k s).continuous).aestronglyMeasurable
    (by simpa only [refl_refl k hs.ne'] using hg.aestronglyMeasurable)
  simp only [refl_refl k hs.ne', himg, restrict_closed] at h
  rw [ENNReal.coe_toNNReal (by finiteness)]
  exact h

/-- The `C¹` extension of `u` from the lower half-space. -/
private noncomputable def ext (k : Fin d) (u : E d → ℝ) (y : E d) : ℝ :=
  if y k ≤ 0 then u y else -3 * u (refl k 1 y) + 4 * u (refl k (1 / 2) y)

private noncomputable def ext' (k : Fin d) (u : E d → ℝ) (y : E d) : E d →L[ℝ] ℝ :=
  if y k ≤ 0 then fderiv ℝ u y else (-3 : ℝ) • (fderiv ℝ u (refl k 1 y)).comp (refl k 1) +
    (4 : ℝ) • (fderiv ℝ u (refl k (1 / 2) y)).comp (refl k (1 / 2))

private theorem ext'_boundary (k : Fin d) (u : E d → ℝ) {y : E d} (hy : y k = 0) :
    (-3 : ℝ) • (fderiv ℝ u (refl k 1 y)).comp (refl k 1) +
      (4 : ℝ) • (fderiv ℝ u (refl k (1 / 2) y)).comp (refl k (1 / 2)) = fderiv ℝ u y := by
  ext w
  simp only [refl_zero k _ hy, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, refl_apply, map_sub, map_smul, smul_eq_mul]
  ring

private theorem ext_contDiff (k : Fin d) {u : E d → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (ext k u) ∧ fderiv ℝ (ext k u) = ext' k u := by
  have hd : ∀ y, HasFDerivAt u (fderiv ℝ u y) y := fun y =>
    (hu.differentiable (by simp) y).hasFDerivAt
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have ha : ∀ y, HasFDerivAt (fun y => -3 * u (refl k 1 y) + 4 * u (refl k (1 / 2) y))
      ((-3 : ℝ) • (fderiv ℝ u (refl k 1 y)).comp (refl k 1) +
        (4 : ℝ) • (fderiv ℝ u (refl k (1 / 2) y)).comp (refl k (1 / 2))) y := fun y =>
    (((hd _).comp y (refl k 1).hasFDerivAt).const_mul (-3)).add
      (((hd _).comp y (refl k (1 / 2)).hasFDerivAt).const_mul 4)
  have hD : ∀ y, HasFDerivAt (ext k u) (ext' k u y) y := by
    intro y
    rcases lt_trichotomy (y k) 0 with h | h | h
    · have h1 : ext' k u y = fderiv ℝ u y := by simp [ext', h.le]
      rw [h1]
      refine (hd y).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (coord_cont k) continuous_const).mem_nhds h] with z hz
      simp [ext, le_of_lt hz]
    · have h1 : ext' k u y = fderiv ℝ u y := by simp [ext', h]
      rw [h1]
      have h2 : (univ : Set (E d)) = {z | z k ≤ 0} ∪ {z | 0 ≤ z k} := by
        ext z; simpa using le_total (z k) 0
      have h0 : HasFDerivWithinAt (ext k u) (fderiv ℝ u y) univ y → HasFDerivAt (ext k u)
        (fderiv ℝ u y) y := hasFDerivWithinAt_univ.1
      apply h0
      rw [h2]
      refine HasFDerivWithinAt.union ?_ ?_
      · refine (hd y).hasFDerivWithinAt.congr (fun z hz => ?_) ?_
        · simp [ext, show z k ≤ 0 from hz]
        · simp [ext, h]
      · have h3 := ha y
        rw [ext'_boundary k u h] at h3
        have h4 : ∀ z : E d, 0 ≤ z k → ext k u z =
            -3 * u (refl k 1 z) + 4 * u (refl k (1 / 2) z) := by
          intro z hz
          rcases hz.lt_or_eq with h5 | h5
          · simp [ext, not_le.2 h5]
          · rw [refl_zero k _ h5.symm, refl_zero k _ h5.symm]
            simp only [ext, h5.symm.le, ite_true]
            ring
        exact h3.hasFDerivWithinAt.congr (fun z hz => h4 z hz) (h4 y h.symm.le)
    · have h1 : ext' k u y = (-3 : ℝ) • (fderiv ℝ u (refl k 1 y)).comp (refl k 1) +
        (4 : ℝ) • (fderiv ℝ u (refl k (1 / 2) y)).comp (refl k (1 / 2)) := by
        simp [ext', not_le.2 h]
      rw [h1]
      refine (ha y).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (coord_cont k)).mem_nhds h] with z hz
      simp [ext, not_le.2 (show 0 < z k from hz)]
  have hcont : Continuous (ext' k u) := by
    refine Continuous.if_le hc ?_ (coord_cont k) continuous_const fun y hy =>
      (ext'_boundary k u hy).symm
    have h1 (s : ℝ) : Continuous fun y => (fderiv ℝ u (refl k s y)).comp (refl k s) :=
      (hc.comp (refl k s).continuous).clm_comp continuous_const
    exact ((h1 1).const_smul (-3 : ℝ)).add ((h1 (1 / 2)).const_smul (4 : ℝ))
  exact ⟨contDiff_one_iff_hasFDerivAt.2 ⟨_, hcont, hD⟩, funext fun y => (hD y).fderiv⟩

private theorem ext_support (k : Fin d) {u : E d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hu : Function.support u ⊆ closedBall 0 R) : Function.support (ext k u) ⊆
      closedBall 0 ((1 + ‖refl k (1 : ℝ)⁻¹‖ + ‖refl k (1 / 2 : ℝ)⁻¹‖) * R) := by
  intro y hy
  rw [mem_closedBall_zero_iff]
  have key : ∀ s : ℝ, s ≠ 0 → u (refl k s y) ≠ 0 → ‖y‖ ≤ ‖refl k s⁻¹‖ * R := by
    intro s hs h
    have h1 : ‖refl k s y‖ ≤ R := by simpa using hu h
    have h2 : refl k s⁻¹ (refl k s y) = y := by simpa using refl_refl k (inv_ne_zero hs) y
    calc ‖y‖ = ‖refl k s⁻¹ (refl k s y)‖ := by rw [h2]
      _ ≤ ‖refl k s⁻¹‖ * ‖refl k s y‖ := (refl k s⁻¹).le_opNorm _
      _ ≤ _ := by gcongr
  have n1 := mul_nonneg (norm_nonneg (refl k (1 : ℝ)⁻¹)) hR
  have n2 := mul_nonneg (norm_nonneg (refl k (1 / 2 : ℝ)⁻¹)) hR
  rw [add_mul, add_mul, one_mul]
  by_cases h : y k ≤ 0
  · have h1 : u y ≠ 0 := by simpa [ext, h] using hy
    have h2 : ‖y‖ ≤ R := by simpa using hu h1
    linarith
  · by_cases h1 : u (refl k 1 y) = 0
    · have h2 : u (refl k (1 / 2) y) ≠ 0 := by
        intro h2
        apply hy
        simp only [ext, h, ite_false, h1, h2]
        ring
      have := key _ (by norm_num) h2
      linarith
    · have := key _ one_ne_zero h1
      linarith

set_option maxSynthPendingDepth 3 in
-- the norm instance on `E d →L[ℝ] ℝ` is found only at a larger depth
/-- Sobolev bound on a half-space for functions with bounded support. -/
private theorem half_bound (hd : d = 2 ∨ d = 3) (k : Fin d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ u : E d → ℝ, ContDiff ℝ 1 u → Function.support u ⊆ closedBall 0 R →
      eLpNorm u 4 (volume.restrict (half k)) ≤
        C * eLpNorm (fderiv ℝ u) 2 (volume.restrict (half k)) := by
  set R' : ℝ := (1 + ‖refl k (1 : ℝ)⁻¹‖ + ‖refl k (1 / 2 : ℝ)⁻¹‖) * R with hR'
  obtain ⟨C₁, h₁⟩ := refl_bound k (s := 1) one_pos
  obtain ⟨C₂, h₂⟩ := refl_bound k (s := 1 / 2) (by norm_num)
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ : ∃ p : ℝ≥0, 1 ≤ p ∧ p < Module.finrank ℝ (E d) ∧
      ((p : ℝ)⁻¹ - (Module.finrank ℝ (E d) : ℝ)⁻¹ ≤ ((4 : ℝ≥0) : ℝ)⁻¹) ∧ p ≤ 2 := by
    rcases hd with rfl | rfl
    · refine ⟨4 / 3, ?_, ?_, ?_, ?_⟩
      · rw [one_le_div (by norm_num)]; norm_num
      · rw [finrank_euclideanSpace_fin, div_lt_iff₀ (by norm_num)]; norm_num
      · rw [finrank_euclideanSpace_fin]; push_cast; norm_num
      · rw [div_le_iff₀ (by norm_num)]; norm_num
    · refine ⟨2, by norm_num, ?_, ?_, le_rfl⟩
      · rw [finrank_euclideanSpace_fin]; norm_num
      · rw [finrank_euclideanSpace_fin]; push_cast; norm_num
  let S : Set (E d) := closedBall 0 R'
  let c₀ : ℝ≥0 := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure (E d)) S p 4
  let c₁ : ℝ≥0∞ := volume S ^ (1 / ((p : ℝ≥0∞)).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hc₁ : c₁ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (isCompact_closedBall _ _).measure_lt_top.ne
    have h2p : (p : ℝ) ≤ 2 := by exact_mod_cast hp4
    have hp0 : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le one_pos hp1
    simp only [ENNReal.coe_toReal, ENNReal.toReal_ofNat, sub_nonneg]
    exact one_div_le_one_div_of_le hp0 h2p
  let c₂ : ℝ≥0 := 1 + (3 * ‖refl k (1 : ℝ)‖₊ * C₁ + 4 * ‖refl k (1 / 2 : ℝ)‖₊ * C₂)
  refine ⟨c₀ * (c₁.toNNReal * c₂), fun u hu hs => ?_⟩
  obtain ⟨hv, hv'⟩ := ext_contDiff k hu
  have hvs := ext_support k hR hs
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hvc : Continuous (fderiv ℝ (ext k u)) := hv.continuous_fderiv (by simp)
  have hmh : MeasurableSet (half k : Set (E d)) :=
    measurableSet_lt (coord_cont k).measurable measurable_const
  have e1 : eLpNorm u 4 (volume.restrict (half k)) = eLpNorm (ext k u) 4
      (volume.restrict (half k)) := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' hmh).2 (ae_of_all _ fun y hy => ?_))
    simp [ext, le_of_lt (show y k < 0 from hy)]
  have e2 : eLpNorm (ext k u) 4 volume ≤ c₀ * eLpNorm (fderiv ℝ (ext k u)) p volume :=
    eLpNorm_le_eLpNorm_fderiv_of_le (q := 4) (volume : Measure (E d)) hv hvs hp1 hp2 hp3
      isBounded_closedBall
  have hsf : Function.support (fderiv ℝ (ext k u)) ⊆ S := by
    refine (support_fderiv_subset ℝ).trans ?_
    exact closure_minimal hvs isClosed_closedBall
  have e3 : eLpNorm (fderiv ℝ (ext k u)) p volume ≤
      eLpNorm (fderiv ℝ (ext k u)) 2 volume * c₁ := by
    rw [← eLpNorm_restrict_eq_of_support_subset hvc.aestronglyMeasurable hsf]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by exact_mod_cast hp4 : (p : ℝ≥0∞) ≤ 2)
      hvc.aestronglyMeasurable.restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl
  have e4 : eLpNorm (fderiv ℝ (ext k u)) 2 volume ≤
      c₂ * eLpNorm (fderiv ℝ u) 2 (volume.restrict (half k)) := by
    have h0 : fderiv ℝ (ext k u) = (half k).indicator (fderiv ℝ (ext k u)) +
        (half k)ᶜ.indicator (fderiv ℝ (ext k u)) := (indicator_self_add_compl _ _).symm
    have hcomp : ((half k)ᶜ : Set (E d)) = {y | 0 ≤ y k} := by
      ext y; simp [half]
    rw [h0]
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hmh.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hmh.compl.nullMeasurableSet, hcomp]
    have f1 : eLpNorm (fderiv ℝ (ext k u)) 2 (volume.restrict (half k)) =
        eLpNorm (fderiv ℝ u) 2 (volume.restrict (half k)) := by
      refine eLpNorm_congr_ae ((ae_restrict_iff' hmh).2 (ae_of_all _ fun y hy => ?_))
      simp [hv', ext', le_of_lt (show y k < 0 from hy)]
    have hm : MeasurableSet {y : E d | 0 ≤ y k} :=
      measurableSet_le measurable_const (coord_cont k).measurable
    let g (s : ℝ) (y : E d) : E d →L[ℝ] ℝ := (fderiv ℝ u (refl k s y)).comp (refl k s)
    have hg (s : ℝ) : Continuous (g s) :=
      (hc.comp (refl k s).continuous).clm_comp continuous_const
    have f2 : eLpNorm (fderiv ℝ (ext k u)) 2 (volume.restrict {y | 0 ≤ y k}) =
        eLpNorm ((-3 : ℝ) • g 1 + (4 : ℝ) • g (1 / 2)) 2 (volume.restrict {y | 0 ≤ y k}) := by
      refine eLpNorm_congr_ae ((ae_restrict_iff' hm).2 (ae_of_all _ fun y hy => ?_))
      rcases (show 0 ≤ y k from hy).lt_or_eq with h5 | h5
      · simp [hv', ext', not_le.2 h5, g]
      · have := ext'_boundary k u h5.symm
        simp only [hv', ext', h5.symm.le, ite_true]
        exact this.symm
    have f3 (s : ℝ) : eLpNorm (g s) 2 (volume.restrict {y | 0 ≤ y k}) ≤ ‖refl k s‖₊ *
        eLpNorm (fun y => fderiv ℝ u (refl k s y)) 2 (volume.restrict {y | 0 ≤ y k}) := by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (hg s).aestronglyMeasurable (ae_of_all _ fun y => ?_) 2
      rw [mul_comm]
      exact ContinuousLinearMap.opNNNorm_comp_le _ _
    rw [f1, f2]
    have f4 : eLpNorm ((-3 : ℝ) • g 1 + (4 : ℝ) • g (1 / 2)) 2
        (volume.restrict {y | 0 ≤ y k}) ≤
        (3 * (‖refl k (1 : ℝ)‖₊ * (C₁ * eLpNorm (fderiv ℝ u) 2 (volume.restrict (half k)))) +
        4 * (‖refl k (1 / 2 : ℝ)‖₊ *
          (C₂ * eLpNorm (fderiv ℝ u) 2 (volume.restrict (half k)))) : ℝ≥0∞) := by
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul]
      have t3 : ‖(-3 : ℝ)‖ₑ = 3 := by
        rw [Real.eNorm_eq_ofReal_abs]; norm_num
      have t4 : ‖(4 : ℝ)‖ₑ = 4 := by
        rw [Real.eNorm_eq_ofReal_abs]; norm_num
      rw [t3, t4]
      gcongr
      · exact (f3 1).trans (by gcongr; exact h₁ _ hc)
      · exact (f3 _).trans (by gcongr; exact h₂ _ hc)
    refine (add_le_add le_rfl f4).trans (le_of_eq ?_)
    simp only [c₂]
    push_cast
    ring
  rw [e1]
  calc eLpNorm (ext k u) 4 (volume.restrict (half k)) ≤ eLpNorm (ext k u) 4 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ c₀ * (c₂ * eLpNorm (fderiv ℝ u) 2 (volume.restrict (half k)) * c₁) := by
        refine e2.trans ?_
        gcongr
        exact e3.trans (by gcongr)
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal hc₁]
        ring

/-- Local Sobolev bound for `C¹` functions supported in a compact part of a chart. -/
private theorem chart_bound (hd : d = 2 ∨ d = 3) {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    {k : Fin d} {Φ : OpenPartialHomeomorph (E d) (E d)} (h : IsChart Ω k Φ) {K : Set (E d)}
    (hK : IsCompact K) (hKs : K ⊆ Φ.source) : ∃ C : ℝ≥0, ∀ g : E d → ℝ, ContDiff ℝ 1 g →
      Function.support g ⊆ K → eLpNorm g 4 (volume.restrict Ω) ≤
        C * eLpNorm (fderiv ℝ g) 2 (volume.restrict Ω) := by
  have hL : IsCompact (Φ '' K) := hK.image_of_continuousOn (Φ.continuousOn.mono hKs)
  have hLt : Φ '' K ⊆ Φ.target := by
    rintro _ ⟨x, hx, rfl⟩; exact Φ.map_source (hKs hx)
  have hdΦ : ∀ x ∈ Φ.source, HasFDerivAt Φ (fderiv ℝ Φ x) x := fun x hx =>
    ((h.smooth.contDiffAt (Φ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdΨ : ∀ y ∈ Φ.target, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y := fun y hy =>
    ((h.smooth_symm.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have hcΦ : ContinuousOn (fderiv ℝ Φ) K :=
    (h.smooth.continuousOn_fderiv_of_isOpen Φ.open_source (by simp)).mono hKs
  have hcΨ : ContinuousOn (fderiv ℝ Φ.symm) (Φ '' K) :=
    (h.smooth_symm.continuousOn_fderiv_of_isOpen Φ.open_target (by simp)).mono hLt
  have hdet : Continuous fun A : E d →L[ℝ] E d => A.det := ContinuousLinearMap.continuous_det
  obtain ⟨c₁, hc₁⟩ := hK.exists_bound_of_continuousOn (hdet.comp_continuousOn hcΦ)
  obtain ⟨c₂, hc₂⟩ := hL.exists_bound_of_continuousOn (hdet.comp_continuousOn hcΨ)
  obtain ⟨c₃, hc₃⟩ := hL.exists_bound_of_continuousOn hcΨ
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := half_bound hd k (le_max_right R 0)
  refine ⟨(ENNReal.ofReal c₂ ^ (1 / ((4 : ℝ≥0) : ℝ))).toNNReal * (C *
    ((ENNReal.ofReal c₁ ^ (1 / ((2 : ℝ≥0) : ℝ))).toNNReal * c₃.toNNReal)),
    fun g hg hgK => ?_⟩
  classical
  let u : E d → ℝ := fun y => if y ∈ Φ.target then g (Φ.symm y) else 0
  have hu0 : ∀ y, y ∉ Φ '' K → u y = 0 := by
    intro y hy
    by_cases hyt : y ∈ Φ.target
    · by_contra hne
      have h1 : g (Φ.symm y) ≠ 0 := by simpa [u, hyt] using hne
      exact hy ⟨Φ.symm y, hgK h1, Φ.right_inv hyt⟩
    · simp [u, hyt]
  have hev : ∀ y ∈ Φ.target, u =ᶠ[𝓝 y] fun y => g (Φ.symm y) := fun y hy => by
    filter_upwards [Φ.open_target.mem_nhds hy] with z hz
    simp [u, hz]
  have hu : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Φ '' K
    · have hyt := hLt hy
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hev y hyt)
      exact hg.contDiffAt.comp y ((h.smooth_symm.contDiffAt
        (Φ.open_target.mem_nhds hyt)).of_le (by norm_num))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact hu0 z hz
  have hus : Function.support u ⊆ Φ '' K := fun y hy => by
    by_contra h1; exact hy (hu0 y h1)
  have hcu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hcg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  let A : Set (E d) := Ω ∩ K
  have hA : MeasurableSet A := hΩ.inter hK.measurableSet
  have hAK : A ⊆ K := inter_subset_right
  have hAs : A ⊆ Φ.source := hAK.trans hKs
  have hinj : InjOn Φ A := Φ.injOn.mono hAs
  have hBL : Φ '' A ⊆ Φ '' K := image_mono hAK
  have hB : MeasurableSet (Φ '' A) :=
    measurable_image_of_fderivWithin hA (fun x hx => (hdΦ x (hAs hx)).hasFDerivWithinAt) hinj
  have hBh : Φ '' A ⊆ half k := by
    rintro _ ⟨x, hx, rfl⟩; exact (h.side x (hAs hx)).1 hx.1
  have hBeq : half k ∩ Φ '' K = Φ '' A := by
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨(h.side x (hKs hx)).2 hy, hx⟩, rfl⟩
    · intro hy; exact ⟨hBh hy, hBL hy⟩
  have himg : Φ.symm '' (Φ '' A) = A := by
    rw [← image_comp]
    refine (image_congr fun x hx => ?_).trans (image_id A)
    exact Φ.left_inv (hAs hx)
  have hmh : MeasurableSet (half k : Set (E d)) :=
    measurableSet_lt (coord_cont k).measurable measurable_const
  -- the norm of `g`
  have e1 : eLpNorm g 4 (volume.restrict Ω) = eLpNorm g 4 (volume.restrict A) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hg.continuous.aestronglyMeasurable hgK,
      Measure.restrict_restrict hK.measurableSet, inter_comm]
  have e2 : eLpNorm g 4 (volume.restrict A) ≤ ENNReal.ofReal c₂ ^ (1 / ((4 : ℝ≥0) : ℝ)) *
      eLpNorm u 4 (volume.restrict (Φ '' A)) := by
    have hcs : ContinuousOn (fun y => g (Φ.symm y)) (Φ '' A) :=
      hg.continuous.comp_continuousOn (Φ.continuousOn_symm.mono (hBL.trans hLt))
    have h1 := cov hB (f := Φ.symm) (f' := fderiv ℝ Φ.symm)
      (fun y hy => (hdΨ y (hLt (hBL hy))).hasFDerivWithinAt)
      (Φ.symm.injOn.mono (hBL.trans hLt)) (c := c₂) (fun y hy => hc₂ y (hBL hy)) (p := 4)
      (by norm_num) (g := g) hg.continuous.aestronglyMeasurable.restrict
      (hcs.aestronglyMeasurable hB)
    rw [himg] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    refine eLpNorm_congr_ae ((ae_restrict_iff' hB).2 (ae_of_all _ fun y hy => ?_))
    simp [u, hLt (hBL hy)]
  have e3 : eLpNorm u 4 (volume.restrict (Φ '' A)) ≤ eLpNorm u 4 (volume.restrict (half k)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hBh le_rfl)
  have e4 := hC u hu ((hus.trans hR).trans (closedBall_subset_closedBall (le_max_left _ _)))
  have hsf : Function.support (fderiv ℝ u) ⊆ Φ '' K :=
    (support_fderiv_subset ℝ).trans (closure_minimal hus hL.isClosed)
  have e5 : eLpNorm (fderiv ℝ u) 2 (volume.restrict (half k)) =
      eLpNorm (fderiv ℝ u) 2 (volume.restrict (Φ '' A)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hcu.aestronglyMeasurable hsf,
      Measure.restrict_restrict hL.measurableSet, inter_comm, hBeq]
  have hcs : ContinuousOn (fun x => fderiv ℝ u (Φ x)) A :=
    hcu.comp_continuousOn (Φ.continuousOn.mono hAs)
  have e6 : eLpNorm (fderiv ℝ u) 2 (volume.restrict (Φ '' A)) ≤
      ENNReal.ofReal c₁ ^ (1 / ((2 : ℝ≥0) : ℝ)) *
        eLpNorm (fun x => fderiv ℝ u (Φ x)) 2 (volume.restrict A) :=
    cov hA (f' := fderiv ℝ Φ) (fun x hx => (hdΦ x (hAs hx)).hasFDerivWithinAt) hinj
      (fun x hx => hc₁ x (hAK hx)) (p := 2) two_ne_zero hcu.aestronglyMeasurable.restrict
      (hcs.aestronglyMeasurable hA)
  have e7 : eLpNorm (fun x => fderiv ℝ u (Φ x)) 2 (volume.restrict A) ≤
      c₃.toNNReal * eLpNorm (fderiv ℝ g) 2 (volume.restrict A) := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hcs.aestronglyMeasurable hA)
      ((ae_restrict_iff' hA).2 (ae_of_all _ fun x hx => ?_)) 2
    have hy : Φ x ∈ Φ.target := Φ.map_source (hAs hx)
    have h1 : fderiv ℝ u (Φ x) = (fderiv ℝ g x).comp (fderiv ℝ Φ.symm (Φ x)) := by
      rw [(hev _ hy).fderiv_eq]
      have h2 : HasFDerivAt g (fderiv ℝ g x) (Φ.symm (Φ x)) := by
        rw [Φ.left_inv (hAs hx)]
        exact (hg.differentiable (by simp) x).hasFDerivAt
      exact (h2.comp _ (hdΨ _ hy)).fderiv
    rw [h1, mul_comm]
    refine (ContinuousLinearMap.opNNNorm_comp_le _ _).trans ?_
    gcongr
    exact NNReal.le_toNNReal_of_coe_le (hc₃ _ ⟨x, hAK hx, rfl⟩)
  have e8 : eLpNorm (fderiv ℝ g) 2 (volume.restrict A) ≤
      eLpNorm (fderiv ℝ g) 2 (volume.restrict Ω) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
  rw [e1]
  simp only [ENNReal.coe_mul]
  rw [ENNReal.coe_toNNReal (by finiteness), ENNReal.coe_toNNReal (by finiteness)]
  calc eLpNorm g 4 (volume.restrict A)
      ≤ ENNReal.ofReal c₂ ^ (1 / ((4 : ℝ≥0) : ℝ)) * (C *
          (ENNReal.ofReal c₁ ^ (1 / ((2 : ℝ≥0) : ℝ)) *
            (c₃.toNNReal * eLpNorm (fderiv ℝ g) 2 (volume.restrict Ω)))) := by
        refine e2.trans ?_
        gcongr
        refine e3.trans (e4.trans ?_)
        gcongr
        rw [e5]
        refine e6.trans ?_
        gcongr
        exact e7.trans (by gcongr)
    _ = _ := by ring

private theorem fderiv_le_sum {η : E d → ℝ} (x : E d) :
    ‖fderiv ℝ η x‖ ≤ ∑ i, ‖partialDeriv i η x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun w => ?_
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w).symm
  have h1 : fderiv ℝ η x w = ∑ i, w i * partialDeriv i η x := by
    conv_lhs => rw [hw]
    simp [partialDeriv]
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  gcongr
  exact PiLp.norm_apply_le w i

private theorem union_le {A B : Set (E d)} {f : E d → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 (volume.restrict (A ∪ B)) ≤
      eLpNorm f 4 (volume.restrict A) + eLpNorm f 4 (volume.restrict B) := by
  have h4 : ((4 : ℝ≥0) : ℝ) ≠ 0 := by norm_num
  have e (S : Set (E d)) := eLpNorm_nnreal_pow_eq_lintegral (p := 4) (by norm_num)
    (hf.restrict (s := S))
  have h : eLpNorm f (4 : ℝ≥0) (volume.restrict (A ∪ B)) ^ ((4 : ℝ≥0) : ℝ) ≤
      (eLpNorm f (4 : ℝ≥0) (volume.restrict A) + eLpNorm f (4 : ℝ≥0) (volume.restrict B)) ^
        ((4 : ℝ≥0) : ℝ) := by
    refine le_trans ?_ (ENNReal.add_rpow_le_rpow_add _ _ (by norm_num))
    rw [e, e, e]
    exact lintegral_union_le _ _ _
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h

set_option maxSynthPendingDepth 3 in
-- the norm instance on `E d →L[ℝ] ℝ` is found only at a larger depth
/-- The Sobolev bound for `C¹` functions on the whole domain. -/
private theorem test_bound (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C : ℝ≥0,
    ∀ η : E d → ℝ, ContDiff ℝ 1 η → eLpNorm η 4 (volume.restrict D.carrier) ≤
      C * (eLpNorm η 2 (volume.restrict D.carrier) +
        eLpNorm (fderiv ℝ η) 2 (volume.restrict D.carrier)) := by
  have hd0 : 0 < d := by omega
  have hΩ : MeasurableSet D.carrier := D.isOpen.measurableSet
  have hc : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  have key : ∃ C : ℝ≥0, ∀ η : E d → ℝ, ContDiff ℝ 1 η →
      eLpNorm η 4 (volume.restrict (D.carrier ∩ closure D.carrier)) ≤
      C * (eLpNorm η 2 (volume.restrict D.carrier) +
        eLpNorm (fderiv ℝ η) 2 (volume.restrict D.carrier)) := by
    refine hc.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ η : E d → ℝ, ContDiff ℝ 1 η →
      eLpNorm η 4 (volume.restrict (D.carrier ∩ S)) ≤
      C * (eLpNorm η 2 (volume.restrict D.carrier) +
        eLpNorm (fderiv ℝ η) 2 (volume.restrict D.carrier))) ⟨0, fun η _ => by simp⟩ ?_ ?_ ?_
    · rintro S S' hSS' ⟨C, hC⟩
      exact ⟨C, fun η hη => (eLpNorm_mono_measure _ (Measure.restrict_mono
        (inter_subset_inter_right _ hSS') le_rfl)).trans (hC η hη)⟩
    · rintro S S' ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨C + C', fun η hη => ?_⟩
      rw [inter_union_distrib_left]
      refine (union_le hη.continuous.aestronglyMeasurable).trans ?_
      push_cast
      rw [add_mul]
      exact add_le_add (hC η hη) (hC' η hη)
    · intro x₀ hx₀
      obtain ⟨k, Φ, hΦ, hxs⟩ := exists_chart D hd0 hx₀
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 Φ.open_source x₀ hxs
      let ζ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
      have hζ1 : ContDiff ℝ 1 ζ := ζ.contDiff
      have hKs : closedBall x₀ (r / 2) ⊆ Φ.source :=
        (closedBall_subset_ball (by linarith)).trans hrs
      obtain ⟨C, hC⟩ := chart_bound hd hΩ hΦ (isCompact_closedBall x₀ (r / 2)) hKs
      obtain ⟨c, hc'⟩ := ζ.hasCompactSupport.fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous
        (hζ1.continuous_fderiv (by simp))
      refine ⟨closedBall x₀ (r / 4), mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds _ (by positivity)), C * (c.toNNReal + 1), fun η hη => ?_⟩
      have hζη : ContDiff ℝ 1 (fun x => ζ x * η x) := hζ1.mul hη
      have hs : Function.support (fun x => ζ x * η x) ⊆ closedBall x₀ (r / 2) := by
        intro x hx
        have h1 : ζ x ≠ 0 := left_ne_zero_of_mul hx
        have h2 : x ∈ Function.support ζ := h1
        rw [ζ.support_eq] at h2
        exact ball_subset_closedBall h2
      have h1 := hC _ hζη hs
      have h2 : eLpNorm η 4 (volume.restrict (D.carrier ∩ closedBall x₀ (r / 4))) ≤
          eLpNorm (fun x => ζ x * η x) 4 (volume.restrict D.carrier) := by
        have hm : MeasurableSet (D.carrier ∩ closedBall x₀ (r / 4)) :=
          hΩ.inter isClosed_closedBall.measurableSet
        have h3 : eLpNorm η 4 (volume.restrict (D.carrier ∩ closedBall x₀ (r / 4))) =
            eLpNorm (fun x => ζ x * η x) 4
              (volume.restrict (D.carrier ∩ closedBall x₀ (r / 4))) := by
          refine eLpNorm_congr_ae ((ae_restrict_iff' hm).2 (ae_of_all _ fun x hx => ?_))
          simp [ζ.one_of_mem_closedBall hx.2]
        rw [h3]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
      refine h2.trans (h1.trans ?_)
      push_cast
      rw [mul_assoc]
      gcongr
      have h4 : fderiv ℝ (fun x => ζ x * η x) =
          (fun x => ζ x • fderiv ℝ η x) + fun x => η x • fderiv ℝ ζ x := by
        funext x
        exact ((hζ1.differentiable (by simp) x).hasFDerivAt.mul
          (hη.differentiable (by simp) x).hasFDerivAt).fderiv
      have hcη : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
      have hcζ : Continuous (fderiv ℝ ζ) := hζ1.continuous_fderiv (by simp)
      rw [h4]
      refine (eLpNorm_add_le one_le_two).trans ?_
      have h5 : eLpNorm (fun x => ζ x • fderiv ℝ η x) 2 (volume.restrict D.carrier) ≤
          eLpNorm (fderiv ℝ η) 2 (volume.restrict D.carrier) := by
        refine eLpNorm_mono (ζ.continuous.smul hcη).aestronglyMeasurable fun x => ?_
        rw [norm_smul, Real.norm_of_nonneg ζ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) ζ.le_one
      have h6 : eLpNorm (fun x => η x • fderiv ℝ ζ x) 2 (volume.restrict D.carrier) ≤
          c.toNNReal * eLpNorm η 2 (volume.restrict D.carrier) := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          (hη.continuous.smul hcζ).aestronglyMeasurable (ae_of_all _ fun x => ?_) 2
        rw [Pi.smul_apply', nnNorm_smul, mul_comm]
        gcongr
        exact NNReal.le_toNNReal_of_coe_le (hc' x)
      refine (add_le_add h5 h6).trans ?_
      calc eLpNorm (fderiv ℝ η) 2 (volume.restrict D.carrier) +
            c.toNNReal * eLpNorm η 2 (volume.restrict D.carrier)
          ≤ eLpNorm (fderiv ℝ η) 2 (volume.restrict D.carrier) +
            c.toNNReal * eLpNorm η 2 (volume.restrict D.carrier) +
            (c.toNNReal * eLpNorm (fderiv ℝ η) 2 (volume.restrict D.carrier) +
              eLpNorm η 2 (volume.restrict D.carrier)) := le_self_add
        _ = _ := by ring
  rwa [inter_eq_left.2 subset_closure] at key

end Sob

/-- `H¹(Ω) ⊂ L⁴(Ω)` in dimension two and three. -/
private theorem sobolev_L4 (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : E d → ℝ) (Df : Fin d → E d → ℝ), IsH1 D.carrier f Df →
      MemLp f 4 (volume.restrict D.carrier) ∧
      (eLpNorm f 4 (volume.restrict D.carrier)).toReal ≤
        C * (nrm D.carrier f + ∑ i, nrm D.carrier (Df i)) := by
  obtain ⟨C, hC⟩ := Sob.test_bound D hd
  refine ⟨C, C.coe_nonneg, fun f Df hf => ?_⟩
  set μ := volume.restrict D.carrier with hμ
  obtain ⟨η, hη, hη0, hη1⟩ := density D (by omega) hf
  have hηm n : AEStronglyMeasurable (η n) μ := (hη n).1.continuous.aestronglyMeasurable
  have hη' n : ContDiff ℝ 1 (η n) := (hη n).1.of_le (by simp)
  have hpm n i : AEStronglyMeasurable (partialDeriv i (η n)) μ :=
    (((hη' n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  let a (n : ℕ) : ℝ≥0∞ := eLpNorm (η n - f) 2 μ + ∑ i, eLpNorm (partialDeriv i (η n) - Df i) 2 μ
  let b : ℝ≥0∞ := eLpNorm f 2 μ + ∑ i, eLpNorm (Df i) 2 μ
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa using hη0.add (tendsto_finsetSum Finset.univ fun i _ => hη1 i)
  have hb n : eLpNorm (η n) 4 μ ≤ C * (a n + b) := by
    refine (hC _ (hη' n)).trans (mul_le_mul' le_rfl ?_)
    have h1 : eLpNorm (η n) 2 μ ≤ eLpNorm (η n - f) 2 μ + eLpNorm f 2 μ := by
      simpa using eLpNorm_add_le (f := η n - f) (g := f) (μ := μ) one_le_two
    have h2 i : eLpNorm (partialDeriv i (η n)) 2 μ ≤
        eLpNorm (partialDeriv i (η n) - Df i) 2 μ + eLpNorm (Df i) 2 μ := by
      simpa using eLpNorm_add_le (f := partialDeriv i (η n) - Df i) (g := Df i) (μ := μ)
        one_le_two
    have h3 : eLpNorm (fderiv ℝ (η n)) 2 μ ≤ ∑ i, eLpNorm (partialDeriv i (η n)) 2 μ := by
      calc eLpNorm (fderiv ℝ (η n)) 2 μ
          ≤ eLpNorm (∑ i, fun x => ‖partialDeriv i (η n) x‖) 2 μ := by
            refine eLpNorm_mono_real
              ((hη' n).continuous_fderiv (by simp)).aestronglyMeasurable fun x => ?_
            simpa using Sob.fderiv_le_sum x
        _ ≤ ∑ i, eLpNorm (fun x => ‖partialDeriv i (η n) x‖) 2 μ :=
            eLpNorm_sum_le one_le_two
        _ = _ := Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hpm n i)
    calc eLpNorm (η n) 2 μ + eLpNorm (fderiv ℝ (η n)) 2 μ
        ≤ (eLpNorm (η n - f) 2 μ + eLpNorm f 2 μ) +
          ∑ i, (eLpNorm (partialDeriv i (η n) - Df i) 2 μ + eLpNorm (Df i) 2 μ) :=
          add_le_add h1 (h3.trans (Finset.sum_le_sum fun i _ => h2 i))
      _ = a n + b := by simp only [a, b, Finset.sum_add_distrib]; ring
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    hη0).exists_seq_tendsto_ae
  have hbfin : b ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨hf.1.eLpNorm_ne_top, ?_⟩
    exact ENNReal.sum_ne_top.2 fun i _ => (hf.2 i).1.eLpNorm_ne_top
  have hle : eLpNorm f 4 μ ≤ C * b := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => hηm (ns n)) f
      hf.1.aestronglyMeasurable hlim).trans ?_
    have h1 : Tendsto (fun n => (C : ℝ≥0∞) * (a (ns n) + b)) atTop (𝓝 (C * (0 + b))) :=
      ENNReal.Tendsto.const_mul ((ha.comp hns.tendsto_atTop).add_const b)
        (Or.inr ENNReal.coe_ne_top)
    rw [zero_add] at h1
    rw [← h1.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => hb (ns n))
  have hfin : (C : ℝ≥0∞) * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hbfin
  refine ⟨hle.trans_lt hfin.lt_top, ?_⟩
  refine (ENNReal.toReal_mono hfin hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hf.1.eLpNorm_ne_top
    (ENNReal.sum_ne_top.2 fun i _ => (hf.2 i).1.eLpNorm_ne_top),
    ENNReal.toReal_sum fun i _ => (hf.2 i).1.eLpNorm_ne_top]
  rfl

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Half
variable {d : ℕ}

/-- Lebesgue measure on the half-space. -/
private noncomputable abbrev hm (k : Fin d) : Measure (E d) := volume.restrict (half k)

/-- Undivided difference. -/
private noncomputable def sd (v : E d) (f : E d → ℝ) (x : E d) : ℝ := f (x + v) - f x

private theorem nrm_nonneg (Ω : Set (E d)) (f : E d → ℝ) : 0 ≤ nrm Ω f := ENNReal.toReal_nonneg

private theorem half_open (k : Fin d) : IsOpen (half k) :=
  isOpen_lt (by fun_prop) continuous_const

private theorem mp {k : Fin d} {v : E d} (hv : v k = 0) :
    MeasurePreserving (fun x : E d => x + v) (hm k) (hm k) := by
  have h := (measurePreserving_add_right (volume : Measure (E d)) v).restrict_preimage
    (half_open k).measurableSet
  have e : (fun x : E d => x + v) ⁻¹' half k = half k := by
    ext x; simp [half, hv]
  rwa [e] at h

private theorem emb (v : E d) : MeasurableEmbedding (fun x : E d => x + v) :=
  (MeasurableEquiv.addRight v).measurableEmbedding

private theorem sh_mem {k : Fin d} {v : E d} (hv : v k = 0) {f : E d → ℝ}
    (hf : MemLp f 2 (hm k)) : MemLp (fun x => f (x + v)) 2 (hm k) :=
  hf.comp_measurePreserving (mp hv)

private theorem sh_nrm {k : Fin d} {v : E d} (hv : v k = 0) {f : E d → ℝ}
    (hf : MemLp f 2 (hm k)) : nrm (half k) (fun x => f (x + v)) = nrm (half k) f :=
  congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (mp hv))

private theorem sd_mem {k : Fin d} {v : E d} (hv : v k = 0) {f : E d → ℝ}
    (hf : MemLp f 2 (hm k)) : MemLp (sd v f) 2 (hm k) := (sh_mem hv hf).sub hf

private theorem sd_ibp {k : Fin d} {v : E d} (hv : v k = 0) {f g : E d → ℝ}
    (hf : MemLp f 2 (hm k)) (hg : MemLp g 2 (hm k)) :
    ∫ x in half k, f x * sd (-v) g x = ∫ x in half k, sd v f x * g x := by
  have hv' : (-v) k = 0 := by simp [hv]
  have h1 : ∫ x in half k, f x * g (x + -v) = ∫ x in half k, f (x + v) * g x := by
    rw [← (mp hv).integral_comp (emb v)]
    simp
  have i1 : Integrable (fun x => f x * g (x + -v)) (hm k) := hf.integrable_mul (sh_mem hv' hg)
  have i2 : Integrable (fun x => f x * g x) (hm k) := hf.integrable_mul hg
  have i3 : Integrable (fun x => f (x + v) * g x) (hm k) := (sh_mem hv hf).integrable_mul hg
  simp only [sd, mul_sub, sub_mul]
  rw [integral_sub i1 i2, integral_sub i3 i2, h1]

private theorem im {μ : Measure (E d)} {f g : E d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

private theorem pair_sd {k : Fin d} {v : E d} (hv : v k = 0) {f g : E d → ℝ}
    (hf : MemLp f 2 (hm k)) (hg : MemLp g 2 (hm k)) : ∫ x in half k, f x * sd v g x =
      (∫ x in half k, f x * g (x + v)) - ∫ x in half k, f x * g x := by
  rw [← integral_sub (im hf (sh_mem hv hg)) (im hf hg)]
  simp only [sd, mul_sub]

/-- Convergence in `L²`. -/
private structure Lim (μ : Measure (E d)) (u : ℕ → E d → ℝ) (U : E d → ℝ) : Prop where
  mem : ∀ n, MemLp (u n) 2 μ
  lim : MemLp U 2 μ
  tend : Tendsto (fun n => eLpNorm (u n - U) 2 μ) atTop (𝓝 0)

private theorem Lim.toLp {μ : Measure (E d)} {u : ℕ → E d → ℝ} {U : E d → ℝ} (h : Lim μ u U) :
    Tendsto (fun n => (h.mem n).toLp (u n)) atTop (𝓝 (h.lim.toLp U)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine h.tend.congr fun n => eLpNorm_congr_ae ?_
  exact ((h.mem n).coeFn_toLp.sub h.lim.coeFn_toLp).symm

private theorem Lim.mul {μ : Measure (E d)} {u v : ℕ → E d → ℝ} {U V : E d → ℝ} (h : Lim μ u U)
    (h' : Lim μ v V) : Tendsto (fun n => ∫ x, u n x * v n x ∂μ) atTop (𝓝 (∫ x, U x * V x ∂μ)) := by
  have key {f g : E d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner]
    simp [mul_comm]
  have := h.toLp.inner h'.toLp (𝕜 := ℝ)
  simpa only [key] using this

private theorem Lim.const {μ : Measure (E d)} {U : E d → ℝ} (h : MemLp U 2 μ) :
    Lim μ (fun _ => U) U := ⟨fun _ => h, h, by simp⟩

private theorem mem_bdd {μ : Measure (E d)} {b f : E d → ℝ} (hb : Continuous b) {M : ℝ}
    (hM : ∀ x, |b x| ≤ M) (hf : MemLp f 2 μ) : MemLp (fun x => b x * f x) 2 μ :=
  hf.of_le_mul (c := M) (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

private theorem Lim.bdd {μ : Measure (E d)} {u : ℕ → E d → ℝ} {U b : E d → ℝ} (h : Lim μ u U)
    (hb : Continuous b) {M : ℝ} (hM : ∀ x, |b x| ≤ M) :
    Lim μ (fun n x => b x * u n x) (fun x => b x * U x) := by
  refine ⟨fun n => mem_bdd hb hM (h.mem n), mem_bdd hb hM h.lim, ?_⟩
  have h2 : Tendsto (fun n => ENNReal.ofReal M * eLpNorm (u n - U) 2 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h.tend (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (.of_forall fun x => ?_) 2
  · exact ((mem_bdd hb hM (h.mem n)).sub (mem_bdd hb hM h.lim)).aestronglyMeasurable
  · simp only [Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private theorem Lim.sd {k : Fin d} {v : E d} (hv : v k = 0) {u : ℕ → E d → ℝ} {U : E d → ℝ}
    (h : Lim (hm k) u U) : Lim (hm k) (fun n => sd v (u n)) (sd v U) := by
  refine ⟨fun n => sd_mem hv (h.mem n), sd_mem hv h.lim, ?_⟩
  have h2 : Tendsto (fun n => eLpNorm (u n - U) 2 (hm k) + eLpNorm (u n - U) 2 (hm k)) atTop
      (𝓝 0) := by simpa using h.tend.add h.tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  have hs := (h.mem n).sub h.lim
  have e : Half.sd v (u n) - Half.sd v U = (fun x => (u n - U) (x + v)) - (u n - U) := by
    ext x; simp only [Half.sd, Pi.sub_apply]; ring
  rw [e, ← eLpNorm_comp_measurePreserving hs.aestronglyMeasurable (mp hv)]
  refine (eLpNorm_sub_le (by norm_num)).trans ?_
  exact le_of_eq (by rw [← eLpNorm_comp_measurePreserving hs.aestronglyMeasurable (mp hv)]; rfl)

private theorem test_mem {V : Set (E d)} {ψ : E d → ℝ} (h : TestC1 V ψ) (μ : Measure (E d))
    [IsFiniteMeasureOnCompacts μ] : MemLp ψ 2 μ :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

private theorem partial_cont {ψ : E d → ℝ} (h : ContDiff ℝ 1 ψ) (i : Fin d) :
    Continuous (partialDeriv i ψ) := (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_mem {V : Set (E d)} {ψ : E d → ℝ} (h : TestC1 V ψ) (i : Fin d)
    (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] : MemLp (partialDeriv i ψ) 2 μ :=
  (partial_cont h.1 i).memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ _)

/-- A bound on all pairings with test functions bounds the norm. -/
private theorem nrm_le_of_tests {Ω : Set (E d)} (hΩ : IsOpen Ω) {f : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ, IsTestFunctionOn Ω ψ → |∫ x in Ω, f x * ψ x| ≤ C * nrm Ω ψ) : nrm Ω f ≤ C := by
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
    { carrier := {g | ∃ ψ, IsTestFunctionOn Ω ψ ∧ g =ᵐ[volume.restrict Ω] ψ}
      add_mem' := by
        rintro a b ⟨ψ, h1, h2⟩ ⟨φ, h3, h4⟩
        exact ⟨ψ + φ, ⟨h1.1.add h3.1, h1.2.1.add h3.2.1,
          (tsupport_add ψ φ).trans (union_subset h1.2.2 h3.2.2)⟩,
          (Lp.coeFn_add a b).trans (h2.add h4)⟩
      zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩,
        Lp.coeFn_zero ..⟩
      smul_mem' := by
        rintro c a ⟨ψ, h1, h2⟩
        exact ⟨c • ψ, ⟨h1.1.const_smul c, h1.2.1.smul_left (f := fun _ => c),
          (tsupport_smul_subset_right (fun _ => c) ψ).trans h1.2.2⟩,
          (Lp.coeFn_smul c a).trans (h2.const_smul c)⟩ }
  have key (g u : Lp ℝ 2 (volume.restrict Ω)) {G U : E d → ℝ} (hg : g =ᵐ[volume.restrict Ω] G)
      (hu : u =ᵐ[volume.restrict Ω] U) : inner ℝ g u = ∫ x in Ω, G x * U x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg, hu] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner]
    simp [mul_comm]
  have hS : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_orthogonal'] at hg
    have h0 : ∀ᵐ x ∂volume, x ∈ Ω → g x = 0 := by
      refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun ψ h1 h2 h3 => ?_
      · exact locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp g).locallyIntegrable (by norm_num))
      · have hm : MemLp ψ 2 (volume.restrict Ω) := h1.continuous.memLp_of_hasCompactSupport h2
        have h4 := hg (hm.toLp ψ) ⟨ψ, ⟨h1, h2, h3⟩, hm.coeFn_toLp⟩
        rw [key g _ (ae_eq_refl _) hm.coeFn_toLp] at h4
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω), ← h4]
        · simp [mul_comm]
        · intro x hx
          rw [image_eq_zero_of_notMem_tsupport fun h' => hx (h3 h'), zero_smul]
    refine Lp.ext ?_
    have h5 : g =ᵐ[volume.restrict Ω] fun _ => (0 : ℝ) := (ae_restrict_iff' hΩ.measurableSet).2 h0
    exact h5.trans (Lp.coeFn_zero ..).symm
  let F := hf.toLp f
  have hc : IsClosed {g : Lp ℝ 2 (volume.restrict Ω) | |inner ℝ F g| ≤ C * ‖g‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : (S : Set (Lp ℝ 2 (volume.restrict Ω))) ⊆ {g | |inner ℝ F g| ≤ C * ‖g‖} := by
    rintro g ⟨ψ, h1, h2⟩
    have hn : nrm Ω ψ = ‖g‖ := by rw [Lp.norm_def, nrm, eLpNorm_congr_ae h2]
    simpa only [mem_ofPred_eq, key F g hf.coeFn_toLp h2, hn] using h ψ h1
  have hF : F ∈ S.topologicalClosure := by rw [hS]; trivial
  have h1 := closure_minimal hsub hc hF
  have h2 : ‖F‖ * ‖F‖ ≤ C * ‖F‖ := by
    simpa only [mem_ofPred_eq, real_inner_self_eq_norm_mul_norm, abs_mul_abs_self,
      abs_of_nonneg (mul_self_nonneg ‖F‖)] using h1
  have h3 : nrm Ω f = ‖F‖ := by rw [Lp.norm_toLp]; rfl
  rw [h3]
  by_cases h0 : ‖F‖ = 0
  · rwa [h0]
  · exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private theorem pair_deriv {k j : Fin d} {f ψ : E d → ℝ} (hf : MemLp f 2 (hm k))
    (hψ : TestC1 univ ψ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in half k, f x * ψ (x + -(s • EuclideanSpace.single j 1)))
      (-∫ x in half k, f x * partialDeriv j ψ (x + -(s • EuclideanSpace.single j 1))) s := by
  let e : E d := EuclideanSpace.single j 1
  obtain ⟨R, hR⟩ := hψ.2.1.isCompact.isBounded.subset_closedBall (0 : E d)
  have hpc := partial_cont hψ.1 j
  obtain ⟨C, hC⟩ := hpc.bounded_above_of_compact_support (hψ.2.1.fderiv_apply ℝ _)
  have hz (y : E d) (hy : R < ‖y‖) : partialDeriv j ψ y = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h' => ?_
    have := hR (tsupport_fderiv_apply_subset ℝ e h')
    rw [mem_closedBall_zero_iff] at this
    linarith
  let B : E d → ℝ := (closedBall (0 : E d) (R + |s| + 1)).indicator fun _ => C
  have hB : MemLp B 2 (hm k) := by
    refine memLp_indicator_const 2 (s := closedBall (0 : E d) (R + |s| + 1))
      measurableSet_closedBall.nullMeasurableSet C (Or.inr ?_)
    exact ((Measure.restrict_apply_le (μ := volume) _ _).trans_lt
      (measure_closedBall_lt_top (μ := (volume : Measure (E d))))).ne
  have hsh (t : ℝ) : Continuous fun x : E d => ψ (x + -(t • e)) := by
    have := hψ.1.continuous; fun_prop
  have hsh' (t : ℝ) : Continuous fun x : E d => partialDeriv j ψ (x + -(t • e)) := by
    fun_prop
  have hcs (t : ℝ) : HasCompactSupport fun x : E d => ψ (x + -(t • e)) :=
    hψ.2.1.comp_homeomorph (Homeomorph.addRight (-(t • e)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := hm k) (𝕜 := ℝ)
    (F := fun t x => f x * ψ (x + -(t • e))) (F' := fun t x => f x * -partialDeriv j ψ
      (x + -(t • e))) (x₀ := s) (s := ball s 1) (bound := fun x => |f x| * B x)
    (ball_mem_nhds s one_pos)
    (.of_forall fun t => hf.aestronglyMeasurable.mul (hsh t).aestronglyMeasurable)
    (im hf ((hsh s).memLp_of_hasCompactSupport (hcs s)))
    (hf.aestronglyMeasurable.mul (hsh' s).neg.aestronglyMeasurable)
    (.of_forall fun x t ht => ?_) (im hf.norm hB) (.of_forall fun x t _ => ?_)
  · convert h.2 using 1
    rw [← integral_neg]
    simp [e]
  · rw [norm_mul, norm_neg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hx : x ∈ closedBall (0 : E d) (R + |s| + 1)
    · simpa [B, hx] using hC _
    · rw [hz _ ?_]
      · simp [B, hx]
      · rw [mem_closedBall_zero_iff, not_le] at hx
        have h1 : ‖t • e‖ ≤ |s| + 1 := by
          have h2 : |t - s| < 1 := by simpa [Real.dist_eq] using ht
          have h3 : ‖t • e‖ = |t| := by simp [e, norm_smul]
          rw [h3]
          calc |t| = |s + (t - s)| := by ring_nf
            _ ≤ |s| + |t - s| := abs_add_le _ _
            _ ≤ _ := by linarith
        have h2 := norm_sub_le (x + -(t • e)) (-(t • e))
        rw [add_sub_cancel_right, norm_neg] at h2
        linarith
  · have h1 : HasFDerivAt ψ (fderiv ℝ ψ (x + -(t • e))) (x + -(t • e)) :=
      (hψ.1.differentiable (by simp) _).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + -(t • e)) (-e) t := by
      simpa using ((hasDerivAt_id t).smul_const e).neg.const_add x
    have h3 := (h1.comp_hasDerivAt t h2).const_mul (f x)
    simpa [partialDeriv, e] using h3

private theorem shift_test {k : Fin d} {v : E d} (hv : v k = 0) {ψ : E d → ℝ}
    (h : IsTestFunctionOn (half k) ψ) : IsTestFunctionOn (half k) fun x => ψ (x + v) := by
  refine ⟨h.1.comp (contDiff_id.add contDiff_const),
    h.2.1.comp_homeomorph (Homeomorph.addRight v), fun x hx => ?_⟩
  have h1 : x + v ∈ tsupport ψ := by
    have := tsupport_comp_eq_preimage ψ (Homeomorph.addRight v)
    exact (this ▸ hx : x ∈ Homeomorph.addRight v ⁻¹' tsupport ψ)
  have h2 := h.2.2 h1
  simpa [half, hv] using h2

private theorem partial_shift (v : E d) (ψ : E d → ℝ) (i : Fin d) :
    partialDeriv i (fun x => ψ (x + v)) = fun x => partialDeriv i ψ (x + v) := by
  ext x; simp only [partialDeriv, fderiv_comp_add_right]

/-- Differences in a tangential direction are bounded by the weak derivative. -/
private theorem sd_bound {k j : Fin d} (hj : j ≠ k) {f g : E d → ℝ} (hf : MemLp f 2 (hm k))
    (hg : MemLp g 2 (hm k)) (hw : IsWeakPartialDerivOn (half k) j f g) (h : ℝ) :
    nrm (half k) (sd (h • EuclideanSpace.single j 1) f) ≤ |h| * nrm (half k) g := by
  have hv (s : ℝ) : (s • EuclideanSpace.single j (1 : ℝ) : E d) k = 0 := by simp [hj.symm]
  have hv' (s : ℝ) : (-(s • EuclideanSpace.single j (1 : ℝ)) : E d) k = 0 := by simp [hj.symm]
  refine nrm_le_of_tests (half_open k) (sd_mem (hv h) hf)
    (mul_nonneg (abs_nonneg h) ENNReal.toReal_nonneg) fun ψ hψ => ?_
  have h2 : MemLp ψ 2 (hm k) := test_mem (IsTestFunctionOn.testC1 hψ) _
  rw [← sd_ibp (hv h) hf h2]
  have h3 (s : ℝ) : MemLp (fun x => ψ (x + -(s • EuclideanSpace.single j 1))) 2 (hm k) :=
    sh_mem (hv' s) h2
  have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := 0) (y := h)
    (C := nrm (half k) g * nrm (half k) ψ)
    (fun s _ => (pair_deriv (j := j) hf
      ⟨(IsTestFunctionOn.testC1 hψ).1, hψ.2.1, subset_univ _⟩ s).hasDerivWithinAt)
    (fun s _ => by
      have h5 := hw _ (shift_test (hv' s) hψ)
      rw [partial_shift] at h5
      rw [h5, neg_neg, Real.norm_eq_abs]
      refine (abs_integral_mul_le hg (h3 s)).trans (le_of_eq ?_)
      rw [sh_nrm (hv' s) h2]) convex_univ trivial trivial
  simp only [sub_zero, Real.norm_eq_abs, zero_smul, neg_zero, add_zero] at h4
  rw [pair_sd (hv' h) hf h2]
  refine h4.trans (le_of_eq (by ring))

/-- Bounded differences give a weak derivative. -/
private theorem weak_of_sd {k j : Fin d} (hj : j ≠ k) {f : E d → ℝ} (hf : MemLp f 2 (hm k))
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (h : ∀ s : ℝ, |s| < ε →
      nrm (half k) (sd (s • EuclideanSpace.single j 1) f) ≤ |s| * C) :
    ∃ g, MemLp g 2 (hm k) ∧ IsWeakPartialDerivOn (half k) j f g ∧ nrm (half k) g ≤ C := by
  have hv (s : ℝ) : (s • EuclideanSpace.single j (1 : ℝ) : E d) k = 0 := by simp [hj.symm]
  have hv' (s : ℝ) : (-(s • EuclideanSpace.single j (1 : ℝ)) : E d) k = 0 := by simp [hj.symm]
  refine weak_of_bound (half_open k) hf hC fun ψ hψ => ?_
  have h2 : MemLp ψ 2 (hm k) := test_mem (IsTestFunctionOn.testC1 hψ) _
  have h1 := pair_deriv (j := j) hf ⟨(IsTestFunctionOn.testC1 hψ).1, hψ.2.1, subset_univ _⟩ 0
  have h3 := h1.le_of_lip' (C := C * nrm (half k) ψ) (mul_nonneg hC ENNReal.toReal_nonneg) (by
    filter_upwards [ball_mem_nhds (0 : ℝ) hε] with s hs
    have hs' : |s| < ε := by simpa [Real.dist_eq] using hs
    simp only [zero_smul, neg_zero, add_zero, sub_zero, Real.norm_eq_abs]
    rw [← pair_sd (hv' s) hf h2, sd_ibp (hv s) hf h2]
    refine (abs_integral_mul_le (sd_mem (hv s) hf) h2).trans ?_
    calc _ ≤ |s| * C * nrm (half k) ψ :=
          mul_le_mul_of_nonneg_right (h s hs') ENNReal.toReal_nonneg
      _ = _ := by ring)
  simpa using h3

private theorem partial_sd (v : E d) {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    partialDeriv i (sd v f) = sd v (partialDeriv i f) := by
  have hd := hf.differentiable (by simp)
  ext x
  have h1 : DifferentiableAt ℝ (fun x => f (x + v)) x := by fun_prop
  have h2 : sd v f = (fun x => f (x + v)) - f := rfl
  rw [partialDeriv, h2, fderiv_sub h1 (hd x), fderiv_comp_add_right]
  rfl

private theorem sd_test {k : Fin d} {v : E d} (hv : v k = 0) {V : Set (E d)}
    (hV : V = univ ∨ V = half k) {y₀ : E d} {ρ ε : ℝ} (hε : ‖v‖ ≤ ε) {f : E d → ℝ}
    (h : TestC1 (V ∩ ball y₀ ρ) f) : TestC1 (V ∩ ball y₀ (ρ + ε)) (sd v f) := by
  have hc1 : HasCompactSupport fun x => f (x + v) :=
    h.2.1.comp_homeomorph (Homeomorph.addRight v)
  have hVs (x : E d) : x + v ∈ V ↔ x ∈ V := by
    rcases hV with rfl | rfl
    · simp
    · simp [half, hv]
  refine ⟨(h.1.comp (contDiff_id.add contDiff_const)).sub h.1, ?_, ?_⟩
  · exact hc1.sub h.2.1
  have h1 : tsupport (sd v f) ⊆ (Homeomorph.addRight v ⁻¹' tsupport f) ∪ tsupport f := by
    refine closure_minimal (fun x hx => ?_)
      (((isClosed_tsupport f).preimage (Homeomorph.addRight v).continuous).union
        (isClosed_tsupport f))
    by_contra hc
    rw [mem_union, not_or] at hc
    refine hx ?_
    have h3 : f (x + v) = 0 := image_eq_zero_of_notMem_tsupport hc.1
    rw [sd, h3, image_eq_zero_of_notMem_tsupport hc.2, sub_zero]
  have hε0 := (norm_nonneg v).trans hε
  intro x hx
  rcases h1 hx with hx | hx
  · have h2 := h.2.2 (show x + v ∈ tsupport f from hx)
    refine ⟨(hVs x).1 h2.1, ?_⟩
    have h3 := h2.2
    rw [mem_ball_iff_norm] at h3 ⊢
    calc ‖x - y₀‖ = ‖(x + v - y₀) - v‖ := by congr 1; abel
      _ ≤ ‖x + v - y₀‖ + ‖v‖ := norm_sub_le _ _
      _ < _ := by linarith
  · have h2 := h.2.2 hx
    exact ⟨h2.1, ball_subset_ball (by linarith) h2.2⟩

private theorem int4 {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : Measure (E d)}
    {F : ι → ι → κ → κ → E d → ℝ} (h : ∀ α β i j, Integrable (F α β i j) μ) :
    ∫ x, ∑ α, ∑ β, ∑ i, ∑ j, F α β i j x ∂μ = ∑ α, ∑ β, ∑ i, ∑ j, ∫ x, F α β i j x ∂μ := by
  have h1 α β i : Integrable (fun x => ∑ j, F α β i j x) μ :=
    integrable_finsetSum _ fun j _ => h α β i j
  have h2 α β : Integrable (fun x => ∑ i, ∑ j, F α β i j x) μ :=
    integrable_finsetSum _ fun i _ => h1 α β i
  have h3 α : Integrable (fun x => ∑ β, ∑ i, ∑ j, F α β i j x) μ :=
    integrable_finsetSum _ fun β _ => h2 α β
  rw [integral_finsetSum _ fun α _ => h3 α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => h2 α β]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_finsetSum _ fun i _ => h1 α β i]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h α β i j

private theorem int12 {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : Measure (E d)}
    {F : ι → E d → ℝ} {G : ι → κ → E d → ℝ} (h : ∀ α, Integrable (F α) μ)
    (h' : ∀ α i, Integrable (G α i) μ) :
    ∫ x, (∑ α, F α x + ∑ α, ∑ i, G α i x) ∂μ =
      ∑ α, ∫ x, F α x ∂μ + ∑ α, ∑ i, ∫ x, G α i x ∂μ := by
  have h1 α : Integrable (fun x => ∑ i, G α i x) μ := integrable_finsetSum _ fun i _ => h' α i
  rw [integral_add (integrable_finsetSum _ fun α _ => h α) (integrable_finsetSum _ fun α _ => h1 α),
    integral_finsetSum _ fun α _ => h α, integral_finsetSum _ fun α _ => h1 α]
  congr 1
  exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun i _ => h' α i

private theorem nrm_bdd {Ω : Set (E d)} {b f : E d → ℝ} (hb : Continuous b) {M : ℝ}
    (hM : ∀ x, |b x| ≤ M) (hf : MemLp f 2 (volume.restrict Ω)) :
    nrm Ω (fun x => b x * f x) ≤ M * nrm Ω f := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : eLpNorm (fun x => b x * f x) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal M * eLpNorm f 2 (volume.restrict Ω) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (mem_bdd hb hM hf).aestronglyMeasurable
      (.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)) 2
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at h2

private theorem absorb {ι : Type*} [Fintype ι] {X : ι → ℝ} {θ a b s : ℝ} (hθ : 0 < θ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (h : θ * ∑ i, X i ^ 2 ≤ a * s * ∑ i, X i + b * s ^ 2) (i : ι) :
    X i ≤ √(Fintype.card ι * a ^ 2 / θ ^ 2 + 2 * b / θ) * s := by
  have h1 : a * s * ∑ i, X i ≤ ∑ i, (θ / 2 * X i ^ 2 + (a * s) ^ 2 / (2 * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : 0 ≤ (θ * X i - a * s) ^ 2 / (2 * θ) := by positivity
    have h3 : (θ * X i - a * s) ^ 2 / (2 * θ) =
        θ / 2 * X i ^ 2 + (a * s) ^ 2 / (2 * θ) - a * s * X i := by field_simp; ring
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h1
  have h4 : X i ^ 2 ≤ ∑ i, X i ^ 2 :=
    Finset.single_le_sum (f := fun i => X i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h5 : X i ^ 2 ≤ (Fintype.card ι * a ^ 2 / θ ^ 2 + 2 * b / θ) * s ^ 2 := by
    have h6 : θ / 2 * ∑ i, X i ^ 2 ≤ Fintype.card ι * ((a * s) ^ 2 / (2 * θ)) + b * s ^ 2 := by
      linarith
    have h7 : θ / 2 * X i ^ 2 ≤ Fintype.card ι * ((a * s) ^ 2 / (2 * θ)) + b * s ^ 2 :=
      (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h6
    have h8 : Fintype.card ι * ((a * s) ^ 2 / (2 * θ)) + b * s ^ 2 =
        θ / 2 * ((Fintype.card ι * a ^ 2 / θ ^ 2 + 2 * b / θ) * s ^ 2) := by field_simp
    rw [h8] at h7
    exact le_of_mul_le_mul_left h7 (by positivity)
  calc X i ≤ √(X i ^ 2) := Real.le_sqrt_of_sq_le le_rfl
    _ ≤ √((Fintype.card ι * a ^ 2 / θ ^ 2 + 2 * b / θ) * s ^ 2) := Real.sqrt_le_sqrt h5
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs]

section Tangential
variable {m : ℕ} {k : Fin d} {a : Fin m → Fin m → Fin d → Fin d → E d → ℝ} {M θ C₀ r : ℝ}
  {y₀ : E d} {V : Set (E d)} {w : Fin m → E d → ℝ} {Dw : Fin m → Fin d → E d → ℝ}
  {g : Fin m → E d → ℝ} {G : Fin m → Fin d → E d → ℝ} {DG : Fin m → Fin d → Fin d → E d → ℝ}

/-- The equation with the sums outside the integrals. -/
private theorem eq_sum (hac : ∀ α β i j, Continuous (a α β i j))
    (hM : ∀ α β i j y, |a α β i j y| ≤ M)
    (hDw : ∀ α i, MemLp (Dw α i) 2 (hm k)) (hg : ∀ α, MemLp (g α) 2 (hm k))
    (hG : ∀ α i, MemLp (G α i) 2 (hm k)) {η : Fin m → E d → ℝ} (hη : ∀ α, TestC1 univ (η α))
    (h : ∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j y * Dw β j y * partialDeriv i (η α) y =
      ∫ y in half k, (∑ α, g α y * η α y + ∑ α, ∑ i, G α i y * partialDeriv i (η α) y)) :
    ∑ α, ∑ β, ∑ i, ∑ j, ∫ y in half k, a α β i j y * Dw β j y * partialDeriv i (η α) y =
      (∑ α, ∫ y in half k, g α y * η α y) +
        ∑ α, ∑ i, ∫ y in half k, G α i y * partialDeriv i (η α) y := by
  rw [← int4 fun α β i j => im (mem_bdd (hac α β i j) (hM α β i j) (hDw β j))
    (partial_mem (hη α) i _), ← int12 (fun α => im (hg α) (test_mem (hη α) _))
    fun α i => im (hG α i) (partial_mem (hη α) i _)]
  exact h

private theorem tangential_step (ha : ∀ α β i j, ContDiff ℝ 1 (a α β i j)) (hr : 0 < r)
    (hM : ∀ α β i j y, |a α β i j y| ≤ M ∧ ‖fderiv ℝ (a α β i j) y‖ ≤ M)
    (hM0 : 0 ≤ M) (hV : V = univ ∨ V = half k)
    (hGa : ∀ η : Fin m → E d → ℝ, (∀ α, TestC1 (V ∩ ball y₀ (2 * r)) (η α)) →
      θ * ∑ α, ∑ i, ∫ y in half k, partialDeriv i (η α) y ^ 2 ≤
        (∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j,
          a α β i j y * partialDeriv j (η β) y * partialDeriv i (η α) y) +
          C₀ * ∑ α, ∫ y in half k, η α y ^ 2)
    (hw : ∀ α, IsH1c (V ∩ ball y₀ r) (half k) (w α) (Dw α)) (hg : ∀ α, MemLp (g α) 2 (hm k))
    (hG : ∀ α i, IsH1 (half k) (G α i) (DG α i))
    (heq : ∀ η : Fin m → E d → ℝ, (∀ α, TestC1 (V ∩ ball y₀ (2 * r)) (η α)) →
      ∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j y * Dw β j y * partialDeriv i (η α) y =
        ∫ y in half k, (∑ α, g α y * η α y + ∑ α, ∑ i, G α i y * partialDeriv i (η α) y))
    {K : ℝ} (hKg : ∀ α, nrm (half k) (g α) ≤ K) (hKG : ∀ α i j, nrm (half k) (DG α i j) ≤ K)
    (hKw : ∀ α i, nrm (half k) (Dw α i) ≤ K) (hK : 0 ≤ K) {j₀ : Fin d} (hj : j₀ ≠ k) {h : ℝ}
    (hh : |h| < r / 2) :
    θ * ∑ α, ∑ i, nrm (half k) (sd (h • EuclideanSpace.single j₀ 1) (Dw α i)) ^ 2 ≤
      (m * d * M + 2) * (|h| * K) *
        ∑ α, ∑ i, nrm (half k) (sd (h • EuclideanSpace.single j₀ 1) (Dw α i)) +
        m * |C₀| * (|h| * K) ^ 2 := by
  classical
  set v : E d := h • EuclideanSpace.single j₀ 1 with hvdef
  have hv : v k = 0 := by simp [v, hj.symm]
  have hv' : (-v) k = 0 := by simp [hv]
  have hvn : ‖v‖ = |h| := by simp [v, norm_smul]
  have hac α β i j : Continuous (a α β i j) := (ha α β i j).continuous
  have hMa α β i j y : |a α β i j y| ≤ M := (hM α β i j y).1
  have hDm α i : MemLp (Dw α i) 2 (hm k) := (hw α).2.1 i
  choose η hη hη0 hη1 using fun α => (hw α).2.2
  have hη2 α n : TestC1 univ (η α n) := ⟨(hη α n).1, (hη α n).2.1, subset_univ _⟩
  have L0 α : Lim (hm k) (η α) (w α) := ⟨fun n => test_mem (hη α n) _, (hw α).1, hη0 α⟩
  have L1 α i : Lim (hm k) (fun n => partialDeriv i (η α n)) (Dw α i) :=
    ⟨fun n => partial_mem (hη α n) i _, hDm α i, hη1 α i⟩
  have S0 α := (L0 α).sd hv
  have S1 α i := (L1 α i).sd hv
  have T0 α := (S0 α).sd hv'
  have T1 α i := (S1 α i).sd hv'
  -- test functions
  have t1 α n : TestC1 (V ∩ ball y₀ (r + r / 2)) (sd v (η α n)) :=
    sd_test hv hV (hvn.le.trans hh.le) (hη α n)
  have t2 α n : TestC1 (V ∩ ball y₀ (2 * r)) (sd (-v) (sd v (η α n))) := by
    have := sd_test hv' hV (ε := r / 2) (by rw [norm_neg, hvn]; exact hh.le) (t1 α n)
    rwa [show r + r / 2 + r / 2 = 2 * r by ring] at this
  have t1' α n : TestC1 (V ∩ ball y₀ (2 * r)) (sd v (η α n)) :=
    ⟨(t1 α n).1, (t1 α n).2.1, (t1 α n).2.2.trans
      (inter_subset_inter_right _ (ball_subset_ball (by linarith)))⟩
  have p1 α n i : partialDeriv i (sd v (η α n)) = sd v (partialDeriv i (η α n)) :=
    partial_sd v (hη α n).1 i
  have p2 α n i : partialDeriv i (sd (-v) (sd v (η α n))) =
      sd (-v) (sd v (partialDeriv i (η α n))) := by
    rw [partial_sd _ (t1 α n).1, p1]
  let U α i := sd v (Dw α i)
  let W α := sd v (w α)
  have hU α i : MemLp (U α i) 2 (hm k) := sd_mem hv (hDm α i)
  have hW α : MemLp (W α) 2 (hm k) := sd_mem hv (hw α).1
  have haD α β i j : MemLp (fun y => a α β i j y * Dw β j y) 2 (hm k) :=
    mem_bdd (hac α β i j) (hMa α β i j) (hDm β j)
  have haU α β i j : MemLp (fun y => a α β i j y * U β j y) 2 (hm k) :=
    mem_bdd (hac α β i j) (hMa α β i j) (hU β j)
  -- the differenced equation
  have E1 : ∑ α, ∑ β, ∑ i, ∑ j, ∫ y in half k, sd v (fun y => a α β i j y * Dw β j y) y * U α i y =
      (∑ α, ∫ y in half k, g α y * sd (-v) (W α) y) +
        ∑ α, ∑ i, ∫ y in half k, sd v (G α i) y * U α i y := by
    have e n := eq_sum hac hMa hDm hg (fun α i => (hG α i).1)
      (fun α => ⟨(t2 α n).1, (t2 α n).2.1, subset_univ _⟩) (heq _ fun α => t2 α n)
    simp only [p2] at e
    have l1 : Tendsto (fun n => ∑ α, ∑ β, ∑ i, ∑ j, ∫ y in half k, a α β i j y * Dw β j y *
        sd (-v) (sd v (partialDeriv i (η α n))) y) atTop (𝓝 (∑ α, ∑ β, ∑ i, ∑ j,
          ∫ y in half k, a α β i j y * Dw β j y * sd (-v) (sd v (Dw α i)) y)) :=
      tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => tendsto_finsetSum _
        fun i _ => tendsto_finsetSum _ fun j _ => (Lim.const (haD α β i j)).mul (T1 α i)
    have l2 : Tendsto (fun n => (∑ α, ∫ y in half k, g α y * sd (-v) (sd v (η α n)) y) +
        ∑ α, ∑ i, ∫ y in half k, G α i y * sd (-v) (sd v (partialDeriv i (η α n))) y) atTop
        (𝓝 ((∑ α, ∫ y in half k, g α y * sd (-v) (sd v (w α)) y) +
          ∑ α, ∑ i, ∫ y in half k, G α i y * sd (-v) (sd v (Dw α i)) y)) :=
      (tendsto_finsetSum _ fun α _ => (Lim.const (hg α)).mul (T0 α)).add
        (tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun i _ =>
          (Lim.const (hG α i).1).mul (T1 α i))
    have l3 := tendsto_nhds_unique l1 (l2.congr fun n => (e n).symm)
    calc _ = ∑ α, ∑ β, ∑ i, ∑ j,
          ∫ y in half k, a α β i j y * Dw β j y * sd (-v) (sd v (Dw α i)) y :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              (sd_ibp hv (haD α β i j) (hU α i)).symm
      _ = _ := l3
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
          sd_ibp hv (hG α i).1 (hU α i)
  -- the differenced Gårding inequality
  have G1 : θ * ∑ α, ∑ i, nrm (half k) (U α i) ^ 2 ≤
      (∑ α, ∑ β, ∑ i, ∑ j, ∫ y in half k, a α β i j y * U β j y * U α i y) +
        C₀ * ∑ α, nrm (half k) (W α) ^ 2 := by
    have e n := hGa _ fun α => t1' α n
    have e2 n : ∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j y *
        partialDeriv j (sd v (η β n)) y * partialDeriv i (sd v (η α n)) y =
        ∑ α, ∑ β, ∑ i, ∑ j, ∫ y in half k, a α β i j y *
          partialDeriv j (sd v (η β n)) y * partialDeriv i (sd v (η α n)) y :=
      int4 fun α β i j => im (mem_bdd (hac α β i j) (hMa α β i j) (partial_mem (t1 β n) j _))
        (partial_mem (t1 α n) i _)
    simp only [p1] at e e2
    simp only [e2, pow_two] at e
    simp only [nrm_sq (hU _ _), nrm_sq (hW _), pow_two]
    have l1 := (tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun i _ =>
      (S1 α i).mul (S1 α i)).const_mul θ
    have l2 := (tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ =>
      tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
        ((S1 β j).bdd (hac α β i j) (hMa α β i j)).mul (S1 α i)).add
      ((tendsto_finsetSum Finset.univ fun α _ => (S0 α).mul (S0 α)).const_mul C₀)
    exact le_of_tendsto_of_tendsto' l1 l2 e
  -- the product rule for differences
  have R1 α β i j : ∫ y in half k, a α β i j y * U β j y * U α i y ≤
      (∫ y in half k, sd v (fun y => a α β i j y * Dw β j y) y * U α i y) +
        M * (|h| * K) * nrm (half k) (U α i) := by
    have hb y : |sd v (a α β i j) y| ≤ M * |h| := by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := a α β i j) (s := univ)
        (x := y) (y := y + v) (fun x _ => (ha α β i j).differentiable (by simp) x)
        (fun x _ => (hM α β i j x).2) convex_univ trivial trivial
      simpa [sd, hvn] using this
    have hbc : Continuous (sd v (a α β i j)) :=
      ((hac α β i j).comp (continuous_id.add continuous_const)).sub (hac α β i j)
    have hs := sh_mem hv (hDm β j)
    have h1 : ∫ y in half k, sd v (fun y => a α β i j y * Dw β j y) y * U α i y =
        (∫ y in half k, a α β i j y * U β j y * U α i y) +
          ∫ y in half k, sd v (a α β i j) y * Dw β j (y + v) * U α i y := by
      rw [← integral_add (im (haU α β i j) (hU α i)) (im (mem_bdd hbc hb hs) (hU α i))]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [sd, U]; ring
    have h2 : -(nrm (half k) (fun y => sd v (a α β i j) y * Dw β j (y + v)) *
        nrm (half k) (U α i)) ≤ ∫ y in half k, sd v (a α β i j) y * Dw β j (y + v) * U α i y :=
      (abs_le.1 (abs_integral_mul_le (mem_bdd hbc hb hs) (hU α i))).1
    have h3 : nrm (half k) (fun y => sd v (a α β i j) y * Dw β j (y + v)) ≤ M * (|h| * K) := by
      refine (nrm_bdd hbc hb hs).trans ?_
      rw [sh_nrm hv (hDm β j), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKw β j) (abs_nonneg h)) hM0
    have h4 := mul_le_mul_of_nonneg_right h3 (nrm_nonneg (half k) (U α i))
    rw [h1]
    linarith
  -- bounds for the lower order terms
  have hwk α : IsH1 (half k) (w α) (Dw α) := (hw α).isH1 (half_open k)
  have hWk α : IsWeakPartialDerivOn (half k) j₀ (W α) (U α j₀) := by
    have : IsH1c univ (half k) (W α) (U α) := ⟨hW α, hU α, fun n => sd v (η α n),
      fun n => ⟨(t1 α n).1, (t1 α n).2.1, subset_univ _⟩, (S0 α).tend, fun i => by
        simpa only [p1] using (S1 α i).tend⟩
    exact ((this.isH1 (half_open k)).2 j₀).2
  have B1 α : ∫ y in half k, g α y * sd (-v) (W α) y ≤ |h| * K * nrm (half k) (U α j₀) := by
    have h1 := sd_bound hj (hW α) (hU α j₀) (hWk α) (-h)
    rw [neg_smul, ← hvdef, abs_neg] at h1
    refine (le_abs_self _).trans ((abs_integral_mul_le (hg α) (sd_mem hv' (hW α))).trans ?_)
    calc _ ≤ K * (|h| * nrm (half k) (U α j₀)) :=
          mul_le_mul (hKg α) h1 ENNReal.toReal_nonneg hK
      _ = _ := by ring
  have B2 α i : ∫ y in half k, sd v (G α i) y * U α i y ≤ |h| * K * nrm (half k) (U α i) := by
    refine (le_abs_self _).trans
      ((abs_integral_mul_le (sd_mem hv (hG α i).1) (hU α i)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    exact (sd_bound hj (hG α i).1 ((hG α i).2 j₀).1 ((hG α i).2 j₀).2 h).trans
      (mul_le_mul_of_nonneg_left (hKG α i j₀) (abs_nonneg h))
  have B3 α : nrm (half k) (W α) ^ 2 ≤ (|h| * K) ^ 2 := by
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
    exact (sd_bound hj (hw α).1 (hDm α j₀) ((hwk α).2 j₀).2 h).trans
      (mul_le_mul_of_nonneg_left (hKw α j₀) (abs_nonneg h))
  have s1 : ∑ α, ∑ β, ∑ i, ∑ j, ∫ y in half k, a α β i j y * U β j y * U α i y ≤
      ∑ α, ∑ β, ∑ i, ∑ j, (∫ y in half k, sd v (fun y => a α β i j y * Dw β j y) y * U α i y) +
        m * d * M * (|h| * K) * ∑ α, ∑ i, nrm (half k) (U α i) := by
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => Finset.sum_le_sum
      fun i _ => Finset.sum_le_sum fun j _ => R1 α β i j).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
  have s2 : ∑ α, ∫ y in half k, g α y * sd (-v) (W α) y ≤
      |h| * K * ∑ α, ∑ i, nrm (half k) (U α i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => (B1 α).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.single_le_sum (f := fun i => nrm (half k) (U α i))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j₀)
  have s3 : ∑ α, ∑ i, ∫ y in half k, sd v (G α i) y * U α i y ≤
      |h| * K * ∑ α, ∑ i, nrm (half k) (U α i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => B2 α i
  have s4 : C₀ * ∑ α, nrm (half k) (W α) ^ 2 ≤ m * |C₀| * (|h| * K) ^ 2 := by
    calc C₀ * ∑ α, nrm (half k) (W α) ^ 2 ≤ |C₀| * ∑ α, nrm (half k) (W α) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ |C₀| * ∑ _α : Fin m, (|h| * K) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => B3 α) (abs_nonneg _)
      _ = _ := by simp; ring
  have := G1.trans (add_le_add (s1.trans (add_le_add (E1.trans_le (add_le_add s2 s3)) le_rfl)) s4)
  refine this.trans (le_of_eq ?_)
  ring

private theorem tangential (ha : ∀ α β i j, ContDiff ℝ 1 (a α β i j)) (hr : 0 < r)
    (hθ : 0 < θ) (hM : ∀ α β i j y, |a α β i j y| ≤ M ∧ ‖fderiv ℝ (a α β i j) y‖ ≤ M)
    (hM0 : 0 ≤ M) (hV : V = univ ∨ V = half k)
    (hGa : ∀ η : Fin m → E d → ℝ, (∀ α, TestC1 (V ∩ ball y₀ (2 * r)) (η α)) →
      θ * ∑ α, ∑ i, ∫ y in half k, partialDeriv i (η α) y ^ 2 ≤
        (∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j,
          a α β i j y * partialDeriv j (η β) y * partialDeriv i (η α) y) +
          C₀ * ∑ α, ∫ y in half k, η α y ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ)
      (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ)
      (DG : Fin m → Fin d → Fin d → E d → ℝ) (K : ℝ),
      (∀ α, IsH1c (V ∩ ball y₀ r) (half k) (w α) (Dw α)) → (∀ α, MemLp (g α) 2 (hm k)) →
      (∀ α i, IsH1 (half k) (G α i) (DG α i)) →
      (∀ η : Fin m → E d → ℝ, (∀ α, TestC1 (V ∩ ball y₀ (2 * r)) (η α)) →
        ∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j y * Dw β j y * partialDeriv i (η α) y =
          ∫ y in half k, (∑ α, g α y * η α y + ∑ α, ∑ i, G α i y * partialDeriv i (η α) y)) →
      (∀ α, nrm (half k) (g α) ≤ K) → (∀ α i j, nrm (half k) (DG α i j) ≤ K) →
      (∀ α i, nrm (half k) (Dw α i) ≤ K) → 0 ≤ K → ∀ α i j, j ≠ k →
      ∃ D, MemLp D 2 (hm k) ∧ IsWeakPartialDerivOn (half k) j (Dw α i) D ∧
        nrm (half k) D ≤ C * K := by
  refine ⟨√(Fintype.card (Fin m × Fin d) * (m * d * M + 2) ^ 2 / θ ^ 2 + 2 * (m * |C₀|) / θ),
    Real.sqrt_nonneg _, fun w Dw g G DG K hw hg hG heq h1 h2 h3 hK α i j hj => ?_⟩
  refine weak_of_sd hj ((hw α).2.1 i) (by positivity) (half_pos hr) fun s hs => ?_
  have h4 := tangential_step ha hr hM hM0 hV hGa hw hg hG heq h1 h2 h3 hK hj hs
  have h5 := absorb (ι := Fin m × Fin d) (X := fun p => nrm (half k)
    (sd (s • EuclideanSpace.single j 1) (Dw p.1 p.2))) hθ (b := m * |C₀|) (by positivity)
    (s := |s| * K) (a := m * d * M + 2) (by positivity)
    (by simpa only [Fintype.sum_prod_type] using h4) (α, i)
  refine h5.trans (le_of_eq (by ring))

end Tangential

private theorem test_partial {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTestFunctionOn Ω φ)
    (i : Fin d) : IsTestFunctionOn Ω (partialDeriv i φ) :=
  ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.2.1.fderiv_apply ℝ _,
    (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

private theorem partial_comm {φ : E d → ℝ} (h : ContDiff ℝ ∞ φ) (i j : Fin d) :
    partialDeriv i (partialDeriv j φ) = partialDeriv j (partialDeriv i φ) := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  ext x
  have key (i j : Fin d) : partialDeriv i (partialDeriv j φ) x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have h1 : HasFDerivAt (partialDeriv j φ) _ x := (hd x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
    rw [partialDeriv, h1.fderiv]
    simp
  rw [key, key]
  have := (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact this _ _

/-- Weak derivatives commute. -/
private theorem weak_comm {Ω : Set (E d)} {w g : E d → ℝ} {Dw : Fin d → E d → ℝ}
    (h : IsH1 Ω w Dw) {i j : Fin d} (hg : IsWeakPartialDerivOn Ω j (Dw i) g) :
    IsWeakPartialDerivOn Ω i (Dw j) g := by
  intro φ hφ
  have h1 := (h.2 j).2 _ (test_partial hφ i)
  have h2 := (h.2 i).2 _ (test_partial hφ j)
  rw [partial_comm hφ.1 j i] at h1
  rw [← hg φ hφ]
  linarith

private theorem nrm_mono {Ω : Set (E d)} {η ψ : E d → ℝ} (hη : MemLp η 2 (volume.restrict Ω))
    (hψ : MemLp ψ 2 (volume.restrict Ω)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂volume.restrict Ω, |η y| ≤ B * |ψ y|) : nrm Ω η ≤ B * nrm Ω ψ := by
  have h1 : eLpNorm η 2 (volume.restrict Ω) ≤ ENNReal.ofReal B *
      eLpNorm ψ 2 (volume.restrict Ω) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hη.aestronglyMeasurable hB 2
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0] at h2

private theorem term_bound {k i : Fin d} {f q a η : E d → ℝ} (hf : MemLp f 2 (hm k))
    (hq : MemLp q 2 (hm k)) (hw : IsWeakPartialDerivOn (half k) i f q) (ha : ContDiff ℝ 1 a)
    {M : ℝ} (hM : ∀ y, |a y| ≤ M ∧ ‖fderiv ℝ a y‖ ≤ M) (hη : TestC1 (half k) η) :
    |∫ y in half k, a y * f y * partialDeriv i η y| ≤
      (M * nrm (half k) q + M * nrm (half k) f) * nrm (half k) η := by
  have hη2 := test_mem hη (hm k)
  have hc : TestC1 (half k) fun y => a y * η y := ⟨ha.mul hη.1, hη.2.1.mul_left,
    (tsupport_mul_subset_right (f := a) (g := η)).trans hη.2.2⟩
  have h1 := weak_testC1 (half_open k) hf hq hw hc
  have hp y : partialDeriv i (fun y => a y * η y) y =
      a y * partialDeriv i η y + partialDeriv i a y * η y := by
    simp only [partialDeriv]
    rw [fderiv_fun_mul (ha.differentiable (by simp) y) (hη.1.differentiable (by simp) y)]
    simp [mul_comm]
  have hdM y : |partialDeriv i a y| ≤ M := by
    refine ((fderiv ℝ a y).le_opNorm _).trans ?_
    simpa using (hM y).2
  have m1 : MemLp (fun y => a y * f y) 2 (hm k) := mem_bdd ha.continuous (fun y => (hM y).1) hf
  have m2 : MemLp (fun y => partialDeriv i a y * f y) 2 (hm k) :=
    mem_bdd (partial_cont ha i) hdM hf
  have m3 : MemLp (fun y => a y * q y) 2 (hm k) := mem_bdd ha.continuous (fun y => (hM y).1) hq
  have h2 : ∫ y in half k, a y * f y * partialDeriv i η y =
      -(∫ y in half k, a y * q y * η y) - ∫ y in half k, partialDeriv i a y * f y * η y := by
    have e1 : ∫ y in half k, f y * partialDeriv i (fun y => a y * η y) y =
        (∫ y in half k, a y * f y * partialDeriv i η y) +
          ∫ y in half k, partialDeriv i a y * f y * η y := by
      rw [← integral_add (im m1 (partial_mem hη i _)) (im m2 hη2)]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [hp]; ring
    have e2 : ∫ y in half k, q y * (a y * η y) = ∫ y in half k, a y * q y * η y :=
      integral_congr_ae (.of_forall fun y => by ring)
    rw [e1, e2] at h1
    linarith
  rw [h2]
  have b1 := (abs_integral_mul_le m3 hη2).trans (mul_le_mul_of_nonneg_right
    (nrm_bdd ha.continuous (fun y => (hM y).1) hq) (nrm_nonneg _ _))
  have b2 := (abs_integral_mul_le m2 hη2).trans (mul_le_mul_of_nonneg_right
    (nrm_bdd (partial_cont ha i) hdM hf) (nrm_nonneg _ _))
  have b3 := abs_sub (-(∫ y in half k, a y * q y * η y))
    (∫ y in half k, partialDeriv i a y * f y * η y)
  rw [abs_neg] at b3
  linarith

private theorem contDiffAt_det {m : ℕ} {B : E d → Matrix (Fin m) (Fin m) ℝ} {y : E d}
    (h : ∀ α β, ContDiffAt ℝ 1 (fun y => B y α β) y) : ContDiffAt ℝ 1 (fun y => (B y).det) y := by
  simp only [Matrix.det_apply]
  exact ContDiffAt.sum fun σ _ => (contDiffAt_prod fun i _ => h _ _).const_smul _

/-- The inverse of a coercive `C¹` matrix. -/
private theorem exists_inverse {m : ℕ} {A : Fin m → Fin m → E d → ℝ}
    (hA : ∀ α β, ContDiff ℝ 1 (A α β)) {N : Set (E d)} {θ : ℝ} (hθ : 0 < θ)
    (hN : ∀ y ∈ N, ∀ ξ : Fin m → ℝ, θ * ∑ α, ξ α ^ 2 ≤ ∑ α, ∑ β, A α β y * ξ α * ξ β) :
    ∃ b : Fin m → Fin m → E d → ℝ, (∀ γ α, ∀ y ∈ closure N, ContDiffAt ℝ 1 (b γ α) y) ∧
      ∀ γ β, ∀ y ∈ N, ∑ α, b γ α y * A α β y = if γ = β then 1 else 0 := by
  classical
  let Q (y : E d) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun α β => A α β y
  have hN' : ∀ y ∈ closure N, ∀ ξ : Fin m → ℝ,
      θ * ∑ α, ξ α ^ 2 ≤ ∑ α, ∑ β, A α β y * ξ α * ξ β := by
    intro y hy ξ
    have hc : IsClosed {y | θ * ∑ α, ξ α ^ 2 ≤ ∑ α, ∑ β, A α β y * ξ α * ξ β} := by
      have hAc α β := (hA α β).continuous
      exact isClosed_le continuous_const (by fun_prop)
    exact closure_minimal (fun z hz => hN z hz ξ) hc hy
  have hdet : ∀ y ∈ closure N, (Q y).det ≠ 0 := by
    intro y hy h0
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h2 := hN' y hy v
    have h3 : ∑ α, ∑ β, A α β y * v α * v β = 0 := by
      refine Finset.sum_eq_zero fun α _ => ?_
      have h4 := congrFun h1 α
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Pi.zero_apply] at h4
      calc _ = v α * ∑ β, A α β y * v β := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
        _ = 0 := by rw [h4, mul_zero]
    rw [h3] at h2
    have h5 : ∑ α, v α ^ 2 = 0 := le_antisymm
      (le_of_mul_le_mul_left (by simpa using h2) hθ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine hv (funext fun α => ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h5 α (Finset.mem_univ α)
    simpa using this
  refine ⟨fun γ α y => (Q y).det⁻¹ * (Q y).adjugate γ α, fun γ α y hy => ?_, fun γ β y hy => ?_⟩
  · refine ((contDiffAt_det fun α β => (hA α β).contDiffAt).inv (hdet y hy)).mul ?_
    simp only [Matrix.adjugate_apply]
    refine contDiffAt_det fun i j => ?_
    by_cases hi : i = α
    · subst hi
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hi]
      exact (hA i j).contDiffAt
  · have h1 := Matrix.adjugate_mul (Q y)
    have h2 := congrFun (congrFun h1 γ) β
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
    calc _ = (Q y).det⁻¹ * ∑ α, (Q y).adjugate γ α * Q y α β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [mul_assoc]
          rfl
      _ = _ := by
          rw [h2, ← mul_assoc, inv_mul_cancel₀ (hdet y (subset_closure hy)), one_mul]

/-- Limits vanish where the sequence vanishes. -/
private theorem Lim.zero {μ : Measure (E d)} {u : ℕ → E d → ℝ} {U : E d → ℝ} (h : Lim μ u U)
    {S : Set (E d)} (hS : MeasurableSet S) (h0 : ∀ n, ∀ x ∉ S, u n x = 0) :
    ∀ᵐ x ∂μ, x ∉ S → U x = 0 := by
  have h1 n : eLpNorm U 2 (μ.restrict Sᶜ) ≤ eLpNorm (u n - U) 2 μ := by
    refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure (u n - U)
      (Measure.restrict_le_self (s := Sᶜ)))
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hS.compl] with x hx
    simp [h0 n x hx]
  have h2 : eLpNorm U 2 (μ.restrict Sᶜ) = 0 :=
    le_antisymm (ge_of_tendsto' h.tend h1) zero_le
  have h3 := (eLpNorm_eq_zero_iff (by norm_num)).1 h2
  exact (ae_restrict_iff' hS.compl).1 h3

private theorem abs_sum_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ Fintype.card ι * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp

section Normal
variable {m : ℕ} {k : Fin d} {a : Fin m → Fin m → Fin d → Fin d → E d → ℝ} {M θ r : ℝ}
  {y₀ : E d} {V : Set (E d)}

private theorem normal (ha : ∀ α β i j, ContDiff ℝ 1 (a α β i j)) (hr : 0 < r) (hθ : 0 < θ)
    (hM : ∀ α β i j y, |a α β i j y| ≤ M ∧ ‖fderiv ℝ (a α β i j) y‖ ≤ M) (hM0 : 0 ≤ M)
    (hV : V = univ ∨ V = half k)
    (hN : ∀ y ∈ ball y₀ (2 * r) ∩ half k, ∀ ξ : Fin m → ℝ,
      θ * ∑ α, ξ α ^ 2 ≤ ∑ α, ∑ β, a α β k k y * ξ α * ξ β) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ)
      (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ)
      (DG : Fin m → Fin d → Fin d → E d → ℝ) (K : ℝ),
      (∀ α, IsH1c (V ∩ ball y₀ r) (half k) (w α) (Dw α)) → (∀ α, MemLp (g α) 2 (hm k)) →
      (∀ α i, IsH1 (half k) (G α i) (DG α i)) →
      (∀ η : Fin m → E d → ℝ, (∀ α, TestC1 (V ∩ ball y₀ (2 * r)) (η α)) →
        ∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j y * Dw β j y * partialDeriv i (η α) y =
          ∫ y in half k, (∑ α, g α y * η α y + ∑ α, ∑ i, G α i y * partialDeriv i (η α) y)) →
      (∀ α, nrm (half k) (g α) ≤ K) → (∀ α i j, nrm (half k) (DG α i j) ≤ K) →
      (∀ α i, nrm (half k) (Dw α i) ≤ K) → 0 ≤ K →
      (∀ α i j, ¬(i = k ∧ j = k) → ∃ q, MemLp q 2 (hm k) ∧
        IsWeakPartialDerivOn (half k) i (Dw α j) q ∧ nrm (half k) q ≤ c * K) →
      ∀ γ, ∃ D, MemLp D 2 (hm k) ∧ IsWeakPartialDerivOn (half k) k (Dw γ k) D ∧
        nrm (half k) D ≤ C * K := by
  classical
  obtain ⟨b, hb, hbi⟩ := exists_inverse (A := fun α β => a α β k k) (fun α β => ha α β k k)
    (N := ball y₀ (2 * r) ∩ half k) hθ hN
  let χ : ContDiffBump y₀ := ⟨r, 3 / 2 * r, hr, by linarith⟩
  have hχs : tsupport χ ⊆ ball y₀ (2 * r) := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [χ]; linarith)
  have hχ1 : ∀ y ∈ ball y₀ r, χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  let N := ball y₀ (2 * r) ∩ half k
  have hNo : IsOpen N := isOpen_ball.inter (half_open k)
  let e (γ α : Fin m) (y : E d) : ℝ := χ y * b γ α y
  have he γ α : ∀ y ∈ closure N, ContDiffAt ℝ 1 (e γ α) y := fun y hy =>
    (χ.contDiff (n := 1)).contDiffAt.mul (hb γ α y hy)
  have hcomp : IsCompact (closure N) :=
    (isBounded_ball.subset inter_subset_left).isCompact_closure
  -- a common bound for the cut-off inverse and its gradient
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ γ α, ∀ y ∈ N, |e γ α y| ≤ B ∧ ‖fderiv ℝ (e γ α) y‖ ≤ B := by
    have h1 γ α : ∃ B : ℝ, ∀ y ∈ closure N, |e γ α y| ≤ B := hcomp.exists_bound_of_continuousOn
      fun y hy => (he γ α y hy).continuousAt.continuousWithinAt
    have h2 γ α : ∃ B : ℝ, ∀ y ∈ closure N, ‖fderiv ℝ (e γ α) y‖ ≤ B :=
      hcomp.exists_bound_of_continuousOn fun y hy =>
        ((he γ α y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    choose B1 hB1 using h1
    choose B2 hB2 using h2
    refine ⟨∑ γ, ∑ α, (|B1 γ α| + |B2 γ α|), by positivity, fun γ α y hy => ?_⟩
    have h3 : |B1 γ α| + |B2 γ α| ≤ ∑ γ, ∑ α, (|B1 γ α| + |B2 γ α|) :=
      (Finset.single_le_sum (f := fun α => |B1 γ α| + |B2 γ α|) (fun _ _ => by positivity)
        (Finset.mem_univ α)).trans (Finset.single_le_sum
          (f := fun γ => ∑ α, (|B1 γ α| + |B2 γ α|)) (fun _ _ => by positivity)
          (Finset.mem_univ γ))
    have h4 := abs_nonneg (B1 γ α)
    have h5 := abs_nonneg (B2 γ α)
    exact ⟨((hB1 γ α y (subset_closure hy)).trans (le_abs_self _)).trans (by linarith),
      ((hB2 γ α y (subset_closure hy)).trans (le_abs_self _)).trans (by linarith)⟩
  obtain ⟨B, hB0, hB⟩ := hB
  -- products with test functions
  have hprod γ α {φ : E d → ℝ} (hφ : TestC1 (half k) φ) : TestC1 N (fun y => e γ α y * φ y) := by
    have hs : tsupport (fun y => e γ α y * φ y) ⊆ N := by
      refine subset_inter ?_ ((tsupport_mul_subset_right (f := e γ α) (g := φ)).trans hφ.2.2)
      exact ((tsupport_mul_subset_left (f := e γ α) (g := φ)).trans
        (tsupport_mul_subset_left (f := χ) (g := b γ α))).trans hχs
    refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hφ.2.1.mul_left, hs⟩
    by_cases hy : y ∈ N
    · exact (he γ α y (subset_closure hy)).mul hφ.1.contDiffAt
    · have h0 := notMem_tsupport_iff_eventuallyEq.1 fun h' => hy (hs h')
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hNV : N ⊆ V ∩ ball y₀ (2 * r) := by
    rcases hV with rfl | rfl
    · exact fun y hy => ⟨trivial, hy.1⟩
    · exact fun y hy => ⟨hy.2, hy.1⟩
  refine ⟨(m + m * d + m * m * d * d * (M * c + M) + m * m * M) * B, by positivity,
    fun w Dw g G DG K hw hg hG heq h1 h2 h3 hK hq γ => ?_⟩
  refine weak_of_bound (half_open k) ((hw γ).2.1 k) (by positivity) fun ψ hψ => ?_
  have hψ1 : TestC1 (half k) ψ := IsTestFunctionOn.testC1 hψ
  have hψ2 := test_mem hψ1 (hm k)
  have hdψ : TestC1 (half k) (partialDeriv k ψ) := IsTestFunctionOn.testC1 (test_partial hψ k)
  let η (α : Fin m) (y : E d) : ℝ := e γ α y * ψ y
  have hη α : TestC1 N (η α) := hprod γ α hψ1
  have hηh α : TestC1 (half k) (η α) :=
    ⟨(hη α).1, (hη α).2.1, (hη α).2.2.trans inter_subset_right⟩
  have hη2 α := test_mem (hηh α) (hm k)
  let ρ (α : Fin m) (y : E d) : ℝ := partialDeriv k (η α) y - e γ α y * partialDeriv k ψ y
  have hρ2 α : MemLp (ρ α) 2 (hm k) :=
    (partial_mem (hηh α) k _).sub (test_mem (hprod γ α hdψ) _)
  have hz α y (hy : y ∉ ball y₀ (2 * r)) : e γ α y = 0 := by
    have : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (hχs h')
    simp only [e, this, zero_mul]
  have hz' α y (hy : y ∉ N) : partialDeriv k (η α) y = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h' => hy ((hη α).2.2 ?_)
    exact tsupport_fderiv_apply_subset ℝ _ h'
  have nη α : nrm (half k) (η α) ≤ B * nrm (half k) ψ := by
    refine nrm_mono (hη2 α) hψ2 hB0 ?_
    filter_upwards [ae_restrict_mem (half_open k).measurableSet] with y hy
    simp only [η, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases h' : y ∈ ball y₀ (2 * r)
    · exact (hB γ α y ⟨h', hy⟩).1
    · rw [hz α y h', abs_zero]; exact hB0
  have nρ α : nrm (half k) (ρ α) ≤ B * nrm (half k) ψ := by
    refine nrm_mono (hρ2 α) hψ2 hB0 ?_
    filter_upwards [ae_restrict_mem (half_open k).measurableSet] with y hy
    by_cases h' : y ∈ ball y₀ (2 * r)
    · have hyN : y ∈ N := ⟨h', hy⟩
      have h4 : ρ α y = partialDeriv k (e γ α) y * ψ y := by
        have h5 := (he γ α y (subset_closure hyN)).differentiableAt (by simp)
        simp only [ρ, η, partialDeriv]
        rw [fderiv_fun_mul h5 (hψ1.1.differentiable (by simp) y)]
        simp [mul_comm]
      rw [h4, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine ((fderiv ℝ (e γ α) y).le_opNorm _).trans ?_
      simpa using (hB γ α y hyN).2
    · have h4 : ρ α y = 0 := by
        simp only [ρ, hz α y h', hz' α y fun h => h' h.1, zero_mul, sub_zero]
      rw [h4, abs_zero]; positivity
  -- the gradient vanishes off the small ball
  have hDm α i : MemLp (Dw α i) 2 (hm k) := (hw α).2.1 i
  have hoffD β : ∀ᵐ y ∂hm k, y ∉ ball y₀ r → Dw β k y = 0 := by
    obtain ⟨u, hu, -, hu1⟩ := (hw β).2.2
    refine Lim.zero (u := fun n => partialDeriv k (u n))
      ⟨fun n => partial_mem (hu n) k _, hDm β k, hu1 k⟩ measurableSet_ball fun n x hx => ?_
    refine image_eq_zero_of_notMem_tsupport fun h' => hx ((hu n).2.2 ?_).2
    exact tsupport_fderiv_apply_subset ℝ _ h'
  have hMa α β i j y : |a α β i j y| ≤ M := (hM α β i j y).1
  have hac α β i j : Continuous (a α β i j) := (ha α β i j).continuous
  have haD α β i j : MemLp (fun y => a α β i j y * Dw β j y) 2 (hm k) :=
    mem_bdd (hac α β i j) (hMa α β i j) (hDm β j)
  let T α β i j : ℝ := ∫ y in half k, a α β i j y * Dw β j y * partialDeriv i (η α) y
  let Z α β : ℝ := ∫ y in half k, a α β k k y * Dw β k y * ρ α y
  have main : ∫ y in half k, Dw γ k y * partialDeriv k ψ y =
      ∑ α, ∑ β, T α β k k - ∑ α, ∑ β, Z α β := by
    have i1 α β := im (haD α β k k) (partial_mem (hηh α) k (hm k))
    have i2 α β := im (haD α β k k) (hρ2 α)
    have i4 α β : Integrable (fun y => a α β k k y * Dw β k y * partialDeriv k (η α) y -
        a α β k k y * Dw β k y * ρ α y) (hm k) := (i1 α β).sub (i2 α β)
    have i3 α : Integrable (fun y => ∑ β, (a α β k k y * Dw β k y * partialDeriv k (η α) y -
        a α β k k y * Dw β k y * ρ α y)) (hm k) :=
      integrable_finsetSum _ fun β _ => i4 α β
    have h4 : ∑ α, ∑ β, T α β k k - ∑ α, ∑ β, Z α β = ∫ y in half k, ∑ α, ∑ β,
        (a α β k k y * Dw β k y * partialDeriv k (η α) y - a α β k k y * Dw β k y * ρ α y) := by
      rw [integral_finsetSum _ fun α _ => i3 α, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => i4 α β, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun β _ => (integral_sub (i1 α β) (i2 α β)).symm
    rw [h4]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (half_open k).measurableSet, ae_all_iff.2 hoffD] with y hy h0
    by_cases h' : y ∈ ball y₀ r
    · have hyN : y ∈ N := ⟨ball_subset_ball (by linarith) h', hy⟩
      calc Dw γ k y * partialDeriv k ψ y =
          ∑ β, Dw β k y * partialDeriv k ψ y * (∑ α, b γ α y * a α β k k y) := by
            simp only [hbi γ _ y hyN, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true]
        _ = ∑ α, ∑ β, Dw β k y * partialDeriv k ψ y * (b γ α y * a α β k k y) := by
            simp only [Finset.mul_sum]; exact Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            simp only [ρ, e, hχ1 y h', one_mul]; ring
    · simp only [h0 _ h', mul_zero, zero_mul, sub_zero, Finset.sum_const_zero]
  have hE := eq_sum hac hMa hDm hg (fun α i => (hG α i).1)
    (fun α => ⟨(hη α).1, (hη α).2.1, subset_univ _⟩)
    (heq η fun α => ⟨(hη α).1, (hη α).2.1, (hη α).2.2.trans hNV⟩)
  let T' α β i j : ℝ := if i = k ∧ j = k then 0 else T α β i j
  have hsplit α β : ∑ i, ∑ j, T α β i j = T α β k k + ∑ i, ∑ j, T' α β i j := by
    have h4 i j : T α β i j = (if i = k ∧ j = k then T α β k k else 0) + T' α β i j := by
      by_cases h : i = k ∧ j = k
      · simp [T', h.1, h.2]
      · simp [T', h]
    have h5 : ∑ i, ∑ j, (if i = k ∧ j = k then T α β k k else 0) = T α β k k := by
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k] <;> simp +contextual
    calc _ = ∑ i, ∑ j, ((if i = k ∧ j = k then T α β k k else 0) + T' α β i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h4 i j
      _ = _ := by simp only [Finset.sum_add_distrib, h5]
  have hE2 : ∑ α, ∑ β, T α β k k = (∑ α, ∫ y in half k, g α y * η α y) +
      (∑ α, ∑ i, ∫ y in half k, G α i y * partialDeriv i (η α) y) -
        ∑ α, ∑ β, ∑ i, ∑ j, T' α β i j := by
    rw [← hE]
    change _ = ∑ α, ∑ β, ∑ i, ∑ j, T α β i j - _
    simp only [hsplit, Finset.sum_add_distrib]
    ring
  let n := nrm (half k) ψ
  have hn : 0 ≤ n := nrm_nonneg _ _
  have b1 : |∑ α, ∫ y in half k, g α y * η α y| ≤ m * (K * (B * n)) := by
    simpa using abs_sum_le fun α => (abs_integral_mul_le (hg α) (hη2 α)).trans
      (mul_le_mul (h1 α) (nη α) (nrm_nonneg _ _) hK)
  have b2 : |∑ α, ∑ i, ∫ y in half k, G α i y * partialDeriv i (η α) y| ≤
      m * (d * (K * (B * n))) := by
    have h4 α i : |∫ y in half k, G α i y * partialDeriv i (η α) y| ≤ K * (B * n) := by
      rw [weak_testC1 (half_open k) (hG α i).1 ((hG α i).2 i).1 ((hG α i).2 i).2 (hηh α), abs_neg]
      exact (abs_integral_mul_le ((hG α i).2 i).1 (hη2 α)).trans
        (mul_le_mul (h2 α i i) (nη α) (nrm_nonneg _ _) hK)
    simpa using abs_sum_le fun α => abs_sum_le (h4 α)
  have b3 : |∑ α, ∑ β, ∑ i, ∑ j, T' α β i j| ≤
      m * (m * (d * (d * ((M * c + M) * K * (B * n))))) := by
    have h4 α β i j : |T' α β i j| ≤ (M * c + M) * K * (B * n) := by
      by_cases h : i = k ∧ j = k
      · simp only [T', h, and_self, ite_true, abs_zero]; positivity
      · simp only [T', h, ite_false]
        obtain ⟨q, hq1, hq2, hq3⟩ := hq β i j h
        refine (term_bound (hDm β j) hq1 hq2 (ha α β i j) (hM α β i j) (hηh α)).trans ?_
        refine mul_le_mul ?_ (nη α) (nrm_nonneg _ _) (by positivity)
        have h5 := mul_le_mul_of_nonneg_left hq3 hM0
        have h6 := mul_le_mul_of_nonneg_left (h3 β j) hM0
        linarith
    simpa using abs_sum_le fun α => abs_sum_le fun β => abs_sum_le fun i => abs_sum_le (h4 α β i)
  have b4 : |∑ α, ∑ β, Z α β| ≤ m * (m * (M * K * (B * n))) := by
    simpa using abs_sum_le fun α => abs_sum_le fun β =>
      (abs_integral_mul_le (haD α β k k) (hρ2 α)).trans (mul_le_mul
        ((nrm_bdd (hac α β k k) (hMa α β k k) (hDm β k)).trans
          (mul_le_mul_of_nonneg_left (h3 β k) hM0)) (nρ α) (nrm_nonneg _ _) (by positivity))
  rw [main, hE2]
  have tri (p q s t : ℝ) : |p + q - s - t| ≤ |p| + |q| + |s| + |t| :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine (tri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans
    (le_of_eq ?_))
  simp only [n]
  ring

end Normal

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Half

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}
/-- `H²` regularity up to the flat boundary for systems with `C¹` coefficients. -/
private theorem half_H2 (k : Fin d) {m : ℕ} (a : Fin m → Fin m → Fin d → Fin d → E d → ℝ)
    (ha : ∀ α β i j, ContDiff ℝ 1 (a α β i j)) {M θ C₀ r : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hM : ∀ α β i j y, |a α β i j y| ≤ M ∧ ‖fderiv ℝ (a α β i j) y‖ ≤ M) (y₀ : E d)
    (V : Set (E d)) (hV : V = univ ∨ V = half k)
    (hG : ∀ η : Fin m → E d → ℝ, (∀ α, TestC1 (V ∩ ball y₀ (2 * r)) (η α)) →
      θ * ∑ α, ∑ i, ∫ y in half k, partialDeriv i (η α) y ^ 2 ≤
        (∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j,
          a α β i j y * partialDeriv j (η β) y * partialDeriv i (η α) y) +
          C₀ * ∑ α, ∫ y in half k, η α y ^ 2)
    (hN : ∀ y ∈ ball y₀ (2 * r) ∩ half k, ∀ ξ : Fin m → ℝ,
      θ * ∑ α, ξ α ^ 2 ≤ ∑ α, ∑ β, a α β k k y * ξ α * ξ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ)
      (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ)
      (DG : Fin m → Fin d → Fin d → E d → ℝ),
      (∀ α, IsH1c (V ∩ ball y₀ r) (half k) (w α) (Dw α)) →
      (∀ α, MemLp (g α) 2 (volume.restrict (half k))) →
      (∀ α i, IsH1 (half k) (G α i) (DG α i)) →
      (∀ η : Fin m → E d → ℝ, (∀ α, TestC1 (V ∩ ball y₀ (2 * r)) (η α)) →
        ∫ y in half k, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j y * Dw β j y * partialDeriv i (η α) y =
          ∫ y in half k, (∑ α, g α y * η α y +
            ∑ α, ∑ i, G α i y * partialDeriv i (η α) y)) →
      ∃ D2w : Fin m → Fin d → Fin d → E d → ℝ,
        (∀ α i, IsH1 (half k) (Dw α i) (D2w α i)) ∧
        ∀ α i j, nrm (half k) (D2w α i j) ≤ C * (∑ α, nrm (half k) (g α) +
          ∑ α, ∑ i, nrm (half k) (G α i) + ∑ α, ∑ i, ∑ j, nrm (half k) (DG α i j) +
          ∑ α, nrm (half k) (w α) + ∑ α, ∑ i, nrm (half k) (Dw α i)) := by
  have hM' : ∀ α β i j y, |a α β i j y| ≤ |M| ∧ ‖fderiv ℝ (a α β i j) y‖ ≤ |M| :=
    fun α β i j y => ⟨(hM α β i j y).1.trans (le_abs_self _),
      (hM α β i j y).2.trans (le_abs_self _)⟩
  obtain ⟨C₁, hC₁, h1⟩ := Half.tangential (k := k) ha hr hθ hM' (abs_nonneg M) hV hG
  obtain ⟨C₂, hC₂, h2⟩ := Half.normal (k := k) ha hr hθ hM' (abs_nonneg M) hV hN hC₁
  refine ⟨C₁ + C₂, by positivity, fun w Dw g G DG hw hg hG' heq => ?_⟩
  set K := ∑ α, nrm (half k) (g α) + ∑ α, ∑ i, nrm (half k) (G α i) +
    ∑ α, ∑ i, ∑ j, nrm (half k) (DG α i j) + ∑ α, nrm (half k) (w α) +
      ∑ α, ∑ i, nrm (half k) (Dw α i) with hK
  have p0 (f : E d → ℝ) := Half.nrm_nonneg (half k) f
  have q1 : 0 ≤ ∑ α, nrm (half k) (g α) := Finset.sum_nonneg fun _ _ => p0 _
  have q2 : 0 ≤ ∑ α, ∑ i, nrm (half k) (G α i) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p0 _
  have q3 : 0 ≤ ∑ α, ∑ i, ∑ j, nrm (half k) (DG α i j) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p0 _
  have q4 : 0 ≤ ∑ α, nrm (half k) (w α) := Finset.sum_nonneg fun _ _ => p0 _
  have q5 : 0 ≤ ∑ α, ∑ i, nrm (half k) (Dw α i) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p0 _
  have hK0 : 0 ≤ K := by linarith
  have k1 α : nrm (half k) (g α) ≤ K := by
    have := Finset.single_le_sum (f := fun α => nrm (half k) (g α)) (fun _ _ => p0 _)
      (Finset.mem_univ α)
    linarith
  have k2 α i j : nrm (half k) (DG α i j) ≤ K := by
    have e1 := Finset.single_le_sum (f := fun j => nrm (half k) (DG α i j)) (fun _ _ => p0 _)
      (Finset.mem_univ j)
    have e2 := Finset.single_le_sum (f := fun i => ∑ j, nrm (half k) (DG α i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => p0 _) (Finset.mem_univ i)
    have e3 := Finset.single_le_sum (f := fun α => ∑ i, ∑ j, nrm (half k) (DG α i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p0 _)
      (Finset.mem_univ α)
    linarith
  have k3 α i : nrm (half k) (Dw α i) ≤ K := by
    have e1 := Finset.single_le_sum (f := fun i => nrm (half k) (Dw α i)) (fun _ _ => p0 _)
      (Finset.mem_univ i)
    have e2 := Finset.single_le_sum (f := fun α => ∑ i, nrm (half k) (Dw α i))
      (fun _ _ => Finset.sum_nonneg fun _ _ => p0 _) (Finset.mem_univ α)
    linarith
  have t1 := h1 w Dw g G DG K hw hg hG' heq k1 k2 k3 hK0
  have hw1 α : IsH1 (half k) (w α) (Dw α) := (hw α).isH1 (Half.half_open k)
  have t2 α i j (hij : ¬(i = k ∧ j = k)) : ∃ q, MemLp q 2 (volume.restrict (half k)) ∧
      IsWeakPartialDerivOn (half k) i (Dw α j) q ∧ nrm (half k) q ≤ C₁ * K := by
    by_cases hi : i = k
    · obtain ⟨q, q1, q2, q3⟩ := t1 α i j fun hj => hij ⟨hi, hj⟩
      exact ⟨q, q1, Half.weak_comm (hw1 α) q2, q3⟩
    · exact t1 α j i hi
  have t3 := h2 w Dw g G DG K hw hg hG' heq k1 k2 k3 hK0 t2
  have t4 α i j : ∃ q, MemLp q 2 (volume.restrict (half k)) ∧
      IsWeakPartialDerivOn (half k) j (Dw α i) q ∧ nrm (half k) q ≤ (C₁ + C₂) * K := by
    have e1 : C₁ * K ≤ (C₁ + C₂) * K := mul_le_mul_of_nonneg_right (by linarith) hK0
    have e2 : C₂ * K ≤ (C₁ + C₂) * K := mul_le_mul_of_nonneg_right (by linarith) hK0
    by_cases h : j = k ∧ i = k
    · obtain ⟨q, q1, q2, q3⟩ := t3 α
      rw [h.1, h.2]
      exact ⟨q, q1, q2, q3.trans e2⟩
    · obtain ⟨q, q1, q2, q3⟩ := t2 α j i h
      exact ⟨q, q1, q2, q3.trans e1⟩
  choose D2w u1 u2 u3 using t4
  exact ⟨D2w, fun α i => ⟨(hw α).2.1 i, fun j => ⟨u1 α i j, u2 α i j⟩⟩, u3⟩

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Loc
variable {d : ℕ}

/-- The Jacobian entry `∂ᵢΦⱼ`. -/
private noncomputable def J (Φ : E d → E d) (i j : Fin d) (x : E d) : ℝ :=
  fderiv ℝ Φ x (EuclideanSpace.single i 1) j

/-- A `C²` diffeomorphism of open sets with bounded Jacobians. -/
private structure BC (S T : Set (E d)) (Φ Ψ : E d → E d) (M : ℝ) : Prop where
  oS : IsOpen S
  oT : IsOpen T
  mS : ∀ x ∈ S, Φ x ∈ T
  mT : ∀ y ∈ T, Ψ y ∈ S
  l : ∀ x ∈ S, Ψ (Φ x) = x
  r : ∀ y ∈ T, Φ (Ψ y) = y
  cS : ContDiffOn ℝ 2 Φ S
  cT : ContDiffOn ℝ 2 Ψ T
  M0 : 0 ≤ M
  bS : ∀ x ∈ S, |(fderiv ℝ Φ x).det| ≤ M ∧ ∀ i j, |J Φ i j x| ≤ M
  bT : ∀ y ∈ T, |(fderiv ℝ Ψ y).det| ≤ M ∧ ∀ i j, |J Ψ i j y| ≤ M

variable {S T A B : Set (E d)} {Φ Ψ : E d → E d} {M : ℝ}

private theorem BC.symm (h : BC S T Φ Ψ M) : BC T S Ψ Φ M :=
  ⟨h.oT, h.oS, h.mT, h.mS, h.r, h.l, h.cT, h.cS, h.M0, h.bT, h.bS⟩

private theorem BC.side_symm (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) :
    ∀ y ∈ T, (y ∈ B ↔ Ψ y ∈ A) := fun y hy => by
  rw [hs _ (h.mT y hy), h.r y hy]

private theorem BC.hasFDerivAt (h : BC S T Φ Ψ M) {x : E d} (hx : x ∈ S) :
    HasFDerivAt Φ (fderiv ℝ Φ x) x :=
  ((h.cS.contDiffAt (h.oS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

private theorem BC.image (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) :
    Φ '' (A ∩ S) = B ∩ T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hs x hx.2).1 hx.1, h.mS x hx.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Ψ y, ⟨(h.side_symm hs y h2).1 h1, h.mT y h2⟩, h.r y h2⟩

private theorem BC.injOn (h : BC S T Φ Ψ M) : InjOn Φ (A ∩ S) := fun x hx y hy e => by
  rw [← h.l x hx.2, e, h.l y hy.2]

/-- Change of variables. -/
private theorem BC.cov (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (F : E d → ℝ) :
    ∫ y in B ∩ T, F y = ∫ x in A ∩ S, |(fderiv ℝ Φ x).det| * F (Φ x) := by
  rw [← h.image hs]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume (hA.inter h.oS).measurableSet
    (fun x hx => (h.hasFDerivAt hx.2).hasFDerivWithinAt) h.injOn F

private theorem BC.map_le (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) : AEMeasurable Φ (volume.restrict (A ∩ S)) ∧
      Measure.map Φ (volume.restrict (A ∩ S)) ≤ ENNReal.ofReal M • volume.restrict B := by
  have hm : AEMeasurable Φ (volume.restrict (A ∩ S)) :=
    (h.cS.continuousOn.mono inter_subset_right).aemeasurable (hA.inter h.oS).measurableSet
  refine ⟨hm, Measure.le_iff.2 fun s hsm => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hsm,
    Measure.restrict_apply' (hA.inter h.oS).measurableSet, _root_.smul_apply,
    Measure.restrict_apply hsm, smul_eq_mul]
  have hY : Φ ⁻¹' s ∩ (A ∩ S) = Ψ '' (s ∩ B ∩ T) := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Φ x, ⟨⟨h1, (hs x h3).1 h2⟩, h.mS x h3⟩, h.l x h3⟩
    · rintro ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨by rw [mem_preimage, h.r y h3]; exact h1, (h.side_symm hs y h3).1 h2, h.mT y h3⟩
  rw [hY, ← lintegral_abs_det_fderiv_eq_addHaar_image volume
    ((hsm.inter hB.measurableSet).inter h.oT.measurableSet)
    (fun y hy => (h.symm.hasFDerivAt hy.2).hasFDerivWithinAt) h.symm.injOn]
  calc ∫⁻ y in s ∩ B ∩ T, ENNReal.ofReal |(fderiv ℝ Ψ y).det|
      ≤ ∫⁻ _ in s ∩ B ∩ T, ENNReal.ofReal M := by
        refine setLIntegral_mono' ((hsm.inter hB.measurableSet).inter h.oT.measurableSet) ?_
        exact fun y hy => ENNReal.ofReal_le_ofReal (h.bT y hy.2).1
    _ = ENNReal.ofReal M * volume (s ∩ B ∩ T) := by simp
    _ ≤ _ := mul_le_mul_right (measure_mono inter_subset_left) _

/-- Composition with the diffeomorphism and multiplication by a bounded factor on `L²`. -/
private theorem BC.comp_L2 (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {c : E d → ℝ} (hc : AEStronglyMeasurable c (volume.restrict (A ∩ S))) {C : ℝ}
    (hC : 0 ≤ C) (hcC : ∀ x ∈ S, |c x| ≤ C) (hc0 : ∀ x, x ∉ S → c x = 0) {u : E d → ℝ}
    (hu : MemLp u 2 (volume.restrict B)) :
    MemLp (fun x => c x * u (Φ x)) 2 (volume.restrict A) ∧
      eLpNorm (fun x => c x * u (Φ x)) 2 (volume.restrict A) ≤
        ENNReal.ofReal (C * √M) * eLpNorm u 2 (volume.restrict B) := by
  obtain ⟨hm, hle⟩ := h.map_le hs hA hB
  have h1 : MemLp u 2 (Measure.map Φ (volume.restrict (A ∩ S))) :=
    hu.of_measure_le_smul (by simp) hle
  have h2 : MemLp (u ∘ Φ) 2 (volume.restrict (A ∩ S)) :=
    (memLp_map_measure_iff h1.aestronglyMeasurable hm).1 h1
  have hn : eLpNorm (u ∘ Φ) 2 (volume.restrict (A ∩ S)) ≤
      ENNReal.ofReal (√M) * eLpNorm u 2 (volume.restrict B) := by
    rw [← eLpNorm_map_measure h1.aestronglyMeasurable hm]
    refine (eLpNorm_mono_measure u hle).trans ?_
    by_cases hM : ENNReal.ofReal M = 0
    · simp [hM]
    · rw [eLpNorm_smul_measure_of_ne_zero hM, smul_eq_mul, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg h.M0 (by norm_num)]
      simp
  have hcA : ∀ᵐ x ∂volume.restrict (A ∩ S), ‖c x * u (Φ x)‖ ≤ C * ‖(u ∘ Φ) x‖ := by
    refine ae_restrict_of_forall_mem (hA.inter h.oS).measurableSet fun x hx => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcC x hx.2) (norm_nonneg _)
  have hmem : MemLp (fun x => c x * u (Φ x)) 2 (volume.restrict (A ∩ S)) :=
    h2.of_le_mul (hc.mul h2.aestronglyMeasurable) hcA
  have hi : (fun x => c x * u (Φ x)) = S.indicator (fun x => c x * u (Φ x)) := by
    ext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hc0 x hx, zero_mul]
  have hr : (volume.restrict A).restrict S = volume.restrict (A ∩ S) := by
    rw [Measure.restrict_restrict h.oS.measurableSet, inter_comm]
  refine ⟨?_, ?_⟩
  · rw [hi, memLp_indicator_iff_restrict h.oS.measurableSet.nullMeasurableSet, hr]
    exact hmem
  · rw [hi, eLpNorm_indicator_eq_eLpNorm_restrict h.oS.measurableSet.nullMeasurableSet, hr]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmem.aestronglyMeasurable hcA 2).trans ?_
    rw [ENNReal.ofReal_mul hC, mul_assoc]
    exact mul_le_mul_right hn _

private theorem BC.comp_nrm (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {c : E d → ℝ} (hc : AEStronglyMeasurable c (volume.restrict (A ∩ S))) {C : ℝ}
    (hC : 0 ≤ C) (hcC : ∀ x ∈ S, |c x| ≤ C) (hc0 : ∀ x, x ∉ S → c x = 0) {u : E d → ℝ}
    (hu : MemLp u 2 (volume.restrict B)) :
    MemLp (fun x => c x * u (Φ x)) 2 (volume.restrict A) ∧
      nrm A (fun x => c x * u (Φ x)) ≤ C * √M * nrm B u := by
  obtain ⟨h1, h2⟩ := h.comp_L2 hs hA hB hc hC hcC hc0 hu
  refine ⟨h1, ?_⟩
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this

/-! ### Jacobians -/

private theorem partial_eq {f : E d → ℝ} (i : Fin d) (x : E d) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

private theorem fderiv_expand (f : E d → ℝ) (x v : E d) :
    fderiv ℝ f x v = ∑ j, partialDeriv j f x * v j := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  simp [partial_eq, mul_comm]

private theorem BC.partial_comp (h : BC S T Φ Ψ M) {f : E d → ℝ} (hf : ContDiff ℝ 1 f) {x : E d}
    (hx : x ∈ S) (i : Fin d) :
    partialDeriv i (fun x => f (Φ x)) x = ∑ j, partialDeriv j f (Φ x) * J Φ i j x := by
  have h1 : HasFDerivAt (fun x => f (Φ x)) ((fderiv ℝ f (Φ x)).comp (fderiv ℝ Φ x)) x :=
    ((hf.differentiable (by simp)) (Φ x)).hasFDerivAt.comp x (h.hasFDerivAt hx)
  rw [partial_eq, h1.fderiv, ContinuousLinearMap.comp_apply, fderiv_expand]
  rfl

private theorem BC.comp_fderiv (h : BC S T Φ Ψ M) {x : E d} (hx : x ∈ S) :
    (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ (E d) := by
  have h1 : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x)) x :=
    (h.symm.hasFDerivAt (h.mS x hx)).comp x (h.hasFDerivAt hx)
  have h2 : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ (E d)) x := by
    refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [h.oS.mem_nhds hx] with y hy
    exact h.l y hy
  exact h1.unique h2

/-- The Jacobian matrices are inverse to each other. -/
private theorem BC.J_mul (h : BC S T Φ Ψ M) {x : E d} (hx : x ∈ S) (i q : Fin d) :
    ∑ j, J Φ i j x * J Ψ j q (Φ x) = if i = q then 1 else 0 := by
  have h1 := congrArg (fun L : E d →L[ℝ] E d => (L (EuclideanSpace.single i 1)) q)
    (h.comp_fderiv hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  have hv : fderiv ℝ Φ x (EuclideanSpace.single i 1) =
      ∑ j, J Φ i j x • EuclideanSpace.single j (1 : ℝ) := by
    simpa [J] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr
      (fderiv ℝ Φ x (EuclideanSpace.single i 1))).symm
  rw [hv] at h1
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at h1
  simpa [J, eq_comm] using h1

private theorem BC.det_mul (h : BC S T Φ Ψ M) {x : E d} (hx : x ∈ S) :
    (fderiv ℝ Ψ (Φ x)).det * (fderiv ℝ Φ x).det = 1 := by
  have h1 := congrArg ContinuousLinearMap.det (h.comp_fderiv hx)
  have h2 : ((fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x)).det =
      (fderiv ℝ Ψ (Φ x)).det * (fderiv ℝ Φ x).det := by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.det_comp _ _
  rw [← h2, h1]
  simp [ContinuousLinearMap.det]

private theorem BC.contDiffOn_J (h : BC S T Φ Ψ M) (i j : Fin d) : ContDiffOn ℝ 1 (J Φ i j) S := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) S := h.cS.fderiv_of_isOpen h.oS (by norm_num)
  exact ((EuclideanSpace.proj j : E d →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (h1.clm_apply contDiffOn_const))

private theorem BC.contDiffOn_det (h : BC S T Φ Ψ M) :
    ContDiffOn ℝ 1 (fun x => |(fderiv ℝ Φ x).det|) S := by
  have h0 : ∀ x, (fderiv ℝ Φ x).det = (Matrix.of fun i j => J Φ j i x).det := fun x => by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
    congr 1
  have h1 : ContDiffOn ℝ 1 (fun x => (fderiv ℝ Φ x).det) S := by
    simp only [h0, Matrix.det_apply]
    refine ContDiffOn.sum fun σ _ => ContDiffOn.const_smul _ ?_
    exact contDiffOn_prod fun i _ => h.contDiffOn_J _ _
  intro x hx
  have hne : (fderiv ℝ Φ x).det ≠ 0 := fun h' => by simpa [h'] using h.det_mul hx
  exact (contDiffAt_abs hne).comp_contDiffWithinAt x (h1 x hx)

/-! ### Test functions -/

private theorem partial_zero {f : E d → ℝ} (i : Fin d) {x : E d} (hx : x ∉ tsupport f) :
    partialDeriv i f x = 0 := by
  have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [partial_eq, h0.fderiv_eq]
  simp

private theorem test_cont {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem test_bdd {V : Set (E d)} {f : E d → ℝ} (hf : TestC1 V f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |f x| ≤ K) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ K) ∧
      ∀ i x, |partialDeriv i f x| ≤ K := by
  obtain ⟨a, ha⟩ := hf.2.1.exists_bound_of_continuous hf.1.continuous
  obtain ⟨b, hb⟩ := (hf.2.1.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.1.continuous_fderiv (by simp))
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  refine ⟨a + b, by positivity, fun x => (ha x).trans (by linarith),
    fun x => (hb x).trans (by linarith), fun i x => ?_⟩
  have h1 := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h1
  exact h1.trans ((hb x).trans (by linarith))

private theorem test_memLp {V : Set (E d)} {f : E d → ℝ} (hf : TestC1 V f)
    (μ : Measure (E d)) [IsFiniteMeasureOnCompacts μ] : MemLp f 2 μ ∧
      ∀ i, MemLp (partialDeriv i f) 2 μ :=
  ⟨hf.1.continuous.memLp_of_hasCompactSupport hf.2.1, fun i =>
    (test_cont hf.1 i).memLp_of_hasCompactSupport (hf.2.1.fderiv_apply ℝ _)⟩

private theorem unif {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hP : ∀ i a b, a ≤ b → P i a → P i b) (h : ∀ i, ∃ K, 0 ≤ K ∧ P i K) :
    ∃ K, 0 ≤ K ∧ ∀ i, P i K := by
  have := Fintype.ofFinite ι
  choose K h0 h1 using h
  exact ⟨∑ i, K i, Finset.sum_nonneg fun i _ => h0 i, fun i =>
    hP i _ _ (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)) (h1 i)⟩

private theorem test_mul (hT : IsOpen T) {e q : E d → ℝ} (he : TestC1 T e)
    (hq : ContDiffOn ℝ 1 q T) : TestC1 T (fun y => e y * q y) ∧
      tsupport (fun y => e y * q y) ⊆ tsupport e := by
  have h1 : tsupport (fun y => e y * q y) ⊆ tsupport e :=
    closure_mono fun y hy => left_ne_zero_of_mul hy
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun y => ?_, he.2.1.mul_right, h1.trans he.2.2⟩, h1⟩
  by_cases hy : y ∈ T
  · exact he.1.contDiffAt.mul (hq.contDiffAt (hT.mem_nhds hy))
  · have h0 : e =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => hy (he.2.2 h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with z hz
    simp [hz]

/-- Pull-back of a function, extended by zero. -/
private noncomputable def pl (Φ : E d → E d) (S : Set (E d)) (η : E d → ℝ) : E d → ℝ :=
  S.indicator fun x => η (Φ x)

private theorem BC.pull_test (h : BC S T Φ Ψ M) {η : E d → ℝ} (hη : TestC1 T η) :
    TestC1 S (pl Φ S η) ∧ tsupport (pl Φ S η) ⊆ Ψ '' tsupport η := by
  have hK : IsCompact (Ψ '' tsupport η) :=
    hη.2.1.isCompact.image_of_continuousOn (h.cT.continuousOn.mono hη.2.2)
  have h1 : tsupport (pl Φ S η) ⊆ Ψ '' tsupport η := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    have hxS : x ∈ S := by
      by_contra h'
      exact hx (indicator_of_notMem h' _)
    have h2 : η (Φ x) ≠ 0 := by simpa [pl, hxS] using hx
    exact ⟨Φ x, subset_tsupport _ h2, h.l x hxS⟩
  have h2 : Ψ '' tsupport η ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.mT y (hη.2.2 hy)
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun x => ?_, hK.of_isClosed_subset (isClosed_tsupport _) h1,
    h1.trans h2⟩, h1⟩
  by_cases hx : x ∈ S
  · have h3 : ContDiffAt ℝ 1 (fun x => η (Φ x)) x := hη.1.contDiffAt.comp x
      ((h.cS.contDiffAt (h.oS.mem_nhds hx)).of_le (by norm_num))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h.oS.mem_nhds hx] with z hz
    exact indicator_of_mem hz _
  · have h0 : pl Φ S η =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h' => hx (h2 (h1 h'))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0

private theorem BC.pull_partial (h : BC S T Φ Ψ M) {η : E d → ℝ} (hη : TestC1 T η) (i : Fin d)
    (x : E d) : partialDeriv i (pl Φ S η) x =
      S.indicator (fun x => ∑ j, partialDeriv j η (Φ x) * J Φ i j x) x := by
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← h.partial_comp hη.1 hx, partial_eq, partial_eq]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h.oS.mem_nhds hx] with z hz
    exact indicator_of_mem hz _
  · rw [indicator_of_notMem hx]
    exact partial_zero i fun h' => hx ((h.pull_test hη).1.2.2 h')

private theorem setInt_inter (hA : IsOpen A) {F : E d → ℝ} (h0 : ∀ x, x ∉ S → F x = 0) :
    ∫ x in A, F x = ∫ x in A ∩ S, F x :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA.measurableSet inter_subset_left
    fun x hx => h0 x fun h => hx.2 ⟨hx.1, h⟩

/-- Composition with a `C²` diffeomorphism and multiplication by a `C¹` factor on `H¹`. -/
private theorem BC.comp_H1 (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {c : E d → ℝ} (hc : TestC1 S c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E d → ℝ) (Df : Fin d → E d → ℝ), IsH1 B f Df →
      ∃ Dg : Fin d → E d → ℝ, IsH1 A (fun x => c x * f (Φ x)) Dg ∧
        nrm A (fun x => c x * f (Φ x)) ≤ C * nrm B f ∧
        ∀ l, nrm A (Dg l) ≤ C * (nrm B f + ∑ m, nrm B (Df m)) := by
  have hs' := h.side_symm hs
  let q (l m : Fin d) (y : E d) : ℝ := |(fderiv ℝ Ψ y).det| * J Φ l m (Ψ y)
  have hq l m : ContDiffOn ℝ 1 (q l m) T := h.symm.contDiffOn_det.mul
    ((h.contDiffOn_J l m).comp (h.cT.of_le (by norm_num)) h.mT)
  let e (l m : Fin d) (y : E d) : ℝ := pl Ψ T c y * q l m y
  have he l m : TestC1 T (e l m) := (test_mul h.oT (h.symm.pull_test hc).1 (hq l m)).1
  obtain ⟨K₁, hK₁, hb₁, -⟩ := test_bdd hc
  obtain ⟨K₂, hK₂, hb₂⟩ := unif (ι := Fin d × Fin d)
    (P := fun p K => (∀ x, |e p.1 p.2 x| ≤ K) ∧ ∀ x, |partialDeriv p.2 (e p.1 p.2) x| ≤ K)
    (fun i a b hab hP => ⟨fun x => (hP.1 x).trans hab, fun x => (hP.2 x).trans hab⟩)
    (fun p => by
      obtain ⟨K, h0, h1, -, h2⟩ := test_bdd (he p.1 p.2)
      exact ⟨K, h0, h1, h2 _⟩)
  have hM := Real.sqrt_nonneg M
  refine ⟨(K₁ + K₂) * √M * (d + 1), by positivity, fun f Df hf => ?_⟩
  obtain ⟨hg1, hg2⟩ := h.comp_nrm hs hA hB hc.1.continuous.aestronglyMeasurable hK₁
    (fun x _ => hb₁ x) (fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (hc.2.2 h')) hf.1
  have hnf : 0 ≤ nrm B f := ENNReal.toReal_nonneg
  have hnD : 0 ≤ ∑ m, nrm B (Df m) := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hc0 : ∀ x, x ∉ S → c x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hc.2.2 h')
  have key (l : Fin d) (η : E d → ℝ) (hη : IsTestFunctionOn A η) :
      |∫ x in A, c x * f (Φ x) * partialDeriv l η x| ≤
        (K₁ + K₂) * √M * (d + 1) * (nrm B f + ∑ m, nrm B (Df m)) * nrm A η := by
    have hη1 : TestC1 A η := IsTestFunctionOn.testC1 hη
    let ζ (m : Fin d) (y : E d) : ℝ := e l m y * η (Ψ y)
    have hηΨ : ContDiffOn ℝ 1 (fun y => η (Ψ y)) T :=
      hη1.1.comp_contDiffOn (h.cT.of_le (by norm_num))
    have hζ m : TestC1 B (ζ m) := by
      obtain ⟨h1, h2⟩ := test_mul h.oT (he l m) hηΨ
      refine ⟨h1.1, h1.2.1, fun y hy => ?_⟩
      have hyT : y ∈ T := h1.2.2 hy
      rw [hs' y hyT]
      by_contra hyA
      have h3 : η =ᶠ[𝓝 (Ψ y)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h' => hyA (hη1.2.2 h')
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
      have hcont : ContinuousAt Ψ y := h.cT.continuousOn.continuousAt (h.oT.mem_nhds hyT)
      filter_upwards [hcont.eventually h3] with z hz
      have hz' : η (Ψ z) = 0 := hz
      change e l m z * η (Ψ z) = 0
      rw [hz', mul_zero]
    have hη2 := (test_memLp hη1 (volume.restrict A)).1
    have hem m : AEStronglyMeasurable (e l m) (volume.restrict (B ∩ T)) :=
      (he l m).1.continuous.aestronglyMeasurable
    have hedm m : AEStronglyMeasurable (partialDeriv m (e l m)) (volume.restrict (B ∩ T)) :=
      (test_cont (he l m).1 m).aestronglyMeasurable
    have hζ2 m := h.symm.comp_nrm hs' hB hA (hem m) hK₂ (fun x _ => (hb₂ (l, m)).1 x)
      (fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx ((he l m).2.2 h')) hη2
    have hξ2 m := h.symm.comp_nrm hs' hB hA (hedm m) hK₂ (fun x _ => (hb₂ (l, m)).2 x)
      (fun x hx => partial_zero m fun h' => hx ((he l m).2.2 h')) hη2
    have hpt y (hy : y ∈ T) : |(fderiv ℝ Ψ y).det| *
        (c (Ψ y) * f (Φ (Ψ y)) * partialDeriv l η (Ψ y)) = ∑ m, (f y * partialDeriv m (ζ m) y -
          f y * (partialDeriv m (e l m) y * η (Ψ y))) := by
      have h1 m : partialDeriv m (ζ m) y = partialDeriv m (e l m) y * η (Ψ y) +
          e l m y * ∑ j, partialDeriv j η (Ψ y) * J Ψ m j y := by
        rw [← h.symm.partial_comp hη1.1 hy m]
        have h2 : DifferentiableAt ℝ (e l m) y := ((he l m).1.differentiable (by simp)) y
        have h3 : DifferentiableAt ℝ (fun y => η (Ψ y)) y :=
          (hηΨ.contDiffAt (h.oT.mem_nhds hy)).differentiableAt (by simp)
        simp only [partial_eq, ζ]
        rw [fderiv_fun_mul h2 h3]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have h2 : ∑ m, e l m y * ∑ j, partialDeriv j η (Ψ y) * J Ψ m j y =
          |(fderiv ℝ Ψ y).det| * c (Ψ y) * partialDeriv l η (Ψ y) := by
        have h3 (j : Fin d) := h.J_mul (h.mT y hy) l j
        rw [h.r y hy] at h3
        have h4 : partialDeriv l η (Ψ y) =
            ∑ j, partialDeriv j η (Ψ y) * ∑ m, J Φ l m (Ψ y) * J Ψ m j y := by
          simp [h3]
        rw [h4]
        simp only [e, q, pl, indicator_of_mem hy, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
      have h5 : ∑ m, (f y * partialDeriv m (ζ m) y -
          f y * (partialDeriv m (e l m) y * η (Ψ y))) =
            f y * ∑ m, e l m y * ∑ j, partialDeriv j η (Ψ y) * J Ψ m j y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [h1]; ring
      rw [h5, h2, h.r y hy]
      ring
    have hI1 m : Integrable (fun y => f y * partialDeriv m (ζ m) y) (volume.restrict B) :=
      hf.1.integrable_mul ((test_memLp (hζ m) _).2 m)
    have hI2 m : Integrable (fun y => f y * (partialDeriv m (e l m) y * η (Ψ y)))
        (volume.restrict B) := hf.1.integrable_mul (hξ2 m).1
    have hint : ∫ x in A, c x * f (Φ x) * partialDeriv l η x =
        ∑ m, (-(∫ y in B, Df m y * ζ m y) -
          ∫ y in B, f y * (partialDeriv m (e l m) y * η (Ψ y))) := by
      rw [setInt_inter (S := S) hA (fun x hx => by rw [hc0 x hx]; ring), h.symm.cov hs' hB,
        setIntegral_congr_fun (hB.inter h.oT).measurableSet fun y hy => hpt y hy.2,
        ← setInt_inter (S := T) hB (fun y hy => Finset.sum_eq_zero fun m _ => by
          have hy' : y ∉ tsupport (e l m) := fun h' => hy ((he l m).2.2 h')
          have hy'' : y ∉ tsupport (ζ m) := fun h' =>
            hy' ((test_mul h.oT (he l m) hηΨ).2 h')
          rw [partial_zero m hy', partial_zero m hy'']; ring)]
      refine (integral_finsetSum _ fun m _ => (hI1 m).sub (hI2 m)).trans ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      refine (integral_sub (hI1 m) (hI2 m)).trans ?_
      rw [weak_testC1 hB hf.1 (hf.2 m).1 (hf.2 m).2 (hζ m)]
    have hnη : 0 ≤ nrm A η := ENNReal.toReal_nonneg
    rw [hint]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm m : |-(∫ y in B, Df m y * ζ m y) -
        ∫ y in B, f y * (partialDeriv m (e l m) y * η (Ψ y))| ≤
          K₂ * √M * nrm A η * (nrm B (Df m) + nrm B f) := by
      have a1 := (abs_integral_mul_le (hf.2 m).1 (hζ2 m).1).trans
        (mul_le_mul_of_nonneg_left (hζ2 m).2 ENNReal.toReal_nonneg)
      have a2 := (abs_integral_mul_le hf.1 (hξ2 m).1).trans
        (mul_le_mul_of_nonneg_left (hξ2 m).2 hnf)
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      refine (add_le_add a1 a2).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h6 : ∑ m, nrm B (Df m) + d * nrm B f ≤
        (d + 1) * (nrm B f + ∑ m, nrm B (Df m)) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith [mul_nonneg this hnD]
    calc _ ≤ K₂ * √M * nrm A η * ((d + 1) * (nrm B f + ∑ m, nrm B (Df m))) := by gcongr
      _ ≤ (K₁ + K₂) * √M * nrm A η * ((d + 1) * (nrm B f + ∑ m, nrm B (Df m))) := by
        gcongr; linarith
      _ = _ := by ring
  choose Dg h1 h2 h3 using fun l => weak_of_bound hA (i := l) hg1 (by positivity) (key l)
  refine ⟨Dg, ⟨hg1, fun l => ⟨h1 l, h2 l⟩⟩, hg2.trans ?_, h3⟩
  refine mul_le_mul_of_nonneg_right ?_ hnf
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h7 : 0 ≤ (K₁ + K₂) * √M := by positivity
  nlinarith [mul_nonneg hK₂ hM, mul_nonneg h7 hd]

/-! ### Finite sums -/

private theorem nrm_sum_le {ι : Type*} [Fintype ι] {Ω : Set (E d)} {f : ι → E d → ℝ}
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict Ω)) :
    MemLp (fun x => ∑ j, f j x) 2 (volume.restrict Ω) ∧
      nrm Ω (fun x => ∑ j, f j x) ≤ ∑ j, nrm Ω (f j) := by
  have he : (fun x => ∑ j, f j x) = ∑ j, f j := by ext x; simp
  refine ⟨memLp_finsetSum _ fun j _ => hf j, ?_⟩
  rw [he, nrm]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun j _ => (hf j).eLpNorm_ne_top)
    (eLpNorm_sum_le (by norm_num))).trans (le_of_eq ?_)
  exact ENNReal.toReal_sum fun j _ => (hf j).eLpNorm_ne_top

private theorem isH1_sum {ι : Type*} [Fintype ι] {Ω : Set (E d)}
    {f : ι → E d → ℝ} {Df : ι → Fin d → E d → ℝ} (hf : ∀ j, IsH1 Ω (f j) (Df j)) :
    IsH1 Ω (fun x => ∑ j, f j x) (fun l x => ∑ j, Df j l x) := by
  refine ⟨(nrm_sum_le fun j => (hf j).1).1, fun l => ⟨(nrm_sum_le fun j => ((hf j).2 l).1).1,
    fun η hη => ?_⟩⟩
  have h2 := test_memLp (IsTestFunctionOn.testC1 hη) (volume.restrict Ω)
  have i1 j : Integrable (fun x => f j x * partialDeriv l η x) (volume.restrict Ω) :=
    (hf j).1.integrable_mul (h2.2 l)
  have i2 j : Integrable (fun x => Df j l x * η x) (volume.restrict Ω) :=
    ((hf j).2 l).1.integrable_mul h2.1
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun j _ => i2 j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => ((hf j).2 l).2 η hη

private theorem isH1_congr {Ω : Set (E d)} {f f' : E d → ℝ} {Df : Fin d → E d → ℝ}
    (h : f =ᵐ[volume.restrict Ω] f') (hf : IsH1 Ω f Df) : IsH1 Ω f' Df := by
  refine ⟨(memLp_congr_ae h).1 hf.1, fun i => ⟨(hf.2 i).1, fun η hη => ?_⟩⟩
  rw [← (hf.2 i).2 η hη]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private theorem sum_le_card {ι : Type*} [Fintype ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ Fintype.card ι * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun i _ => h i

/-! ### Transfer of `H¹` functions, forms and equations -/

/-- The gradient after composition. -/
private noncomputable def hat (Ψ : E d → E d) (T : Set (E d)) (X : Fin d → E d → ℝ) (j : Fin d) :
    E d → ℝ := T.indicator fun y => ∑ q, X q (Ψ y) * J Ψ j q y

private theorem BC.hat_L2 (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {X : Fin d → E d → ℝ} (hX : ∀ q, MemLp (X q) 2 (volume.restrict A))
    (j : Fin d) : MemLp (hat Ψ T X j) 2 (volume.restrict B) ∧
      nrm B (hat Ψ T X j) ≤ M * √M * ∑ q, nrm A (X q) := by
  have hm q : AEStronglyMeasurable (T.indicator (J Ψ j q)) volume :=
    (aestronglyMeasurable_indicator_iff h.oT.measurableSet).2
      ((h.symm.contDiffOn_J j q).continuousOn.aestronglyMeasurable h.oT.measurableSet)
  have h1 q := h.symm.comp_nrm (h.side_symm hs) hB hA (hm q).restrict h.M0
    (fun y hy => by rw [indicator_of_mem hy]; exact (h.bT y hy).2 j q)
    (fun y hy => indicator_of_notMem hy _) (hX q)
  have h2 : hat Ψ T X j = fun y => ∑ q, T.indicator (J Ψ j q) y * X q (Ψ y) := by
    ext y
    by_cases hy : y ∈ T
    · simp [hat, hy, mul_comm]
    · simp [hat, hy]
  obtain ⟨h3, h4⟩ := nrm_sum_le fun q => (h1 q).1
  rw [h2]
  refine ⟨h3, h4.trans ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => (h1 q).2

private theorem BC.pl_L2 (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {w : E d → ℝ} (hw : MemLp w 2 (volume.restrict A)) :
    MemLp (pl Ψ T w) 2 (volume.restrict B) ∧ nrm B (pl Ψ T w) ≤ √M * nrm A w := by
  have h1 := h.symm.comp_nrm (h.side_symm hs) hB hA (c := T.indicator fun _ => 1) (C := 1)
    ((measurable_const.indicator h.oT.measurableSet).aestronglyMeasurable) zero_le_one
    (fun y hy => by rw [indicator_of_mem hy]; simp)
    (fun y hy => indicator_of_notMem hy _) hw
  have h2 : pl Ψ T w = fun y => T.indicator (fun _ => 1) y * w (Ψ y) := by
    ext y
    by_cases hy : y ∈ T <;> simp [pl, hy]
  rw [h2]
  simpa using h1

private theorem tendsto_of_nrm {Ω : Set (E d)} {f : ℕ → E d → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict Ω)) :
    Tendsto (fun n => nrm Ω (f n)) atTop (𝓝 0) ↔
      Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
  have := ENNReal.tendsto_toReal_iff (f := fun n => eLpNorm (f n) 2 (volume.restrict Ω)) (x := 0)
    (fi := atTop) (fun n => (hf n).eLpNorm_ne_top) (by simp)
  simpa [nrm] using this

private theorem BC.push_H1c (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {W W' : Set (E d)} (hW : W ⊆ S) (hWW : ∀ x ∈ W, Φ x ∈ W') {w : E d → ℝ}
    {Dw : Fin d → E d → ℝ} (hw : IsH1c W A w Dw) :
    IsH1c W' B (pl Ψ T w) (hat Ψ T Dw) := by
  obtain ⟨h0, h1, η, hη, ha, hb⟩ := hw
  have hηS n : TestC1 S (η n) := ⟨(hη n).1, (hη n).2.1, (hη n).2.2.trans hW⟩
  have hηL n := test_memLp (hη n) (volume.restrict A)
  refine ⟨(h.pl_L2 hs hA hB h0).1, fun j => (h.hat_L2 hs hA hB h1 j).1, fun n => pl Ψ T (η n),
    fun n => ?_, ?_, fun j => ?_⟩
  · obtain ⟨h2, h3⟩ := h.symm.pull_test (hηS n)
    refine ⟨h2.1, h2.2.1, h3.trans ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hWW x ((hη n).2.2 hx)
  · have e n : pl Ψ T (η n) - pl Ψ T w = pl Ψ T (η n - w) := by
      ext y
      by_cases hy : y ∈ T <;> simp [pl, hy]
    have h2 n := h.pl_L2 hs hA hB ((hηL n).1.sub h0)
    simp only [e]
    rw [← tendsto_of_nrm fun n => (h2 n).1]
    refine squeeze_zero (fun n => Half.nrm_nonneg _ _) (fun n => (h2 n).2) ?_
    simpa using ((tendsto_of_nrm fun n => (hηL n).1.sub h0).2 ha).const_mul (√M)
  · have e n : partialDeriv j (pl Ψ T (η n)) - hat Ψ T Dw j =
        hat Ψ T (fun q => partialDeriv q (η n) - Dw q) j := by
      ext y
      rw [Pi.sub_apply, h.symm.pull_partial (hηS n) j y]
      by_cases hy : y ∈ T
      · simp [hat, hy, sub_mul]
      · simp [hat, hy]
    have h2 n := h.hat_L2 hs hA hB (fun q => ((hηL n).2 q).sub (h1 q)) j
    simp only [e]
    rw [← tendsto_of_nrm fun n => (h2 n).1]
    refine squeeze_zero (fun n => Half.nrm_nonneg _ _) (fun n => (h2 n).2) ?_
    simpa using (tendsto_finsetSum Finset.univ fun q _ =>
      (tendsto_of_nrm fun n => ((hηL n).2 q).sub (h1 q)).2 (hb q)).const_mul (M * √M)

private theorem sum4 {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ι → κ → κ → ℝ) :
    ∑ i, ∑ j, ∑ p, ∑ q, f i j p q = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q := by
  calc _ = ∑ i, ∑ p, ∑ j, ∑ q, f i j p q := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, ∑ q, f i j p q := Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ q, ∑ j, f i j p q := Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm

private theorem alg {m : ℕ} (δ : ℝ) (a : Fin m → Fin m → Fin d → Fin d → ℝ)
    (P Q : Fin d → Fin d → ℝ) (hPQ : ∀ q q', ∑ j, P q j * Q j q' = if q = q' then 1 else 0)
    (x u : Fin m → Fin d → ℝ) :
    δ * ∑ α, ∑ β, ∑ p, ∑ q, a α β p q * x β q * ∑ i, u α i * P p i =
      ∑ α, ∑ β, ∑ i, ∑ j, δ * (∑ p, ∑ q, a α β p q * P p i * P q j) *
        (∑ q, x β q * Q j q) * u α i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hx q : x β q = ∑ j, P q j * ∑ q', x β q' * Q j q' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ q', ∑ j, P q j * (x β q' * Q j q') = x β q' * if q = q' then 1 else 0 := fun q' => by
      rw [← hPQ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp [this]
  generalize hX : (fun j => ∑ q', x β q' * Q j q') = X
  have hX' j : ∑ q', x β q' * Q j q' = X j := congrFun hX j
  simp only [hX'] at hx ⊢
  calc _ = ∑ p, ∑ q, ∑ i, ∑ j, δ * (a α β p q * P p i * P q j) * X j * u α i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hx q]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ p, ∑ q, δ * (a α β p q * P p i * P q j) * X j * u α i := (sum4 _).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]

/-- The transformed coefficients, cut off by `χ`. -/
private noncomputable def co {m : ℕ} (Φ Ψ : E d → E d) (χ : E d → ℝ)
    (a : Fin m → Fin m → Fin d → Fin d → ℝ) (α β : Fin m) (i j : Fin d) (y : E d) : ℝ :=
  χ y * (|(fderiv ℝ Ψ y).det| * ∑ p, ∑ q, a α β p q * J Φ p i (Ψ y) * J Φ q j (Ψ y))

private theorem BC.form (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {m : ℕ} (a : Fin m → Fin m → Fin d → Fin d → ℝ) {χ : E d → ℝ}
    (X : Fin m → Fin d → E d → ℝ) {η : Fin m → E d → ℝ} (hη : ∀ α, TestC1 T (η α))
    (hχ : ∀ y, χ y = 1 ∨ ∀ α, y ∉ tsupport (η α)) :
    ∫ x in A, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * X β j x * partialDeriv i (pl Φ S (η α)) x =
      ∫ y in B, ∑ α, ∑ β, ∑ i, ∑ j,
        co Φ Ψ χ a α β i j y * hat Ψ T (X β) j y * partialDeriv i (η α) y := by
  have hp α i x := h.pull_partial (hη α) i x
  rw [setInt_inter (S := S) hA (fun x hx => by simp [hp, hx]),
    h.symm.cov (h.side_symm hs) hB, setInt_inter (S := T) hB (fun y hy => by simp [hat, hy])]
  refine setIntegral_congr_fun (hB.inter h.oT).measurableSet fun y hy => ?_
  have hyT := hy.2
  have hS := h.mT y hyT
  have h1 := alg |(fderiv ℝ Ψ y).det| a (fun p i => J Φ p i (Ψ y)) (fun j q => J Ψ j q y)
    (fun q q' => by simpa [h.r y hyT] using h.J_mul hS q q') (fun β q => X β q (Ψ y))
    (fun α i => partialDeriv i (η α) y)
  simp only [hp, indicator_of_mem hS, h.r y hyT]
  refine h1.trans ?_
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases hχ y with h2 | h2
  · simp [co, h2, hat, hyT]
  · simp [partial_zero i (h2 α)]

private theorem BC.load (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {m : ℕ} {χ : E d → ℝ} (hχT : ∀ y, y ∉ T → χ y = 0)
    (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ) {η : Fin m → E d → ℝ}
    (hη : ∀ α, TestC1 T (η α)) (hχ : ∀ y, χ y = 1 ∨ ∀ α, y ∉ tsupport (η α)) :
    ∫ x in A, (∑ α, g α x * pl Φ S (η α) x +
        ∑ α, ∑ i, G α i x * partialDeriv i (pl Φ S (η α)) x) =
      ∫ y in B, (∑ α, χ y * |(fderiv ℝ Ψ y).det| * g α (Ψ y) * η α y +
        ∑ α, ∑ i, (∑ p, χ y * (|(fderiv ℝ Ψ y).det| * J Φ p i (Ψ y)) * G α p (Ψ y)) *
          partialDeriv i (η α) y) := by
  have hp α i x := h.pull_partial (hη α) i x
  have hq α x : pl Φ S (η α) x = S.indicator (fun x => η α (Φ x)) x := rfl
  rw [setInt_inter (S := S) hA (fun x hx => by simp [hp, hq, hx]),
    h.symm.cov (h.side_symm hs) hB, setInt_inter (S := T) hB (fun y hy => by simp [hχT y hy])]
  refine setIntegral_congr_fun (hB.inter h.oT).measurableSet fun y hy => ?_
  have hyT := hy.2
  have hS := h.mT y hyT
  simp only [hp, hq, indicator_of_mem hS, h.r y hyT]
  rcases hχ y with h2 | h2
  · simp only [h2, one_mul]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun α _ => by ring
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
  · have h3 α : η α y = 0 := image_eq_zero_of_notMem_tsupport (h2 α)
    have h4 α i : partialDeriv i (η α) y = 0 := partial_zero i (h2 α)
    simp [h3, h4]

private theorem BC.hat_partial (h : BC S T Φ Ψ M) {η : E d → ℝ} (hη : TestC1 T η) (j : Fin d) :
    hat Ψ T (fun q => partialDeriv q (pl Φ S η)) j = partialDeriv j η := by
  ext y
  by_cases hy : y ∈ T
  · have hS := h.mT y hy
    have h1 := h.symm.J_mul hy j
    simp only [hat, indicator_of_mem hy, h.pull_partial hη, indicator_of_mem hS, h.r y hy,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 i : ∑ q, partialDeriv i η y * J Φ q i (Ψ y) * J Ψ j q y =
        partialDeriv i η y * if j = i then 1 else 0 := by
      rw [← h1 i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp [h2]
  · rw [partial_zero j fun h' => hy (hη.2.2 h')]
    simp [hat, hy]

private theorem ae_zero_off {W A : Set (E d)} (hW : MeasurableSet W) {f : E d → ℝ}
    {Df : Fin d → E d → ℝ} (hf : IsH1c W A f Df) :
    ∀ᵐ x ∂volume.restrict A, x ∉ W → ∀ i, Df i x = 0 := by
  obtain ⟨-, h1, η, hη, -, hb⟩ := hf
  have key i : ∀ᵐ x ∂volume.restrict A, Wᶜ.indicator (Df i) x = 0 := by
    have hm : AEStronglyMeasurable (Wᶜ.indicator (Df i)) (volume.restrict A) :=
      (h1 i).aestronglyMeasurable.indicator hW.compl
    have h2 : eLpNorm (Wᶜ.indicator (Df i)) 2 (volume.restrict A) = 0 := by
      refine le_antisymm (ge_of_tendsto' (hb i) fun n => ?_) bot_le
      refine eLpNorm_mono hm fun x => ?_
      by_cases hx : x ∈ W
      · simp [hx]
      · have h3 : partialDeriv i (η n) x = 0 := partial_zero i fun h' => hx ((hη n).2.2 h')
        simp [hx, h3]
    exact (eLpNorm_eq_zero_iff (by norm_num)).1 h2
  filter_upwards [ae_all_iff.2 key] with x hx hxW i
  simpa [hxW] using hx i

private theorem cpt_bdd {K U : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ U) {f : E d → ℝ}
    (hf : ContinuousOn f U) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, |f y| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKU)
  exact ⟨|C|, abs_nonneg _, fun y hy => (hC y hy).trans (le_abs_self _)⟩

private theorem cont_det {F : E d → E d} {U : Set (E d)} (hF : ContDiffOn ℝ 2 F U)
    (hU : IsOpen U) : ContinuousOn (fun x => (fderiv ℝ F x).det) U :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (hF.continuousOn_fderiv_of_isOpen hU (by norm_num))

private theorem cont_J {F : E d → E d} {U : Set (E d)} (hF : ContDiffOn ℝ 2 F U)
    (hU : IsOpen U) (i j : Fin d) : ContinuousOn (J F i j) U :=
  (EuclideanSpace.proj j : E d →L[ℝ] ℝ).continuous.comp_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)

private theorem jac_bdd {F G : E d → E d} {K U V : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ 2 F V) (hV : IsOpen V) (hG : ContinuousOn G U) (hm : MapsTo G U V) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, |(fderiv ℝ F (G y)).det| ≤ C ∧ ∀ i j, |J F i j (G y)| ≤ C := by
  obtain ⟨C₂, h₂, hC₂⟩ := cpt_bdd hK hKU ((cont_det hF hV).comp hG hm)
  obtain ⟨C₄, h₄, hC₄⟩ := unif (ι := Fin d × Fin d)
    (P := fun p C => ∀ y ∈ K, |J F p.1 p.2 (G y)| ≤ C)
    (fun _ _ _ hab hP y hy => (hP y hy).trans hab)
    fun p => cpt_bdd hK hKU ((cont_J hF hV p.1 p.2).comp hG hm)
  exact ⟨C₂ + C₄, by positivity, fun y hy => ⟨(hC₂ y hy).trans (by linarith),
    fun i j => (hC₄ (i, j) y hy).trans (by linarith)⟩⟩

private theorem exists_BC {Ω : Set (E d)} {k : Fin d} {Φ : OpenPartialHomeomorph (E d) (E d)}
    (hΦ : IsChart Ω k Φ) {y₀ : E d} {ρ : ℝ} (hKT : closedBall y₀ ρ ⊆ Φ.target) :
    ∃ M, BC (Φ.source ∩ Φ ⁻¹' ball y₀ ρ) (ball y₀ ρ) Φ Φ.symm M := by
  have hK : IsCompact (closedBall y₀ ρ) := isCompact_closedBall _ _
  have hbT : ball y₀ ρ ⊆ Φ.target := ball_subset_closedBall.trans hKT
  obtain ⟨C₁, h₁, hC₁⟩ := jac_bdd hK hKT hΦ.smooth_symm Φ.open_target continuousOn_id
    (mapsTo_id _)
  obtain ⟨C₂, h₂, hC₂⟩ := jac_bdd hK hKT hΦ.smooth Φ.open_source hΦ.smooth_symm.continuousOn
    fun y hy => Φ.map_target hy
  have hbS : ∀ x ∈ Φ.source ∩ Φ ⁻¹' ball y₀ ρ, |(fderiv ℝ Φ x).det| ≤ C₁ + C₂ ∧
      ∀ i j, |J Φ i j x| ≤ C₁ + C₂ := fun x hx => by
    obtain ⟨h5, h6⟩ := hC₂ _ (ball_subset_closedBall hx.2)
    rw [Φ.left_inv hx.1] at h5 h6
    exact ⟨h5.trans (by linarith), fun i j => (h6 i j).trans (by linarith)⟩
  have hbY : ∀ y ∈ ball y₀ ρ, |(fderiv ℝ Φ.symm y).det| ≤ C₁ + C₂ ∧
      ∀ i j, |J Φ.symm i j y| ≤ C₁ + C₂ := fun y hy => by
    obtain ⟨h5, h6⟩ := hC₁ _ (ball_subset_closedBall hy)
    exact ⟨h5.trans (by linarith), fun i j => (h6 i j).trans (by linarith)⟩
  have hmT : ∀ y ∈ ball y₀ ρ, Φ.symm y ∈ Φ.source ∩ Φ ⁻¹' ball y₀ ρ := fun y hy =>
    ⟨Φ.map_target (hbT hy), by rw [mem_preimage, Φ.right_inv (hbT hy)]; exact hy⟩
  exact ⟨C₁ + C₂, Φ.isOpen_inter_preimage isOpen_ball, isOpen_ball, fun x hx => hx.2, hmT,
    fun x hx => Φ.left_inv hx.1, fun y hy => Φ.right_inv (hbT hy),
    hΦ.smooth.mono inter_subset_left, hΦ.smooth_symm.mono hbT, by positivity, hbS, hbY⟩

/-- A chart at a point of the closure, with bounded Jacobians and image a ball. -/
private theorem chart_bc (D : C2Domain d) (hd : 0 < d) {x₀ : E d} (hx : x₀ ∈ closure D.carrier) :
    ∃ (k : Fin d) (S T : Set (E d)) (Φ Ψ : E d → E d) (M r : ℝ), BC S T Φ Ψ M ∧ 0 < r ∧
      T = ball (Φ x₀) (3 * r) ∧ x₀ ∈ S ∧ ∀ x ∈ S, (x ∈ D.carrier ↔ Φ x ∈ half k) := by
  obtain ⟨k, Φ, hΦ, hxs⟩ := exists_chart D hd hx
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hxs)
  have hr0 : 0 < ε / 6 := by positivity
  have hKT : closedBall (Φ x₀) (3 * (ε / 6)) ⊆ Φ.target :=
    (closedBall_subset_ball (by linarith)).trans hεT
  obtain ⟨M, hM⟩ := exists_BC hΦ hKT
  have h3 : 0 < 3 * (ε / 6) := by linarith
  have hx1 : x₀ ∈ Φ.source ∩ Φ ⁻¹' ball (Φ x₀) (3 * (ε / 6)) := by
    refine mem_inter hxs ?_
    rw [mem_preimage]
    exact mem_ball_self h3
  have hside : ∀ x ∈ Φ.source ∩ Φ ⁻¹' ball (Φ x₀) (3 * (ε / 6)),
      (x ∈ D.carrier ↔ Φ x ∈ half k) := fun x hx => hΦ.side x hx.1
  exact ⟨k, _, _, Φ, Φ.symm, M, ε / 6, hM, hr0, rfl, hx1, hside⟩

private theorem BC.contDiffOn_comp_J (h : BC S T Φ Ψ M) (i j : Fin d) :
    ContDiffOn ℝ 1 (fun y => J Φ i j (Ψ y)) T :=
  (h.contDiffOn_J i j).comp (h.cT.of_le (by norm_num)) h.mT

/-- Coercivity of the transformed coefficients. -/
private theorem BC.garding (h : BC S T Φ Ψ M) (hs : ∀ x ∈ S, (x ∈ A ↔ Φ x ∈ B)) (hA : IsOpen A)
    (hB : IsOpen B) {m : ℕ} (a : Fin m → Fin m → Fin d → Fin d → ℝ) {χ : E d → ℝ} {θ C₀ : ℝ}
    (hθ : 0 < θ) {η : Fin m → E d → ℝ} (hη : ∀ α, TestC1 T (η α))
    (hχ : ∀ y, χ y = 1 ∨ ∀ α, y ∉ tsupport (η α))
    (hG : θ * ∑ α, ∑ i, ∫ x in A, partialDeriv i (pl Φ S (η α)) x ^ 2 ≤
        (∫ x in A, ∑ α, ∑ β, ∑ i, ∑ j,
          a α β i j * partialDeriv j (pl Φ S (η β)) x * partialDeriv i (pl Φ S (η α)) x) +
          C₀ * ∑ α, ∫ x in A, pl Φ S (η α) x ^ 2) :
    θ / (1 + d ^ 2 * M ^ 3) * ∑ α, ∑ i, ∫ y in B, partialDeriv i (η α) y ^ 2 ≤
      (∫ y in B, ∑ α, ∑ β, ∑ i, ∑ j,
        co Φ Ψ χ a α β i j y * partialDeriv j (η β) y * partialDeriv i (η α) y) +
        |C₀| * M * ∑ α, ∫ y in B, η α y ^ 2 := by
  have hM := h.M0
  rw [h.form hs hA hB a (fun β j => partialDeriv j (pl Φ S (η β))) hη hχ] at hG
  simp only [h.hat_partial (hη _)] at hG
  have hp α := test_memLp (h.pull_test (hη α)).1 (volume.restrict A)
  have hq α := test_memLp (hη α) (volume.restrict B)
  have h1 α i : ∫ y in B, partialDeriv i (η α) y ^ 2 ≤
      d * M ^ 3 * ∑ p, ∫ x in A, partialDeriv p (pl Φ S (η α)) x ^ 2 := by
    have h2 := (h.hat_L2 hs hA hB (fun q => (hp α).2 q) i).2
    rw [h.hat_partial (hη α)] at h2
    rw [← nrm_sq ((hq α).2 i)]
    simp only [← nrm_sq ((hp α).2 _)]
    have h3 : (∑ q, nrm A (partialDeriv q (pl Φ S (η α)))) ^ 2 ≤
        d * ∑ q, nrm A (partialDeriv q (pl Φ S (η α))) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun q => nrm A (partialDeriv q (pl Φ S (η α))))
    calc _ ≤ (M * √M * ∑ q, nrm A (partialDeriv q (pl Φ S (η α)))) ^ 2 :=
          pow_le_pow_left₀ (Half.nrm_nonneg _ _) h2 2
      _ = M ^ 3 * (∑ q, nrm A (partialDeriv q (pl Φ S (η α)))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hM]; ring
      _ ≤ M ^ 3 * (d * ∑ q, nrm A (partialDeriv q (pl Φ S (η α))) ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : ∑ α, ∑ i, ∫ y in B, partialDeriv i (η α) y ^ 2 ≤
      d ^ 2 * M ^ 3 * ∑ α, ∑ i, ∫ x in A, partialDeriv i (pl Φ S (η α)) x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => (sum_le_card (h1 α)).trans (le_of_eq ?_)
    rw [Fintype.card_fin]
    ring
  have h3 α : ∫ x in A, pl Φ S (η α) x ^ 2 ≤ M * ∫ y in B, η α y ^ 2 := by
    rw [← nrm_sq (hp α).1, ← nrm_sq (hq α).1]
    calc _ ≤ (√M * nrm B (η α)) ^ 2 := pow_le_pow_left₀ (Half.nrm_nonneg _ _)
          (h.symm.pl_L2 (h.side_symm hs) hB hA (hq α).1).2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hM]
  have h4 : C₀ * ∑ α, ∫ x in A, pl Φ S (η α) x ^ 2 ≤ |C₀| * M * ∑ α, ∫ y in B, η α y ^ 2 := by
    have h5 : 0 ≤ ∑ α, ∫ x in A, pl Φ S (η α) x ^ 2 :=
      Finset.sum_nonneg fun α _ => integral_nonneg fun x => sq_nonneg _
    calc _ ≤ |C₀| * ∑ α, ∫ x in A, pl Φ S (η α) x ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h5
      _ ≤ |C₀| * ∑ α, M * ∫ y in B, η α y ^ 2 := by
          gcongr with α _; exact h3 α
      _ = _ := by rw [← Finset.mul_sum]; ring
  have h5 : θ / (1 + d ^ 2 * M ^ 3) * ∑ α, ∑ i, ∫ y in B, partialDeriv i (η α) y ^ 2 ≤
      θ * ∑ α, ∑ i, ∫ x in A, partialDeriv i (pl Φ S (η α)) x ^ 2 := by
    have hY : 0 ≤ ∑ α, ∑ i, ∫ x in A, partialDeriv i (pl Φ S (η α)) x ^ 2 :=
      Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun i _ =>
        integral_nonneg fun x => sq_nonneg _
    have hc : 0 < 1 + (d : ℝ) ^ 2 * M ^ 3 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hθ.le
    nlinarith
  exact (h5.trans hG).trans (add_le_add le_rfl h4)

/-- Ellipticity in the normal direction. -/
private theorem BC.normal (h : BC S T Φ Ψ M) {m : ℕ} (a : Fin m → Fin m → Fin d → Fin d → ℝ)
    {χ : E d → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hLH : ∀ (ξ : Fin m → ℝ) (n : Fin d → ℝ), θ * (∑ α, ξ α ^ 2) * (∑ i, n i ^ 2) ≤
      ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * ξ α * ξ β * n i * n j) (k : Fin d) {y : E d} (hy : y ∈ T)
    (hχ : χ y = 1) (ξ : Fin m → ℝ) :
    θ / (1 + d ^ 2 * M ^ 3) * ∑ α, ξ α ^ 2 ≤
      ∑ α, ∑ β, co Φ Ψ χ a α β k k y * ξ α * ξ β := by
  have hM := h.M0
  have hS := h.mT y hy
  set δ := |(fderiv ℝ Ψ y).det| with hδ
  have hδ0 : 0 ≤ δ := abs_nonneg _
  set n : Fin d → ℝ := fun p => J Φ p k (Ψ y) with hn
  have h1 : 1 ≤ M * δ := by
    have h2 := h.symm.det_mul hy
    have h3 : |(fderiv ℝ Φ (Ψ y)).det| * δ = 1 := by rw [hδ, ← abs_mul, h2, abs_one]
    rw [← h3]
    exact mul_le_mul_of_nonneg_right (h.bS _ hS).1 hδ0
  have h2 : 1 ≤ d * M ^ 2 * ∑ p, n p ^ 2 := by
    have h3 := h.symm.J_mul hy k k
    rw [ite_eq_left rfl] at h3
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => J Ψ k p y) n
    rw [h3, one_pow] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun p _ => sq_nonneg _))
    refine (sum_le_card fun p => ?_).trans (le_of_eq (by rw [Fintype.card_fin]))
    exact sq_le_sq' (abs_le.1 ((h.bT y hy).2 k p)).1 (abs_le.1 ((h.bT y hy).2 k p)).2
  have h3 : ∑ α, ∑ β, co Φ Ψ χ a α β k k y * ξ α * ξ β =
      δ * ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * ξ α * ξ β * n i * n j := by
    simp only [co, hχ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hn, hδ]
    ring
  rw [h3]
  have hX : 0 ≤ θ * ∑ α, ξ α ^ 2 := mul_nonneg hθ.le (Finset.sum_nonneg fun α _ => sq_nonneg _)
  have hN : 0 ≤ ∑ p, n p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hc : 0 < 1 + (d : ℝ) ^ 2 * M ^ 3 := by positivity
  have h4 : 1 ≤ (1 + (d : ℝ) ^ 2 * M ^ 3) * (δ * ∑ p, n p ^ 2) := by
    have h5 : 1 ≤ M * δ * (d * M ^ 2 * ∑ p, n p ^ 2) := one_le_mul_of_one_le_of_one_le h1 h2
    have h6 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
    have h7 : 0 ≤ δ * ∑ p, n p ^ 2 := mul_nonneg hδ0 hN
    have h8 : (d : ℝ) * M ^ 3 ≤ (d : ℝ) ^ 2 * M ^ 3 := by gcongr
    calc 1 ≤ d * M ^ 3 * (δ * ∑ p, n p ^ 2) := h5.trans (le_of_eq (by ring))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h7
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  calc θ * ∑ α, ξ α ^ 2 ≤ θ * ∑ α, ξ α ^ 2 *
        ((1 + (d : ℝ) ^ 2 * M ^ 3) * (δ * ∑ p, n p ^ 2)) := by
        rw [← Finset.sum_mul, ← mul_assoc]
        exact le_mul_of_one_le_right hX h4
    _ = δ * (θ * (∑ α, ξ α ^ 2) * ∑ p, n p ^ 2) * (1 + (d : ℝ) ^ 2 * M ^ 3) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ _ := by gcongr; exact hLH ξ n

/-- The gradient is recovered from the transformed gradient. -/
private theorem BC.recover (h : BC S T Φ Ψ M) {χ : E d → ℝ} {U : Set (E d)}
    (hU : MeasurableSet U) (hχ : ∀ x ∈ U, x ∈ S ∧ χ (Φ x) = 1) {w : E d → ℝ}
    {V : Set (E d)} (hVU : V ⊆ U) {Dw : Fin d → E d → ℝ} (hw : IsH1c V A w Dw) (i : Fin d) :
    (fun x => ∑ j, pl Φ S χ x * J Φ i j x * hat Ψ T Dw j (Φ x)) =ᵐ[volume.restrict A] Dw i := by
  obtain ⟨hw0, hw1, η, hη, ha, hb⟩ := hw
  have hw' : IsH1c U A w Dw :=
    ⟨hw0, hw1, η, fun n => ⟨(hη n).1, (hη n).2.1, (hη n).2.2.trans hVU⟩, ha, hb⟩
  filter_upwards [ae_zero_off hU hw'] with x hx
  have key : x ∈ S → ∑ j, pl Φ S χ x * J Φ i j x * hat Ψ T Dw j (Φ x) = χ (Φ x) * Dw i x := by
    intro hxS
    have h1 := h.J_mul hxS i
    simp only [pl, hat, indicator_of_mem hxS, indicator_of_mem (h.mS x hxS), h.l x hxS,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 q : ∑ j, χ (Φ x) * J Φ i j x * (Dw q x * J Ψ j q (Φ x)) =
        χ (Φ x) * Dw q x * if i = q then 1 else 0 := by
      rw [← h1 q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp [h2]
  by_cases hxU : x ∈ U
  · rw [key (hχ x hxU).1, (hχ x hxU).2, one_mul]
  · by_cases hxS : x ∈ S
    · rw [key hxS, hx hxU i, mul_zero]
    · rw [hx hxU i]
      simp [pl, hxS]

/-- Cut-off equal to one on `ball y₀ (2 r)` with compact support in `ball y₀ (3 r)`. -/
private theorem exists_cut (y₀ : E d) {r : ℝ} (hr : 0 < r) : ∃ χ : E d → ℝ,
    TestC1 (ball y₀ (3 * r)) χ ∧ ∀ y ∈ ball y₀ (2 * r), χ y = 1 := by
  have h1 : 0 < 2 * r := by linarith
  have h2 : 2 * r < 5 / 2 * r := by linarith
  have h3 : 5 / 2 * r < 3 * r := by linarith
  obtain ⟨f, hf⟩ : ∃ f : ContDiffBump y₀, f = ⟨2 * r, 5 / 2 * r, h1, h2⟩ := ⟨_, rfl⟩
  have hi : f.rIn = 2 * r := by rw [hf]
  have ho : f.rOut = 5 / 2 * r := by rw [hf]
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, ?_⟩, fun y hy => f.one_of_mem_closedBall ?_⟩
  · rw [f.tsupport_eq, ho]
    exact closedBall_subset_ball h3
  · rw [hi]
    exact ball_subset_closedBall hy

private theorem le_sum1 {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ ∑ i, f i := Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Loc

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
open Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Loc
variable {d : ℕ}

/-- Local `H²` regularity near a point of the closure of a `C²` domain. -/
private theorem reg_local (D : C2Domain d) (hd : 0 < d) {m : ℕ}
    (a : Fin m → Fin m → Fin d → Fin d → ℝ)
    (V : Set (E d)) (hV : V = univ ∨ V = D.carrier) {θ C₀ : ℝ} (hθ : 0 < θ)
    (hG : ∀ η : Fin m → E d → ℝ, (∀ α, TestC1 V (η α)) →
      θ * ∑ α, ∑ i, ∫ x in D.carrier, partialDeriv i (η α) x ^ 2 ≤
        (∫ x in D.carrier, ∑ α, ∑ β, ∑ i, ∑ j,
          a α β i j * partialDeriv j (η β) x * partialDeriv i (η α) x) +
          C₀ * ∑ α, ∫ x in D.carrier, η α x ^ 2)
    (hLH : ∀ (ξ : Fin m → ℝ) (n : Fin d → ℝ), θ * (∑ α, ξ α ^ 2) * (∑ i, n i ^ 2) ≤
      ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * ξ α * ξ β * n i * n j)
    {x₀ : E d} (hx : x₀ ∈ closure D.carrier) :
    ∃ U : Set (E d), IsOpen U ∧ x₀ ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ) (g : Fin m → E d → ℝ)
      (G : Fin m → Fin d → E d → ℝ) (DG : Fin m → Fin d → Fin d → E d → ℝ),
      (∀ α, IsH1c (V ∩ U) D.carrier (w α) (Dw α)) →
      (∀ α, MemLp (g α) 2 (volume.restrict D.carrier)) →
      (∀ α i, IsH1 D.carrier (G α i) (DG α i)) →
      (∀ η : Fin m → E d → ℝ, (∀ α, TestC1 V (η α)) →
        ∫ x in D.carrier, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * Dw β j x * partialDeriv i (η α) x =
          ∫ x in D.carrier, (∑ α, g α x * η α x +
            ∑ α, ∑ i, G α i x * partialDeriv i (η α) x)) →
      ∃ D2w : Fin m → Fin d → Fin d → E d → ℝ,
        (∀ α i, IsH1 D.carrier (Dw α i) (D2w α i)) ∧
        ∀ α i j, nrm D.carrier (D2w α i j) ≤ C * (∑ α, nrm D.carrier (g α) +
          ∑ α, ∑ i, nrm D.carrier (G α i) +
          ∑ α, ∑ i, ∑ j, nrm D.carrier (DG α i j) + ∑ α, nrm D.carrier (w α) +
          ∑ α, ∑ i, nrm D.carrier (Dw α i)) := by
  obtain ⟨k, S, T, Φ, Ψ, M, r, h, hr, hT, hxS, hs⟩ := chart_bc D hd hx
  have hA : IsOpen D.carrier := D.isOpen
  have hB : IsOpen (half k) := isOpen_lt
    (EuclideanSpace.proj k : E d →L[ℝ] ℝ).continuous continuous_const
  have hs' := h.side_symm hs
  have hM := h.M0
  obtain ⟨V', hV', hVV, hVV'⟩ : ∃ V' : Set (E d), (V' = univ ∨ V' = half k) ∧
      (∀ x ∈ S, x ∈ V → Φ x ∈ V') ∧ ∀ y ∈ T, y ∈ V' → Ψ y ∈ V := by
    rcases hV with rfl | rfl
    · exact ⟨univ, .inl rfl, fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
    · exact ⟨half k, .inr rfl, fun x hx => (hs x hx).1, fun y hy => (hs' y hy).1⟩
  obtain ⟨χ, hχT, hχ1⟩ := exists_cut (Φ x₀) hr
  rw [← hT] at hχT
  have hχ0 : ∀ y, y ∉ T → χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hχT.2.2 h')
  have h2T : ball (Φ x₀) (2 * r) ⊆ T := by rw [hT]; exact ball_subset_ball (by linarith)
  have h12 : ball (Φ x₀) r ⊆ ball (Φ x₀) (2 * r) := ball_subset_ball (by linarith)
  -- test functions on the half-space
  have hηT {η : Fin m → E d → ℝ} (hη : ∀ α, TestC1 (V' ∩ ball (Φ x₀) (2 * r)) (η α)) (α) :
      TestC1 T (η α) :=
    ⟨(hη α).1, (hη α).2.1, (hη α).2.2.trans (inter_subset_right.trans h2T)⟩
  have hηV {η : Fin m → E d → ℝ} (hη : ∀ α, TestC1 (V' ∩ ball (Φ x₀) (2 * r)) (η α)) (α) :
      TestC1 V (pl Φ S (η α)) := by
    obtain ⟨h1, h2⟩ := h.pull_test (hηT hη α)
    refine ⟨h1.1, h1.2.1, h2.trans ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hVV' y ((hηT hη α).2.2 hy) ((hη α).2.2 hy).1
  have hηχ {η : Fin m → E d → ℝ} (hη : ∀ α, TestC1 (V' ∩ ball (Φ x₀) (2 * r)) (η α)) (y) :
      χ y = 1 ∨ ∀ α, y ∉ tsupport (η α) := by
    by_cases hy : y ∈ ball (Φ x₀) (2 * r)
    · exact .inl (hχ1 y hy)
    · exact .inr fun α h' => hy ((hη α).2.2 h').2
  -- the transformed coefficients
  have hco α β i j : TestC1 T (co Φ Ψ χ a α β i j) := by
    refine (test_mul h.oT hχT (h.symm.contDiffOn_det.mul ?_)).1
    exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
      (contDiffOn_const.mul (h.contDiffOn_comp_J p i)).mul (h.contDiffOn_comp_J q j)
  obtain ⟨Ma, -, hMa⟩ := unif (ι := Fin m × Fin m × Fin d × Fin d)
    (P := fun p K => ∀ y, |co Φ Ψ χ a p.1 p.2.1 p.2.2.1 p.2.2.2 y| ≤ K ∧
      ‖fderiv ℝ (co Φ Ψ χ a p.1 p.2.1 p.2.2.1 p.2.2.2) y‖ ≤ K)
    (fun _ _ _ hab hP y => ⟨(hP y).1.trans hab, (hP y).2.trans hab⟩)
    (fun p => by
      obtain ⟨K, h0, h1, h2, -⟩ := test_bdd (hco p.1 p.2.1 p.2.2.1 p.2.2.2)
      exact ⟨K, h0, fun y => ⟨h1 y, h2 y⟩⟩)
  obtain ⟨Ch, hCh, hreg⟩ := half_H2 k (co Φ Ψ χ a) (fun α β i j => (hco α β i j).1) hr
    (div_pos hθ (by positivity : (0 : ℝ) < 1 + d ^ 2 * M ^ 3))
    (fun α β i j y => hMa (α, β, i, j) y) (Φ x₀) V' hV'
    (fun η hη => h.garding hs hA hB a hθ (hηT hη) (hηχ hη) (hG _ (hηV hη)))
    (fun y hy ξ => h.normal a hθ hLH k (h2T hy.1) (hχ1 y hy.1) ξ)
  -- the factors of the data
  have hc₀ : TestC1 T (fun y => χ y * |(fderiv ℝ Ψ y).det|) :=
    (test_mul h.oT hχT h.symm.contDiffOn_det).1
  obtain ⟨K₀, hK₀, hb₀, -⟩ := test_bdd hc₀
  have hc₁ p i : TestC1 T (fun y => χ y * (|(fderiv ℝ Ψ y).det| * J Φ p i (Ψ y))) :=
    (test_mul h.oT hχT (h.symm.contDiffOn_det.mul (h.contDiffOn_comp_J p i))).1
  have hc₂ i j : TestC1 S (fun x => pl Φ S χ x * J Φ i j x) :=
    (test_mul h.oS (h.pull_test hχT).1 (h.contDiffOn_J i j)).1
  choose C₁ hC₁ hcomp₁ using fun p : Fin d × Fin d =>
    h.symm.comp_H1 hs' hB hA (hc₁ p.1 p.2)
  choose C₂ hC₂ hcomp₂ using fun p : Fin d × Fin d => h.comp_H1 hs hA hB (hc₂ p.1 p.2)
  set K₁ := ∑ p, C₁ p with hK₁
  set K₂ := ∑ p, C₂ p with hK₂
  have hK₁0 : 0 ≤ K₁ := Finset.sum_nonneg fun p _ => hC₁ p
  have hK₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun p _ => hC₂ p
  have hsM := Real.sqrt_nonneg M
  let U : Set (E d) := S ∩ Φ ⁻¹' ball (Φ x₀) r
  have hU : IsOpen U := h.cS.continuousOn.isOpen_inter_preimage h.oS isOpen_ball
  have hxU : x₀ ∈ U := by
    refine mem_inter hxS ?_
    rw [mem_preimage]
    exact mem_ball_self hr
  let Q : ℝ := m * (K₀ * √M) + m * (d * (d * K₁)) + m * (d * (d * (d * (K₁ * 2)))) + m * √M +
    m * (d * (M * √M))
  have hQ : 0 ≤ Q := by positivity
  refine ⟨U, hU, hxU, d * (K₂ * (M * √M + d * (Ch * Q))), by positivity,
    fun w Dw g G DG hw hg hGG heq => ?_⟩
  set R := ∑ α, nrm D.carrier (g α) + ∑ α, ∑ i, nrm D.carrier (G α i) +
    ∑ α, ∑ i, ∑ j, nrm D.carrier (DG α i j) + ∑ α, nrm D.carrier (w α) +
    ∑ α, ∑ i, nrm D.carrier (Dw α i) with hR
  have n1 : 0 ≤ ∑ α, nrm D.carrier (g α) := Finset.sum_nonneg fun _ _ => Half.nrm_nonneg _ _
  have n2' α : 0 ≤ ∑ i, nrm D.carrier (G α i) := Finset.sum_nonneg fun _ _ => Half.nrm_nonneg _ _
  have n2 : 0 ≤ ∑ α, ∑ i, nrm D.carrier (G α i) := Finset.sum_nonneg fun α _ => n2' α
  have n3'' α i : 0 ≤ ∑ j, nrm D.carrier (DG α i j) :=
    Finset.sum_nonneg fun _ _ => Half.nrm_nonneg _ _
  have n3' α : 0 ≤ ∑ i, ∑ j, nrm D.carrier (DG α i j) := Finset.sum_nonneg fun i _ => n3'' α i
  have n3 : 0 ≤ ∑ α, ∑ i, ∑ j, nrm D.carrier (DG α i j) := Finset.sum_nonneg fun α _ => n3' α
  have n4 : 0 ≤ ∑ α, nrm D.carrier (w α) := Finset.sum_nonneg fun _ _ => Half.nrm_nonneg _ _
  have n5' α : 0 ≤ ∑ i, nrm D.carrier (Dw α i) := Finset.sum_nonneg fun _ _ => Half.nrm_nonneg _ _
  have n5 : 0 ≤ ∑ α, ∑ i, nrm D.carrier (Dw α i) := Finset.sum_nonneg fun α _ => n5' α
  have hR0 : 0 ≤ R := by positivity
  have hRg α : nrm D.carrier (g α) ≤ R :=
    (le_sum1 (fun α => Half.nrm_nonneg _ (g α)) α).trans (by linarith)
  have hRG α i : nrm D.carrier (G α i) ≤ R :=
    ((le_sum1 (fun i => Half.nrm_nonneg _ (G α i)) i).trans (le_sum1 n2' α)).trans (by linarith)
  have hRD α i : nrm D.carrier (G α i) + ∑ j, nrm D.carrier (DG α i j) ≤ R := by
    have h1 := (le_sum1 (fun i => Half.nrm_nonneg _ (G α i)) i).trans (le_sum1 n2' α)
    have h2 := (le_sum1 (n3'' α) i).trans (le_sum1 n3' α)
    linarith
  have hRw α : nrm D.carrier (w α) ≤ R :=
    (le_sum1 (fun α => Half.nrm_nonneg _ (w α)) α).trans (by linarith)
  have hRW α : ∑ i, nrm D.carrier (Dw α i) ≤ R := (le_sum1 n5' α).trans (by linarith)
  -- the transformed problem
  have hwc α : IsH1c (V' ∩ ball (Φ x₀) r) (half k) (pl Ψ T (w α)) (hat Ψ T (Dw α)) :=
    h.push_H1c hs hA hB (W := V ∩ U) (W' := V' ∩ ball (Φ x₀) r)
      (inter_subset_right.trans inter_subset_left)
      (fun x hx => mem_inter (hVV x hx.2.1 hx.1) (mem_preimage.1 hx.2.2)) (hw α)
  have hgL α := h.symm.comp_nrm hs' hB hA hc₀.1.continuous.aestronglyMeasurable hK₀
    (fun y _ => hb₀ y) (fun y hy => by rw [hχ0 y hy, zero_mul]) (hg α)
  choose DG₁ hG₁ hG₁n hG₁D using fun (α : Fin m) (p : Fin d × Fin d) =>
    hcomp₁ p (G α p.1) (DG α p.1) (hGG α p.1)
  have hGH α i := isH1_sum fun p => hG₁ α (p, i)
  obtain ⟨D2, hD2, hD2n⟩ := hreg (fun α => pl Ψ T (w α)) (fun α => hat Ψ T (Dw α))
    (fun α y => χ y * |(fderiv ℝ Ψ y).det| * g α (Ψ y))
    (fun α i y => ∑ p, χ y * (|(fderiv ℝ Ψ y).det| * J Φ p i (Ψ y)) * G α p (Ψ y))
    (fun α i l y => ∑ p, DG₁ α (p, i) l y) hwc (fun α => (hgL α).1) hGH (fun η hη => by
      rw [← h.form hs hA hB a Dw (hηT hη) (hηχ hη), ← h.load hs hA hB hχ0 g G (hηT hη) (hηχ hη)]
      exact heq _ (hηV hη))
  have hDw α j : nrm (half k) (hat Ψ T (Dw α) j) ≤ M * √M * R :=
    (h.hat_L2 hs hA hB (hw α).2.1 j).2.trans
      (mul_le_mul_of_nonneg_left (hRW α) (by positivity))
  have hsum (α : Fin m) (i j : Fin d) : nrm (half k) (D2 α i j) ≤ Ch * (Q * R) := by
    refine (hD2n α i j).trans (mul_le_mul_of_nonneg_left ?_ hCh)
    have b1 : ∑ α, nrm (half k) (fun y => χ y * |(fderiv ℝ Ψ y).det| * g α (Ψ y)) ≤
        m * (K₀ * √M * R) := by
      simpa using sum_le_card fun α : Fin m =>
        (hgL α).2.trans (mul_le_mul_of_nonneg_left (hRg α) (by positivity))
    have b2 : ∑ α, ∑ i, nrm (half k)
        (fun y => ∑ p, χ y * (|(fderiv ℝ Ψ y).det| * J Φ p i (Ψ y)) * G α p (Ψ y)) ≤
          m * (d * (d * (K₁ * R))) := by
      simpa using sum_le_card fun α : Fin m => sum_le_card fun i : Fin d =>
        ((nrm_sum_le fun p => (hG₁ α (p, i)).1).2.trans (sum_le_card fun p : Fin d =>
          (hG₁n α (p, i)).trans (mul_le_mul (le_sum1 hC₁ (p, i)) (hRG α p) (Half.nrm_nonneg _ _)
            hK₁0)))
    have b3 : ∑ α, ∑ i, ∑ l, nrm (half k) (fun y => ∑ p, DG₁ α (p, i) l y) ≤
        m * (d * (d * (d * (K₁ * R)))) := by
      simpa using sum_le_card fun α : Fin m => sum_le_card fun i : Fin d =>
        sum_le_card fun l : Fin d => ((nrm_sum_le fun p => ((hG₁ α (p, i)).2 l).1).2.trans
          (sum_le_card fun p : Fin d => (hG₁D α (p, i) l).trans
            (mul_le_mul (le_sum1 hC₁ (p, i)) (hRD α p)
              (add_nonneg (Half.nrm_nonneg _ _) (n3'' α p)) hK₁0)))
    have b4 : ∑ α, nrm (half k) (pl Ψ T (w α)) ≤ m * (√M * R) := by
      simpa using sum_le_card fun α : Fin m => (h.pl_L2 hs hA hB (hw α).1).2.trans
        (mul_le_mul_of_nonneg_left (hRw α) hsM)
    have b5 : ∑ α, ∑ i, nrm (half k) (hat Ψ T (Dw α) i) ≤ m * (d * (M * √M * R)) := by
      simpa using sum_le_card fun α : Fin m => sum_le_card fun i : Fin d => hDw α i
    have b6 : (m : ℝ) * (d * (d * (d * (K₁ * R)))) ≤ m * (d * (d * (d * (K₁ * 2)))) * R := by
      have : 0 ≤ (m : ℝ) * (d * (d * (d * (K₁ * R)))) := by positivity
      linarith
    have b7 : Q * R = m * (K₀ * √M * R) + m * (d * (d * (K₁ * R))) +
        m * (d * (d * (d * (K₁ * 2)))) * R + m * (√M * R) + m * (d * (M * √M * R)) := by
      simp only [Q]; ring
    rw [b7]
    linarith
  -- back to the domain
  choose D₂ hD₂ _hD₂ hD₂n using fun (α : Fin m) (p : Fin d × Fin d) =>
    hcomp₂ p (hat Ψ T (Dw α) p.2) (D2 α p.2) (hD2 α p.2)
  refine ⟨fun α i l x => ∑ j, D₂ α (i, j) l x, fun α i => ?_, fun α i l => ?_⟩
  · exact isH1_congr (h.recover hU.measurableSet
      (fun x hx => ⟨hx.1, hχ1 _ (h12 hx.2)⟩) inter_subset_right (hw α) i)
      (isH1_sum fun j => hD₂ α (i, j))
  · refine (nrm_sum_le fun j => ((hD₂ α (i, j)).2 l).1).2.trans ?_
    have h1 : ∀ j : Fin d, nrm D.carrier (D₂ α (i, j) l) ≤
        K₂ * ((M * √M + d * (Ch * Q)) * R) := fun j => by
      refine (hD₂n α (i, j) l).trans (mul_le_mul (le_sum1 hC₂ (i, j)) ?_
        (add_nonneg (Half.nrm_nonneg _ _) (Finset.sum_nonneg fun _ _ => Half.nrm_nonneg _ _)) hK₂0)
      have h2 : ∑ l, nrm (half k) (D2 α j l) ≤ d * (Ch * (Q * R)) := by
        simpa using sum_le_card fun l : Fin d => hsum α j l
      have h3 := hDw α j
      linarith
    refine (sum_le_card h1).trans (le_of_eq ?_)
    rw [Fintype.card_fin]
    ring

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
  (testFunction_partitionOfUnity)

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Reg
variable {d : ℕ} {Ω U V : Set (E d)}

/-- Square integrable on `Ω` with norm at most `c`. -/
private def Bd (Ω : Set (E d)) (c : ℝ) (f : E d → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧ nrm Ω f ≤ c

private theorem Bd.add {c c' : ℝ} {f g : E d → ℝ} (hf : Bd Ω c f) (hg : Bd Ω c' g) :
    Bd Ω (c + c') (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  refine le_trans ?_ (add_le_add hf.2 hg.2)
  unfold nrm
  rw [← ENNReal.toReal_add hf.1.eLpNorm_ne_top hg.1.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.1.eLpNorm_ne_top, hg.1.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

private theorem Bd.mul {c Z : ℝ} {f φ : E d → ℝ} (hf : Bd Ω c f) (hφ : Continuous φ)
    (hZ : ∀ x, |φ x| ≤ Z) (hZ0 : 0 ≤ Z) : Bd Ω (Z * c) (fun x => φ x * f x) := by
  have hb : ∀ᵐ x ∂(volume.restrict Ω), ‖φ x * f x‖ ≤ Z * ‖f x‖ := ae_of_all _ fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hZ x) (norm_nonneg _)
  have hm : AEStronglyMeasurable (fun x => φ x * f x) (volume.restrict Ω) :=
    hφ.aestronglyMeasurable.mul hf.1.aestronglyMeasurable
  refine ⟨hf.1.of_le_mul hm hb, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.2 hZ0)
  unfold nrm
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hb 2
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.1.eLpNorm_ne_top)
    h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hZ0]

private theorem Bd.neg {c : ℝ} {f : E d → ℝ} (hf : Bd Ω c f) : Bd Ω c (fun x => -f x) := by
  refine ⟨hf.1.neg, ?_⟩
  have h : nrm Ω (fun x => -f x) = nrm Ω f := by
    unfold nrm; exact congrArg _ (eLpNorm_neg f 2 _)
  rw [h]; exact hf.2

private theorem Bd.sum {n : ℕ} {c : ℝ} {f : Fin n → E d → ℝ} (hf : ∀ i, Bd Ω c (f i)) :
    Bd Ω (n * c) (fun x => ∑ i, f i x) := by
  induction n with
  | zero =>
    have : (fun x : E d => ∑ i : Fin 0, f i x) = 0 := by ext x; simp
    rw [this]
    exact ⟨MemLp.zero, by simp [nrm]⟩
  | succ n ih =>
    have h := (hf 0).add (ih fun i => hf i.succ)
    simp only [Fin.sum_univ_succ]
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    push_cast; ring

private theorem Bd.sumι {ι : Type*} {s : Finset ι} {c : ι → ℝ} {f : ι → E d → ℝ}
    (hf : ∀ i ∈ s, Bd Ω (c i) (f i)) : Bd Ω (∑ i ∈ s, c i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MemLp.zero, by simp [nrm]⟩
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

private theorem iMul {f g : E d → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) : Integrable (fun x => f x * g x) (volume.restrict Ω) :=
  hf.integrable_mul hg

private theorem p_smooth {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem p_compact {f : E d → ℝ} (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialDeriv i f) := hf.fderiv_apply ℝ _

private theorem p_mul {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d)
    (x : E d) : partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h1 := (hf.differentiable (by simp) x).hasFDerivAt
  have h2 := (hg.differentiable (by simp) x).hasFDerivAt
  unfold partialDeriv
  rw [(h1.fun_mul h2).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem c1_memLp {f : E d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 (volume.restrict Ω) := (hf.memLp_of_hasCompactSupport hc).restrict _

private theorem p_cont {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem cut_test {ζ η : E d → ℝ} (hζ : IsTestFunctionOn U ζ) (hη : TestC1 V η) :
    TestC1 (V ∩ U) (fun x => ζ x * η x) := by
  refine ⟨(hζ.1.of_le (by simp)).mul hη.1, hζ.2.1.mul_right, fun x hx => ?_⟩
  exact ⟨hη.2.2 (closure_mono (Function.support_mul_subset_right _ _) hx),
    hζ.2.2 (closure_mono (Function.support_mul_subset_left _ _) hx)⟩

private theorem cut_isH1 {ζ f : E d → ℝ} {Df : Fin d → E d → ℝ} (hζ : IsTestFunctionOn U ζ)
    (hf : IsH1 Ω f Df) (hb : ∃ Z, 0 ≤ Z ∧ (∀ x, |ζ x| ≤ Z) ∧ ∀ i x, |partialDeriv i ζ x| ≤ Z) :
    IsH1 Ω (fun x => ζ x * f x) (fun i x => partialDeriv i ζ x * f x + ζ x * Df i x) := by
  obtain ⟨Z, hZ0, hZ, hZ'⟩ := hb
  have hf0 : Bd Ω (nrm Ω f) f := ⟨hf.1, le_rfl⟩
  have hD i : Bd Ω (nrm Ω (Df i)) (Df i) := ⟨(hf.2 i).1, le_rfl⟩
  have hpc i := (p_smooth hζ.1 i).continuous
  refine ⟨(hf0.mul hζ.1.continuous hZ hZ0).1, fun i => ⟨((hf0.mul (hpc i) (hZ' i) hZ0).add
    ((hD i).mul hζ.1.continuous hZ hZ0)).1, fun φ hφ => ?_⟩⟩
  have ht : IsTestFunctionOn Ω (fun x => ζ x * φ x) :=
    ⟨hζ.1.mul hφ.1, hφ.2.1.mul_left,
      (closure_mono (Function.support_mul_subset_right _ _)).trans hφ.2.2⟩
  have h1 := (hf.2 i).2 _ ht
  have hφ2 : MemLp φ 2 (volume.restrict Ω) := c1_memLp hφ.1.continuous hφ.2.1
  have hφD : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    c1_memLp (p_smooth hφ.1 i).continuous (p_compact hφ.2.1 i)
  have i1 : Integrable (fun x => ζ x * f x * partialDeriv i φ x) (volume.restrict Ω) :=
    (hf0.mul hζ.1.continuous hZ hZ0).1.integrable_mul hφD
  have i2 : Integrable (fun x => partialDeriv i ζ x * f x * φ x) (volume.restrict Ω) :=
    (hf0.mul (hpc i) (hZ' i) hZ0).1.integrable_mul hφ2
  have i3 : Integrable (fun x => ζ x * Df i x * φ x) (volume.restrict Ω) :=
    ((hD i).mul hζ.1.continuous hZ hZ0).1.integrable_mul hφ2
  have e1 : ∫ x in Ω, f x * partialDeriv i (fun y => ζ y * φ y) x =
      (∫ x in Ω, ζ x * f x * partialDeriv i φ x) + ∫ x in Ω, partialDeriv i ζ x * f x * φ x := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [p_mul (hζ.1.of_le (by simp)) (hφ.1.of_le (by simp))]
    ring
  have e2 : ∫ x in Ω, (partialDeriv i ζ x * f x + ζ x * Df i x) * φ x =
      (∫ x in Ω, partialDeriv i ζ x * f x * φ x) + ∫ x in Ω, ζ x * Df i x * φ x := by
    rw [← integral_add i2 i3]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e3 : ∫ x in Ω, Df i x * (ζ x * φ x) = ∫ x in Ω, ζ x * Df i x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e1, e3] at h1
  rw [e2]
  linarith

private theorem isH1_add {f g : E d → ℝ} {Df Dg : Fin d → E d → ℝ} (hf : IsH1 Ω f Df)
    (hg : IsH1 Ω g Dg) : IsH1 Ω (fun x => f x + g x) (fun i x => Df i x + Dg i x) := by
  refine ⟨hf.1.add hg.1, fun i => ⟨(hf.2 i).1.add (hg.2 i).1, fun φ hφ => ?_⟩⟩
  have hφ2 : MemLp φ 2 (volume.restrict Ω) := c1_memLp hφ.1.continuous hφ.2.1
  have hφD : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    c1_memLp (p_smooth hφ.1 i).continuous (p_compact hφ.2.1 i)
  simp only [add_mul]
  rw [integral_add (iMul hf.1 hφD) (iMul hg.1 hφD),
    integral_add (iMul (hf.2 i).1 hφ2) (iMul (hg.2 i).1 hφ2),
    (hf.2 i).2 φ hφ, (hg.2 i).2 φ hφ]
  ring

private theorem isH1_smul {f : E d → ℝ} {Df : Fin d → E d → ℝ} (c : ℝ) (hf : IsH1 Ω f Df) :
    IsH1 Ω (fun x => c * f x) (fun i x => c * Df i x) := by
  refine ⟨hf.1.const_mul c, fun i => ⟨(hf.2 i).1.const_mul c, fun φ hφ => ?_⟩⟩
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, (hf.2 i).2 φ hφ]
  ring

private theorem isH1_zero : IsH1 Ω (fun _ : E d => (0 : ℝ)) (fun _ _ => 0) :=
  ⟨MemLp.zero, fun _ => ⟨MemLp.zero, fun φ _ => by simp⟩⟩

private theorem isH1_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ}
    {Df : ι → Fin d → E d → ℝ} (hf : ∀ l ∈ s, IsH1 Ω (f l) (Df l)) :
    IsH1 Ω (fun x => ∑ l ∈ s, f l x) (fun i x => ∑ l ∈ s, Df l i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isH1_zero
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact isH1_add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

private theorem isH1_congr {f g : E d → ℝ} {Df : Fin d → E d → ℝ} (hf : IsH1 Ω f Df)
    (h : f =ᵐ[volume.restrict Ω] g) : IsH1 Ω g Df := by
  refine ⟨(memLp_congr_ae h).1 hf.1, fun i => ⟨(hf.2 i).1, fun φ hφ => ?_⟩⟩
  rw [← (hf.2 i).2 φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private theorem cut_class {ζ f : E d → ℝ} {Df : Fin d → E d → ℝ} (hζ : IsTestFunctionOn U ζ)
    (hf : IsH1c V Ω f Df) (hb : ∃ Z, 0 ≤ Z ∧ (∀ x, |ζ x| ≤ Z) ∧ ∀ i x, |partialDeriv i ζ x| ≤ Z) :
    IsH1c (V ∩ U) Ω (fun x => ζ x * f x)
      (fun i x => partialDeriv i ζ x * f x + ζ x * Df i x) := by
  obtain ⟨Z, hZ0, hZ, hZ'⟩ := hb
  have hf0 : Bd Ω (nrm Ω f) f := ⟨hf.1, le_rfl⟩
  have hD i : Bd Ω (nrm Ω (Df i)) (Df i) := ⟨hf.2.1 i, le_rfl⟩
  have hpc i := (p_smooth hζ.1 i).continuous
  obtain ⟨η, hη, h0, h1⟩ := hf.2.2
  have hη2 n : MemLp (η n) 2 (volume.restrict Ω) := c1_memLp (hη n).1.continuous (hη n).2.1
  have hηD n i : MemLp (partialDeriv i (η n)) 2 (volume.restrict Ω) :=
    c1_memLp (p_cont (hη n).1 i) (p_compact (hη n).2.1 i)
  -- multiplication by a bounded function is continuous
  have key {φ : E d → ℝ} (hφ : Continuous φ) (hφZ : ∀ x, |φ x| ≤ Z) {u : ℕ → E d → ℝ}
      {v : E d → ℝ} (hu : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
      (hv : MemLp v 2 (volume.restrict Ω))
      (h : Tendsto (fun n => eLpNorm (u n - v) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (fun x => φ x * (u n - v) x) 2 (volume.restrict Ω)) atTop
        (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Z) h (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x => φ x * (u n - v) x)
      (hφ.aestronglyMeasurable.mul ((hu n).sub hv).aestronglyMeasurable) (ae_of_all _ fun x => ?_) 2
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφZ x) (norm_nonneg _)
  refine ⟨(hf0.mul hζ.1.continuous hZ hZ0).1, fun i => ((hf0.mul (hpc i) (hZ' i) hZ0).add
    ((hD i).mul hζ.1.continuous hZ hZ0)).1, fun n x => ζ x * η n x,
    fun n => cut_test hζ (hη n), ?_, fun i => ?_⟩
  · refine (key hζ.1.continuous hZ hη2 hf.1 h0).congr fun n => ?_
    congr 1
    ext x
    simp only [Pi.sub_apply]
    ring
  · have h2 := (key (hpc i) (hZ' i) hη2 hf.1 h0).add
      (key hζ.1.continuous hZ (fun n => hηD n i) (hf.2.1 i) (h1 i))
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le (by norm_num))
    congr 1
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, p_mul (hζ.1.of_le (by simp)) (hη n).1]
    ring

private theorem exists_Z {ζ : E d → ℝ} (hζ : IsTestFunctionOn U ζ) : ∃ Z, 0 ≤ Z ∧
    (∀ x, |ζ x| ≤ Z) ∧ (∀ i x, |partialDeriv i ζ x| ≤ Z) ∧
    ∀ i j x, |partialDeriv i (partialDeriv j ζ) x| ≤ Z := by
  have hb {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
    exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
  obtain ⟨C₀, h₀, h₀'⟩ := hb hζ.1 hζ.2.1
  choose C₁ h₁ h₁' using fun i => hb (p_smooth hζ.1 i) (p_compact hζ.2.1 i)
  choose C₂ h₂ h₂' using fun i j => hb (p_smooth (p_smooth hζ.1 j) i)
    (p_compact (p_compact hζ.2.1 j) i)
  have s1 : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ => h₁ i
  have s2 : 0 ≤ ∑ i, ∑ j, C₂ i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h₂ i j
  refine ⟨C₀ + ∑ i, C₁ i + ∑ i, ∑ j, C₂ i j, by positivity, fun x => ?_, fun i x => ?_,
    fun i j x => ?_⟩
  · linarith [h₀' x]
  · linarith [h₁' i x, Finset.single_le_sum (fun i _ => h₁ i) (Finset.mem_univ i)]
  · have e1 := Finset.single_le_sum (fun j _ => h₂ i j) (Finset.mem_univ j)
    have e2 := Finset.single_le_sum (f := fun i => ∑ j, C₂ i j)
      (fun i _ => Finset.sum_nonneg fun j _ => h₂ i j) (Finset.mem_univ i)
    linarith [h₂' i j x]

/-- The size of the data of the elliptic system. -/
private noncomputable def tot {m : ℕ} (Ω : Set (E d)) (w : Fin m → E d → ℝ)
    (Dw : Fin m → Fin d → E d → ℝ) (g : Fin m → E d → ℝ) (G : Fin m → Fin d → E d → ℝ)
    (DG : Fin m → Fin d → Fin d → E d → ℝ) : ℝ :=
  ∑ α, nrm Ω (g α) + ∑ α, ∑ i, nrm Ω (G α i) + ∑ α, ∑ i, ∑ j, nrm Ω (DG α i j) +
    ∑ α, nrm Ω (w α) + ∑ α, ∑ i, nrm Ω (Dw α i)

private theorem nrm_nonneg (f : E d → ℝ) : 0 ≤ nrm Ω f := ENNReal.toReal_nonneg

/-- The equation for the product with a cut-off function. -/
private theorem cut_data {ζ : E d → ℝ} (hΩ : IsOpen Ω) (hζ : IsTestFunctionOn U ζ) {m : ℕ}
    (a : Fin m → Fin m → Fin d → Fin d → ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ) (g : Fin m → E d → ℝ)
      (G : Fin m → Fin d → E d → ℝ) (DG : Fin m → Fin d → Fin d → E d → ℝ),
      (∀ α, IsH1c V Ω (w α) (Dw α)) → (∀ α, MemLp (g α) 2 (volume.restrict Ω)) →
      (∀ α i, IsH1 Ω (G α i) (DG α i)) →
      (∀ η : Fin m → E d → ℝ, (∀ α, TestC1 V (η α)) →
        ∫ x in Ω, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * Dw β j x * partialDeriv i (η α) x =
          ∫ x in Ω, (∑ α, g α x * η α x + ∑ α, ∑ i, G α i x * partialDeriv i (η α) x)) →
      ∃ (g' : Fin m → E d → ℝ) (G' : Fin m → Fin d → E d → ℝ)
        (DG' : Fin m → Fin d → Fin d → E d → ℝ),
        (∀ α, MemLp (g' α) 2 (volume.restrict Ω)) ∧ (∀ α i, IsH1 Ω (G' α i) (DG' α i)) ∧
        (∀ η : Fin m → E d → ℝ, (∀ α, TestC1 V (η α)) →
          ∫ x in Ω, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j *
              (partialDeriv j ζ x * w β x + ζ x * Dw β j x) * partialDeriv i (η α) x =
            ∫ x in Ω, (∑ α, g' α x * η α x + ∑ α, ∑ i, G' α i x * partialDeriv i (η α) x)) ∧
        tot Ω (fun α x => ζ x * w α x)
          (fun α j x => partialDeriv j ζ x * w α x + ζ x * Dw α j x) g' G' DG' ≤
            K * tot Ω w Dw g G DG := by
  obtain ⟨Z, hZ0, hZ, hZ', hZ''⟩ := exists_Z hζ
  obtain ⟨A, hA0, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ α β i j, |a α β i j| ≤ A := by
    refine ⟨∑ α, ∑ β, ∑ i, ∑ j, |a α β i j|, by positivity, fun α β i j => ?_⟩
    refine (Finset.single_le_sum (f := fun j => |a α β i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ?_
    refine (Finset.single_le_sum (f := fun i => ∑ j, |a α β i j|) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans ?_
    refine (Finset.single_le_sum (f := fun β => ∑ i, ∑ j, |a α β i j|) (fun _ _ => by positivity)
      (Finset.mem_univ β)).trans ?_
    exact Finset.single_le_sum (f := fun α => ∑ β, ∑ i, ∑ j, |a α β i j|)
      (fun _ _ => by positivity) (Finset.mem_univ α)
  let cg : ℝ := Z + d * Z + m * (d * (d * (A * Z)))
  let cG : ℝ := Z + m * (d * (A * Z))
  let cDG : ℝ := (Z + Z) + m * (d * (A * Z + A * Z))
  refine ⟨m * cg + m * (d * cG) + m * (d * (d * cDG)) + m * Z + m * (d * (Z + Z)),
    by positivity, fun w Dw g G DG hw hg hG heq => ?_⟩
  set S := tot Ω w Dw g G DG with hS
  have n1 := fun f : E d → ℝ => nrm_nonneg (Ω := Ω) f
  -- every norm is at most `S`
  have s1 α : nrm Ω (g α) ≤ ∑ α, nrm Ω (g α) :=
    Finset.single_le_sum (f := fun α => nrm Ω (g α)) (fun _ _ => n1 _) (Finset.mem_univ α)
  have s2 α i : nrm Ω (G α i) ≤ ∑ α, ∑ i, nrm Ω (G α i) :=
    (Finset.single_le_sum (f := fun i => nrm Ω (G α i)) (fun _ _ => n1 _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun α => ∑ i, nrm Ω (G α i))
        (fun _ _ => Finset.sum_nonneg fun _ _ => n1 _) (Finset.mem_univ α))
  have s3 α i j : nrm Ω (DG α i j) ≤ ∑ α, ∑ i, ∑ j, nrm Ω (DG α i j) :=
    (Finset.single_le_sum (f := fun j => nrm Ω (DG α i j)) (fun _ _ => n1 _)
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun i => ∑ j, nrm Ω (DG α i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => n1 _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun α => ∑ i, ∑ j, nrm Ω (DG α i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n1 _)
        (Finset.mem_univ α)))
  have s4 α : nrm Ω (w α) ≤ ∑ α, nrm Ω (w α) :=
    Finset.single_le_sum (f := fun α => nrm Ω (w α)) (fun _ _ => n1 _) (Finset.mem_univ α)
  have s5 α i : nrm Ω (Dw α i) ≤ ∑ α, ∑ i, nrm Ω (Dw α i) :=
    (Finset.single_le_sum (f := fun i => nrm Ω (Dw α i)) (fun _ _ => n1 _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun α => ∑ i, nrm Ω (Dw α i))
        (fun _ _ => Finset.sum_nonneg fun _ _ => n1 _) (Finset.mem_univ α))
  have p1 : 0 ≤ ∑ α, nrm Ω (g α) := Finset.sum_nonneg fun _ _ => n1 _
  have p2 : 0 ≤ ∑ α, ∑ i, nrm Ω (G α i) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => n1 _
  have p3 : 0 ≤ ∑ α, ∑ i, ∑ j, nrm Ω (DG α i j) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n1 _
  have p4 : 0 ≤ ∑ α, nrm Ω (w α) := Finset.sum_nonneg fun _ _ => n1 _
  have p5 : 0 ≤ ∑ α, ∑ i, nrm Ω (Dw α i) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => n1 _
  have hSe : S = ∑ α, nrm Ω (g α) + ∑ α, ∑ i, nrm Ω (G α i) + ∑ α, ∑ i, ∑ j, nrm Ω (DG α i j) +
    ∑ α, nrm Ω (w α) + ∑ α, ∑ i, nrm Ω (Dw α i) := rfl
  have hS0 : 0 ≤ S := by rw [hSe]; positivity
  have bg α : Bd Ω S (g α) := ⟨hg α, by linarith [s1 α]⟩
  have bG α i : Bd Ω S (G α i) := ⟨(hG α i).1, by linarith [s2 α i]⟩
  have bDG α i j : Bd Ω S (DG α i j) := ⟨((hG α i).2 j).1, by linarith [s3 α i j]⟩
  have bw α : Bd Ω S (w α) := ⟨(hw α).1, by linarith [s4 α]⟩
  have bDw α i : Bd Ω S (Dw α i) := ⟨(hw α).2.1 i, by linarith [s5 α i]⟩
  have cζ := hζ.1.continuous
  have cζ' i := (p_smooth hζ.1 i).continuous
  have cζ'' i j := (p_smooth (p_smooth hζ.1 j) i).continuous
  have hbZ : ∃ Z, 0 ≤ Z ∧ (∀ x, |ζ x| ≤ Z) ∧ ∀ i x, |partialDeriv i ζ x| ≤ Z := ⟨Z, hZ0, hZ, hZ'⟩
  have hAZ : 0 ≤ A * Z := mul_nonneg hA0 hZ0
  have az α β i j k x : |a α β i j * partialDeriv k ζ x| ≤ A * Z := by
    rw [abs_mul]; exact mul_le_mul (hA _ _ _ _) (hZ' _ _) (abs_nonneg _) hA0
  have az' α β i j k l x : |a α β i j * partialDeriv k (partialDeriv l ζ) x| ≤ A * Z := by
    rw [abs_mul]; exact mul_le_mul (hA _ _ _ _) (hZ'' _ _ _) (abs_nonneg _) hA0
  let g' (α : Fin m) (x : E d) : ℝ := ζ x * g α x + ∑ i, partialDeriv i ζ x * G α i x +
    -(∑ β, ∑ i, ∑ j, a α β i j * partialDeriv i ζ x * Dw β j x)
  let G' (α : Fin m) (i : Fin d) (x : E d) : ℝ := ζ x * G α i x +
    ∑ β, ∑ j, a α β i j * partialDeriv j ζ x * w β x
  let DG' (α : Fin m) (i k : Fin d) (x : E d) : ℝ :=
    (partialDeriv k ζ x * G α i x + ζ x * DG α i k x) +
      ∑ β, ∑ j, (a α β i j * partialDeriv k (partialDeriv j ζ) x * w β x +
        a α β i j * partialDeriv j ζ x * Dw β k x)
  have bg' α : Bd Ω (cg * S) (g' α) := by
    have h := (((bg α).mul cζ hZ hZ0).add (Bd.sum fun i => (bG α i).mul (cζ' i) (hZ' i) hZ0)).add
      (Bd.neg (Bd.sum fun β => Bd.sum fun i => Bd.sum fun j =>
        (bDw β j).mul (continuous_const.mul (cζ' i)) (az α β i j i) hAZ))
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    simp only [cg]; ring
  have bG' α i : Bd Ω (cG * S) (G' α i) := by
    have h := ((bG α i).mul cζ hZ hZ0).add (Bd.sum fun β => Bd.sum fun j =>
      (bw β).mul (continuous_const.mul (cζ' j)) (az α β i j j) hAZ)
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    simp only [cG]; ring
  have bDG' α i k : Bd Ω (cDG * S) (DG' α i k) := by
    have h := (((bG α i).mul (cζ' k) (hZ' k) hZ0).add ((bDG α i k).mul cζ hZ hZ0)).add
      (Bd.sum fun β => Bd.sum fun j =>
        ((bw β).mul (continuous_const.mul (cζ'' k j)) (az' α β i j k j) hAZ).add
          ((bDw β k).mul (continuous_const.mul (cζ' j)) (az α β i j j) hAZ))
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    simp only [cDG]; ring
  have bw' α : Bd Ω (Z * S) (fun x => ζ x * w α x) := (bw α).mul cζ hZ hZ0
  have bDw' α j : Bd Ω ((Z + Z) * S) (fun x => partialDeriv j ζ x * w α x + ζ x * Dw α j x) := by
    have h := ((bw α).mul (cζ' j) (hZ' j) hZ0).add ((bDw α j).mul cζ hZ hZ0)
    exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩
  refine ⟨g', G', DG', fun α => (bg' α).1, fun α i => ?_, fun η hη => ?_, ?_⟩
  · -- the flux is in `H¹`
    have hpt j : IsTestFunctionOn U (partialDeriv j ζ) :=
      ⟨p_smooth hζ.1 j, p_compact hζ.2.1 j, (tsupport_fderiv_apply_subset ℝ _).trans hζ.2.2⟩
    have h1 := cut_isH1 hζ (hG α i) hbZ
    have h2 : IsH1 Ω (fun x => ∑ β, ∑ j, a α β i j * (partialDeriv j ζ x * w β x))
        (fun k x => ∑ β, ∑ j, a α β i j * (partialDeriv k (partialDeriv j ζ) x * w β x +
          partialDeriv j ζ x * Dw β k x)) :=
      isH1_sum _ fun β _ => isH1_sum _ fun j _ => isH1_smul _
        (cut_isH1 (hpt j) ((hw β).isH1 hΩ) ⟨Z, hZ0, hZ' j, fun i x => hZ'' i j x⟩)
    have h3 := isH1_add h1 h2
    have e1 : G' α i = fun x => ζ x * G α i x +
        ∑ β, ∑ j, a α β i j * (partialDeriv j ζ x * w β x) := by
      ext x; simp only [G', mul_assoc]
    have e2 : DG' α i = fun k x => (partialDeriv k ζ x * G α i x + ζ x * DG α i k x) +
        ∑ β, ∑ j, a α β i j * (partialDeriv k (partialDeriv j ζ) x * w β x +
          partialDeriv j ζ x * Dw β k x) := by
      ext k x; simp only [DG', mul_assoc, mul_add]
    rw [e1, e2]
    exact h3
  · -- the equation
    have hη2 α : MemLp (η α) 2 (volume.restrict Ω) := c1_memLp (hη α).1.continuous (hη α).2.1
    have hηD α i : MemLp (partialDeriv i (η α)) 2 (volume.restrict Ω) :=
      c1_memLp (p_cont (hη α).1 i) (p_compact (hη α).2.1 i)
    have ht α := cut_test (V := V) hζ (hη α)
    have ht' α : TestC1 V (fun x => ζ x * η α x) :=
      ⟨(ht α).1, (ht α).2.1, (ht α).2.2.trans inter_subset_left⟩
    have ht2 α : MemLp (fun x => ζ x * η α x) 2 (volume.restrict Ω) :=
      c1_memLp (ht α).1.continuous (ht α).2.1
    have htD α i : MemLp (partialDeriv i (fun x => ζ x * η α x)) 2 (volume.restrict Ω) :=
      c1_memLp (p_cont (ht α).1 i) (p_compact (ht α).2.1 i)
    have h0 := heq _ ht'
    have iL : Integrable (fun x => ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * Dw β j x *
        partialDeriv i (fun x => ζ x * η α x) x) (volume.restrict Ω) :=
      integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          ((bDw β j).1.const_mul _).integrable_mul (htD α i)
    have iR : Integrable (fun x => ∑ α, g α x * (ζ x * η α x) + ∑ α, ∑ i, G α i x *
        partialDeriv i (fun x => ζ x * η α x) x) (volume.restrict Ω) :=
      (integrable_finsetSum _ fun α _ => (bg α).1.integrable_mul (ht2 α)).add
        (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
          (bG α i).1.integrable_mul (htD α i))
    have iR' : Integrable (fun x => ∑ α, g' α x * η α x + ∑ α, ∑ i, G' α i x *
        partialDeriv i (η α) x) (volume.restrict Ω) :=
      (integrable_finsetSum _ fun α _ => (bg' α).1.integrable_mul (hη2 α)).add
        (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
          (bG' α i).1.integrable_mul (hηD α i))
    have hpt x : ∑ α, ∑ β, ∑ i, ∑ j, a α β i j *
        (partialDeriv j ζ x * w β x + ζ x * Dw β j x) * partialDeriv i (η α) x =
        ((∑ α, ∑ β, ∑ i, ∑ j, a α β i j * Dw β j x * partialDeriv i (fun x => ζ x * η α x) x) -
          (∑ α, g α x * (ζ x * η α x) + ∑ α, ∑ i, G α i x *
            partialDeriv i (fun x => ζ x * η α x) x)) +
        (∑ α, g' α x * η α x + ∑ α, ∑ i, G' α i x * partialDeriv i (η α) x) := by
      simp only [p_mul (hζ.1.of_le (by simp)) (hη _).1, g', G']
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have c1 : ∑ i, (ζ x * G α i x + ∑ β, ∑ j, a α β i j * partialDeriv j ζ x * w β x) *
          partialDeriv i (η α) x = ∑ i, ζ x * G α i x * partialDeriv i (η α) x +
            ∑ β, ∑ i, ∑ j, a α β i j * partialDeriv j ζ x * w β x * partialDeriv i (η α) x := by
        rw [Finset.sum_comm (s := Finset.univ (α := Fin m)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun β _ => by rw [Finset.sum_mul]
      have c2 : (ζ x * g α x + ∑ i, partialDeriv i ζ x * G α i x +
          -(∑ β, ∑ i, ∑ j, a α β i j * partialDeriv i ζ x * Dw β j x)) * η α x =
          ζ x * g α x * η α x + ∑ i, partialDeriv i ζ x * G α i x * η α x -
            ∑ β, ∑ i, ∑ j, a α β i j * partialDeriv i ζ x * Dw β j x * η α x := by
        simp only [add_mul, neg_mul, Finset.sum_mul, sub_eq_add_neg]
      rw [c1, c2]
      have c3 : ∑ i, G α i x * (partialDeriv i ζ x * η α x + ζ x * partialDeriv i (η α) x) =
          ∑ i, partialDeriv i ζ x * G α i x * η α x +
            ∑ i, ζ x * G α i x * partialDeriv i (η α) x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have c4 : ∑ β, ∑ i, ∑ j, a α β i j * Dw β j x *
          (partialDeriv i ζ x * η α x + ζ x * partialDeriv i (η α) x) =
          ∑ β, ∑ i, ∑ j, a α β i j * partialDeriv i ζ x * Dw β j x * η α x +
            ∑ β, ∑ i, ∑ j, a α β i j * (ζ x * Dw β j x) * partialDeriv i (η α) x := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      have c5 : ∑ β, ∑ i, ∑ j, a α β i j * (partialDeriv j ζ x * w β x + ζ x * Dw β j x) *
          partialDeriv i (η α) x =
          ∑ β, ∑ i, ∑ j, a α β i j * partialDeriv j ζ x * w β x * partialDeriv i (η α) x +
            ∑ β, ∑ i, ∑ j, a α β i j * (ζ x * Dw β j x) * partialDeriv i (η α) x := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [c3, c4, c5]
      ring
    rw [integral_congr_ae (ae_of_all _ hpt)]
    have e := integral_add (iL.sub iR) iR'
    simp only [Pi.sub_apply] at e
    rw [e, integral_sub iL iR, h0, sub_self, zero_add]
  · -- the bound
    have q1 : ∑ α, nrm Ω (g' α) ≤ m * (cg * S) := by
      refine (Finset.sum_le_sum fun α _ => (bg' α).2).trans (le_of_eq ?_)
      simp
    have q2 : ∑ α, ∑ i, nrm Ω (G' α i) ≤ m * (d * (cG * S)) := by
      refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ =>
        (bG' α i).2).trans (le_of_eq ?_)
      simp
    have q3 : ∑ α, ∑ i, ∑ j, nrm Ω (DG' α i j) ≤ m * (d * (d * (cDG * S))) := by
      refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => (bDG' α i j).2).trans (le_of_eq ?_)
      simp
    have q4 : ∑ α, nrm Ω (fun x => ζ x * w α x) ≤ m * (Z * S) := by
      refine (Finset.sum_le_sum fun α _ => (bw' α).2).trans (le_of_eq ?_)
      simp
    have q5 : ∑ α, ∑ j, nrm Ω (fun x => partialDeriv j ζ x * w α x + ζ x * Dw α j x) ≤
        m * (d * ((Z + Z) * S)) := by
      refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ =>
        (bDw' α i).2).trans (le_of_eq ?_)
      simp
    unfold tot
    refine (add_le_add (add_le_add (add_le_add (add_le_add q1 q2) q3) q4) q5).trans (le_of_eq ?_)
    ring

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Reg

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}
open Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Reg

/-- `H²` regularity up to the boundary on a `C²` domain. -/
private theorem reg_H2 (D : C2Domain d) (hd : 0 < d) {m : ℕ} (a : Fin m → Fin m → Fin d → Fin d → ℝ)
    (V : Set (E d)) (hV : V = univ ∨ V = D.carrier) {θ C₀ : ℝ} (hθ : 0 < θ)
    (hG : ∀ η : Fin m → E d → ℝ, (∀ α, TestC1 V (η α)) →
      θ * ∑ α, ∑ i, ∫ x in D.carrier, partialDeriv i (η α) x ^ 2 ≤
        (∫ x in D.carrier, ∑ α, ∑ β, ∑ i, ∑ j,
          a α β i j * partialDeriv j (η β) x * partialDeriv i (η α) x) +
          C₀ * ∑ α, ∫ x in D.carrier, η α x ^ 2)
    (hLH : ∀ (ξ : Fin m → ℝ) (n : Fin d → ℝ), θ * (∑ α, ξ α ^ 2) * (∑ i, n i ^ 2) ≤
      ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * ξ α * ξ β * n i * n j) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : Fin m → E d → ℝ) (Dw : Fin m → Fin d → E d → ℝ) (g : Fin m → E d → ℝ)
      (G : Fin m → Fin d → E d → ℝ) (DG : Fin m → Fin d → Fin d → E d → ℝ),
      (∀ α, IsH1c V D.carrier (w α) (Dw α)) →
      (∀ α, MemLp (g α) 2 (volume.restrict D.carrier)) →
      (∀ α i, IsH1 D.carrier (G α i) (DG α i)) →
      (∀ η : Fin m → E d → ℝ, (∀ α, TestC1 V (η α)) →
        ∫ x in D.carrier, ∑ α, ∑ β, ∑ i, ∑ j, a α β i j * Dw β j x * partialDeriv i (η α) x =
          ∫ x in D.carrier, (∑ α, g α x * η α x +
            ∑ α, ∑ i, G α i x * partialDeriv i (η α) x)) →
      ∃ D2w : Fin m → Fin d → Fin d → E d → ℝ,
        (∀ α i, IsH1 D.carrier (Dw α i) (D2w α i)) ∧
        ∀ α i j, nrm D.carrier (D2w α i j) ≤ C * (∑ α, nrm D.carrier (g α) +
          ∑ α, ∑ i, nrm D.carrier (G α i) +
          ∑ α, ∑ i, ∑ j, nrm D.carrier (DG α i j) + ∑ α, nrm D.carrier (w α) +
          ∑ α, ∑ i, nrm D.carrier (Dw α i)) := by
  classical
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  choose! U hUo hxU C hC0 hC using fun x (hx : x ∈ closure D.carrier) =>
    reg_local D hd a V hV hθ hG hLH hx
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : closure D.carrier => U x)
    (fun x => hUo x x.2) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU x hx⟩)
  obtain ⟨φ, -, hφU, hφ1⟩ := testFunction_partitionOfUnity
    hK (U := fun x : t => ⟨U x.1, hUo x.1 x.1.2⟩) (fun x hx => by
      obtain ⟨y, hy⟩ := mem_iUnion.1 (ht hx)
      obtain ⟨hy, hx'⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hx'⟩)
  have hζ (l : t) : IsTestFunctionOn (U l.1) (φ l) :=
    ⟨(φ l).contDiff, (φ l).hasCompactSupport, hφU l⟩
  choose K hK0 hKb using fun l : t => cut_data (V := V) D.isOpen (hζ l) a
  refine ⟨∑ l : t, C l.1 * K l, Finset.sum_nonneg fun l _ => mul_nonneg (hC0 _ l.1.2) (hK0 l),
    fun w Dw g G DG hw hg hG' heq => ?_⟩
  have hloc (l : t) : ∃ D2 : Fin m → Fin d → Fin d → E d → ℝ,
      (∀ α i, IsH1 D.carrier (fun x => partialDeriv i (φ l) x * w α x + φ l x * Dw α i x)
        (D2 α i)) ∧ ∀ α i j, Bd D.carrier (C l.1 * K l * tot D.carrier w Dw g G DG)
          (D2 α i j) := by
    obtain ⟨g', G', DG', h1, h2, h3, h4⟩ := hKb l w Dw g G DG hw hg hG' heq
    obtain ⟨Z, hZ0, hZ, hZ', -⟩ := exists_Z (hζ l)
    obtain ⟨D2, h5, h6⟩ := hC l.1 l.1.2 (fun α x => φ l x * w α x)
      (fun α j x => partialDeriv j (φ l) x * w α x + φ l x * Dw α j x) g' G' DG'
      (fun α => cut_class (hζ l) (hw α) ⟨Z, hZ0, hZ, hZ'⟩) h1 h2 h3
    refine ⟨D2, h5, fun α i j => ⟨((h5 α i).2 j).1, (h6 α i j).trans ?_⟩⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (hC0 _ l.1.2)
  choose D2 h1 h2 using hloc
  refine ⟨fun α i j x => ∑ l, D2 l α i j x, fun α i => ?_, fun α i j => ?_⟩
  · have h3 := isH1_sum (Ω := D.carrier) Finset.univ fun l (_ : l ∈ Finset.univ) => h1 l α i
    refine isH1_congr h3 ?_
    refine (ae_restrict_iff' D.isOpen.measurableSet).2 (ae_of_all _ fun x hx => ?_)
    have e1 : ∑ l, φ l x = 1 := hφ1 x (subset_closure hx)
    have e2 : ∑ l, partialDeriv i (φ l) x = 0 := by
      have e3 : (fun y => ∑ l, φ l y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [D.isOpen.mem_nhds hx] with y hy using hφ1 y (subset_closure hy)
      have e4 := e3.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_fun_sum fun l _ => (hζ l).1.differentiable (by simp) x] at e4
      have e5 := congrArg (fun L : E d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) e4
      simpa [partialDeriv, _root_.sum_apply] using e5
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, e1, e2, zero_mul, one_mul, zero_add]
  · have h3 := Bd.sumι (Ω := D.carrier) (s := Finset.univ) fun l (_ : l ∈ Finset.univ) => h2 l α i j
    refine h3.2.trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    rfl

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Neum2
variable {d : ℕ}

/-- Pairings with a fixed square integrable function are continuous. -/
private theorem pair_tendsto {Ω : Set (E d)} {f : E d → ℝ} {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hu : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω))
    (h : Tendsto (fun n => eLpNorm (u n - v) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, f x * u n x) atTop (𝓝 (∫ x in Ω, f x * v x)) := by
  have h1 : Tendsto (fun n => nrm Ω f * nrm Ω (u n - v)) atTop (𝓝 0) := by
    have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul (nrm Ω f)
    simpa [nrm] using h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  have i1 : Integrable (fun x => f x * u n x) (volume.restrict Ω) := hf.integrable_mul (hu n)
  have i2 : Integrable (fun x => f x * v x) (volume.restrict Ω) := hf.integrable_mul hv
  rw [← integral_sub i1 i2]
  have e : (fun x => f x * u n x - f x * v x) = fun x => f x * (u n - v) x := by
    ext x; simp only [Pi.sub_apply]; ring
  rw [e]
  exact abs_integral_mul_le hf ((hu n).sub hv)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Neum2

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

/-- `H²` estimate for the Neumann problem. -/
private theorem neumann_H2 (D : C2Domain d) (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v : E d → ℝ) (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ) (g : E d → ℝ),
      IsH1 D.carrier v Dv → (∀ i, IsH1 D.carrier (Dv i) (D2v i)) →
      MemLp g 2 (volume.restrict D.carrier) →
      (∀ η, IsTestFunctionOn univ η → ∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i η x =
        ∫ x in D.carrier, g x * η x) →
      ∀ i j, nrm D.carrier (D2v i j) ≤
        C * (nrm D.carrier g + nrm D.carrier v + ∑ i, nrm D.carrier (Dv i)) := by
  classical
  let a : Fin 1 → Fin 1 → Fin d → Fin d → ℝ := fun _ _ i j => if i = j then 1 else 0
  have ha (p q : Fin d → ℝ) (α β : Fin 1) :
      ∑ i, ∑ j, a α β i j * p j * q i = ∑ i, p i * q i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [a]
  have c1 {η : E d → ℝ} (hη : TestC1 univ η) : MemLp η 2 (volume.restrict D.carrier) :=
    (hη.1.continuous.memLp_of_hasCompactSupport hη.2.1).restrict _
  have c1D {η : E d → ℝ} (hη : TestC1 univ η) (i : Fin d) :
      MemLp (partialDeriv i η) 2 (volume.restrict D.carrier) :=
    (((hη.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hη.2.1.fderiv_apply ℝ _)).restrict _
  obtain ⟨C, hC0, hC⟩ := reg_H2 D hd a univ (Or.inl rfl) (θ := 1) (C₀ := 0) one_pos
    (fun η hη => by
      simp only [ha, Fin.sum_univ_one, one_mul, zero_mul, add_zero]
      rw [← integral_finsetSum _ fun i _ => (c1D (hη 0) i).integrable_sq]
      exact le_of_eq (integral_congr_ae (ae_of_all _ fun x => by simp only [pow_two])))
    (fun ξ n => by
      refine le_of_eq ?_
      simp only [Fin.sum_univ_one, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j, a 0 0 i j * ξ 0 * ξ 0 * n i * n j = ξ 0 * ξ 0 * n i * n i := by simp [a]
      rw [this]; ring)
  refine ⟨C, hC0, fun v Dv D2v g hv hDv hg heq i j => ?_⟩
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := density D hd hv
  obtain ⟨D2, h1, h2⟩ := hC (fun _ => v) (fun _ => Dv) (fun _ => g) (fun _ _ _ => 0)
    (fun _ _ _ _ => 0)
    (fun _ => ⟨hv.1, fun i => (hv.2 i).1, φ, fun n => IsTestFunctionOn.testC1 (hφ n), hφ0, hφ1⟩)
    (fun _ => hg) (fun _ _ => ⟨MemLp.zero, fun _ => ⟨MemLp.zero, fun φ _ => by simp⟩⟩)
    (fun η hη => by
      simp only [ha, Fin.sum_univ_one, zero_mul, Finset.sum_const_zero, add_zero]
      obtain ⟨ψ, hψ, hψ0, hψ1⟩ := testC1_approx isOpen_univ (hη 0)
      have hψ' n := IsTestFunctionOn.testC1 (hψ n)
      have r0 : Tendsto (fun n => eLpNorm (ψ n - η 0) 2 (volume.restrict D.carrier)) atTop
          (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hψ0
        (fun _ => zero_le) fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
      have r1 i : Tendsto (fun n => eLpNorm (partialDeriv i (ψ n) - partialDeriv i (η 0)) 2
          (volume.restrict D.carrier)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hψ1 i)
          (fun _ => zero_le) fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
      have l1 : Tendsto (fun n => ∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i (ψ n) x) atTop
          (𝓝 (∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i (η 0) x)) := by
        have ii {ψ : E d → ℝ} (h : TestC1 univ ψ) (i : Fin d) :
            Integrable (fun x => Dv i x * partialDeriv i ψ x) (volume.restrict D.carrier) :=
          (hv.2 i).1.integrable_mul (c1D h i)
        rw [integral_finsetSum _ fun i _ => ii (hη 0) i]
        refine (tendsto_finsetSum Finset.univ fun i _ => Neum2.pair_tendsto (hv.2 i).1
          (fun n => c1D (hψ' n) i) (c1D (hη 0) i) (r1 i)).congr fun n => ?_
        rw [integral_finsetSum _ fun i _ => ii (hψ' n) i]
      have l2 := Neum2.pair_tendsto hg (fun n => c1 (hψ' n)) (c1 (hη 0)) r0
      exact tendsto_nhds_unique l1 (l2.congr fun n => (heq _ (hψ n)).symm))
  have h3 := weak_unique D.isOpen ((hDv i).2 j).1 ((h1 0 i).2 j).1 ((hDv i).2 j).2
    ((h1 0 i).2 j).2
  have h4 : nrm D.carrier (D2v i j) = nrm D.carrier (D2 0 i j) := by
    unfold nrm; rw [eLpNorm_congr_ae h3]
  rw [h4]
  refine (h2 0 i j).trans (le_of_eq ?_)
  have h0 : nrm D.carrier (fun _ : E d => (0 : ℝ)) = 0 := by
    have : (fun _ : E d => (0 : ℝ)) = 0 := rfl
    rw [this]; simp [nrm]
  simp only [h0, Finset.sum_const_zero, Fin.sum_univ_one, add_zero]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Neum3

/-! Calculus of partial derivatives. -/

private theorem pd_mul {a b : E d → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (i : Fin d)
    (x : E d) : partialDeriv i (fun y => a y * b y) x =
      a x * partialDeriv i b x + partialDeriv i a x * b x := by
  have h1 := (ha.differentiable (by simp) x).hasFDerivAt
  have h2 := (hb.differentiable (by simp) x).hasFDerivAt
  simp only [partialDeriv]
  rw [show (fun y => a y * b y) = a * b from rfl, (h1.mul h2).fderiv]
  simp [mul_comm (b x)]

private theorem pd_sum {ι : Type*} (s : Finset ι) {a : ι → E d → ℝ}
    (ha : ∀ l, ContDiff ℝ 1 (a l)) (i : Fin d) (x : E d) :
    partialDeriv i (fun y => ∑ l ∈ s, a l y) x = ∑ l ∈ s, partialDeriv i (a l) x := by
  simp only [partialDeriv]
  rw [fderiv_fun_sum fun l _ => (ha l).differentiable (by simp) x]
  simp

private theorem pd_cd {a : E d → ℝ} {n m : ℕ∞} (ha : ContDiff ℝ n a) (h : m + 1 ≤ n) (i : Fin d) :
    ContDiff ℝ m (partialDeriv i a) :=
  (ha.fderiv_right (m := m) (by exact_mod_cast h)).clm_apply contDiff_const

private theorem pd_comm {a : E d → ℝ} (ha : ContDiff ℝ 2 a) (i j : Fin d) (x : E d) :
    partialDeriv i (partialDeriv j a) x = partialDeriv j (partialDeriv i a) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have h2 : IsSymmSndFDerivAt ℝ a x := ha.contDiffAt.isSymmSndFDerivAt (by simp)
  have e (k l : Fin d) : partialDeriv k (partialDeriv l a) x =
      fderiv ℝ (fderiv ℝ a) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    have h3 : partialDeriv l a = fun y => fderiv ℝ a y (EuclideanSpace.single l 1) := rfl
    rw [partialDeriv, h3, fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [e, e]
  exact h2 _ _

/-- `C²` test functions in `Ω`. -/
private def Tst (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

private theorem Tst.c1 {Ω : Set (E d)} {φ : E d → ℝ} (h : Tst Ω φ) : TestC1 Ω φ :=
  ⟨h.1.of_le (by norm_num), h.2⟩

private theorem Tst.mul {Ω : Set (E d)} {φ a : E d → ℝ} (h : Tst Ω φ) (ha : ContDiff ℝ 2 a) :
    Tst Ω (fun x => a x * φ x) :=
  ⟨ha.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right (f := a) (g := φ)).trans h.2.2⟩

private theorem TestC1.mul {V : Set (E d)} {φ a : E d → ℝ} (h : TestC1 V φ)
    (ha : ContDiff ℝ 1 a) : TestC1 V (fun x => a x * φ x) :=
  ⟨ha.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right (f := a) (g := φ)).trans h.2.2⟩

/-! Functions on the bounded domain. -/

section dom
variable (D : C2Domain d)

private theorem finite_vol : IsFiniteMeasure (volume.restrict D.carrier) :=
  ⟨by simpa using D.isBounded.measure_lt_top⟩

private theorem cont_bdd {a : E d → ℝ} (ha : Continuous a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ D.carrier, |a x| ≤ K := by
  obtain ⟨K, hK⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun x hx => (hK x (subset_closure hx)).trans (le_max_left _ _)⟩

private theorem ae_dom {p : E d → Prop} (h : ∀ x ∈ D.carrier, p x) :
    ∀ᵐ x ∂(volume.restrict D.carrier), p x :=
  (ae_restrict_iff' D.isOpen.measurableSet).2 (ae_of_all _ h)

private theorem cont_memLp {a : E d → ℝ} (ha : Continuous a) :
    MemLp a 2 (volume.restrict D.carrier) := by
  have := finite_vol D
  obtain ⟨K, -, hK⟩ := cont_bdd D ha
  exact MemLp.of_bound ha.aestronglyMeasurable K (ae_dom D hK)

private theorem memLp_mul {a f : E d → ℝ} (ha : Continuous a)
    (hf : MemLp f 2 (volume.restrict D.carrier)) :
    MemLp (fun x => a x * f x) 2 (volume.restrict D.carrier) := by
  obtain ⟨K, -, hK⟩ := cont_bdd D ha
  refine hf.of_le_mul (c := K) (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact ae_dom D fun x hx => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _)

private theorem nrm_mul {a f : E d → ℝ} {K : ℝ} (ha : Continuous a) (hK0 : 0 ≤ K)
    (hK : ∀ x ∈ D.carrier, |a x| ≤ K) (hf : MemLp f 2 (volume.restrict D.carrier)) :
    nrm D.carrier (fun x => a x * f x) ≤ K * nrm D.carrier f := by
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := K.toNNReal) (p := 2)
    (f := fun x => a x * f x) (g := f) (μ := volume.restrict D.carrier)
    (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_dom D fun x hx => by
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_mul, coe_nnNorm, norm_mul, Real.coe_toNNReal K hK0]
      exact mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _))
  have h2 := ENNReal.toReal_mono (by
    rw [ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) hf.eLpNorm_ne_top) h
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul] at h2
  simpa [nrm, Real.coe_toNNReal K hK0] using h2

private theorem nrm_add {f g : E d → ℝ} (hf : MemLp f 2 (volume.restrict D.carrier))
    (hg : MemLp g 2 (volume.restrict D.carrier)) :
    nrm D.carrier (fun x => f x + g x) ≤ nrm D.carrier f + nrm D.carrier g := by
  have h := eLpNorm_add_le (f := f) (g := g) (μ := volume.restrict D.carrier) (p := 2) (by norm_num)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h2

private theorem int_mul {f g : E d → ℝ} (hf : MemLp f 2 (volume.restrict D.carrier))
    (hg : MemLp g 2 (volume.restrict D.carrier)) :
    Integrable (fun x => f x * g x) (volume.restrict D.carrier) := hf.integrable_mul hg

/-- Product of a `C¹` function with an `H¹` function. -/
private theorem h1_mul {a f : E d → ℝ} {Df : Fin d → E d → ℝ} (ha : ContDiff ℝ 1 a)
    (hf : IsH1 D.carrier f Df) : IsH1 D.carrier (fun x => a x * f x)
      (fun i x => a x * Df i x + partialDeriv i a x * f x) := by
  have hda (i : Fin d) : Continuous (partialDeriv i a) :=
    (pd_cd (n := 1) (m := 0) ha (by simp) i).continuous
  refine ⟨memLp_mul D ha.continuous hf.1, fun i => ⟨(memLp_mul D ha.continuous (hf.2 i).1).add
    (memLp_mul D (hda i) hf.1), fun φ hφ => ?_⟩⟩
  have hφ1 := IsTestFunctionOn.testC1 hφ
  have hdφ : Continuous (partialDeriv i φ) :=
    (pd_cd (n := 1) (m := 0) hφ1.1 (by simp) i).continuous
  have h := weak_testC1 D.isOpen hf.1 (hf.2 i).1 (hf.2 i).2 (TestC1.mul hφ1 ha)
  have e1 : ∫ x in D.carrier, f x * partialDeriv i (fun y => a y * φ y) x =
      (∫ x in D.carrier, a x * f x * partialDeriv i φ x) +
        ∫ x in D.carrier, partialDeriv i a x * f x * φ x := by
    rw [← integral_add (int_mul D (memLp_mul D ha.continuous hf.1) (cont_memLp D hdφ))
      (int_mul D (memLp_mul D (hda i) hf.1) (cont_memLp D hφ1.1.continuous))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [pd_mul ha hφ1.1]
    ring
  have e2 : ∫ x in D.carrier, (a x * Df i x + partialDeriv i a x * f x) * φ x =
      (∫ x in D.carrier, Df i x * (a x * φ x)) +
        ∫ x in D.carrier, partialDeriv i a x * f x * φ x := by
    rw [← integral_add (int_mul D (g := fun x => a x * φ x) (hf.2 i).1
      (cont_memLp D (ha.continuous.mul hφ1.1.continuous)))
      (int_mul D (memLp_mul D (hda i) hf.1) (cont_memLp D hφ1.1.continuous))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  rw [e2, ← sub_eq_iff_eq_add.2 e1, h]
  ring

private theorem h1_add {f g : E d → ℝ} {Df Dg : Fin d → E d → ℝ} (hf : IsH1 D.carrier f Df)
    (hg : IsH1 D.carrier g Dg) :
    IsH1 D.carrier (fun x => f x + g x) (fun i x => Df i x + Dg i x) := by
  refine ⟨hf.1.add hg.1, fun i => ⟨(hf.2 i).1.add (hg.2 i).1, fun φ hφ => ?_⟩⟩
  have hφ1 := IsTestFunctionOn.testC1 hφ
  have h1 := cont_memLp D hφ1.1.continuous
  have h2 := cont_memLp D (pd_cd (n := 1) (m := 0) hφ1.1 (by simp) i).continuous
  simp only [add_mul]
  rw [integral_add (int_mul D hf.1 h2) (int_mul D hg.1 h2),
    integral_add (int_mul D (hf.2 i).1 h1) (int_mul D (hg.2 i).1 h1), (hf.2 i).2 φ hφ,
    (hg.2 i).2 φ hφ]
  ring

private theorem h1_zero : IsH1 D.carrier (fun _ => 0) (fun _ _ => 0) :=
  ⟨cont_memLp D continuous_const, fun _ => ⟨cont_memLp D continuous_const, fun φ _ => by simp⟩⟩

private theorem h1_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ} {Df : ι → Fin d → E d → ℝ}
    (h : ∀ l, IsH1 D.carrier (f l) (Df l)) :
    IsH1 D.carrier (fun x => ∑ l ∈ s, f l x) (fun i x => ∑ l ∈ s, Df l i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1_zero D
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using h1_add D (h a) ih

/-- An identity tested with smooth functions holds for `C¹` functions. -/
private theorem ext_C1 {F : Fin d → E d → ℝ} {f : E d → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict D.carrier))
    (hf : MemLp f 2 (volume.restrict D.carrier))
    (h : ∀ η, IsTestFunctionOn univ η → ∫ x in D.carrier, ∑ i, F i x * partialDeriv i η x =
      ∫ x in D.carrier, f x * η x) {η : E d → ℝ} (hη : TestC1 univ η) :
    ∫ x in D.carrier, ∑ i, F i x * partialDeriv i η x = ∫ x in D.carrier, f x * η x := by
  obtain ⟨φ, hφ, h0, h1⟩ := testC1_approx isOpen_univ hη
  have cd {ψ : E d → ℝ} (hψ : TestC1 univ ψ) (i : Fin d) : Continuous (partialDeriv i ψ) :=
    (pd_cd (n := 1) (m := 0) hψ.1 (by simp) i).continuous
  have key {a b : E d → ℝ} {b' : ℕ → E d → ℝ} (ha : MemLp a 2 (volume.restrict D.carrier))
      (hb : Continuous b) (hb' : ∀ n, Continuous (b' n))
      (hl : Tendsto (fun n => eLpNorm (b' n - b) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ x in D.carrier, a x * b' n x) atTop
        (𝓝 (∫ x in D.carrier, a x * b x)) := by
    have h2 : Tendsto (fun n => nrm D.carrier a * nrm D.carrier (b' n - b)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => eLpNorm (b' n - b) 2 (volume.restrict D.carrier)) atTop
          (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
        (fun _ => zero_le) fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
      have h4 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3).const_mul (nrm D.carrier a)
      simpa [nrm] using h4
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
    rw [← integral_sub (int_mul D ha (cont_memLp D (hb' n))) (int_mul D ha (cont_memLp D hb))]
    have h5 := abs_integral_mul_le ha (cont_memLp D ((hb' n).sub hb))
    simpa only [Pi.sub_apply, mul_sub, Real.norm_eq_abs] using h5
  have hφ1 n := IsTestFunctionOn.testC1 (hφ n)
  have l1 := key hf hη.1.continuous (fun n => (hφ1 n).1.continuous) h0
  have l2 : Tendsto (fun n => ∑ i, ∫ x in D.carrier, F i x * partialDeriv i (φ n) x) atTop
      (𝓝 (∑ i, ∫ x in D.carrier, F i x * partialDeriv i η x)) :=
    tendsto_finsetSum _ fun i _ => key (hF i) (cd hη i) (fun n => cd (hφ1 n) i) (h1 i)
  have e {ψ : E d → ℝ} (hψ : TestC1 univ ψ) :
      ∫ x in D.carrier, ∑ i, F i x * partialDeriv i ψ x =
        ∑ i, ∫ x in D.carrier, F i x * partialDeriv i ψ x :=
    integral_finsetSum _ fun i _ => int_mul D (hF i) (cont_memLp D (cd hψ i))
  rw [e hη]
  refine tendsto_nhds_unique l2 (l1.congr fun n => ?_)
  rw [← h _ (hφ n), e (hφ1 n)]

/-- Integration by parts along a field that is tangent near the boundary. -/
private theorem ibp {δ : ℝ} (hδ : 0 < δ) {X : Fin d → E d → ℝ} (hX : ∀ l, ContDiff ℝ 1 (X l))
    (ht : ∀ x ∈ D.carrier, -δ < D.ρ x → ∑ l, X l x * partialDeriv l D.ρ x = 0)
    {f : E d → ℝ} {Df : Fin d → E d → ℝ} (hf : IsH1 D.carrier f Df) {h : E d → ℝ}
    (hh : TestC1 univ h) :
    ∑ l, ∫ x in D.carrier, Df l x * (X l x * h x) =
      -∑ l, ∫ x in D.carrier, f x * partialDeriv l (fun y => X l y * h y) x := by
  have hρ1 : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  let e (n : ℕ) : ℝ := δ / (3 * (n + 1))
  have he n : 0 < e n := by positivity
  have he2 n : 2 * e n < δ := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [e]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have he0 : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 3)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [e]; field_simp
  let c (n : ℕ) (x : E d) : ℝ := Real.smoothTransition (-(D.ρ x) / e n - 1)
  have hc n : ContDiff ℝ 1 (c n) :=
    (Real.smoothTransition.contDiff (n := 1)).comp ((hρ1.neg.div_const _).sub contDiff_const)
  have hc1 n x : |c n x| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hdc n x (hx : x ∈ D.carrier) : ∑ l, X l x * partialDeriv l (c n) x = 0 := by
    have hs : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (-(D.ρ x) / e n - 1)) (-(D.ρ x) / e n - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hr : HasFDerivAt (fun y => -(D.ρ y) / e n - 1) ((-(e n)⁻¹) • fderiv ℝ D.ρ x) x := by
      have h1 := (hρ1.differentiable (by simp) x).hasFDerivAt.const_mul (-(e n)⁻¹)
      have h2 := h1.sub_const 1
      refine h2.congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp only
      rw [neg_div, div_eq_inv_mul, neg_mul]
    have hcd := (hs.comp_hasFDerivAt x hr).fderiv
    have e1 l : partialDeriv l (c n) x = deriv Real.smoothTransition (-(D.ρ x) / e n - 1) *
        (-(e n)⁻¹ * partialDeriv l D.ρ x) := by
      simp only [partialDeriv]
      rw [show c n = Real.smoothTransition ∘ fun y => -(D.ρ y) / e n - 1 from rfl, hcd]
      simp
    by_cases hx2 : -δ < D.ρ x
    · have h3 := ht x hx hx2
      calc _ = deriv Real.smoothTransition (-(D.ρ x) / e n - 1) * (-(e n)⁻¹) *
            ∑ l, X l x * partialDeriv l D.ρ x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by rw [e1]; ring
        _ = 0 := by rw [h3, mul_zero]
    · have h4 : 1 < -(D.ρ x) / e n - 1 := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ (he n)]
        linarith [he2 n]
      have h5 : deriv Real.smoothTransition (-(D.ρ x) / e n - 1) = 0 := by
        have : Real.smoothTransition =ᶠ[𝓝 (-(D.ρ x) / e n - 1)] fun _ => (1 : ℝ) := by
          filter_upwards [lt_mem_nhds h4] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [this.deriv_eq]; simp
      simp [e1, h5]
  have hXh l : TestC1 univ (fun x => X l x * h x) := TestC1.mul hh (hX l)
  have htst n l : TestC1 D.carrier (fun x => c n x * (X l x * h x)) := by
    refine ⟨(hc n).mul (hXh l).1, (hXh l).2.1.mul_left, ?_⟩
    intro x hx
    have h1 : x ∈ closure {y | D.ρ y ≤ -(e n)} := by
      refine closure_mono ?_ (tsupport_mul_subset_left hx)
      intro y hy
      by_contra h2
      rw [mem_ofPred_eq, not_le] at h2
      refine hy (Real.smoothTransition.zero_of_nonpos ?_)
      rw [sub_nonpos, div_le_one (he n)]
      linarith
    rw [(isClosed_le hρ1.continuous continuous_const).closure_eq] at h1
    rw [D.carrier_eq]
    exact lt_of_le_of_lt h1 (by linarith [he n])
  have cd {ψ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin d) : Continuous (partialDeriv i ψ) :=
    (pd_cd (n := 1) (m := 0) hψ (by simp) i).continuous
  have hstep n : ∑ l, ∫ x in D.carrier, c n x * (Df l x * (X l x * h x)) =
      -∑ l, ∫ x in D.carrier, c n x * (f x * partialDeriv l (fun y => X l y * h y) x) := by
    have h1 l := weak_testC1 D.isOpen hf.1 (hf.2 l).1 (hf.2 l).2 (htst n l)
    have i1 l : Integrable (fun x => c n x * (f x * partialDeriv l (fun y => X l y * h y) x))
        (volume.restrict D.carrier) := by
      have := int_mul D (memLp_mul D (hc n).continuous hf.1) (cont_memLp D (cd (hXh l).1 l))
      simpa only [mul_assoc] using this
    have i2 l : Integrable (fun x => f x * h x * (X l x * partialDeriv l (c n) x))
        (volume.restrict D.carrier) := by
      have := int_mul D (g := fun x => h x * (X l x * partialDeriv l (c n) x)) hf.1
        (cont_memLp D (hh.1.continuous.mul ((hX l).continuous.mul (cd (hc n) l))))
      simpa only [mul_assoc] using this
    have h2 l : ∫ x in D.carrier, f x * partialDeriv l (fun x => c n x * (X l x * h x)) x =
        (∫ x in D.carrier, c n x * (f x * partialDeriv l (fun y => X l y * h y) x)) +
          ∫ x in D.carrier, f x * h x * (X l x * partialDeriv l (c n) x) := by
      rw [← integral_add (i1 l) (i2 l)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [pd_mul (hc n) (hXh l).1]
      ring
    have h3 : ∑ l, ∫ x in D.carrier, f x * h x * (X l x * partialDeriv l (c n) x) = 0 := by
      rw [← integral_finsetSum _ fun l _ => i2 l]
      refine (integral_congr_ae (g := fun _ => 0) (ae_dom D fun x hx => ?_)).trans (by simp)
      simp only
      rw [← Finset.mul_sum, hdc n x hx, mul_zero]
    calc _ = ∑ l, ∫ x in D.carrier, Df l x * (c n x * (X l x * h x)) := by
          refine Finset.sum_congr rfl fun l _ => integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only; ring
      _ = -∑ l, ∫ x in D.carrier, f x * partialDeriv l (fun x => c n x * (X l x * h x)) x := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun l _ => by rw [h1 l, neg_neg]
      _ = _ := by simp only [h2, Finset.sum_add_distrib, h3, add_zero]
  have hlim {F : E d → ℝ} (hF : Integrable F (volume.restrict D.carrier)) :
      Tendsto (fun n => ∫ x in D.carrier, c n x * F x) atTop (𝓝 (∫ x in D.carrier, F x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun n => (hc n).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable) hF.norm
      (fun n => ae_of_all _ fun x => ?_) (ae_dom D fun x hx => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc1 n x)
    · refine tendsto_const_nhds.congr' ?_
      rw [D.carrier_eq] at hx
      have hx' : 0 < -(D.ρ x) / 2 := by have : D.ρ x < 0 := hx; linarith
      filter_upwards [he0.eventually (gt_mem_nhds hx')] with n hn
      have : c n x = 1 := by
        refine Real.smoothTransition.one_of_one_le ?_
        rw [le_sub_iff_add_le, le_div_iff₀ (he n)]
        linarith
      rw [this, one_mul]
  have L1 := tendsto_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    hlim (int_mul D (hf.2 l).1 (cont_memLp D (hXh l).1.continuous))
  have L2 := (tendsto_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    hlim (int_mul D hf.1 (cont_memLp D (cd (hXh l).1 l)))).neg
  exact tendsto_nhds_unique L1 (L2.congr fun n => (hstep n).symm)

end dom

/-! Families of data with uniform bounds. -/

/-- Data of the Neumann problem with a common bound `N` of the norms. -/
private structure Dat (D : C2Domain d) where
  v : E d → ℝ
  Dv : Fin d → E d → ℝ
  D2v : Fin d → Fin d → E d → ℝ
  g : E d → ℝ
  Dg : Fin d → E d → ℝ
  N : ℝ
  hv : IsH1 D.carrier v Dv
  hD : ∀ i, IsH1 D.carrier (Dv i) (D2v i)
  hg : IsH1 D.carrier g Dg
  eq : ∀ η, IsTestFunctionOn univ η → ∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i η x =
    ∫ x in D.carrier, g x * η x
  bv : ∀ i, nrm D.carrier (Dv i) ≤ N
  bD : ∀ i j, nrm D.carrier (D2v i j) ≤ N
  bg : nrm D.carrier g ≤ N
  bdg : ∀ i, nrm D.carrier (Dg i) ≤ N

section fam
variable (D : C2Domain d)

private theorem Dat.N_nonneg {D : C2Domain d} (A : Dat D) : 0 ≤ A.N :=
    (Half.nrm_nonneg _ _).trans A.bg

/-- Uniform bound in `L²(Ω)`. -/
private def UL (f : Dat D → E d → ℝ) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Dat D,
  MemLp (f A) 2 (volume.restrict D.carrier) ∧ nrm D.carrier (f A) ≤ K * A.N

/-- Uniform bound in `H¹(Ω)`. -/
private def UB (f : Dat D → E d → ℝ) (Df : Dat D → Fin d → E d → ℝ) : Prop :=
  (∀ A, IsH1 D.carrier (f A) (Df A)) ∧ UL D f ∧ ∀ i, UL D fun A => Df A i

/-- Uniform bound of a family of functionals on test functions. -/
private def UT (L : Dat D → (E d → ℝ) → ℝ) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Dat D) φ,
  Tst D.carrier φ → |L A φ| ≤ K * A.N * nrm D.carrier φ

variable {D}

private theorem UL.mul {f : Dat D → E d → ℝ} (h : UL D f) {a : E d → ℝ} (ha : Continuous a) :
    UL D fun A x => a x * f A x := by
  obtain ⟨K, hK0, hK⟩ := h
  obtain ⟨M, hM0, hM⟩ := cont_bdd D ha
  refine ⟨M * K, by positivity, fun A => ⟨memLp_mul D ha (hK A).1, ?_⟩⟩
  refine (nrm_mul D ha hM0 hM (hK A).1).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK A).2 hM0

private theorem UL.add {f g : Dat D → E d → ℝ} (h : UL D f) (h' : UL D g) :
    UL D fun A x => f A x + g A x := by
  obtain ⟨K, hK0, hK⟩ := h
  obtain ⟨M, hM0, hM⟩ := h'
  refine ⟨K + M, by positivity, fun A => ⟨(hK A).1.add (hM A).1, ?_⟩⟩
  refine (nrm_add D (hK A).1 (hM A).1).trans ?_
  rw [add_mul]
  exact add_le_add (hK A).2 (hM A).2

private theorem UL.zero : UL D fun _ _ => 0 :=
  ⟨0, le_rfl, fun _ => ⟨cont_memLp D continuous_const, by simp [nrm]⟩⟩

private theorem UL.sum {ι : Type*} (s : Finset ι) {f : ι → Dat D → E d → ℝ}
    (h : ∀ l, UL D (f l)) : UL D fun A x => ∑ l ∈ s, f l A x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UL.zero
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

private theorem UB.mul {f : Dat D → E d → ℝ} {Df : Dat D → Fin d → E d → ℝ} (h : UB D f Df)
    {a : E d → ℝ} (ha : ContDiff ℝ 1 a) : UB D (fun A x => a x * f A x)
      (fun A i x => a x * Df A i x + partialDeriv i a x * f A x) :=
  ⟨fun A => h1_mul D ha (h.1 A), h.2.1.mul ha.continuous, fun i => ((h.2.2 i).mul ha.continuous).add
    (h.2.1.mul (pd_cd (n := 1) (m := 0) ha (by simp) i).continuous)⟩

private theorem UB.add {f g : Dat D → E d → ℝ} {Df Dg : Dat D → Fin d → E d → ℝ}
    (h : UB D f Df) (h' : UB D g Dg) :
    UB D (fun A x => f A x + g A x) (fun A i x => Df A i x + Dg A i x) :=
  ⟨fun A => h1_add D (h.1 A) (h'.1 A), h.2.1.add h'.2.1, fun i => (h.2.2 i).add (h'.2.2 i)⟩

private theorem UB.sum {ι : Type*} (s : Finset ι) {f : ι → Dat D → E d → ℝ}
    {Df : ι → Dat D → Fin d → E d → ℝ} (h : ∀ l, UB D (f l) (Df l)) :
    UB D (fun A x => ∑ l ∈ s, f l A x) (fun A i x => ∑ l ∈ s, Df l A i x) :=
  ⟨fun A => h1_sum D s fun l => (h l).1 A, UL.sum s fun l => (h l).2.1,
    fun i => UL.sum s fun l => (h l).2.2 i⟩

private theorem UT.add {L M : Dat D → (E d → ℝ) → ℝ} (h : UT D L) (h' : UT D M) :
    UT D fun A φ => L A φ + M A φ := by
  obtain ⟨K, hK0, hK⟩ := h
  obtain ⟨K', hK0', hK'⟩ := h'
  refine ⟨K + K', by positivity, fun A φ hφ => ?_⟩
  refine (abs_add_le _ _).trans ?_
  have := add_le_add (hK A φ hφ) (hK' A φ hφ)
  linarith

private theorem UT.neg {L : Dat D → (E d → ℝ) → ℝ} (h : UT D L) : UT D fun A φ => -L A φ := by
  obtain ⟨K, hK0, hK⟩ := h
  exact ⟨K, hK0, fun A φ hφ => by rw [abs_neg]; exact hK A φ hφ⟩

private theorem UT.sum {ι : Type*} (s : Finset ι) {L : ι → Dat D → (E d → ℝ) → ℝ}
    (h : ∀ l, UT D (L l)) : UT D fun A φ => ∑ l ∈ s, L l A φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun A φ _ => by simp⟩
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

private theorem UT.congr {L M : Dat D → (E d → ℝ) → ℝ} (h : UT D L)
    (h' : ∀ A φ, Tst D.carrier φ → M A φ = L A φ) : UT D M := by
  obtain ⟨K, hK0, hK⟩ := h
  exact ⟨K, hK0, fun A φ hφ => by rw [h' A φ hφ]; exact hK A φ hφ⟩

private theorem UT.pre {L : Dat D → (E d → ℝ) → ℝ} (h : UT D L) {a : E d → ℝ}
    (ha : ContDiff ℝ 2 a) : UT D fun A φ => L A (fun x => a x * φ x) := by
  obtain ⟨K, hK0, hK⟩ := h
  obtain ⟨M, hM0, hM⟩ := cont_bdd D ha.continuous
  refine ⟨K * M, by positivity, fun A φ hφ => ?_⟩
  have h1 := nrm_mul D ha.continuous hM0 hM (cont_memLp D hφ.1.continuous)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK0 A.N_nonneg)
  refine (hK A _ (hφ.mul ha)).trans (h2.trans (le_of_eq ?_))
  ring

private theorem UT.pair {f : Dat D → E d → ℝ} (h : UL D f) :
    UT D fun A φ => ∫ x in D.carrier, f A x * φ x := by
  obtain ⟨K, hK0, hK⟩ := h
  refine ⟨K, hK0, fun A φ hφ => ?_⟩
  exact (abs_integral_mul_le (hK A).1 (cont_memLp D hφ.1.continuous)).trans
    (mul_le_mul_of_nonneg_right (hK A).2 (Half.nrm_nonneg _ _))

private theorem UT.deriv {f : Dat D → E d → ℝ} {Df : Dat D → Fin d → E d → ℝ} (h : UB D f Df)
    (c : Fin d) : UT D fun A φ => ∫ x in D.carrier, f A x * partialDeriv c φ x :=
  (UT.pair (h.2.2 c)).neg.congr fun A _ hφ =>
    weak_testC1 D.isOpen (h.1 A).1 ((h.1 A).2 c).1 ((h.1 A).2 c).2 hφ.c1

/-- `H²` regularity for a family of divergence-form problems. -/
private theorem reg_fam (hd : 0 < d) {w : Dat D → E d → ℝ} {Dw : Dat D → Fin d → E d → ℝ}
    {G : Fin d → Dat D → E d → ℝ} {DG : Fin d → Dat D → Fin d → E d → ℝ} (hw : UB D w Dw)
    (hG : ∀ i, UB D (G i) (DG i))
    (heq : ∀ A η, IsTestFunctionOn univ η →
      ∫ x in D.carrier, ∑ i, Dw A i x * partialDeriv i η x =
      ∫ x in D.carrier, ∑ i, G i A x * partialDeriv i η x) (b c : Fin d) :
    UT D fun A φ => ∫ x in D.carrier, Dw A b x * partialDeriv c φ x := by
  have cd {ψ : E d → ℝ} (hψ : TestC1 univ ψ) (i : Fin d) : Continuous (partialDeriv i ψ) :=
    (pd_cd (n := 1) (m := 0) hψ.1 (by simp) i).continuous
  obtain ⟨C, hC0, hC⟩ := reg_H2 D hd (m := 1) (fun _ _ i j => if i = j then 1 else 0) univ
    (Or.inl rfl) (θ := 1) (C₀ := 0) one_pos (fun η hη => by
      have h1 : ∑ i, ∫ x in D.carrier, partialDeriv i (η 0) x ^ 2 =
          ∫ x in D.carrier, ∑ i, partialDeriv i (η 0) x ^ 2 :=
        (integral_finsetSum _ fun i _ => (cont_memLp D (cd (hη 0) i)).integrable_sq).symm
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, one_mul, zero_mul,
        add_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [h1]
      simp only [sq, le_refl]) (fun ξ n => by simp [sq, Finset.mul_sum, mul_assoc])
  have hC' A := hC (fun _ => w A) (fun _ => Dw A) (fun _ _ => 0) (fun _ i => G i A)
    (fun _ i => DG i A) (fun _ => by
      obtain ⟨η, h1, h2, h3⟩ := density D hd (hw.1 A)
      exact ⟨(hw.1 A).1, fun i => ((hw.1 A).2 i).1, η, fun n => IsTestFunctionOn.testC1 (h1 n),
        h2, h3⟩)
    (fun _ => cont_memLp D continuous_const) (fun _ i => (hG i).1 A) (fun η hη => by
      have h0 := ext_C1 D (F := fun i x => Dw A i x - G i A x) (f := fun _ => 0)
        (fun i => ((hw.1 A).2 i).1.sub ((hG i).1 A).1) (cont_memLp D continuous_const)
        (fun ψ hψ => by
          have hψ1 := IsTestFunctionOn.testC1 hψ
          simp only [sub_mul, Finset.sum_sub_distrib, zero_mul, integral_zero]
          rw [integral_sub, heq A ψ hψ, sub_self]
          · exact integrable_finsetSum _ fun i _ =>
              int_mul D ((hw.1 A).2 i).1 (cont_memLp D (cd hψ1 i))
          · exact integrable_finsetSum _ fun i _ =>
              int_mul D ((hG i).1 A).1 (cont_memLp D (cd hψ1 i))) (hη 0)
      simp only [sub_mul, Finset.sum_sub_distrib, zero_mul, integral_zero] at h0
      rw [integral_sub (integrable_finsetSum _ fun i _ =>
          int_mul D ((hw.1 A).2 i).1 (cont_memLp D (cd (hη 0) i)))
        (integrable_finsetSum _ fun i _ =>
          int_mul D ((hG i).1 A).1 (cont_memLp D (cd (hη 0) i))), sub_eq_zero] at h0
      simpa using h0)
  choose D2w h1 h2 using hC'
  obtain ⟨Kw, hKw0, hKw⟩ := hw.2.1
  choose Kd hKd0 hKd using hw.2.2
  choose KG hKG0 hKG using fun i => (hG i).2.1
  choose KD hKD0 hKD using fun i => (hG i).2.2
  refine UT.deriv (f := fun A => Dw A b) (Df := fun A => D2w A 0 b) ⟨fun A => h1 A 0 b, hw.2.2 b,
    fun j => ⟨C * (∑ i, KG i + ∑ i, ∑ j, KD i j + Kw + ∑ i, Kd i), ?_, fun A =>
      ⟨((h1 A 0 b).2 j).1, (h2 A 0 b j).trans ?_⟩⟩⟩ c
  · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hKG0 i
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hKD0 i j
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hKd0 i
    positivity
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have e0 : nrm D.carrier (fun _ => (0 : ℝ)) = 0 := by simp [nrm]
    rw [e0, zero_add, add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.sum_mul]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) (hKw A).2) ?_
    · exact Finset.sum_le_sum fun i _ => (hKG i A).2
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hKD i j A).2
    · exact Finset.sum_le_sum fun i _ => (hKd i A).2

/-- The second derivatives are symmetric. -/
private theorem Dat.sym (A : Dat D) (i j : Fin d) :
    A.D2v i j =ᵐ[volume.restrict D.carrier] A.D2v j i := by
  refine weak_unique D.isOpen ((A.hD i).2 j).1 ((A.hD j).2 i).1 ((A.hD i).2 j).2 fun φ hφ => ?_
  have ht (k : Fin d) : IsTestFunctionOn D.carrier (partialDeriv k φ) :=
    ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hφ.2.1.fderiv_apply ℝ _,
      (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2⟩
  have h2 := (A.hv.2 i).2 _ (ht j)
  have h3 := (A.hD j).2 i |>.2 φ hφ
  have h4 := (A.hv.2 j).2 _ (ht i)
  have h5 : ∫ x in D.carrier, A.v x * partialDeriv i (partialDeriv j φ) x =
      ∫ x in D.carrier, A.v x * partialDeriv j (partialDeriv i φ) x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [pd_comm (hφ.1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) i j x]
  linarith

/-- For a field `X` tangent near the boundary, `X · ∇v` is in `H²`. -/
private theorem tan_UT (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) {X : Fin d → E d → ℝ}
    (hX : ∀ l, ContDiff ℝ 2 (X l))
    (ht : ∀ x ∈ D.carrier, -δ < D.ρ x → ∑ l, X l x * partialDeriv l D.ρ x = 0) (b c : Fin d) :
    UT D fun A φ => ∑ l, ∫ x in D.carrier, A.D2v l b x *
      partialDeriv c (fun y => X l y * φ y) x := by
  have hX1 l : ContDiff ℝ 1 (X l) := (hX l).of_le (by norm_num)
  have hdX i l : ContDiff ℝ 1 (partialDeriv i (X l)) :=
    pd_cd (n := 2) (m := 1) (hX l) (by norm_num) i
  have cd {ψ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin d) : Continuous (partialDeriv i ψ) :=
    (pd_cd (n := 1) (m := 0) hψ (by simp) i).continuous
  have uD2 i j : UL D fun A => A.D2v i j :=
    ⟨1, zero_le_one, fun A => ⟨((A.hD i).2 j).1, by rw [one_mul]; exact A.bD i j⟩⟩
  have uD i : UB D (fun A => A.Dv i) (fun A => A.D2v i) :=
    ⟨fun A => A.hD i, ⟨1, zero_le_one, fun A => ⟨(A.hD i).1, by rw [one_mul]; exact A.bv i⟩⟩,
      fun j => uD2 i j⟩
  have ug : UB D (fun A => A.g) (fun A => A.Dg) :=
    ⟨fun A => A.hg, ⟨1, zero_le_one, fun A => ⟨A.hg.1, by rw [one_mul]; exact A.bg⟩⟩,
      fun j => ⟨1, zero_le_one, fun A => ⟨(A.hg.2 j).1, by rw [one_mul]; exact A.bdg j⟩⟩⟩
  have hw := UB.sum Finset.univ fun l => (uD l).mul (hX1 l)
  have hG i := (UB.sum Finset.univ fun l => (((uD l).mul (hdX i l)).add
    ((uD i).mul (hdX l l).neg)).add ((uD l).mul (hdX l i))).add (ug.mul (hX1 i).neg)
  have key := reg_fam hd hw hG (fun A η hη => ?_) b c
  · -- conclude
    refine (key.add ((UT.sum Finset.univ fun l => UT.deriv ((uD l).mul (hdX b l)) c).neg.add
      (UT.sum Finset.univ fun l => UT.pair ((uD2 l b).mul (hdX c l).continuous)))).congr
      fun A φ hφ => ?_
    have hφ1 := hφ.c1
    have m1 l : Integrable (fun x => X l x * A.D2v l b x * partialDeriv c φ x)
        (volume.restrict D.carrier) :=
      int_mul D (memLp_mul D (hX l).continuous ((A.hD l).2 b).1) (cont_memLp D (cd hφ1.1 c))
    have m2 l : Integrable (fun x => partialDeriv b (X l) x * A.Dv l x * partialDeriv c φ x)
        (volume.restrict D.carrier) :=
      int_mul D (memLp_mul D (hdX b l).continuous (A.hD l).1) (cont_memLp D (cd hφ1.1 c))
    have m3 l : Integrable (fun x => partialDeriv c (X l) x * A.D2v l b x * φ x)
        (volume.restrict D.carrier) :=
      int_mul D (memLp_mul D (hdX c l).continuous ((A.hD l).2 b).1)
        (cont_memLp D hφ1.1.continuous)
    have e1 : ∫ x in D.carrier, (∑ l, (X l x * A.D2v l b x + partialDeriv b (X l) x * A.Dv l x)) *
        partialDeriv c φ x = (∑ l, ∫ x in D.carrier, X l x * A.D2v l b x * partialDeriv c φ x) +
          ∑ l, ∫ x in D.carrier, partialDeriv b (X l) x * A.Dv l x * partialDeriv c φ x := by
      have m12 l : Integrable (fun x => X l x * A.D2v l b x * partialDeriv c φ x +
          partialDeriv b (X l) x * A.Dv l x * partialDeriv c φ x) (volume.restrict D.carrier) :=
        (m1 l).add (m2 l)
      simp only [Finset.sum_mul, add_mul]
      rw [integral_finsetSum _ fun l _ => m12 l, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => integral_add (m1 l) (m2 l)
    have e2 l : ∫ x in D.carrier, A.D2v l b x * partialDeriv c (fun y => X l y * φ y) x =
        (∫ x in D.carrier, X l x * A.D2v l b x * partialDeriv c φ x) +
          ∫ x in D.carrier, partialDeriv c (X l) x * A.D2v l b x * φ x := by
      rw [← integral_add (m1 l) (m3 l)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [pd_mul (hX1 l) hφ1.1]
      ring
    simp only [e2]
    simp only [e1]
    rw [Finset.sum_add_distrib]
    ring
  · -- the equation of `X · ∇v`
    have hη1 := IsTestFunctionOn.testC1 hη
    have hη2 : ContDiff ℝ 2 η := hη.1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have hdη i : TestC1 univ (partialDeriv i η) :=
      ⟨pd_cd (n := 2) (m := 1) hη2 (by norm_num) i, hη.2.1.fderiv_apply ℝ _, subset_univ _⟩
    have hζ : TestC1 univ (fun x => ∑ l, X l x * partialDeriv l η x) := by
      refine ⟨ContDiff.sum fun l _ => (hX1 l).mul (hdη l).1, ?_, subset_univ _⟩
      refine HasCompactSupport.of_support_subset_isCompact hη.2.1 fun x hx => ?_
      by_contra h0
      refine hx (Finset.sum_eq_zero fun l _ => ?_)
      have : partialDeriv l η x = 0 := by
        have h1 : x ∉ tsupport (partialDeriv l η) := fun h =>
          h0 (tsupport_fderiv_apply_subset ℝ _ h)
        exact image_eq_zero_of_notMem_tsupport h1
      rw [this, mul_zero]
    have neu := ext_C1 D (fun i => (A.hD i).1) A.hg.1 A.eq hζ
    have hib i := ibp D hδ hX1 ht (A.hD i) (hdη i)
    have c1 l i : MemLp (fun x => X l x * partialDeriv i η x) 2 (volume.restrict D.carrier) :=
      cont_memLp D ((hX l).continuous.mul (hdη i).1.continuous)
    have c2 l i : MemLp (partialDeriv l fun x => X l x * partialDeriv i η x) 2
        (volume.restrict D.carrier) := cont_memLp D (cd ((hX1 l).mul (hdη i).1) l)
    have i1 i : Integrable (fun x => ∑ l, A.D2v i l x * (X l x * partialDeriv i η x))
        (volume.restrict D.carrier) :=
      integrable_finsetSum _ fun l _ => int_mul D ((A.hD i).2 l).1 (c1 l i)
    have i2 i : Integrable (fun x => ∑ l, A.Dv i x *
        partialDeriv l (fun x => X l x * partialDeriv i η x) x) (volume.restrict D.carrier) :=
      integrable_finsetSum _ fun l _ => int_mul D (A.hD i).1 (c2 l i)
    have hib2 : ∫ x in D.carrier, ∑ i, ∑ l, A.D2v i l x * (X l x * partialDeriv i η x) =
        -∫ x in D.carrier, ∑ i, ∑ l, A.Dv i x *
          partialDeriv l (fun x => X l x * partialDeriv i η x) x := by
      rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun l _ => int_mul D ((A.hD i).2 l).1 (c1 l i),
        integral_finsetSum _ fun l _ => int_mul D (A.hD i).1 (c2 l i)]
      exact hib i
    have i3 : Integrable (fun x => ∑ i, ∑ l, partialDeriv i (X l) x * A.Dv l x *
        partialDeriv i η x) (volume.restrict D.carrier) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
        int_mul D (memLp_mul D (hdX i l).continuous (A.hD l).1) (cont_memLp D (hdη i).1.continuous)
    have i4 : Integrable (fun x => ∑ i, A.Dv i x *
        partialDeriv i (fun x => ∑ l, X l x * partialDeriv l η x) x) (volume.restrict D.carrier) :=
      integrable_finsetSum _ fun i _ => int_mul D (A.hD i).1 (cont_memLp D (cd hζ.1 i))
    have i5 : Integrable (fun x => A.g x * ∑ l, X l x * partialDeriv l η x)
        (volume.restrict D.carrier) := int_mul D A.hg.1 (cont_memLp D hζ.1.continuous)
    have L : ∫ x in D.carrier, ∑ i, (∑ l, (X l x * A.D2v l i x +
        partialDeriv i (X l) x * A.Dv l x)) * partialDeriv i η x =
        (∫ x in D.carrier, ∑ i, ∑ l, A.D2v i l x * (X l x * partialDeriv i η x)) +
          ∫ x in D.carrier, ∑ i, ∑ l, partialDeriv i (X l) x * A.Dv l x * partialDeriv i η x := by
      rw [← integral_add (integrable_finsetSum _ fun i _ => i1 i) i3]
      have hs : ∀ᵐ x ∂(volume.restrict D.carrier), ∀ i l, A.D2v l i x = A.D2v i l x :=
        ae_all_iff.2 fun i => ae_all_iff.2 fun l => A.sym l i
      refine integral_congr_ae ?_
      filter_upwards [hs] with x hx
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hx i l]; ring
    rw [L, hib2]
    have R : (∫ x in D.carrier, ∑ i, ((∑ l, (partialDeriv i (X l) x * A.Dv l x +
        -partialDeriv l (X l) x * A.Dv i x + partialDeriv l (X i) x * A.Dv l x)) +
          -X i x * A.g x) * partialDeriv i η x) =
        (∫ x in D.carrier, ∑ i, ∑ l, partialDeriv i (X l) x * A.Dv l x * partialDeriv i η x) -
          (∫ x in D.carrier, ∑ i, ∑ l, A.Dv i x *
            partialDeriv l (fun x => X l x * partialDeriv i η x) x) +
          ((∫ x in D.carrier, ∑ i, A.Dv i x *
            partialDeriv i (fun x => ∑ l, X l x * partialDeriv l η x) x) -
          ∫ x in D.carrier, A.g x * ∑ l, X l x * partialDeriv l η x) := by
      have i6 : Integrable (fun x => ∑ i, ∑ l, A.Dv i x *
          partialDeriv l (fun x => X l x * partialDeriv i η x) x) (volume.restrict D.carrier) :=
        integrable_finsetSum _ fun i _ => i2 i
      rw [← integral_sub i3 i6, ← integral_sub i4 i5]
      refine Eq.trans ?_ (integral_add (i3.sub i6) (i4.sub i5))
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [pd_sum _ (fun l => (hX1 l).mul (hdη l).1), pd_mul (hX1 _) (hdη _).1]
      have hc i l : partialDeriv l (partialDeriv i η) x = partialDeriv i (partialDeriv l η) x :=
        pd_comm hη2 l i x
      have hsw : ∑ i, ∑ l, partialDeriv l (X i) x * A.Dv l x * partialDeriv i η x =
          ∑ i, ∑ l, partialDeriv i (X l) x * A.Dv i x * partialDeriv l η x := Finset.sum_comm
      have e1 : ∑ i, ((∑ l, (partialDeriv i (X l) x * A.Dv l x +
          -partialDeriv l (X l) x * A.Dv i x + partialDeriv l (X i) x * A.Dv l x)) +
          -X i x * A.g x) * partialDeriv i η x =
          (∑ i, ∑ l, partialDeriv i (X l) x * A.Dv l x * partialDeriv i η x) -
          (∑ i, ∑ l, partialDeriv l (X l) x * A.Dv i x * partialDeriv i η x) +
          (∑ i, ∑ l, partialDeriv l (X i) x * A.Dv l x * partialDeriv i η x) -
          A.g x * ∑ i, X i x * partialDeriv i η x := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_mul, Finset.sum_mul, sub_eq_add_neg]
        refine congrArg₂ _ (Finset.sum_congr rfl fun l _ => by ring) (by ring)
      rw [e1, hsw]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, hc]
      have e2 : ∑ i, ∑ l, partialDeriv l (X l) x * A.Dv i x * partialDeriv i η x =
          ∑ i, ∑ l, A.Dv i x * (partialDeriv l (X l) x * partialDeriv i η x) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      have e3 : ∑ i, ∑ l, partialDeriv i (X l) x * A.Dv i x * partialDeriv l η x =
          ∑ i, ∑ l, A.Dv i x * (partialDeriv i (X l) x * partialDeriv l η x) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e2, e3]
      ring
    refine Eq.trans ?_ R.symm
    rw [neu]
    ring

/-- The pairing of a second derivative with the derivative of a test function. -/
private noncomputable def T3 (A : Dat D) (c l b : Fin d) (φ : E d → ℝ) : ℝ :=
  ∫ x in D.carrier, A.D2v l b x * partialDeriv c φ x

private theorem cd1 {φ : E d → ℝ} (hφ : Tst D.carrier φ) (i : Fin d) :
    Continuous (partialDeriv i φ) :=
  (pd_cd (n := 1) (m := 0) hφ.c1.1 (by simp) i).continuous

private theorem T3_add (A : Dat D) (c l b : Fin d) {φ ψ : E d → ℝ} (hφ : Tst D.carrier φ)
    (hψ : Tst D.carrier ψ) : T3 A c l b (fun x => φ x + ψ x) = T3 A c l b φ + T3 A c l b ψ := by
  have h1 := int_mul D ((A.hD l).2 b).1 (cont_memLp D (cd1 hφ c))
  have h2 := int_mul D ((A.hD l).2 b).1 (cont_memLp D (cd1 hψ c))
  rw [T3, T3, T3, ← integral_add h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h3 : partialDeriv c (fun x => φ x + ψ x) x = partialDeriv c φ x + partialDeriv c ψ x := by
    simp only [partialDeriv]
    rw [fderiv_fun_add (hφ.c1.1.differentiable (by simp) x) (hψ.c1.1.differentiable (by simp) x)]
    simp
  simp only [h3]
  ring

private theorem T3_sum (A : Dat D) (c l b : Fin d) {ψ : Fin d → E d → ℝ}
    (hψ : ∀ a, Tst D.carrier (ψ a)) :
    T3 A c l b (fun x => ∑ a, ψ a x) = ∑ a, T3 A c l b (ψ a) := by
  simp only [T3]
  rw [← integral_finsetSum _ fun a _ => int_mul D ((A.hD l).2 b).1 (cont_memLp D (cd1 (hψ a) c))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pd_sum _ fun a => (hψ a).c1.1, Finset.mul_sum]

private theorem T3_sym (A : Dat D) (c l b : Fin d) (φ : E d → ℝ) :
    T3 A c l b φ = T3 A c b l φ := by
  refine integral_congr_ae ?_
  filter_upwards [A.sym l b] with x hx
  simp only [hx]

private theorem T3_zero (A : Dat D) (c l b : Fin d) : T3 A c l b (fun _ => 0) = 0 := by
  have h (x : E d) : partialDeriv c (fun _ : E d => (0 : ℝ)) x = 0 := by simp [partialDeriv]
  simp [T3, h]

private theorem T3_neg (A : Dat D) (c l b : Fin d) (φ : E d → ℝ) :
    T3 A c l b (fun x => -φ x) = -T3 A c l b φ := by
  have h (x : E d) : partialDeriv c (fun y => -φ y) x = -partialDeriv c φ x := by
    simp only [partialDeriv]
    rw [fderiv_fun_neg]
    simp
  simp only [T3, h, mul_neg, integral_neg]

/-- Exchange of a derivative index with the normal. -/
private theorem T3_swap (hd : 0 < d) (hρ3 : ContDiff ℝ 3 D.ρ) (i j b c : Fin d) :
    UT D fun A φ => T3 A c j b (fun x => partialDeriv i D.ρ x * φ x) -
      T3 A c i b (fun x => partialDeriv j D.ρ x * φ x) := by
  have hn k : ContDiff ℝ 2 (partialDeriv k D.ρ) := pd_cd (n := 3) (m := 2) hρ3 (by norm_num) k
  have h1 := tan_UT hd (D := D) one_pos
    (X := fun l x => (if l = j then partialDeriv i D.ρ x else 0) +
      -(if l = i then partialDeriv j D.ρ x else 0))
    (fun l => by
      refine ContDiff.add ?_ (ContDiff.neg ?_)
      · split_ifs
        exacts [hn i, contDiff_const]
      · split_ifs
        exacts [hn j, contDiff_const]) (fun x _ _ => by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, neg_mul,
        Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring) b c
  refine h1.congr fun A φ hφ => ?_
  have z : Tst D.carrier (fun _ : E d => (0 : ℝ)) := by
    simpa using hφ.mul (contDiff_const (c := (0 : ℝ)))
  have ti : Tst D.carrier (fun x => partialDeriv i D.ρ x * φ x) := hφ.mul (hn i)
  have tj : Tst D.carrier (fun x => -partialDeriv j D.ρ x * φ x) := hφ.mul (hn j).neg
  have e l : ∫ x in D.carrier, A.D2v l b x * partialDeriv c (fun y =>
      ((if l = j then partialDeriv i D.ρ y else 0) +
        -(if l = i then partialDeriv j D.ρ y else 0)) * φ y) x =
      (if l = j then T3 A c l b (fun x => partialDeriv i D.ρ x * φ x) else 0) +
        (if l = i then T3 A c l b (fun x => -partialDeriv j D.ρ x * φ x) else 0) := by
    change T3 A c l b (fun y => ((if l = j then partialDeriv i D.ρ y else 0) +
      -(if l = i then partialDeriv j D.ρ y else 0)) * φ y) = _
    split_ifs
    · simp only [add_mul]
      exact T3_add A c l b ti tj
    · simp only [neg_zero, add_zero]
    · simp only [zero_add]
    · simp only [neg_zero, add_zero, zero_mul]
      exact T3_zero A c l b
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul,
    T3_neg]
  ring

/-- The trace of the third derivatives. -/
private theorem T3_trace (c : Fin d) : UT D fun A φ => ∑ a, T3 A c a a φ := by
  have ug : UB D (fun A => A.g) (fun A => A.Dg) :=
    ⟨fun A => A.hg, ⟨1, zero_le_one, fun A => ⟨A.hg.1, by rw [one_mul]; exact A.bg⟩⟩,
      fun j => ⟨1, zero_le_one, fun A => ⟨(A.hg.2 j).1, by rw [one_mul]; exact A.bdg j⟩⟩⟩
  refine (UT.deriv ug c).neg.congr fun A φ hφ => ?_
  have h1 : TestC1 D.carrier (partialDeriv c φ) :=
    ⟨pd_cd (n := 2) (m := 1) hφ.1 (by norm_num) c, hφ.2.1.fderiv_apply ℝ _,
      (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2⟩
  have h2 : TestC1 univ (partialDeriv c φ) := ⟨h1.1, h1.2.1, subset_univ _⟩
  have h3 := ext_C1 D (fun i => (A.hD i).1) A.hg.1 A.eq h2
  rw [integral_finsetSum _ fun i _ => int_mul D (A.hD i).1 (cont_memLp D
    (pd_cd (n := 1) (m := 0) h1.1 (by simp) i).continuous)] at h3
  rw [← h3, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [weak_testC1 D.isOpen (A.hD a).1 ((A.hD a).2 a).1 ((A.hD a).2 a).2 h1, neg_neg, T3]

/-- Near the boundary the gradient of the defining function is bounded below. -/
private theorem exists_strip (hρ1 : ContDiff ℝ 1 D.ρ) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ D.carrier,
    -c < D.ρ x → c ≤ ∑ i, partialDeriv i D.ρ x ^ 2 := by
  have hc : Continuous fun x => ∑ i, partialDeriv i D.ρ x ^ 2 - D.ρ x :=
    (continuous_finsetSum _ fun i _ =>
      (pd_cd (n := 1) (m := 0) hρ1 (by simp) i).continuous.pow 2).sub hρ1.continuous
  obtain ⟨x₀, hx₀, hm⟩ := D.isBounded.isCompact_closure.exists_isMinOn
    D.isConnected.nonempty.closure hc.continuousOn
  have hle : D.ρ x₀ ≤ 0 := by
    have h1 : closure D.carrier ⊆ {x | D.ρ x ≤ 0} := by
      refine closure_minimal ?_ (isClosed_le hρ1.continuous continuous_const)
      rw [D.carrier_eq]
      intro x hx
      have h : D.ρ x ≤ 0 := le_of_lt (show D.ρ x < 0 from hx)
      exact h
    exact h1 hx₀
  have hs0 : 0 ≤ ∑ i, partialDeriv i D.ρ x₀ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpos : 0 < ∑ i, partialDeriv i D.ρ x₀ ^ 2 - D.ρ x₀ := by
    rcases hle.lt_or_eq with h | h
    · linarith
    · rw [h, sub_zero]
      refine lt_of_le_of_ne hs0 fun h0 => D.fderiv_ne_zero x₀ h ?_
      have h2 i : partialDeriv i D.ρ x₀ = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0.symm i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_)
      simpa [partialDeriv] using h2 i
  refine ⟨(∑ i, partialDeriv i D.ρ x₀ ^ 2 - D.ρ x₀) / 2, by positivity, fun x hx h => ?_⟩
  have h3 : ∑ i, partialDeriv i D.ρ x₀ ^ 2 - D.ρ x₀ ≤ ∑ i, partialDeriv i D.ρ x ^ 2 - D.ρ x :=
    hm (subset_closure hx)
  linarith

/-- A smooth function that equals `1 / s` for `s ≥ c`. -/
private theorem exists_inv {c : ℝ} (hc : 0 < c) : ∃ P : ℝ → ℝ, ContDiff ℝ 2 P ∧
    ∀ s, c ≤ s → s * P s = 1 := by
  refine ⟨fun s => Real.smoothTransition (2 * s / c - 1) / s, ?_, fun s hs => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases h : s = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : s < c / 2 := by rw [h]; positivity
      filter_upwards [gt_mem_nhds this] with y hy
      rw [Real.smoothTransition.zero_of_nonpos, zero_div]
      rw [sub_nonpos, div_le_one hc]
      linarith
    · refine ContDiffAt.div ?_ contDiffAt_id h
      exact ((Real.smoothTransition.contDiff (n := 2)).comp
        (((contDiff_const.mul contDiff_id).div_const c).sub contDiff_const)).contDiffAt
  · have h0 : 0 < s := hc.trans_le hs
    simp only
    rw [Real.smoothTransition.one_of_one_le, mul_one_div, div_self h0.ne']
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith

/-- All third derivatives are bounded functionals on `L²(Ω)`. -/
private theorem T3_UT (hd : 0 < d) (hρ3 : ContDiff ℝ 3 D.ρ) (c j b : Fin d) :
    UT D fun A φ => T3 A c j b φ := by
  obtain ⟨δ, hδ, hs⟩ := exists_strip (D := D) (hρ3.of_le (by norm_num))
  obtain ⟨P, hP, hP1⟩ := exists_inv hδ
  let n k : E d → ℝ := partialDeriv k D.ρ
  have hn k : ContDiff ℝ 2 (n k) := pd_cd (n := 3) (m := 2) hρ3 (by norm_num) k
  have hS : ContDiff ℝ 2 fun x => ∑ k, n k x ^ 2 := ContDiff.sum fun k _ => (hn k).pow 2
  let p x := P (∑ k, n k x ^ 2)
  have hp : ContDiff ℝ 2 p := hP.comp hS
  let q x := 1 + -((∑ k, n k x ^ 2) * p x)
  have hq : ContDiff ℝ 2 q := contDiff_const.add (hS.mul hp).neg
  -- the interior part
  have I : UT D fun A φ => T3 A c j b (fun x => q x * φ x) := by
    refine (tan_UT hd (D := D) hδ (X := fun l x => if l = j then q x else 0) (fun l => by
      split_ifs
      exacts [hq, contDiff_const]) (fun x hx h => by
        have h0 : q x = 0 := by simp only [q, p, n]; rw [hP1 _ (hs x hx h)]; ring
        simp [h0]) b c).congr fun A φ hφ => ?_
    have e l : ∫ x in D.carrier, A.D2v l b x *
        partialDeriv c (fun y => (if l = j then q y else 0) * φ y) x =
        if l = j then T3 A c l b (fun x => q x * φ x) else 0 := by
      change T3 A c l b (fun y => (if l = j then q y else 0) * φ y) = _
      split_ifs
      · rfl
      · simp only [zero_mul]
        exact T3_zero A c l b
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hnp a : ContDiff ℝ 2 fun x => n a x * p x := (hn a).mul hp
  have R1 := UT.sum Finset.univ fun a => (T3_swap hd hρ3 a j b c).pre (hnp a)
  have R2 := UT.sum Finset.univ fun a => (T3_swap hd hρ3 a b a c).pre (hnp j)
  have R3 := (T3_trace (D := D) c).pre ((hn b).mul (hnp j))
  refine ((R1.add R2).add (R3.add I)).congr fun A φ hφ => ?_
  have t1 a : Tst D.carrier (fun x => n a x * (n a x * p x * φ x)) :=
    (hφ.mul (hnp a)).mul (hn a)
  have e1 : T3 A c j b φ = (∑ a, T3 A c j b (fun x => n a x * (n a x * p x * φ x))) +
      T3 A c j b (fun x => q x * φ x) := by
    rw [← T3_sum A c j b t1, ← T3_add A c j b]
    · congr 1
      funext x
      have : ∑ a, n a x * (n a x * p x * φ x) = (∑ a, n a x ^ 2) * p x * φ x := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this]
      simp only [q]
      ring
    · refine ⟨ContDiff.sum fun a _ => (t1 a).1, ?_, ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 fun x hx => ?_
        by_contra h0
        exact hx (by simp [image_eq_zero_of_notMem_tsupport h0])
      · refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans hφ.2.2
        by_contra h0
        exact hx (by simp [image_eq_zero_of_notMem_tsupport h0])
    · exact hφ.mul hq
  have e2 a : T3 A c a b (fun x => n j x * (n a x * p x * φ x)) =
      T3 A c b a (fun x => n a x * (n j x * p x * φ x)) := by
    rw [T3_sym]
    congr 1
    funext x
    ring
  have e3 a : T3 A c a a (fun x => n b x * (n j x * p x * φ x)) =
      T3 A c a a (fun x => n b x * (n j x * p x) * φ x) := by
    congr 1
    funext x
    ring
  rw [e1]
  simp only [n] at e2 e3 ⊢
  simp only [Finset.sum_sub_distrib, e2, e3]
  ring

end fam

end Neum3

open Neum3 in
/-- `H³` regularity for the Neumann problem on a `C³` domain. -/
private theorem neumann_H3 (D : C2Domain d) (hd : 0 < d) (hρ3 : ContDiff ℝ 3 D.ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v : E d → ℝ) (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ) (g : E d → ℝ)
      (Dg : Fin d → E d → ℝ),
      IsH1 D.carrier v Dv → (∀ i, IsH1 D.carrier (Dv i) (D2v i)) → IsH1 D.carrier g Dg →
      (∀ η, IsTestFunctionOn univ η → ∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i η x =
        ∫ x in D.carrier, g x * η x) →
      ∃ D3v : Fin d → Fin d → Fin d → E d → ℝ, (∀ i j, IsH1 D.carrier (D2v i j) (D3v i j)) ∧
        ∀ i j k, nrm D.carrier (D3v i j k) ≤
          C * (nrm D.carrier g + ∑ i, nrm D.carrier (Dg i) + nrm D.carrier v +
            ∑ i, nrm D.carrier (Dv i) + ∑ i, ∑ j, nrm D.carrier (D2v i j)) := by
  choose K hK0 hK using fun c j b => T3_UT (D := D) hd hρ3 c j b
  have hC i j k : K k i j ≤ ∑ c, ∑ j, ∑ b, K c j b := by
    refine (Finset.single_le_sum (f := fun b => K k i b) (fun b _ => hK0 k i b)
      (Finset.mem_univ j)).trans ?_
    refine (Finset.single_le_sum (f := fun i => ∑ b, K k i b)
      (fun i _ => Finset.sum_nonneg fun b _ => hK0 k i b) (Finset.mem_univ i)).trans ?_
    exact Finset.single_le_sum (f := fun k => ∑ i, ∑ b, K k i b)
      (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => hK0 k i b)
      (Finset.mem_univ k)
  have hC0 : 0 ≤ ∑ c, ∑ j, ∑ b, K c j b := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => hK0 k i b
  refine ⟨∑ c, ∑ j, ∑ b, K c j b, hC0, fun v Dv D2v g Dg hv hD hg heq => ?_⟩
  have p0 := Half.nrm_nonneg D.carrier
  have s1 : 0 ≤ ∑ i, nrm D.carrier (Dg i) := Finset.sum_nonneg fun i _ => p0 _
  have s2 : 0 ≤ ∑ i, nrm D.carrier (Dv i) := Finset.sum_nonneg fun i _ => p0 _
  have s3 : 0 ≤ ∑ i, ∑ j, nrm D.carrier (D2v i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => p0 _
  have b1 i : nrm D.carrier (Dg i) ≤ ∑ i, nrm D.carrier (Dg i) :=
    Finset.single_le_sum (f := fun i => nrm D.carrier (Dg i)) (fun i _ => p0 _) (Finset.mem_univ i)
  have b2 i : nrm D.carrier (Dv i) ≤ ∑ i, nrm D.carrier (Dv i) :=
    Finset.single_le_sum (f := fun i => nrm D.carrier (Dv i)) (fun i _ => p0 _) (Finset.mem_univ i)
  have b3 i j : nrm D.carrier (D2v i j) ≤ ∑ i, ∑ j, nrm D.carrier (D2v i j) :=
    (Finset.single_le_sum (f := fun j => nrm D.carrier (D2v i j)) (fun j _ => p0 _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i => ∑ j, nrm D.carrier (D2v i j))
        (fun i _ => Finset.sum_nonneg fun j _ => p0 _) (Finset.mem_univ i))
  have q1 := p0 g
  have q2 := p0 v
  let A : Dat D := ⟨v, Dv, D2v, g, Dg, _, hv, hD, hg, heq,
    fun i => (b2 i).trans (by linarith : _ ≤ nrm D.carrier g + ∑ i, nrm D.carrier (Dg i) +
      nrm D.carrier v + ∑ i, nrm D.carrier (Dv i) + ∑ i, ∑ j, nrm D.carrier (D2v i j)),
    fun i j => (b3 i j).trans (by linarith), by linarith, fun i => (b1 i).trans (by linarith)⟩
  have hN : 0 ≤ A.N := A.N_nonneg
  have hex i j k := weak_of_bound D.isOpen (f := D2v i j) (i := k) ((hD i).2 j).1
    (mul_nonneg hC0 hN) (fun η hη => (hK k i j A η
      ⟨hη.1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)), hη.2⟩).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC i j k) hN) (p0 _)))
  choose D3v h1 h2 h3 using hex
  exact ⟨D3v, fun i j => ⟨((hD i).2 j).1, fun k => ⟨h1 i j k, h2 i j k⟩⟩, h3⟩

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Parab
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem ac_of_dominated {g G : ℝ → ℝ} {a b C : ℝ} (hC : 0 ≤ C)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (h : ∀ s ∈ uIcc a b, ∀ r ∈ uIcc a b, |g s - g r| ≤ C * |G s - G r|) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := hG (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun I hI hIδ => ?_⟩
  have h1 := hδG I hI hIδ
  have hmem := hI.1
  calc ∑ i ∈ Finset.range I.1, dist (g (I.2 i).1) (g (I.2 i).2)
      ≤ ∑ i ∈ Finset.range I.1, C * dist (G (I.2 i).1) (G (I.2 i).2) :=
        Finset.sum_le_sum fun i hi => h _ (hmem i hi).1 _ (hmem i hi).2
    _ = C * ∑ i ∈ Finset.range I.1, dist (G (I.2 i).1) (G (I.2 i).2) := by rw [Finset.mul_sum]
    _ ≤ (C + 1) * ∑ i ∈ Finset.range I.1, dist (G (I.2 i).1) (G (I.2 i).2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => dist_nonneg)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = ε := by field_simp

omit [CompleteSpace H] in
private theorem prim_continuousOn {S : ℝ} (hS : 0 ≤ S) {x f : ℝ → H} {x₀ : H}
    (hf : IntervalIntegrable f volume 0 S)
    (hx : ∀ t ∈ Icc 0 S, x t = x₀ + ∫ s in (0 : ℝ)..t, f s) : ContinuousOn x (Icc 0 S) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  rw [uIcc_of_le hS] at h1
  exact (continuousOn_const.add h1).congr hx

/-- The norm square of an absolutely continuous Hilbert space valued function. -/
private theorem norm_sq_prim {S : ℝ} (hS : 0 ≤ S) {x f : ℝ → H} {x₀ : H}
    (hf : IntervalIntegrable f volume 0 S)
    (hx : ∀ t ∈ Icc 0 S, x t = x₀ + ∫ s in (0 : ℝ)..t, f s) :
    IntervalIntegrable (fun s => 2 * inner ℝ (x s) (f s)) volume 0 S ∧
    ∀ t ∈ Icc 0 S, ‖x t‖ ^ 2 = ‖x₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, 2 * inner ℝ (x s) (f s) := by
  let Y (s : ℝ) : H := x₀ + ∫ r in (0 : ℝ)..s, f r
  have hsub {s r : ℝ} (hs : s ∈ uIcc 0 S) (hr : r ∈ uIcc 0 S) : Y s - Y r = ∫ v in r..s, f v := by
    have e1 := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hs)
    have e2 := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hr)
    simp only [Y, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left e1 e2
  have hYc : ContinuousOn Y (uIcc 0 S) := by
    rw [uIcc_of_le hS]
    exact prim_continuousOn hS hf fun t _ => rfl
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hYc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 left_mem_uIcc)
  have hG := hf.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hac : AbsolutelyContinuousOnInterval (fun s => ‖Y s‖ ^ 2) 0 S := by
    refine ac_of_dominated (C := 2 * R) (by positivity) hG fun s hs r hr => ?_
    have e1 := hf.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hs)
    have e2 := hf.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hr)
    rw [intervalIntegral.integral_interval_sub_left e1 e2]
    have h1 : ‖Y s - Y r‖ ≤ |∫ v in r..s, ‖f v‖| := by
      rw [hsub hs hr]; exact intervalIntegral.norm_integral_le_abs_integral_norm
    have h2 : ‖Y s‖ ^ 2 - ‖Y r‖ ^ 2 = (‖Y s‖ + ‖Y r‖) * (‖Y s‖ - ‖Y r‖) := by ring
    rw [h2, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [hR s hs, hR r hr])
      ((abs_norm_sub_norm_le _ _).trans h1) (abs_nonneg _) (by positivity)
  have hder : ∀ᵐ s, s ∈ uIcc 0 S →
      deriv (fun s => ‖Y s‖ ^ 2) s = 2 * inner ℝ (Y s) (f s) := by
    filter_upwards [hf.ae_hasDerivAt_integral] with s hs hmem
    have h1 : HasDerivAt Y (f s) s := (hs hmem 0 left_mem_uIcc).const_add _
    exact h1.norm_sq.deriv
  have hYx : ∀ s ∈ Icc 0 S, Y s = x s := fun s hs => (hx s hs).symm
  have hu := uIcc_of_le hS
  have hder' : ∀ᵐ s, s ∈ uIoc 0 S →
      deriv (fun s => ‖Y s‖ ^ 2) s = 2 * inner ℝ (x s) (f s) := by
    filter_upwards [hder] with s hs hmem
    have h1 := uIoc_subset_uIcc hmem
    rw [hs h1, hYx s (hu ▸ h1)]
  refine ⟨hac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hder'),
    fun t ht => ?_⟩
  have ht' : uIcc 0 t ⊆ uIcc 0 S := uIcc_subset_uIcc left_mem_uIcc (hu ▸ ht)
  have h2 := (hac.mono ht').integral_deriv_eq_sub
  have h3 : ∫ s in (0 : ℝ)..t, deriv (fun s => ‖Y s‖ ^ 2) s =
      ∫ s in (0 : ℝ)..t, 2 * inner ℝ (x s) (f s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hder'] with s hs hmem
    refine hs ?_
    rw [uIoc_of_le ht.1] at hmem
    rw [uIoc_of_le hS]
    exact ⟨hmem.1, hmem.2.trans ht.2⟩
  rw [h3] at h2
  have h4 : Y 0 = x₀ := by simp [Y]
  rw [h2, h4, hYx t ht]
  ring

omit [InnerProductSpace ℝ K] in
/-- Energy inequality in integrated form. -/
private theorem energy_gronwall {S c A : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) {x f : ℝ → H} {x₀ : H}
    {q : ℝ → K}
    {φ : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 S)
    (hx : ∀ t ∈ Icc 0 S, x t = x₀ + ∫ s in (0 : ℝ)..t, f s)
    (hq : IntervalIntegrable (fun t => ‖q t‖ ^ 2) volume 0 S)
    (hφ : IntervalIntegrable φ volume 0 S) (hφA : ∀ t ∈ Icc 0 S, ∫ s in (0 : ℝ)..t, φ s ≤ A)
    (h : ∀ᵐ t, t ∈ Ioo 0 S → 2 * inner ℝ (x t) (f t) + ‖q t‖ ^ 2 ≤ φ t + c * ‖x t‖ ^ 2) :
    (∀ t ∈ Icc 0 S, ‖x t‖ ^ 2 ≤ (‖x₀‖ ^ 2 + A) * Real.exp (c * S)) ∧
      ∫ s in (0 : ℝ)..S, ‖q s‖ ^ 2 ≤ (‖x₀‖ ^ 2 + A) * (1 + c * S * Real.exp (c * S)) := by
  obtain ⟨hi, hn⟩ := norm_sq_prim hS hf hx
  have hxc := prim_continuousOn hS hf hx
  have hx2 : ContinuousOn (fun t => ‖x t‖ ^ 2) (Icc 0 S) := hxc.norm.pow 2
  have hx2i : IntervalIntegrable (fun t => ‖x t‖ ^ 2) volume 0 S :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hS])
  have sub {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 S) {t : ℝ} (ht : t ∈ Icc 0 S) :
      IntervalIntegrable g volume 0 t :=
    hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hS]))
  have key (t : ℝ) (ht : t ∈ Icc 0 S) : ‖x t‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2 ≤
      (‖x₀‖ ^ 2 + A) + c * ∫ s in (0 : ℝ)..t, ‖x s‖ ^ 2 := by
    have h1 : ∫ s in (0 : ℝ)..t, (2 * inner ℝ (x s) (f s) + ‖q s‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t, (φ s + c * ‖x s‖ ^ 2) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 ((sub hi ht).add (sub hq ht))
        ((sub hφ ht).add ((sub hx2i ht).const_mul c)) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have e0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
      have e1 : ∀ᵐ s : ℝ, s ≠ S := by simp [ae_iff, measure_singleton]
      filter_upwards [h, e0, e1] with s hs h0 h1 hm
      exact hs ⟨lt_of_le_of_ne hm.1 (Ne.symm h0), lt_of_le_of_ne (hm.2.trans ht.2) h1⟩
    rw [intervalIntegral.integral_add (sub hi ht) (sub hq ht),
      intervalIntegral.integral_add (sub hφ ht) ((sub hx2i ht).const_mul c),
      intervalIntegral.integral_const_mul c] at h1
    linarith [hn t ht, hφA t ht]
  have hq0 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ∫ s in (0 : ℝ)..t, ‖q s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  have hA : 0 ≤ ‖x₀‖ ^ 2 + A := by
    have := hφA 0 ⟨le_rfl, hS⟩
    rw [intervalIntegral.integral_same] at this
    positivity
  have hG := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral
    (u := fun t => ‖x t‖ ^ 2) (a := ‖x₀‖ ^ 2 + A) (K := c) (T := S) hc
    hx2.integrableOn_Icc (fun t _ => sq_nonneg _)
    (fun t ht => by linarith [key t ht, hq0 ht.1])
  have hb (t : ℝ) (ht : t ∈ Icc 0 S) : ‖x t‖ ^ 2 ≤ (‖x₀‖ ^ 2 + A) * Real.exp (c * S) := by
    refine (hG t ht).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hc)
  refine ⟨hb, ?_⟩
  have h1 := key S ⟨hS, le_rfl⟩
  have h2 : ∫ s in (0 : ℝ)..S, ‖x s‖ ^ 2 ≤ S * ((‖x₀‖ ^ 2 + A) * Real.exp (c * S)) := by
    have := intervalIntegral.integral_mono_on hS hx2i
      (intervalIntegrable_const (c := (‖x₀‖ ^ 2 + A) * Real.exp (c * S))) hb
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  nlinarith [sq_nonneg ‖x S‖]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Parab

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Parab
section Shift
variable {X : Type*} [NormedAddCommGroup X] {T h : ℝ}

private theorem intervalIntegrable_of_memLp (hT : 0 ≤ T) {g : ℝ → X}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) : IntervalIntegrable g volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 (hg.integrable one_le_two)

private theorem intervalIntegrable_sq (hT : 0 ≤ T) {g : ℝ → X}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hg.norm.integrable_sq

private theorem measurePreserving_shift (T h : ℝ) : MeasurePreserving (fun t : ℝ => t + h)
    (volume.restrict (Ioo 0 (T - h))) (volume.restrict (Ioo h T)) := by
  have h1 := (measurePreserving_add_right volume h).restrict_preimage
    (measurableSet_Ioo (a := h) (b := T))
  have h2 : (fun t : ℝ => t + h) ⁻¹' Ioo h T = Ioo 0 (T - h) := by
    ext t
    simp [lt_sub_iff_add_lt]
  rwa [h2] at h1

private theorem memLp_shift (hh : 0 ≤ h) {g : ℝ → X} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => g (t + h)) 2 (volume.restrict (Ioo 0 (T - h))) :=
  (hg.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hh) le_rfl)).comp_measurePreserving
    (measurePreserving_shift T h)

private theorem ae_shift (hh : 0 ≤ h) {Q : ℝ → Prop} (hQ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Q t) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - h))), Q (t + h) :=
  (measurePreserving_shift T h).quasiMeasurePreserving.ae
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hh) le_rfl) hQ)

private theorem ae_shorten (hh : 0 ≤ h) {Q : ℝ → Prop}
    (hQ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Q t) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - h))), Q t :=
  ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl) hQ

private theorem memLp_shorten (hh : 0 ≤ h) {g : ℝ → X} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    :
    MemLp g 2 (volume.restrict (Ioo 0 (T - h))) :=
  hg.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl)

private theorem memLp_dq (hh : 0 ≤ h) {g : ℝ → X} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t => g (t + h) - g t) 2 (volume.restrict (Ioo 0 (T - h))) :=
  (memLp_shift hh hg).sub (memLp_shorten hh hg)

/-- Increments of a sliding window integral. -/
private theorem window [NormedSpace ℝ X] (hh : 0 ≤ h) {f : ℝ → X}
    (hf : IntervalIntegrable f volume 0 T) {t : ℝ} (ht : t ∈ Icc 0 (T - h)) :
    ∫ s in t..(t + h), f s = (∫ s in (0 : ℝ)..h, f s) +
      ∫ s in (0 : ℝ)..t, (f (s + h) - f s) := by
  obtain ⟨h0, h1⟩ := ht
  have hT : 0 ≤ T := by linarith
  have ii {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : IntervalIntegrable f volume a b :=
    hf.mono_set (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc ha hb)
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have mt : t ∈ Icc 0 T := ⟨h0, by linarith⟩
  have mh : h ∈ Icc 0 T := ⟨hh, by linarith⟩
  have mth : t + h ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hs : IntervalIntegrable (fun s => f (s + h)) volume 0 t := by
    have := (ii mh mth).comp_add_right h
    simpa using this
  rw [intervalIntegral.integral_sub hs (ii m0 mt), intervalIntegral.integral_comp_add_right,
    zero_add, ← intervalIntegral.integral_add_adjacent_intervals (ii mt m0) (ii m0 mth),
    ← intervalIntegral.integral_add_adjacent_intervals (ii m0 mh) (ii mh mth),
    intervalIntegral.integral_symm 0 t]
  abel

end Shift

section Limit
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem sq_norm_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → K}
    (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

/-- Bounded difference quotients in time give a time derivative in the graph space. -/
private theorem dq_limit [CompleteSpace H] [CompleteSpace K] {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {Γ : Submodule ℝ (H × K)} (hΓ : IsClosed (Γ : Set (H × K))) {y₀ : H} {y y' : ℝ → H}
    {p : ℝ → K} (hy' : MemLp y' 2 (volume.restrict (Ioo 0 T)))
    (hp : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hy : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, y' s)
    (hg : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (y t, p t) ∈ Γ)
    (h1 : ∀ h ∈ Ioo 0 T, ∀ t ∈ Icc 0 (T - h), ‖y (t + h) - y t‖ ≤ M * h)
    (h2 : ∀ h ∈ Ioo 0 T, ∫ t in Ioo 0 (T - h), ‖p (t + h) - p t‖ ^ 2 ≤ M ^ 2 * h ^ 2) :
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖y' t‖ ≤ M) ∧
      ∃ p' : ℝ → K, MemLp p' 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (y' t, p' t) ∈ Γ) ∧
        ∫ t in Ioo 0 T, ‖p' t‖ ^ 2 ≤ M ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let r (n : ℕ) : ℝ := T / ((n : ℝ) + 2)
  have hr0 n : 0 < r n := by positivity
  have hrT n : r n < T := div_lt_self hT (by have := n.cast_nonneg (α := ℝ); linarith)
  have hrI n : r n ∈ Ioo 0 T := ⟨hr0 n, hrT n⟩
  have hrl : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let J (n : ℕ) : Set ℝ := Ioo 0 (T - r n)
  let a (n : ℕ) : ℝ → H := (J n).indicator fun t => (r n)⁻¹ • (y (t + r n) - y t)
  let b (n : ℕ) : ℝ → K := (J n).indicator fun t => (r n)⁻¹ • (p (t + r n) - p t)
  have hJ (n : ℕ) : J n ⊆ Ioo 0 T := Ioo_subset_Ioo_right (by linarith [hr0 n])
  have hJμ n : μ.restrict (J n) = volume.restrict (J n) := by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (hJ n)]
  have hbm n : MemLp (b n) 2 μ := by
    rw [memLp_indicator_iff_restrict (measurableSet_Ioo (a := 0) (b := T - r n)).nullMeasurableSet,
      hJμ]
    exact MemLp.const_smul (memLp_dq (hr0 n).le hp) (r n)⁻¹
  -- the pairs lie in the graph
  have hab n : ∀ᵐ t ∂μ, (a n t, b n t) ∈ Γ := by
    have e1 := ae_shift (hr0 n).le hg
    have e2 := ae_shorten (hr0 n).le hg
    rw [ae_restrict_iff' measurableSet_Ioo] at e1 e2
    filter_upwards [ae_restrict_of_ae e1, ae_restrict_of_ae e2] with t h3 h4
    by_cases ht : t ∈ J n
    · simp only [a, b, indicator_of_mem ht]
      exact Γ.smul_mem _ (Γ.sub_mem (h3 ht) (h4 ht))
    · simp only [a, b, indicator_of_notMem ht]
      exact Γ.zero_mem
  -- pointwise convergence of the difference quotients of `y`
  have hal : ∀ᵐ t ∂μ, Tendsto (fun n => a n t) atTop (𝓝 (y' t)) := by
    refine (ae_restrict_iff' (μ := volume) measurableSet_Ioo).2 ?_
    filter_upwards [(intervalIntegrable_of_memLp hT.le hy').ae_hasDerivAt_integral] with t hd ht
    have hu := uIcc_of_le hT.le
    have hd' := hd (by rw [hu]; exact ⟨ht.1.le, ht.2.le⟩) 0 left_mem_uIcc
    have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 hd').comp
      (tendsto_nhdsWithin_iff.2 ⟨hrl, Eventually.of_forall fun n => (hr0 n).ne'⟩)
    refine h3.congr' ?_
    filter_upwards [hrl.eventually (gt_mem_nhds (sub_pos.2 ht.2))] with n hn
    have hm : t ∈ J n := ⟨ht.1, by linarith⟩
    simp only [Function.comp_apply, a, indicator_of_mem hm]
    rw [hy _ ⟨by linarith [ht.1, hr0 n], by linarith⟩, hy _ ⟨ht.1.le, ht.2.le⟩,
      add_sub_add_left_eq_sub]
  have hay n t : ‖a n t‖ ≤ M := by
    by_cases ht : t ∈ J n
    · simp only [a, indicator_of_mem ht, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (hr0 n)]
      rw [inv_mul_le_iff₀ (hr0 n), mul_comm]
      exact h1 _ (hrI n) t ⟨ht.1.le, ht.2.le⟩
    · simp only [a, indicator_of_notMem ht, norm_zero, hM]
  refine ⟨hal.mono fun t ht => le_of_tendsto ht.norm (Eventually.of_forall fun n => hay n t), ?_⟩
  -- the sequence in `L²`
  let x (n : ℕ) : Lp K 2 μ := (hbm n).toLp (b n)
  have hxn n : ‖x n‖ ≤ M := by
    refine abs_le_of_sq_le_sq' ?_ hM |>.2
    rw [sq_norm_toLp]
    have e1 : ∀ t, ‖b n t‖ ^ 2 =
        (J n).indicator (fun t => (r n)⁻¹ ^ 2 * ‖p (t + r n) - p t‖ ^ 2) t := fun t => by
      by_cases ht : t ∈ J n
      · simp only [b, indicator_of_mem ht, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos (hr0 n), mul_pow]
      · simp only [b, indicator_of_notMem ht, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    simp only [e1]
    rw [integral_indicator measurableSet_Ioo, hJμ, integral_const_mul]
    have h3 := h2 _ (hrI n)
    calc (r n)⁻¹ ^ 2 * ∫ t in J n, ‖p (t + r n) - p t‖ ^ 2
        ≤ (r n)⁻¹ ^ 2 * (M ^ 2 * r n ^ 2) := by gcongr
      _ = M ^ 2 := by have := (hr0 n).ne'; field_simp
  obtain ⟨φ, hφ, z, hz⟩ :=
    MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted.banach_saks (x := x)
      (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨n, rfl⟩; exact hxn n⟩)
  have hzn : ‖z‖ ≤ M := by
    refine le_of_tendsto hz.norm (Eventually.of_forall fun n => ?_)
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hM
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hn'.le, inv_mul_le_iff₀ hn']
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hxn (φ i)).trans ?_)
    simp
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  have hav (n : ℕ) : ∀ᵐ t ∂μ, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x (φ i) : Lp K 2 μ) t =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, b (φ i) t := by
    have e1 : ∀ᵐ t ∂μ, ∀ i, x (φ i) t = b (φ i) t :=
      ae_all_iff.2 fun i => (hbm (φ i)).coeFn_toLp
    filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (∑ i ∈ Finset.range n, x (φ i)),
      Lp.coeFn_fun_finsetSum (Finset.range n) fun i => x (φ i), e1] with t h3 h4 h5
    rw [h3, Pi.smul_apply, h4]
    simp only [h5]
  refine ⟨z, Lp.memLp z, ?_, ?_⟩
  · filter_upwards [hal, hlim, ae_all_iff.2 hav, ae_all_iff.2 hab] with t h3 h4 h5 h6
    have h7 : Tendsto (fun i => (((ns i : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (ns i), a (φ j) t,
        ((ns i : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (ns i), b (φ j) t)) atTop (𝓝 (y' t, z t)) :=
      ((h3.comp hφ.tendsto_atTop).cesaro_smul.comp hns.tendsto_atTop).prodMk_nhds
        (h4.congr fun i => h5 (ns i))
    refine hΓ.mem_of_tendsto h7 (Eventually.of_forall fun i => ?_)
    have h8 := Γ.smul_mem ((ns i : ℕ) : ℝ)⁻¹
      (Γ.sum_mem fun j (_ : j ∈ Finset.range (ns i)) => h6 (φ j))
    have h9 : ((ns i : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (ns i), (a (φ j) t, b (φ j) t) =
        (((ns i : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (ns i), a (φ j) t,
          ((ns i : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (ns i), b (φ j) t) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rwa [h9] at h8
  · have h3 := sq_norm_toLp (Lp.memLp z)
    rw [Lp.toLp_coeFn] at h3
    calc ∫ t in Ioo 0 T, ‖z t‖ ^ 2 = ‖z‖ ^ 2 := h3.symm
      _ ≤ M ^ 2 := by gcongr

end Limit
end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Parab

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Abstract parabolic trajectory: `y' + A y = F` in weak form on the graph `Γ` of the gradient. -/
private structure ATraj (Γ : Submodule ℝ (H × K)) (T : ℝ) (y₀ : H) (y y' : ℝ → H) (p : ℝ → K)
    (F : ℝ → H) : Prop where
  y'_mem : MemLp y' 2 (volume.restrict (Ioo 0 T))
  p_mem : MemLp p 2 (volume.restrict (Ioo 0 T))
  F_mem : MemLp F 2 (volume.restrict (Ioo 0 T))
  prim : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in Ioc 0 t, y' s
  graph : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (y t, p t) ∈ Γ
  eq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v ∈ Γ,
    inner ℝ (y' t) v.1 + inner ℝ (p t) v.2 = inner ℝ (F t) v.1

namespace Parab

omit [CompleteSpace H] [CompleteSpace K] in
private theorem ATraj.prim' {Γ : Submodule ℝ (H × K)} {T : ℝ} {y₀ : H} {y y' : ℝ → H} {p : ℝ → K}
    {F : ℝ → H} (h : ATraj Γ T y₀ y y' p F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = y₀ + ∫ s in (0 : ℝ)..t, y' s := by
  rw [h.prim t ht, intervalIntegral.integral_of_le ht.1]

omit [InnerProductSpace ℝ K] [CompleteSpace K] in
/-- The energy inequality with hypotheses on the open interval. -/
private theorem energy_ioo {S c A : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) {x f : ℝ → H} {x₀ : H} {q : ℝ → K}
    {φ : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 S)
    (hx : ∀ t ∈ Icc 0 S, x t = x₀ + ∫ s in (0 : ℝ)..t, f s)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 S)))
    (hφ : IntervalIntegrable φ volume 0 S) (hφA : ∀ t ∈ Icc 0 S, ∫ s in (0 : ℝ)..t, φ s ≤ A)
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 S)),
      2 * inner ℝ (x t) (f t) + ‖q t‖ ^ 2 ≤ φ t + c * ‖x t‖ ^ 2) :
    (∀ t ∈ Icc 0 S, ‖x t‖ ^ 2 ≤ (‖x₀‖ ^ 2 + A) * Real.exp (c * S)) ∧
      ∫ s in Ioo 0 S, ‖q s‖ ^ 2 ≤ (‖x₀‖ ^ 2 + A) * (1 + c * S * Real.exp (c * S)) := by
  have h1 := energy_gronwall hS hc hf hx (intervalIntegrable_sq hS hq) hφ hφA
    ((ae_restrict_iff' measurableSet_Ioo).1 h)
  rwa [intervalIntegral.integral_of_le hS, integral_Ioc_eq_integral_Ioo] at h1

omit [CompleteSpace K] in
/-- The increment over a short initial interval is of the order of its length. -/
private theorem init_bound {Γ : Submodule ℝ (H × K)} {T C₀ : ℝ} {y₀ g₀ : H} {p₀ : K} {y y' : ℝ → H}
    {p : ℝ → K} {F : ℝ → H} (h : ATraj Γ T y₀ y y' p F) (h0 : (y₀, p₀) ∈ Γ)
    (hg : ∀ v ∈ Γ, inner ℝ p₀ v.2 = inner ℝ g₀ v.1)
    (hF : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖F t - g₀‖ ≤ C₀) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    ‖y τ - y₀‖ ^ 2 ≤ Real.exp 1 * C₀ ^ 2 * τ ^ 2 := by
  obtain ⟨hτ0, hτT⟩ := hτ
  have hT : 0 ≤ T := by linarith
  have hsub : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτT.le
  have hf : IntervalIntegrable y' volume 0 τ :=
    intervalIntegrable_of_memLp hτ0.le (h.y'_mem.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hq : MemLp (fun t => p t - p₀) 2 (volume.restrict (Ioo 0 τ)) :=
    (h.p_mem.mono_measure (Measure.restrict_mono hsub le_rfl)).sub (memLp_const p₀)
  have key := energy_ioo (c := τ⁻¹) (A := C₀ ^ 2 * τ * τ) (x := fun t => y t - y₀) (f := y')
    (x₀ := 0) (q := fun t => p t - p₀) (φ := fun _ => C₀ ^ 2 * τ) hτ0.le (by positivity) hf
    (fun t ht => by rw [ATraj.prim' h ⟨ht.1, ht.2.trans hτT.le⟩]; abel) hq
    intervalIntegrable_const (fun t ht => ?_) ?_
  · have h1 := key.1 τ ⟨hτ0.le, le_rfl⟩
    rw [inv_mul_cancel₀ hτ0.ne', norm_zero] at h1
    linarith
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  · have e1 := ae_mono (Measure.restrict_mono hsub le_rfl) h.graph
    have e2 := ae_mono (Measure.restrict_mono hsub le_rfl) h.eq
    have e3 := ae_mono (Measure.restrict_mono hsub le_rfl) hF
    filter_upwards [e1, e2, e3] with t h1 h2 h3
    have h4 := h2 _ (Γ.sub_mem h1 h0)
    have h5 := hg _ (Γ.sub_mem h1 h0)
    simp only [Prod.mk_sub_mk] at h4 h5
    have h6 : inner ℝ (y' t) (y t - y₀) + ‖p t - p₀‖ ^ 2 = inner ℝ (F t - g₀) (y t - y₀) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left (p t), inner_sub_left (F t)]
      linarith
    have h7 : inner ℝ (F t - g₀) (y t - y₀) ≤ C₀ * ‖y t - y₀‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have h8 : 2 * (C₀ * ‖y t - y₀‖) ≤ C₀ ^ 2 * τ + τ⁻¹ * ‖y t - y₀‖ ^ 2 := by
      have h9 : C₀ ^ 2 * τ + τ⁻¹ * ‖y t - y₀‖ ^ 2 - 2 * (C₀ * ‖y t - y₀‖) =
          τ⁻¹ * (C₀ * τ - ‖y t - y₀‖) ^ 2 := by
        field_simp
        ring
      have : 0 ≤ τ⁻¹ * (C₀ * τ - ‖y t - y₀‖) ^ 2 := by positivity
      linarith
    rw [real_inner_comm]
    linarith [sq_nonneg ‖p t - p₀‖]

private theorem norm_le_mul_of_sq {X : Type*} [NormedAddCommGroup X] {v : X} {N h : ℝ} (hh : 0 ≤ h)
    (hN : 0 ≤ N) (H : ‖v‖ ^ 2 ≤ N * h ^ 2) : ‖v‖ ≤ √N * h := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rwa [mul_pow, Real.sq_sqrt hN]

omit [CompleteSpace K] in
private theorem sq_integral_le {G : ℝ → K} {a b : ℝ} (hab : a < b)
    (h1 : IntervalIntegrable G volume a b)
    (h2 : IntervalIntegrable (fun s => ‖G s‖ ^ 2) volume a b) :
    ‖∫ s in a..b, G s‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖G s‖ ^ 2 := by
  have h3 := intervalIntegral.norm_integral_le_integral_norm (f := G) (μ := volume) hab.le
  set I := ∫ s in a..b, ‖G s‖ with hI
  have hba : 0 < b - a := sub_pos.2 hab
  have h4 : 0 ≤ ∫ s in a..b, (‖G s‖ - I / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have h5 : ∫ s in a..b, (‖G s‖ - I / (b - a)) ^ 2 =
      (∫ s in a..b, ‖G s‖ ^ 2) - I ^ 2 / (b - a) := by
    have e : ∀ s, (‖G s‖ - I / (b - a)) ^ 2 =
        ‖G s‖ ^ 2 - 2 * (I / (b - a)) * ‖G s‖ + (I / (b - a)) ^ 2 := fun s => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (h2.sub (h1.norm.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub h2 (h1.norm.const_mul _),
      intervalIntegral.integral_const_mul, ← hI, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have h6 : I ^ 2 ≤ (b - a) * ∫ s in a..b, ‖G s‖ ^ 2 := by
    rw [h5, sub_nonneg, div_le_iff₀ hba] at h4
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans h6

private theorem integral_mem_graph {Γ : Submodule ℝ (H × K)} (hΓ : IsClosed (Γ : Set (H × K)))
    {F : ℝ → H} {G : ℝ → K} {a b : ℝ} (hab : a < b) (hF : IntervalIntegrable F volume a b)
    (hG : IntervalIntegrable G volume a b)
    (h : ∀ᵐ t ∂(volume.restrict (Ioo a b)), (F t, G t) ∈ Γ) :
    (∫ s in a..b, F s, ∫ s in a..b, G s) ∈ Γ := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have h1 : IntegrableOn F (Ioo a b) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hF
  have h2 : IntegrableOn G (Ioo a b) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hG
  have h3 : IntegrableOn (fun t => (F t, G t)) (Ioo a b) := Integrable.prodMk h1 h2
  rw [← integral_pair h1 h2]
  have h4 := Γ.convex.set_average_mem hΓ (by simp [hab]) (by simp) h h3
  rw [setAverage_eq] at h4
  have h5 := Γ.smul_mem (volume.real (Ioo a b)) h4
  rwa [smul_smul, mul_inv_cancel₀, one_smul] at h5
  rw [Real.volume_real_Ioo_of_le hab.le]
  exact (sub_pos.2 hab).ne'

omit [InnerProductSpace ℝ K] [CompleteSpace K] in
private theorem interval_ii {f : ℝ → K} {T a b : ℝ} (hf : IntervalIntegrable f volume 0 T)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : IntervalIntegrable f volume a b := by
  refine hf.mono_set ?_
  rw [uIcc_of_le (ha.1.trans ha.2)]
  exact uIcc_subset_Icc ha hb

end Parab

open Parab

omit [CompleteSpace K] in
/-- Basic energy bound. -/
private theorem abs_energy {T : ℝ} (hT : 0 < T) (C₀ A₀ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (Γ : Submodule ℝ (H × K)) (y₀ : H) (y y' : ℝ → H) (p : ℝ → K) (F : ℝ → H),
      ATraj Γ T y₀ y y' p F → ‖y₀‖ ≤ A₀ → (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖F t‖ ≤ C₀) →
      (∀ t ∈ Icc 0 T, ‖y t‖ ≤ M) ∧ ∫ t in Ioo 0 T, ‖p t‖ ^ 2 ≤ M ^ 2 := by
  set N := (A₀ ^ 2 + C₀ ^ 2 * T) * (1 + (1 + T) * Real.exp T) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨√N, Real.sqrt_nonneg _, fun Γ y₀ y y' p F h hy₀ hF => ?_⟩
  have hsq : ‖y₀‖ ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy₀ 2
  have key := energy_ioo (c := 1) (A := C₀ ^ 2 * T) (φ := fun _ => C₀ ^ 2) hT.le zero_le_one
    (intervalIntegrable_of_memLp hT.le h.y'_mem) (fun t ht => ATraj.prim' h ht) h.p_mem
    intervalIntegrable_const (fun t ht => ?_) ?_
  · simp only [one_mul] at key
    have hE := Real.exp_pos T
    have hB : ‖y₀‖ ^ 2 + C₀ ^ 2 * T ≤ A₀ ^ 2 + C₀ ^ 2 * T := by linarith
    have hB0 : 0 ≤ A₀ ^ 2 + C₀ ^ 2 * T := by positivity
    refine ⟨fun t ht => Real.le_sqrt_of_sq_le ((key.1 t ht).trans ?_), ?_⟩
    · refine mul_le_mul hB ?_ hE.le hB0
      nlinarith
    · rw [Real.sq_sqrt hN0]
      refine key.2.trans (mul_le_mul hB ?_ (by positivity) hB0)
      nlinarith
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  · filter_upwards [h.graph, h.eq, hF] with t h1 h2 h3
    have h4 := h2 _ h1
    simp only at h4
    rw [real_inner_self_eq_norm_sq] at h4
    have h5 : inner ℝ (F t) (y t) ≤ C₀ * ‖y t‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    rw [real_inner_comm]
    nlinarith [sq_nonneg (C₀ - ‖y t‖), sq_nonneg ‖p t‖]

/-- Time regularity when the source is a Lipschitz image of functions in `H¹(0, T)`. -/
private theorem abs_A {T : ℝ} (hT : 0 < T) (C₀ B L : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (Γ : Submodule ℝ (H × K)) (_ : IsClosed (Γ : Set (H × K))) (y₀ g₀ : H) (p₀ : K)
      (y y' : ℝ → H) (p : ℝ → K) (F : ℝ → H),
      ATraj Γ T y₀ y y' p F → (y₀, p₀) ∈ Γ →
      (∀ v ∈ Γ, inner ℝ p₀ v.2 = inner ℝ g₀ v.1) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖F t - g₀‖ ≤ C₀) →
      (∀ h ∈ Ioo 0 T, ∃ ω : ℝ → ℝ, MemLp ω 2 (volume.restrict (Ioo 0 (T - h))) ∧
        ∫ t in Ioo 0 (T - h), ω t ^ 2 ≤ B ^ 2 * h ^ 2 ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - h))),
          ‖F (t + h) - F t‖ ≤ ω t + L * ‖y (t + h) - y t‖) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖y' t‖ ≤ M) ∧
      ∃ p' : ℝ → K, MemLp p' 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (y' t, p' t) ∈ Γ) ∧
        ∫ t in Ioo 0 T, ‖p' t‖ ^ 2 ≤ M ^ 2 := by
  set c := 1 + 2 * |L| with hc
  have hc0 : 0 ≤ c := by positivity
  set N := (Real.exp 1 * C₀ ^ 2 + B ^ 2) * (1 + (1 + c * T) * Real.exp (c * T)) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨√N, Real.sqrt_nonneg _, fun Γ hΓ y₀ g₀ p₀ y y' p F H h0 hg hF hω => ?_⟩
  have hy'i := intervalIntegrable_of_memLp hT.le H.y'_mem
  have main (h : ℝ) (hh : h ∈ Ioo 0 T) : (∀ t ∈ Icc 0 (T - h),
      ‖y (t + h) - y t‖ ^ 2 ≤ N * h ^ 2) ∧
      ∫ t in Ioo 0 (T - h), ‖p (t + h) - p t‖ ^ 2 ≤ N * h ^ 2 := by
    obtain ⟨hh0, hhT⟩ := hh
    have hS : 0 ≤ T - h := by linarith
    obtain ⟨ω, hω1, hω2, hω3⟩ := hω h ⟨hh0, hhT⟩
    have hωi : IntervalIntegrable (fun t => ω t ^ 2) volume 0 (T - h) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hS).2 hω1.integrable_sq
    have hyh := init_bound H h0 hg hF ⟨hh0, hhT⟩
    have key := energy_ioo (c := c) (A := B ^ 2 * h ^ 2) (x := fun t => y (t + h) - y t)
      (f := fun t => y' (t + h) - y' t) (x₀ := y h - y₀) (q := fun t => p (t + h) - p t)
      (φ := fun t => ω t ^ 2) hS hc0
      (intervalIntegrable_of_memLp hS (memLp_dq hh0.le H.y'_mem)) (fun t ht => ?_)
      (memLp_dq hh0.le H.p_mem) hωi (fun t ht => ?_) ?_
    · have hE := Real.exp_pos (c * T)
      have hE' : Real.exp (c * (T - h)) ≤ Real.exp (c * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hc0)
      have hcT : c * (T - h) ≤ c * T := mul_le_mul_of_nonneg_left (by linarith) hc0
      have hcS : 0 ≤ c * (T - h) := by positivity
      have hB : ‖y h - y₀‖ ^ 2 + B ^ 2 * h ^ 2 ≤ (Real.exp 1 * C₀ ^ 2 + B ^ 2) * h ^ 2 := by
        linarith
      have hB0 : 0 ≤ (Real.exp 1 * C₀ ^ 2 + B ^ 2) * h ^ 2 := by positivity
      have hrw : N * h ^ 2 = (Real.exp 1 * C₀ ^ 2 + B ^ 2) * h ^ 2 *
        (1 + (1 + c * T) * Real.exp (c * T)) := by rw [hN]; ring
      have hcTE : 0 ≤ c * T * Real.exp (c * T) := by positivity
      rw [hrw]
      refine ⟨fun t ht => (key.1 t ht).trans (mul_le_mul hB ?_ (Real.exp_pos _).le hB0),
        key.2.trans (mul_le_mul hB ?_ (by positivity) hB0)⟩
      · linarith
      · have := mul_le_mul hcT hE' (Real.exp_pos _).le (hcS.trans hcT)
        linarith
    · have e1 := window hh0.le hy'i ht
      have m1 : t ∈ Icc 0 T := ⟨ht.1, by linarith [ht.2]⟩
      have m2 : t + h ∈ Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have m3 : h ∈ Icc 0 T := ⟨hh0.le, hhT.le⟩
      have hu {s : ℝ} (hs : s ∈ Icc 0 T) : IntervalIntegrable y' volume 0 s :=
        hy'i.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le]))
      rw [ATraj.prim' H m1, ATraj.prim' H m2, ATraj.prim' H m3, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hu m2) (hu m1), e1]
      abel
    · refine le_trans ?_ hω2
      rw [intervalIntegral.integral_of_le ht.1]
      rw [← integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).1 hωi
    · filter_upwards [ae_shift hh0.le H.graph, ae_shorten hh0.le H.graph, ae_shift hh0.le H.eq,
        ae_shorten hh0.le H.eq, hω3] with t g1 g2 e1 e2 h3
      have hm := Γ.sub_mem g1 g2
      have e3 := e1 _ hm
      have e4 := e2 _ hm
      simp only [Prod.mk_sub_mk] at e3 e4
      set X := y (t + h) - y t
      set Q := p (t + h) - p t
      have e5 : inner ℝ (y' (t + h) - y' t) X + ‖Q‖ ^ 2 = inner ℝ (F (t + h) - F t) X := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left (y' (t + h)), inner_sub_left (F (t + h))]
        have : inner ℝ Q Q = inner ℝ (p (t + h)) Q - inner ℝ (p t) Q := inner_sub_left _ _ _
        linarith
      have e6 : inner ℝ (F (t + h) - F t) X ≤ (ω t + L * ‖X‖) * ‖X‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      have e7 : L * ‖X‖ * ‖X‖ ≤ |L| * ‖X‖ ^ 2 := by
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right (le_abs_self L) (sq_nonneg _)
      rw [real_inner_comm]
      nlinarith [sq_nonneg (ω t - ‖X‖), sq_nonneg ‖Q‖]
  exact dq_limit hT (Real.sqrt_nonneg _) hΓ H.y'_mem H.p_mem (fun t ht => ATraj.prim' H ht) H.graph
    (fun h hh t ht => norm_le_mul_of_sq hh.1.le hN0 ((main h hh).1 t ht))
    (fun h hh => by rw [Real.sq_sqrt hN0]; exact (main h hh).2)

/-- Time regularity when the source has a gradient in `L²`. -/
private theorem abs_B {T : ℝ} (hT : 0 < T) (C₀ B : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (Γ : Submodule ℝ (H × K)) (_ : IsClosed (Γ : Set (H × K))) (y₀ g₀ : H) (p₀ : K)
      (y y' : ℝ → H) (p : ℝ → K) (F : ℝ → H) (G : ℝ → K),
      ATraj Γ T y₀ y y' p F → (y₀, p₀) ∈ Γ →
      (∀ v ∈ Γ, inner ℝ p₀ v.2 = inner ℝ g₀ v.1) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖F t - g₀‖ ≤ C₀ ∧ ‖F t‖ ≤ C₀) →
      MemLp G 2 (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (F t, G t) ∈ Γ) →
      ∫ t in Ioo 0 T, ‖G t‖ ^ 2 ≤ B ^ 2 →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖y' t‖ ≤ M) ∧
      ∃ p' : ℝ → K, MemLp p' 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (y' t, p' t) ∈ Γ) ∧
        ∫ t in Ioo 0 T, ‖p' t‖ ^ 2 ≤ M ^ 2 := by
  set N₁ := 2 * C₀ ^ 2 + 2 * (Real.exp 1 * C₀ ^ 2) + B ^ 2 with hN₁
  set N := 2 * C₀ ^ 2 + 2 * N₁ with hN
  have hN₁0 : 0 ≤ N₁ := by positivity
  have hN0 : 0 ≤ N := by positivity
  refine ⟨√N, Real.sqrt_nonneg _, fun Γ hΓ y₀ g₀ p₀ y y' p F G hA h0 hg hF hGm hFG hGB => ?_⟩
  have hy'i := intervalIntegrable_of_memLp hT.le hA.y'_mem
  have hFi := intervalIntegrable_of_memLp hT.le hA.F_mem
  have hGi := intervalIntegrable_of_memLp hT.le hGm
  have hG2 := intervalIntegrable_sq hT.le hGm
  have hrm := hA.F_mem.sub hA.y'_mem
  have hri := intervalIntegrable_of_memLp hT.le hrm
  let Ĝ (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, ‖G s‖ ^ 2
  have hĜc : ContinuousOn Ĝ (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hG2 left_mem_uIcc
    rwa [uIcc_of_le hT.le] at h1
  have hĜi : IntervalIntegrable Ĝ volume 0 T :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT.le])
  have hĜ0 (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ Ĝ t :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have hĜB (t : ℝ) (ht : t ∈ Icc 0 T) : Ĝ t ≤ B ^ 2 := by
    refine le_trans ?_ hGB
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ => sq_nonneg _) hG2
  have main (h : ℝ) (hh : h ∈ Ioo 0 T) : (∀ t ∈ Icc 0 (T - h),
      ‖y (t + h) - y t‖ ^ 2 ≤ N * h ^ 2) ∧
      ∫ t in Ioo 0 (T - h), ‖p (t + h) - p t‖ ^ 2 ≤ N * h ^ 2 := by
    obtain ⟨hh0, hhT⟩ := hh
    have hS : 0 ≤ T - h := by linarith
    have mT {t : ℝ} (ht : t ∈ Icc 0 (T - h)) : t ∈ Icc 0 T ∧ t + h ∈ Icc 0 T :=
      ⟨⟨ht.1, by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
    let r (t : ℝ) : H := F t - y' t
    let R (t : ℝ) : H := ∫ s in t..(t + h), r s
    have hdy {t : ℝ} (ht : t ∈ Icc 0 (T - h)) : y (t + h) - y t = ∫ s in t..(t + h), y' s := by
      have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
      rw [ATraj.prim' hA (mT ht).1, ATraj.prim' hA (mT ht).2, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (interval_ii hy'i m0 (mT ht).2)
          (interval_ii hy'i m0 (mT ht).1)]
    have hR {t : ℝ} (ht : t ∈ Icc 0 (T - h)) :
        y (t + h) - y t = (∫ s in t..(t + h), F s) - R t := by
      rw [hdy ht]
      simp only [R, r]
      rw [intervalIntegral.integral_sub (interval_ii hFi (mT ht).1 (mT ht).2)
        (interval_ii hy'i (mT ht).1 (mT ht).2)]
      abel
    have hF1 {t : ℝ} (ht : t ∈ Icc 0 (T - h)) :
        ‖∫ s in t..(t + h), F s‖ ^ 2 ≤ C₀ ^ 2 * h ^ 2 := by
      have h1 : ‖∫ s in t..(t + h), F s‖ ≤ C₀ * |t + h - t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        have e1 : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hF, e1] with s hs hsT hm
        rw [uIoc_of_le (by linarith)] at hm
        exact (hs ⟨ht.1.trans_lt hm.1, lt_of_le_of_ne (hm.2.trans (mT ht).2.2) hsT⟩).2
      rw [add_sub_cancel_left, abs_of_pos hh0] at h1
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq (u v : H) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    have m00 : (0 : ℝ) ∈ Icc 0 (T - h) := ⟨le_rfl, hS⟩
    have hy0 : y 0 = y₀ := by simpa using ATraj.prim' hA ⟨le_rfl, hT.le⟩
    have hR0 : ‖R 0‖ ^ 2 ≤ (2 * C₀ ^ 2 + 2 * (Real.exp 1 * C₀ ^ 2)) * h ^ 2 := by
      have h1 := init_bound hA h0 hg (hF.mono fun _ ht => ht.1) ⟨hh0, hhT⟩
      have h2 := hR m00
      rw [zero_add, hy0] at h2
      have h3 : R 0 = (∫ s in (0 : ℝ)..h, F s) - (y h - y₀) := by rw [h2]; abel
      have h4 := hF1 m00
      rw [zero_add] at h4
      rw [h3]
      linarith [hsq (∫ s in (0 : ℝ)..h, F s) (y h - y₀)]
    have hφc : ContinuousOn (fun t => h * (Ĝ (t + h) - Ĝ t)) (Icc 0 (T - h)) := by
      refine continuousOn_const.mul (ContinuousOn.sub ?_ (hĜc.mono fun t ht => (mT ht).1))
      exact hĜc.comp (continuous_add_const h).continuousOn fun t ht => (mT ht).2
    have hφ (t : ℝ) (ht : t ∈ Icc 0 (T - h)) :
        ∫ s in (0 : ℝ)..t, h * (Ĝ (s + h) - Ĝ s) ≤ B ^ 2 * h ^ 2 := by
      have e1 := window hh0.le hĜi ht
      have e2 : 0 ≤ ∫ s in (0 : ℝ)..h, Ĝ s :=
        intervalIntegral.integral_nonneg hh0.le fun s hs => hĜ0 s ⟨hs.1, hs.2.trans hhT.le⟩
      have e3 : ∫ s in t..(t + h), Ĝ s ≤ h * B ^ 2 := by
        have := intervalIntegral.integral_mono_on (by linarith : t ≤ t + h)
          (interval_ii hĜi (mT ht).1 (mT ht).2) (intervalIntegrable_const (c := B ^ 2))
          (fun s hs => hĜB s ⟨ht.1.trans hs.1, hs.2.trans (mT ht).2.2⟩)
        rwa [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at this
      rw [intervalIntegral.integral_const_mul]
      have e4 : ∫ s in (0 : ℝ)..t, (Ĝ (s + h) - Ĝ s) ≤ h * B ^ 2 := by linarith
      calc _ ≤ h * (h * B ^ 2) := mul_le_mul_of_nonneg_left e4 hh0.le
        _ = _ := by ring
    have key := energy_ioo (c := 0) (A := B ^ 2 * h ^ 2) (x := R)
      (f := fun t => r (t + h) - r t) (x₀ := R 0) (q := fun t => p (t + h) - p t)
      (φ := fun t => h * (Ĝ (t + h) - Ĝ t)) hS le_rfl
      (intervalIntegrable_of_memLp hS (memLp_dq hh0.le hrm)) (fun t ht => ?_)
      (memLp_dq hh0.le hA.p_mem) (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hS])) hφ ?_
    · simp only [zero_mul, Real.exp_zero, mul_one, add_zero] at key
      have hN1 : ‖R 0‖ ^ 2 + B ^ 2 * h ^ 2 ≤ N₁ * h ^ 2 := by rw [hN₁]; linarith
      have hNe : N * h ^ 2 = 2 * (C₀ ^ 2 * h ^ 2) + 2 * (N₁ * h ^ 2) := by rw [hN]; ring
      refine ⟨fun t ht => ?_, ?_⟩
      · rw [hR ht, hNe]
        linarith [hsq (∫ s in t..(t + h), F s) (R t), hF1 ht, key.1 t ht]
      · have h3 : 0 ≤ C₀ ^ 2 * h ^ 2 := by positivity
        have h4 : 0 ≤ N₁ * h ^ 2 := by positivity
        linarith [key.2]
    · have e1 := window hh0.le hri ht
      simp only [R, r, zero_add]
      exact e1
    · have hmem : ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - h))), t ∈ Ioo 0 (T - h) :=
        ae_restrict_mem measurableSet_Ioo
      filter_upwards [ae_shift hh0.le hA.graph, ae_shorten hh0.le hA.graph, ae_shift hh0.le hA.eq,
        ae_shorten hh0.le hA.eq, hmem] with t g1 g2 e1 e2 ht
      have ht' : t ∈ Icc 0 (T - h) := Ioo_subset_Icc_self ht
      have m1 := (mT ht').1
      have m2 := (mT ht').2
      have hlt : t < t + h := by linarith
      set 𝓖 := ∫ s in t..(t + h), G s with h𝓖
      have hΓ1 : (∫ s in t..(t + h), F s, 𝓖) ∈ Γ := by
        refine integral_mem_graph hΓ hlt (interval_ii hFi m1 m2) (interval_ii hGi m1 m2) ?_
        exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo m1.1 m2.2) le_rfl) hFG
      have hq (v : H × K) (hv : v ∈ Γ) :
          inner ℝ (p (t + h) - p t) v.2 = inner ℝ (r (t + h) - r t) v.1 := by
        have e3 := e1 v hv
        have e4 := e2 v hv
        simp only [r, inner_sub_left]
        linarith
      have e5 := hq _ (Γ.sub_mem g1 g2)
      have e6 := hq _ hΓ1
      simp only [Prod.mk_sub_mk] at e5 e6
      rw [real_inner_self_eq_norm_sq, hR ht', inner_sub_right, ← e6] at e5
      have e7 := real_inner_le_norm (p (t + h) - p t) 𝓖
      have e8 : ‖𝓖‖ ^ 2 ≤ h * (Ĝ (t + h) - Ĝ t) := by
        have h1 := sq_integral_le hlt (interval_ii hGi m1 m2) (interval_ii hG2 m1 m2)
        have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
        rwa [add_sub_cancel_left, ← intervalIntegral.integral_interval_sub_left
          (interval_ii hG2 m0 m2) (interval_ii hG2 m0 m1)] at h1
      rw [real_inner_comm]
      nlinarith [sq_nonneg (‖p (t + h) - p t‖ - ‖𝓖‖)]
  exact dq_limit hT (Real.sqrt_nonneg _) hΓ hA.y'_mem hA.p_mem
    (fun t ht => ATraj.prim' hA ht) hA.graph
    (fun h hh t ht => norm_le_mul_of_sq hh.1.le hN0 ((main h hh).1 t ht))
    (fun h hh => by rw [Real.sq_sqrt hN0]; exact (main h hh).2)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Bridge

section Curry
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν]

/-- A function in `L²` of a product is an `L²`-valued `L²` function of the first variable. -/
private theorem exists_curry [SecondCountableTopology (Lp ℝ 2 ν)] {f : α × β → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) : ∃ F : α → Lp ℝ 2 ν, MemLp F 2 μ ∧
      (∀ᵐ t ∂μ, F t =ᵐ[ν] fun x => f (t, x)) ∧ eLpNorm F 2 μ = eLpNorm f 2 (μ.prod ν) := by
  classical
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
  have hg2 : MemLp g 2 (μ.prod ν) := (memLp_congr_ae hfg).1 hf
  have hgs : ∀ t, StronglyMeasurable fun x => g (t, x) := fun t =>
    hg.comp_measurable measurable_prodMk_left
  let N (c : β → ℝ) (t : α) : ℝ≥0∞ := ∫⁻ x, ‖g (t, x) - c x‖ₑ ^ 2 ∂ν
  have hN : ∀ c : β → ℝ, StronglyMeasurable c → Measurable (N c) := fun c hc =>
    ((hg.sub (hc.comp_measurable measurable_snd)).eNorm.pow_const 2).lintegral_prod_right'
  have hNm : ∀ t, MemLp (fun x => g (t, x)) 2 ν ↔ N 0 t < ⊤ := fun t => by
    have e := Lift.sq_eLp (hgs t).aestronglyMeasurable (μ := ν)
    have e' : N 0 t = eLpNorm (fun x => g (t, x)) 2 ν ^ 2 := by rw [e]; simp [N]
    rw [e']
    exact ⟨fun h => ENNReal.pow_lt_top h.eLpNorm_lt_top, fun h =>
      (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero⟩
  let F (t : α) : Lp ℝ 2 ν :=
    if h : MemLp (fun x => g (t, x)) 2 ν then h.toLp _ else 0
  have hA : MeasurableSet {t | MemLp (fun x => g (t, x)) 2 ν} := by
    simp only [hNm]; exact measurableSet_lt (hN 0 stronglyMeasurable_zero) measurable_const
  have hball : ∀ (c : Lp ℝ 2 ν) (r : ℝ), MeasurableSet (F ⁻¹' ball c r) := by
    intro c r
    obtain ⟨c', hc', hcc⟩ := (Lp.memLp c).aestronglyMeasurable
    have e1 : F ⁻¹' ball c r = ({t | MemLp (fun x => g (t, x)) 2 ν} ∩
        {t | N c' t < ENNReal.ofReal r ^ 2}) ∪ ({t | MemLp (fun x => g (t, x)) 2 ν}ᶜ ∩
          {_t | (0 : Lp ℝ 2 ν) ∈ ball c r}) := by
      ext t
      by_cases ht : MemLp (fun x => g (t, x)) 2 ν
      · have e2 : F t = ht.toLp _ := dite_eq_left ht
        have e3 : edist (F t) c ^ 2 = N c' t := by
          have e4 : c = (Lp.memLp c).toLp c := (Lp.toLp_coeFn c _).symm
          rw [e2, e4, Lp.edist_toLp_toLp, Lift.sq_eLp (ht.sub (Lp.memLp c)).aestronglyMeasurable]
          refine lintegral_congr_ae ?_
          filter_upwards [hcc] with x hx
          simp only [Pi.sub_apply, hx]
        have e5 : F t ∈ ball c r ↔ N c' t < ENNReal.ofReal r ^ 2 := by
          rw [← e3, ENNReal.pow_lt_pow_left_iff two_ne_zero, ← mem_eball,
            eball_ofReal]
        simp [ht, e5]
      · have e2 : F t = 0 := dite_eq_right ht
        simp [ht, e2]
    rw [e1]
    exact (hA.inter (measurableSet_lt (hN c' hc') measurable_const)).union
      (hA.compl.inter (MeasurableSet.const _))
  have hFm : AEStronglyMeasurable F μ := by
    borelize ↥(Lp ℝ 2 ν)
    refine Measurable.aestronglyMeasurable (measurable_of_isOpen fun O hO => ?_)
    obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense (Lp ℝ 2 ν)
    have e1 : O = ⋃ c ∈ S, ⋃ q : ℚ, ⋃ (_ : ball c (q : ℝ) ⊆ O), ball c (q : ℝ) := by
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hy
        obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO y hy
        obtain ⟨c, hc, hyc⟩ := hSd.exists_dist_lt y (half_pos hε)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hyc
        refine ⟨c, hc, q, fun z hz => hεO ?_, hq1⟩
        have h1 := dist_triangle z c y
        have h2 := mem_ball.1 hz
        rw [mem_ball]; rw [dist_comm c y] at h1; linarith
      · rintro ⟨c, -, q, hq, hy⟩; exact hq hy
    rw [e1]
    simp only [preimage_iUnion]
    exact .biUnion hS fun c _ => .iUnion fun q => .iUnion fun _ => hball c q
  have hfin : ∀ᵐ t ∂μ, MemLp (fun x => g (t, x)) 2 ν := by
    have h1 : Integrable (fun p => g p ^ 2) (μ.prod ν) := hg2.integrable_sq
    filter_upwards [h1.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq (hgs t).aestronglyMeasurable).2 ht
  have hnorm : eLpNorm F 2 μ = eLpNorm f 2 (μ.prod ν) := by
    have h2 : eLpNorm F 2 μ ^ 2 = eLpNorm f 2 (μ.prod ν) ^ 2 := by
      rw [eLpNorm_congr_ae hfg, Lift.sq_eLp hFm, Lift.sq_eLp hg.aestronglyMeasurable,
        lintegral_prod _ (hg.eNorm.pow_const 2).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with t ht
      have e2 : F t = ht.toLp _ := dite_eq_left ht
      rw [e2, ← Lift.sq_eLp (hgs t).aestronglyMeasurable, Lp.eNorm_def,
        eLpNorm_congr_ae ht.coeFn_toLp]
    exact le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2.le)
      ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2.ge)
  refine ⟨F, by rw [MemLp, hnorm]; exact hf.eLpNorm_lt_top, ?_, hnorm⟩
  filter_upwards [hfin, Measure.ae_ae_of_ae_prod hfg] with t ht h1
  have e2 : F t = ht.toLp _ := dite_eq_left ht
  rw [e2]
  exact ht.coeFn_toLp.trans (h1.mono fun x hx => hx.symm)

end Curry

variable {d : ℕ}

/-- The Hilbert space `L²(Ω)`. -/
private noncomputable abbrev HS (D : C2Domain d) := Lp ℝ 2 (volume.restrict D.carrier)

private theorem finite_dom (D : C2Domain d) : IsFiniteMeasure (volume.restrict D.carrier) :=
  ⟨by simpa using D.isBounded.measure_lt_top⟩

private theorem curry (D : C2Domain d) (T : ℝ) {f : ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier))) :
    ∃ Y : ℝ → HS D, MemLp Y 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Y t =ᵐ[volume.restrict D.carrier] f t) ∧
      eLpNorm Y 2 (volume.restrict (Ioo 0 T)) = D.l2Q T f := by
  rw [cyl_measure] at hf
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨Y, h1, h2, h3⟩ := exists_curry hf
  exact ⟨Y, h1, h2, by rw [h3, C2Domain.l2Q, cyl_measure]⟩

/-- The Bochner integral of the slices is the slice of the pointwise integral. -/
private theorem bochner_ae (D : C2Domain d) {T : ℝ} {g : ℝ → E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier)))
    {Y : ℝ → HS D} (hY : MemLp Y 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Y t =ᵐ[volume.restrict D.carrier] g t)
    {S : Set ℝ} (hS : S ⊆ Ioc 0 T) :
    (∫ s in S, Y s : HS D) =ᵐ[volume.restrict D.carrier] fun x => ∫ s in S, g s x := by
  have := finite_dom D
  have hle : volume.restrict S ≤ volume.restrict (Ioo 0 T) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact Measure.restrict_mono_set _ hS
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hYi : IntegrableOn Y S := (hY.integrable (by norm_num)).mono_measure hle
  rw [cyl_measure] at hg
  have hgi : Integrable (Function.uncurry g)
      ((volume.restrict S).prod (volume.restrict D.carrier)) :=
    (hg.integrable (by norm_num)).mono_measure (Measure.prod_mono hle le_rfl)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) hgi.integral_prod_right fun A hA hfA => ?_
  rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) hA hfA.ne, ← integral_inner hYi]
  have h1 : ∀ᵐ t ∂(volume.restrict S), inner ℝ (indicatorConstLp 2 hA hfA.ne (1 : ℝ)) (Y t) =
      ∫ x in A, g t x ∂(volume.restrict D.carrier) := by
    filter_upwards [ae_mono hle h] with t ht
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae ht)
  rw [integral_congr_ae h1]
  have h2 : Integrable (Function.uncurry g)
      ((volume.restrict S).prod ((volume.restrict D.carrier).restrict A)) :=
    hgi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact integral_integral_swap h2

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Bridge

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.ParQ

variable {d : ℕ}

/-- The Hilbert space `L²(Ω)`. -/
private noncomputable abbrev HS (D : C2Domain d) := Lp ℝ 2 (volume.restrict D.carrier)

/-- Gradient fields in `L²(Ω)`. -/
private noncomputable abbrev KS (D : C2Domain d) := PiLp 2 (fun _ : Fin d => HS D)

private theorem inner_ae {D : C2Domain d} {a b : HS D} {f g : E d → ℝ}
    (ha : a =ᵐ[volume.restrict D.carrier] f) (hb : b =ᵐ[volume.restrict D.carrier] g) :
    inner ℝ a b = ∫ x in D.carrier, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

private theorem nrm_ae {D : C2Domain d} {a : HS D} {f : E d → ℝ}
    (ha : a =ᵐ[volume.restrict D.carrier] f) : nrm D.carrier f = ‖a‖ := by
  rw [nrm, Lp.norm_def, eLpNorm_congr_ae ha]

private theorem weak_congr {Ω : Set (E d)} {i : Fin d} {f f' g g' : E d → ℝ}
    (hf : f =ᵐ[volume.restrict Ω] f') (hg : g =ᵐ[volume.restrict Ω] g')
    (h : IsWeakPartialDerivOn Ω i f g) : IsWeakPartialDerivOn Ω i f' g' := fun φ hφ => by
  have h1 : ∫ x in Ω, f' x * partialDeriv i φ x = ∫ x in Ω, f x * partialDeriv i φ x :=
    integral_congr_ae (hf.mono fun x hx => by simp only [hx])
  have h2 : ∫ x in Ω, g' x * φ x = ∫ x in Ω, g x * φ x :=
    integral_congr_ae (hg.mono fun x hx => by simp only [hx])
  rw [h1, h2, h φ hφ]

private theorem test_mem {V Ω : Set (E d)} {φ : E d → ℝ} (hφ : IsTestFunctionOn V φ) :
    MemLp φ 2 (volume.restrict Ω) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict _

private theorem test_mem' {V Ω : Set (E d)} {φ : E d → ℝ} (hφ : IsTestFunctionOn V φ)
    (i : Fin d) : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
  (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hφ.2.1.fderiv_apply ℝ _)).restrict _

/-- The functional whose kernel is a weak derivative condition. -/
private noncomputable def wfun (D : C2Domain d)
    (c : Fin d × {φ : E d → ℝ // IsTestFunctionOn D.carrier φ}) : HS D × KS D →L[ℝ] ℝ :=
  (innerSL ℝ ((test_mem' c.2.2 c.1).toLp _)).comp (ContinuousLinearMap.fst ℝ (HS D) (KS D)) +
    ((innerSL ℝ ((test_mem c.2.2).toLp _)).comp
      (PiLp.proj 2 (fun _ : Fin d => HS D) c.1)).comp (ContinuousLinearMap.snd ℝ (HS D) (KS D))

/-- The graph of the weak gradient. -/
private noncomputable def Gam (D : C2Domain d) : Submodule ℝ (HS D × KS D) :=
  ⨅ c, LinearMap.ker (wfun D c).toLinearMap

private theorem gam_closed (D : C2Domain d) : IsClosed (Gam D : Set (HS D × KS D)) := by
  rw [Gam, Submodule.coe_iInf]
  exact isClosed_iInter fun c => (wfun D c).isClosed_ker

private theorem mem_gam {D : C2Domain d} {v : HS D × KS D} :
    v ∈ Gam D ↔ ∀ i, IsWeakPartialDerivOn D.carrier i v.1 (v.2 i) := by
  have key (i : Fin d) (φ : E d → ℝ) (hφ : IsTestFunctionOn D.carrier φ) :
      wfun D (i, ⟨φ, hφ⟩) v = (∫ x in D.carrier, v.1 x * partialDeriv i φ x) +
        ∫ x in D.carrier, v.2 i x * φ x := by
    have h1 := inner_ae (MemLp.coeFn_toLp (test_mem' (Ω := D.carrier) hφ i))
      (Filter.EventuallyEq.refl _ (v.1 : E d → ℝ))
    have h2 := inner_ae (MemLp.coeFn_toLp (test_mem (Ω := D.carrier) hφ))
      (Filter.EventuallyEq.refl _ (v.2 i : E d → ℝ))
    simp only [mul_comm (v.1 _), mul_comm (v.2 i _), ← h1, ← h2]
    rfl
  simp only [Gam, Submodule.mem_iInf]
  refine ⟨fun h i φ hφ => ?_, fun h c => ?_⟩
  · have h1 := LinearMap.mem_ker.1 (h (i, ⟨φ, hφ⟩))
    have h2 := (key i φ hφ).symm.trans h1
    linarith
  · obtain ⟨i, φ, hφ⟩ := c
    refine LinearMap.mem_ker.2 ((key i φ hφ).trans ?_)
    rw [h i φ hφ]
    ring

private theorem density' (D : C2Domain d) {f : E d → ℝ} {Df : Fin d → E d → ℝ}
    (h : IsH1 D.carrier f Df) : ∃ η : ℕ → E d → ℝ, (∀ n, IsTestFunctionOn univ (η n)) ∧
      Tendsto (fun n => eLpNorm (η n - f) 2 (volume.restrict D.carrier)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (partialDeriv i (η n) - Df i) 2 (volume.restrict D.carrier))
        atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hf : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
    refine ⟨fun _ => f, fun _ => ⟨by rw [hf]; exact contDiff_const, .of_compactSpace f,
      subset_univ _⟩,
      by simp, fun i => i.elim0⟩
  · exact density D hd h

/-- Pairs of test functions with their gradients are dense in the graph. -/
private theorem dense_pairs (D : C2Domain d) {v : HS D × KS D} (hv : v ∈ Gam D) :
    ∃ u : ℕ → HS D × KS D, Tendsto u atTop (𝓝 v) ∧ ∀ n, ∃ η : E d → ℝ, IsTestFunctionOn univ η ∧
      (u n).1 =ᵐ[volume.restrict D.carrier] η ∧
      ∀ i, (u n).2 i =ᵐ[volume.restrict D.carrier] partialDeriv i η := by
  obtain ⟨η, hη, h0, h1⟩ := density' D (f := v.1) (Df := fun i => v.2 i)
    ⟨Lp.memLp _, fun i => ⟨Lp.memLp _, mem_gam.1 hv i⟩⟩
  refine ⟨fun n => ((test_mem (hη n)).toLp (η n),
    WithLp.toLp 2 fun i => (test_mem' (hη n) i).toLp (partialDeriv i (η n))),
    ?_, fun n => ⟨η n, hη n, (test_mem (hη n)).coeFn_toLp,
      fun i => (test_mem' (hη n) i).coeFn_toLp⟩⟩
  refine Tendsto.prodMk_nhds ?_ ?_
  · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h0.congr fun n => ?_)
    exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (test_mem (hη n))).symm.sub .rfl)
  · refine ((PiLp.continuous_toLp 2 _).tendsto v.2.ofLp).comp (tendsto_pi_nhds.2 fun i => ?_)
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ((h1 i).congr fun n => ?_)
    exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (test_mem' (hη n) i)).symm.sub .rfl)

/-- An equation tested with test functions holds on the whole graph. -/
private theorem ext_eq {D : C2Domain d} {a c : HS D} {b : KS D} {fa fc : E d → ℝ}
    {fb : Fin d → E d → ℝ} (ha : a =ᵐ[volume.restrict D.carrier] fa)
    (hc : c =ᵐ[volume.restrict D.carrier] fc)
    (hb : ∀ i, b i =ᵐ[volume.restrict D.carrier] fb i)
    (h : ∀ η, IsTestFunctionOn univ η →
      ∫ x in D.carrier, (fa x * η x + ∑ i, fb i x * partialDeriv i η x) =
        ∫ x in D.carrier, fc x * η x) {v : HS D × KS D} (hv : v ∈ Gam D) :
    inner ℝ a v.1 + inner ℝ b v.2 = inner ℝ c v.1 := by
  obtain ⟨u, hu, hη⟩ := dense_pairs D hv
  have h1 : Tendsto (fun n => inner ℝ a (u n).1 + inner ℝ b (u n).2) atTop
      (𝓝 (inner ℝ a v.1 + inner ℝ b v.2)) :=
    ((tendsto_const_nhds.inner ((continuous_fst.tendsto v).comp hu))).add
      (tendsto_const_nhds.inner ((continuous_snd.tendsto v).comp hu))
  have h2 : Tendsto (fun n => inner ℝ c (u n).1) atTop (𝓝 (inner ℝ c v.1)) :=
    tendsto_const_nhds.inner ((continuous_fst.tendsto v).comp hu)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  obtain ⟨η, hη0, h3, h4⟩ := hη n
  have m {a : HS D} {f : E d → ℝ} (ha : a =ᵐ[volume.restrict D.carrier] f) :
      MemLp f 2 (volume.restrict D.carrier) := (memLp_congr_ae ha).1 (Lp.memLp a)
  rw [inner_ae hc h3, inner_ae ha h3, PiLp.inner_apply]
  simp only [fun i => inner_ae (hb i) (h4 i)]
  have e1 : ∫ x in D.carrier, ∑ i, fb i x * partialDeriv i η x =
      ∑ i, ∫ x in D.carrier, fb i x * partialDeriv i η x :=
    integral_finsetSum _ fun i _ => (m (hb i)).integrable_mul (test_mem' hη0 i)
  rw [← h η hη0, ← e1]
  exact integral_add ((m ha).integrable_mul (test_mem hη0))
    (integrable_finsetSum _ fun i _ => (m (hb i)).integrable_mul (test_mem' hη0 i))

/-- Hilbert-valued trajectory of a weak solution of the Neumann problem. -/
private theorem traj {D : C2Domain d} {T : ℝ} {f₀ : E d → ℝ}
    (hf₀ : MemLp f₀ 2 (volume.restrict D.carrier)) {f ft : ℝ → E d → ℝ}
    {Df : Fin d → ℝ → E d → ℝ} {F : ℝ → E d → ℝ} (h : IsParab D T f₀ f ft Df F) :
    ∃ (y y' : ℝ → HS D) (p : ℝ → KS D) (G : ℝ → HS D),
      ATraj (Gam D) T (hf₀.toLp f₀) y y' p G ∧
      (∀ t ∈ Icc 0 T, y t =ᵐ[volume.restrict D.carrier] f t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), y' t =ᵐ[volume.restrict D.carrier] ft t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i, p t i =ᵐ[volume.restrict D.carrier] Df i t) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), G t =ᵐ[volume.restrict D.carrier] F t := by
  obtain ⟨y', hy', hy't, -⟩ := Bridge.curry D T h.time.1
  obtain ⟨G, hG, hGt, -⟩ := Bridge.curry D T h.rhs
  choose p hp hpt _ using fun i => Bridge.curry D T (h.grad i).2.1
  have hpt' := ae_all_iff.2 hpt
  have hy : ∀ t ∈ Icc 0 T, (hf₀.toLp f₀ + ∫ s in Ioc 0 t, y' s : HS D)
      =ᵐ[volume.restrict D.carrier] f t := by
    intro t ht
    filter_upwards [Lp.coeFn_add (hf₀.toLp f₀) (∫ s in Ioc 0 t, y' s), hf₀.coeFn_toLp,
      Bridge.bochner_ae D h.time.1 hy' hy't (Ioc_subset_Ioc_right ht.2), h.time.2 t ht]
        with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
  refine ⟨fun t => hf₀.toLp f₀ + ∫ s in Ioc 0 t, y' s, y', fun t => WithLp.toLp 2 fun i => p i t,
    G, ⟨hy', .of_eval_piLp hp, hG, fun t _ => rfl, ?_, ?_⟩, hy, hy't, hpt', hGt⟩
  · filter_upwards [hpt', ae_all_iff.2 fun i => (h.grad i).2.2, ae_restrict_mem measurableSet_Ioo]
      with t h1 h2 h3
    exact mem_gam.2 fun i => weak_congr (hy t (Ioo_subset_Icc_self h3)).symm (h1 i).symm (h2 i)
  · filter_upwards [hpt', hy't, hGt, h.eq] with t h1 h2 h3 h4 v hv
    exact ext_eq h2 h3 h1 h4 hv

/-- A bound on the cylinder bounds the slices in `L²(Ω)`. -/
private theorem slice_bound (D : C2Domain d) (T C₀ : ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : ℝ → E d → ℝ) (G : ℝ → HS D),
      (∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), |F y.1 y.2| ≤ C₀) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), G t =ᵐ[volume.restrict D.carrier] F t) →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖G t‖ ≤ A := by
  have := Bridge.finite_dom D
  refine ⟨(measureUnivNNReal (volume.restrict D.carrier) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * |C₀|,
    by positivity, fun F G hF hG => ?_⟩
  rw [cyl_measure] at hF
  filter_upwards [Measure.ae_ae_of_ae_prod hF, hG] with t h1 h2
  refine Lp.norm_le_of_ae_bound (abs_nonneg C₀) ?_
  filter_upwards [h1, h2] with x h3 h4
  rw [h4]
  exact h3.trans (le_abs_self C₀)

private theorem elp_le_iff {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {μ : Measure α}
    {f : α → G} (hf : MemLp f 2 μ) {M : ℝ} (hM : 0 ≤ M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal M ↔ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ M ^ 2 := by
  have h1 : eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [Lift.sq_eLp hf.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
      (.of_forall fun x => by positivity)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, h1, ← ENNReal.ofReal_pow hM,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- Return from Hilbert-valued functions to functions on the cylinder. -/
private theorem back (D : C2Domain d) {T M : ℝ} (hM : 0 ≤ M) {ft : ℝ → E d → ℝ}
    (hft : MemLp (Function.uncurry ft) 2 (volume.restrict (cylinder T D.carrier)))
    {y' : ℝ → HS D}
    (hy : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), y' t =ᵐ[volume.restrict D.carrier] ft t)
    (h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖y' t‖ ≤ M)
    (h2 : ∃ p' : ℝ → KS D, MemLp p' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (y' t, p' t) ∈ Gam D) ∧
      ∫ t in Ioo 0 T, ‖p' t‖ ^ 2 ≤ M ^ 2) :
    D.linftyL2 T ft ≤ ENNReal.ofReal M ∧ ∃ Dft : Fin d → ℝ → E d → ℝ,
      (∀ i, D.IsSliceDeriv T i ft (Dft i)) ∧ ∀ i, D.l2Q T (Dft i) ≤ ENNReal.ofReal M := by
  obtain ⟨p', hp, hpG, hpM⟩ := h2
  refine ⟨(linftyL2_le_iff D T hft hM).2 ?_, ?_⟩
  · filter_upwards [hy, h1] with t h3 h4
    rwa [nrm_ae h3]
  have key (i : Fin d) := lift_deriv D T hft i hp.norm (by
    filter_upwards [hy, hpG] with t h3 h4
    refine ⟨p' t i, Lp.memLp _, weak_congr h3 .rfl (mem_gam.1 h4 i), ?_⟩
    rw [nrm_ae (.refl _ _)]
    exact PiLp.norm_apply_le (p' t) i)
  choose Dft h3 h4 using key
  refine ⟨Dft, h3, fun i => (l2Q_le_of_slice D T (h3 i).2.1 (h4 i)).trans ?_⟩
  rw [eLpNorm_norm _ hp.aestronglyMeasurable]
  exact (elp_le_iff hp hM).2 hpM

/-- The initial value of the Neumann class in Hilbert form. -/
private theorem init {D : C2Domain d} {f₀ : E d → ℝ} (h : MemNeumannH2 D.carrier f₀) :
    ∃ (p₀ : KS D) (g₀ : HS D), (h.1.toLp f₀, p₀) ∈ Gam D ∧
      ∀ v ∈ Gam D, inner ℝ p₀ v.2 = inner ℝ g₀ v.1 := by
  obtain ⟨h0, Dv, D2v, h1, h2, h3⟩ := h
  have h4 : MemLp (fun x => -∑ i, D2v i i x) 2 (volume.restrict D.carrier) :=
    (memLp_finsetSum _ fun i _ => (h2 i i).1).neg
  refine ⟨WithLp.toLp 2 fun i => (h1 i).1.toLp (Dv i), h4.toLp _,
    mem_gam.2 fun i => weak_congr h0.coeFn_toLp.symm (h1 i).1.coeFn_toLp.symm (h1 i).2,
    fun v hv => ?_⟩
  have h5 := ext_eq (a := 0) (fa := fun _ => 0) (fb := Dv) (Lp.coeFn_zero _ _ _) h4.coeFn_toLp
    (b := WithLp.toLp 2 fun i => (h1 i).1.toLp (Dv i)) (fun i => (h1 i).1.coeFn_toLp)
    (fun η hη => ?_) hv
  · rwa [inner_zero_left, zero_add] at h5
  · have h6 := h3 η hη
    have i1 : Integrable (fun x => (∑ i, D2v i i x) * η x) (volume.restrict D.carrier) :=
      (memLp_finsetSum _ fun i _ => (h2 i i).1).integrable_mul (test_mem hη)
    have i2 : Integrable (fun x => ∑ i, Dv i x * partialDeriv i η x) (volume.restrict D.carrier) :=
      integrable_finsetSum _ fun i _ => (h1 i).1.integrable_mul (test_mem' hη i)
    rw [integral_add i1 i2] at h6
    simp only [zero_mul, zero_add, neg_mul, integral_neg]
    linarith

private theorem shift_ae {T h : ℝ} (hh : 0 < h) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - h))), P (t + h) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hP ⊢
  filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hP] with t ht h1
  exact ht ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- `L²` bound for the integral over a moving window. -/
private theorem window {β : ℝ → ℝ} (hβ : MemLp β 2 volume) {h : ℝ} (hh : 0 < h) :
    MemLp (fun t => ∫ s in Ioc t (t + h), β s) 2 volume ∧
      eLpNorm (fun t => ∫ s in Ioc t (t + h), β s) 2 volume ≤
        ENNReal.ofReal h * eLpNorm β 2 volume := by
  obtain ⟨g, hg, hβg⟩ := hβ.aestronglyMeasurable
  have e1 : (fun t => ∫ s in Ioc t (t + h), β s) = fun t => ∫ r in Ioc 0 h, g (t + r) := by
    funext t
    rw [setIntegral_congr_ae₀ nullMeasurableSet_Ioc (hβg.mono fun x hx _ => hx),
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_comp_add_left (fun x => g x) t, add_zero]
  have hm : Measurable (Function.uncurry fun t r : ℝ => ‖g (t + r)‖ₑ ^ 2) :=
    (hg.measurable.comp measurable_add).eNorm.pow_const 2
  have hω : StronglyMeasurable fun t => ∫ r in Ioc 0 h, g (t + r) :=
    StronglyMeasurable.integral_prod_right (f := fun t r => g (t + r))
      (hg.comp_measurable measurable_add)
  have hfin : volume (Ioc 0 h) = ENNReal.ofReal h := by simp
  have key : eLpNorm (fun t => ∫ r in Ioc 0 h, g (t + r)) 2 volume ≤
      ENNReal.ofReal h * eLpNorm β 2 volume := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, Lift.sq_eLp hω.aestronglyMeasurable, mul_pow,
      eLpNorm_congr_ae hβg, Lift.sq_eLp hg.aestronglyMeasurable]
    have hpt (t : ℝ) : ‖∫ r in Ioc 0 h, g (t + r)‖ₑ ^ 2 ≤
        ENNReal.ofReal h * ∫⁻ r in Ioc 0 h, ‖g (t + r)‖ₑ ^ 2 := by
      have hgt : AEStronglyMeasurable (fun r => g (t + r)) (volume.restrict (Ioc 0 h)) :=
        (hg.comp_measurable (measurable_const_add t)).aestronglyMeasurable
      have h1 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ioc 0 h))
        fun r => g (t + r)
      have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
        (by norm_num) hgt
      rw [eLpNorm_one_eq_lintegral_eNorm hgt] at h2
      calc _ ≤ _ := ENNReal.pow_le_pow_left (h1.trans h2)
        _ = _ := by
          rw [mul_pow, Lift.sq_eLp hgt, Measure.restrict_apply_univ, hfin, mul_comm,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
    calc _ ≤ ∫⁻ t, ENNReal.ofReal h * ∫⁻ r in Ioc 0 h, ‖g (t + r)‖ₑ ^ 2 := lintegral_mono hpt
      _ = ENNReal.ofReal h * ∫⁻ r in Ioc 0 h, ∫⁻ t, ‖g (t + r)‖ₑ ^ 2 := by
        have h3 : Measurable fun t => ∫⁻ r in Ioc 0 h, ‖g (t + r)‖ₑ ^ 2 := hm.lintegral_prod_right'
        rw [lintegral_const_mul _ h3, lintegral_lintegral_swap hm.aemeasurable]
      _ = _ := by
        simp only [fun r => lintegral_add_right_eq_self (μ := volume) (fun t => ‖g t‖ₑ ^ 2) r]
        rw [lintegral_const, Measure.restrict_apply_univ, hfin]
        ring
  rw [e1]
  exact ⟨lt_of_le_of_lt key (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hβ.eLpNorm_lt_top), key⟩

private theorem lp_abs_le {D : C2Domain d} {a g c : HS D} {L : ℝ}
    (h : ∀ᵐ x ∂(volume.restrict D.carrier), |a x| ≤ g x + L * |c x|) :
    ‖a‖ ≤ ‖g‖ + |L| * ‖c‖ := by
  have h1 : ‖a‖ ≤ ‖|g| + |L| • |c|‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_add |g| (|L| • |c|), Lp.coeFn_smul |L| |c|, Lp.coeFn_abs g,
      Lp.coeFn_abs c] with x h1 h2 h3 h4 h5
    rw [h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, Real.norm_eq_abs, Real.norm_eq_abs]
    refine h1.trans ((add_le_add (le_abs_self _) ?_).trans (le_abs_self _))
    exact mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
  refine h1.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_abs_eq_norm g, norm_abs_eq_norm c, Real.norm_eq_abs, abs_abs]

/-- A pointwise modulus of continuity in time gives one in `L²(Ω)`. -/
private theorem time_modulus {D : C2Domain d} {T K L : ℝ} {F b f : ℝ → E d → ℝ}
    (hb : MemLp (Function.uncurry b) 2 (volume.restrict (cylinder T D.carrier)))
    (hbK : D.l2Q T b ≤ ENNReal.ofReal K) {G y : ℝ → HS D}
    (h5 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), G t =ᵐ[volume.restrict D.carrier] F t)
    (h2 : ∀ t ∈ Icc 0 T, y t =ᵐ[volume.restrict D.carrier] f t) {r : ℝ} (hr : r ∈ Ioo 0 T)
    (hd : ∀ᵐ y ∂(volume.restrict (cylinder (T - r) D.carrier)),
      |F (y.1 + r) y.2 - F y.1 y.2| ≤ (∫ s in Ioc y.1 (y.1 + r), b s y.2) +
        L * |f (y.1 + r) y.2 - f y.1 y.2|) :
    ∃ m : ℝ → ℝ, MemLp m 2 (volume.restrict (Ioo 0 (T - r))) ∧
      ∫ t in Ioo 0 (T - r), m t ^ 2 ≤ max K 0 ^ 2 * r ^ 2 ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - r))),
        ‖G (t + r) - G t‖ ≤ m t + |L| * ‖y (t + r) - y t‖ := by
  obtain ⟨B, hB, hBb, hBn⟩ := Bridge.curry D T hb
  let β : ℝ → ℝ := (Ioo 0 T).indicator fun t => ‖B t‖
  have hβ : MemLp β 2 volume :=
    (memLp_indicator_iff_restrict (μ := volume) measurableSet_Ioo.nullMeasurableSet).2 hB.norm
  have hβn : eLpNorm β 2 volume ≤ ENNReal.ofReal (max K 0) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      eLpNorm_norm _ hB.aestronglyMeasurable, hBn]
    exact hbK.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨hω, hωn⟩ := window hβ hr.1
  refine ⟨_, hω.restrict _, ?_, ?_⟩
  · have h6 : eLpNorm (fun t => ∫ s in Ioc t (t + r), β s) 2 (volume.restrict (Ioo 0 (T - r))) ≤
        ENNReal.ofReal (max K 0 * r) := by
      refine (eLpNorm_restrict_le _ _ _ _).trans (hωn.trans ?_)
      rw [mul_comm (max K 0), ENNReal.ofReal_mul hr.1.le]
      gcongr
    have h7 := (elp_le_iff (hω.restrict _) (mul_nonneg (le_max_right K 0) hr.1.le)).1 h6
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using h7
  rw [cyl_measure] at hd
  have h50 : ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - r))), G t =ᵐ[volume.restrict D.carrier] F t :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith [hr.1])) le_rfl) h5
  filter_upwards [Measure.ae_ae_of_ae_prod hd, h50, shift_ae hr.1 h5,
    ae_restrict_mem measurableSet_Ioo] with t e1 e2 e3 ht
  have hsub : Ioc t (t + r) ⊆ Ioo 0 T := fun s hs =>
    ⟨ht.1.trans hs.1, by linarith [hs.2, ht.2]⟩
  have e4 := Bridge.bochner_ae D hb hB hBb (hsub.trans Ioo_subset_Ioc_self)
  have e5 : ‖(∫ s in Ioc t (t + r), B s : HS D)‖ ≤ ∫ s in Ioc t (t + r), β s := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      (indicator_of_mem (hsub hs) fun t => ‖B t‖).symm
  refine (lp_abs_le (L := L) (g := ∫ s in Ioc t (t + r), B s) (c := y (t + r) - y t) ?_).trans
    (add_le_add_left e5 _)
  filter_upwards [e1, e2, e3, e4, h2 t ⟨ht.1.le, by linarith [ht.2, hr.1]⟩,
    h2 (t + r) ⟨by linarith [ht.1, hr.1], by linarith [ht.2]⟩, Lp.coeFn_sub (G (t + r)) (G t),
    Lp.coeFn_sub (y (t + r)) (y t)] with x a1 a2 a3 a4 a5 a6 a7 a8
  rw [a7, a8, Pi.sub_apply, Pi.sub_apply, a2, a3, a4, a5, a6]
  exact a1

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.ParQ

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
open ParQ
variable {d : ℕ}

private theorem parab_energy (D : C2Domain d) {T : ℝ} (hT : 0 < T) {f₀ : E d → ℝ}
    (hf₀ : MemLp f₀ 2 (volume.restrict D.carrier)) (C₀ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f ft : ℝ → E d → ℝ) (Df : Fin d → ℝ → E d → ℝ) (F : ℝ → E d → ℝ),
      IsParab D T f₀ f ft Df F →
      (∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), |F y.1 y.2| ≤ C₀) →
      ∀ i, D.l2Q T (Df i) ≤ ENNReal.ofReal M := by
  obtain ⟨A, -, hA⟩ := slice_bound D T C₀
  obtain ⟨M, hM, h⟩ := abs_energy (H := HS D) (K := KS D) hT A ‖hf₀.toLp f₀‖
  refine ⟨M, hM, fun f ft Df F hP hF i => ?_⟩
  obtain ⟨y, y', p, G, h1, -, -, h4, h5⟩ := traj hf₀ hP
  have h6 := (h _ _ _ _ _ _ h1 le_rfl (hA F G hF h5)).2
  refine (l2Q_le_of_slice D T (hP.grad i).2.1 (m := fun t => ‖p t‖) ?_).trans ?_
  · filter_upwards [h4] with t h7
    rw [nrm_ae (h7 i)]
    exact PiLp.norm_apply_le (p t) i
  · rw [eLpNorm_norm _ h1.p_mem.aestronglyMeasurable]
    exact (elp_le_iff h1.p_mem hM).2 h6

private theorem parab_A (D : C2Domain d) {T : ℝ} (hT : 0 < T) {f₀ : E d → ℝ}
    (hf₀ : MemNeumannH2 D.carrier f₀) (C₀ K L : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f ft : ℝ → E d → ℝ) (Df : Fin d → ℝ → E d → ℝ) (F b : ℝ → E d → ℝ),
      IsParab D T f₀ f ft Df F →
      (∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), |F y.1 y.2| ≤ C₀) →
      MemLp (Function.uncurry b) 2 (volume.restrict (cylinder T D.carrier)) →
      D.l2Q T b ≤ ENNReal.ofReal K →
      (∀ h ∈ Ioo 0 T, ∀ᵐ y ∂(volume.restrict (cylinder (T - h) D.carrier)),
        |F (y.1 + h) y.2 - F y.1 y.2| ≤ (∫ s in Ioc y.1 (y.1 + h), b s y.2) +
          L * |f (y.1 + h) y.2 - f y.1 y.2|) →
      D.linftyL2 T ft ≤ ENNReal.ofReal M ∧ ∃ Dft : Fin d → ℝ → E d → ℝ,
        (∀ i, D.IsSliceDeriv T i ft (Dft i)) ∧ ∀ i, D.l2Q T (Dft i) ≤ ENNReal.ofReal M := by
  obtain ⟨A, -, hA⟩ := slice_bound D T C₀
  obtain ⟨p₀, g₀, hp₀, hg₀⟩ := init hf₀
  obtain ⟨M, hM, h⟩ := abs_A (H := HS D) (K := KS D) hT (A + ‖g₀‖) (max K 0) |L|
  refine ⟨M, hM, fun f ft Df F b hP hF hb hbK hdiff => ?_⟩
  obtain ⟨y, y', p, G, h1, h2, h3, h4, h5⟩ := traj hf₀.1 hP
  have hres := h (Gam D) (gam_closed D) _ g₀ p₀ y y' p G h1 hp₀ hg₀ ?_ ?_
  · exact back D hM hP.time.1 h3 hres.1 hres.2
  · filter_upwards [hA F G hF h5] with t ht
    exact (norm_sub_le _ _).trans (by gcongr)
  exact fun r hr => time_modulus hb hbK h5 h2 hr (hdiff r hr)

private theorem parab_B (D : C2Domain d) {T : ℝ} (hT : 0 < T) {f₀ : E d → ℝ}
    (hf₀ : MemNeumannH2 D.carrier f₀) (C₀ K : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f ft : ℝ → E d → ℝ) (Df : Fin d → ℝ → E d → ℝ) (F : ℝ → E d → ℝ)
      (DF : Fin d → ℝ → E d → ℝ),
      IsParab D T f₀ f ft Df F →
      (∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), |F y.1 y.2| ≤ C₀) →
      (∀ i, D.IsSliceDeriv T i F (DF i)) → (∀ i, D.l2Q T (DF i) ≤ ENNReal.ofReal K) →
      D.linftyL2 T ft ≤ ENNReal.ofReal M ∧ ∃ Dft : Fin d → ℝ → E d → ℝ,
        (∀ i, D.IsSliceDeriv T i ft (Dft i)) ∧ ∀ i, D.l2Q T (Dft i) ≤ ENNReal.ofReal M := by
  obtain ⟨A, -, hA⟩ := slice_bound D T C₀
  obtain ⟨p₀, g₀, hp₀, hg₀⟩ := init hf₀
  obtain ⟨M, hM, h⟩ := abs_B (H := HS D) (K := KS D) hT (A + ‖g₀‖) (√d * max K 0)
  refine ⟨M, hM, fun f ft Df F DF hP hF hDF hDK => ?_⟩
  obtain ⟨y, y', p, G, h1, h2, h3, h4, h5⟩ := traj hf₀.1 hP
  choose q hq hqt hqn using fun i => Bridge.curry D T (hDF i).2.1
  have hQ : MemLp (fun t => (WithLp.toLp 2 fun i => q i t : KS D)) 2 (volume.restrict (Ioo 0 T)) :=
    .of_eval_piLp hq
  have hres := h (Gam D) (gam_closed D) _ g₀ p₀ y y' p G
    (fun t => WithLp.toLp 2 fun i => q i t) h1 hp₀ hg₀ ?_ hQ ?_ ?_
  · exact back D hM hP.time.1 h3 hres.1 hres.2
  · filter_upwards [hA F G hF h5] with t ht
    exact ⟨(norm_sub_le _ _).trans (by gcongr), ht.trans (by linarith [norm_nonneg g₀])⟩
  · filter_upwards [h5, ae_all_iff.2 hqt, ae_all_iff.2 fun i => (hDF i).2.2] with t e1 e2 e3
    exact mem_gam.2 fun i => weak_congr e1.symm (e2 i).symm (e3 i)
  · have hK : 0 ≤ max K 0 := le_max_right _ _
    have e1 (i : Fin d) : ∫ t in Ioo 0 T, ‖q i t‖ ^ 2 ≤ max K 0 ^ 2 :=
      (elp_le_iff (hq i) hK).1 (by
        rw [hqn]; exact (hDK i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [integral_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hq i).aestronglyMeasurable).1 (hq i)]
    refine (Finset.sum_le_sum fun i _ => e1 i).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Chain

private theorem finite_vol (D : C2Domain d) : IsFiniteMeasure (volume.restrict D.carrier) :=
  isFiniteMeasure_restrict.2 D.isBounded.measure_lt_top.ne

private theorem nrm_tendsto {Ω : Set (E d)} {f : ℕ → E d → ℝ}
    (h : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => nrm Ω (f n)) atTop (𝓝 0) := by
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Pairings with a fixed function are continuous in `L²`. -/
private theorem pair_tendsto {Ω : Set (E d)} {η : ℕ → E d → ℝ} {f h : E d → ℝ}
    (hη : ∀ n, MemLp (η n) 2 (volume.restrict Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    (hh : MemLp h 2 (volume.restrict Ω))
    (hl : Tendsto (fun n => eLpNorm (η n - f) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, η n x * h x) atTop (𝓝 (∫ x in Ω, f x * h x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb := (nrm_tendsto hl).mul_const (nrm Ω h)
  rw [zero_mul] at hb
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  have e : (∫ x in Ω, η n x * h x) - ∫ x in Ω, f x * h x = ∫ x in Ω, (η n - f) x * h x := by
    refine (integral_sub ((hη n).integrable_mul hh) (hf.integrable_mul hh)).symm.trans ?_
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  rw [e, Real.norm_eq_abs]
  exact abs_integral_mul_le ((hη n).sub hf) hh

private theorem test_memLp {η : E d → ℝ} (hη : IsTestFunctionOn univ η) (μ : Measure (E d))
    [IsLocallyFiniteMeasure μ] : MemLp η 2 μ :=
  hη.1.continuous.memLp_of_hasCompactSupport hη.2.1

private theorem partial_continuous {η : E d → ℝ} (hη : ContDiff ℝ 1 η) (i : Fin d) :
    Continuous (partialDeriv i η) :=
  (hη.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_memLp {η : E d → ℝ} (hη : TestC1 univ η) (i : Fin d)
    (μ : Measure (E d)) [IsLocallyFiniteMeasure μ] : MemLp (partialDeriv i η) 2 μ :=
  (partial_continuous hη.1 i).memLp_of_hasCompactSupport (hη.2.1.fderiv_apply ℝ _)

private theorem bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {a g : α → ℝ} {C : ℝ}
    (hg : MemLp g 2 μ) (ha : AEStronglyMeasurable a μ) (hb : ∀ᵐ x ∂μ, |a x| ≤ C) :
    MemLp (fun x => a x * g x) 2 μ := by
  refine hg.of_le_mul (c := C) (ha.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem bdd_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a g : α → ℝ} {C : ℝ}
    (hg : AEStronglyMeasurable g μ) (ha : AEStronglyMeasurable a μ) (hb : ∀ᵐ x ∂μ, |a x| ≤ C) :
    eLpNorm (fun x => a x * g x) 2 μ ≤ ENNReal.ofReal C * eLpNorm g 2 μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ha.mul hg) ?_ 2
  filter_upwards [hb] with x hx
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Dominated convergence in `L²` for bounded coefficients. -/
private theorem dom_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : ℕ → α → ℝ}
    {b g : α → ℝ} {C : ℝ} (hg : MemLp g 2 μ) (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : AEStronglyMeasurable b μ) (haC : ∀ n x, |a n x| ≤ C) (hbC : ∀ x, |b x| ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => eLpNorm (fun x => (a n x - b x) * g x) 2 μ) atTop (𝓝 0) := by
  have hm n : AEStronglyMeasurable (fun x => (a n x - b x) * g x) μ :=
    ((ha n).sub hb).mul hg.aestronglyMeasurable
  have hsq {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
      eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  have h2C : MemLp (fun x => (2 * C) * g x) 2 μ := hg.const_mul _
  have key : Tendsto (fun n => ∫⁻ x, ‖(a n x - b x) * g x‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖(2 * C) * g x‖ₑ ^ 2)
      (fun n => (hm n).eNorm.pow_const 2) (fun n => .of_forall fun x => ?_) ?_ ?_
    · refine pow_le_pow_left₀ zero_le ?_ 2
      rw [eNorm_le_iff_norm_le, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := abs_sub (a n x) (b x)
      have h2 := haC n x
      have h3 := hbC x
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (le_trans ?_ (le_abs_self _))
      linarith
    · rw [← hsq h2C.aestronglyMeasurable]
      exact (ENNReal.pow_lt_top h2C.eLpNorm_lt_top).ne
    · filter_upwards [hl] with x hx
      have h1 : Tendsto (fun n => (a n x - b x) * g x) atTop (𝓝 0) := by
        simpa using (hx.sub_const (b x)).mul_const (g x)
      simpa [Function.comp_def] using
        (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h1.eNorm
  rw [lintegral_zero] at key
  have h1 : Tendsto (fun n => (∫⁻ x, ‖(a n x - b x) * g x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) atTop
      (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp key
    simpa [Function.comp_def] using this
  refine h1.congr fun n => ?_
  rw [← hsq (hm n), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The chain rule for a function that vanishes at the origin. -/
private theorem chain_zero (D : C2Domain d) (hd : 0 < d) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) {C : ℝ} (hC : ∀ q, ‖fderiv ℝ f q‖ ≤ C)
    {v : Fin n → E d → ℝ} {Dv : Fin n → Fin d → E d → ℝ}
    (hv : ∀ l, IsH1 D.carrier (v l) (Dv l)) :
    IsH1 D.carrier (fun x => f fun l => v l x)
      (fun i x => ∑ l, fderiv ℝ f (fun l => v l x) (Pi.single l 1) * Dv l i x) := by
  classical
  choose η hη hη0 hη1 using fun l => density D hd (hv l)
  have hc l k : TestC1 univ (η l k) := IsTestFunctionOn.testC1 (hη l k)
  let μ := volume.restrict D.carrier
  have m0 l k : MemLp (η l k) 2 μ := test_memLp (hη l k) μ
  have m1 l k i : MemLp (partialDeriv i (η l k)) 2 μ := partial_memLp (hc l k) i μ
  let V (x : E d) : Fin n → ℝ := fun l => v l x
  let H (k : ℕ) (x : E d) : Fin n → ℝ := fun l => η l k x
  have hVm : AEStronglyMeasurable V μ :=
    (AEMeasurable.of_eval fun l =>
      (hv l).1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hHc k : ContDiff ℝ 1 (H k) := contDiff_pi.2 fun l => (hc l k).1
  have hsub k : eLpNorm (fun x => ‖H k x - V x‖) 2 μ ≤ ∑ l, eLpNorm (η l k - v l) 2 μ := by
    have hm : AEStronglyMeasurable (fun x => ‖H k x - V x‖) μ :=
      ((hHc k).continuous.aestronglyMeasurable.sub hVm).norm
    have hle : ∀ᵐ x ∂μ, ‖‖H k x - V x‖‖ ≤ ∑ l, ‖(η l k - v l) x‖ := by
      refine .of_forall fun x => ?_
      rw [norm_norm]
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun l => ?_
      exact Finset.single_le_sum (f := fun l => ‖(η l k - v l) x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ l)
    refine (eLpNorm_mono_ae_real hm hle).trans ?_
    refine (le_of_eq ?_).trans ((eLpNorm_sum_le (s := Finset.univ)
      (f := fun l x => ‖(η l k - v l) x‖) (by norm_num)).trans
        (Finset.sum_le_sum fun l _ => (eLpNorm_norm _
          ((m0 l k).sub (hv l).1).aestronglyMeasurable).le))
    congr 1
    ext x
    simp
  have hlim : Tendsto (fun k => eLpNorm (fun x => ‖H k x - V x‖) 2 μ) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun l _ => hη0 l
    simp only [Finset.sum_const_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) hsub
  have hlim' : Tendsto (fun k => eLpNorm ((fun x => ‖H k x - V x‖) - fun _ => (0 : ℝ)) 2 μ)
      atTop (𝓝 0) := by
    refine hlim.congr fun k => ?_
    congr 1
    ext x
    simp
  obtain ⟨φ, hφ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim').exists_seq_tendsto_ae
  have hae' : ∀ᵐ x ∂μ, Tendsto (fun k => H (φ k) x) atTop (𝓝 (V x)) := by
    filter_upwards [hae] with x hx
    exact tendsto_iff_norm_sub_tendsto_zero.2 hx
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hLip q q' : ‖f q - f q'‖ ≤ C * ‖q - q'‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd1 x) (fun x _ => hC x)
      (mem_univ q') (mem_univ q)
  have hfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  let c (l : Fin n) (q : Fin n → ℝ) : ℝ := fderiv ℝ f q (Pi.single l 1)
  have hcc l : Continuous (c l) := hfc.clm_apply continuous_const
  have hcb l q : |c l q| ≤ C := by
    refine ((fderiv ℝ f q).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hC q
  have hpd k i x : partialDeriv i (fun x => f (H k x)) x =
      ∑ l, c l (H k x) * partialDeriv i (η l k) x := by
    have h1 : HasFDerivAt (H k) (ContinuousLinearMap.pi fun l => fderiv ℝ (η l k) x) x :=
      hasFDerivAt_pi.2 fun l => ((hc l k).1.differentiable (by simp) x).hasFDerivAt
    have h2 := ((hd1 (H k x)).hasFDerivAt.comp x h1).fderiv
    simp only [partialDeriv]
    rw [show (fun x => f (H k x)) = f ∘ H k from rfl, h2, ContinuousLinearMap.comp_apply,
      ← Finset.univ_sum_single (ContinuousLinearMap.pi (fun l => fderiv ℝ (η l k) x) _), map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : Pi.single (M := fun _ => ℝ) l (fderiv ℝ (η l k) x (EuclideanSpace.single i 1)) =
        fderiv ℝ (η l k) x (EuclideanSpace.single i 1) • Pi.single (M := fun _ => ℝ) l 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [ContinuousLinearMap.pi_apply, e, map_smul, smul_eq_mul, mul_comm]
  have hV0 : MemLp (fun x => f (V x)) 2 μ := by
    refine (memLp_finsetSum Finset.univ fun l _ => (hv l).1.norm).of_le_mul (c := C)
      (hf.continuous.comp_aestronglyMeasurable hVm) (.of_forall fun x => ?_)
    have h1 := hLip (V x) 0
    rw [hf0, sub_zero, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine le_trans ?_ (le_abs_self _)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun l => ?_
    exact Finset.single_le_sum (f := fun l => ‖v l x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ l)
  have hG i l : MemLp (fun x => c l (V x) * Dv l i x) 2 μ :=
    bdd_mul ((hv l).2 i).1 ((hcc l).comp_aestronglyMeasurable hVm) (.of_forall fun x => hcb l _)
  refine IsH1c.isH1 (V := univ) D.isOpen ⟨hV0, fun i => memLp_finsetSum _ fun l _ => hG i l,
    fun k x => f (H (φ k) x), fun k => ⟨hf.comp (hHc _), ?_, subset_univ _⟩, ?_, fun i => ?_⟩
  · refine HasCompactSupport.intro
      (K := ⋃ l, tsupport (η l (φ k))) (isCompact_iUnion fun l => (hc l (φ k)).2.1) fun x hx => ?_
    have : H (φ k) x = 0 := by
      ext l
      exact image_eq_zero_of_notMem_tsupport (f := η l (φ k)) fun h => hx (mem_iUnion.2 ⟨l, h⟩)
    simp only [this, hf0]
  · have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (hlim.comp hφ.tendsto_atTop)
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun k => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hf.comp (hHc _)).continuous.aestronglyMeasurable.sub hV0.aestronglyMeasurable)
      (.of_forall fun x => ?_) 2
    rw [norm_norm]
    exact hLip _ _
  · have t1 l : Tendsto (fun k => ENNReal.ofReal C *
        eLpNorm (partialDeriv i (η l (φ k)) - Dv l i) 2 μ +
        eLpNorm (fun x => (c l (H (φ k) x) - c l (V x)) * Dv l i x) 2 μ) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
        ((hη1 l i).comp hφ.tendsto_atTop) (.inr ENNReal.ofReal_ne_top)
      have h2 := dom_tendsto ((hv l).2 i).1
        (fun k => ((hcc l).comp (hHc (φ k)).continuous).aestronglyMeasurable)
        ((hcc l).comp_aestronglyMeasurable hVm) (fun k x => hcb l _) (fun x => hcb l _)
        (hae'.mono fun x hx => ((hcc l).tendsto _).comp hx)
      simpa using h1.add h2
    have t2 := tendsto_finsetSum Finset.univ fun l _ => t1 l
    simp only [Finset.sum_const_zero] at t2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2 (fun _ => zero_le)
      fun k => ?_
    have hm1 l : MemLp (fun x => c l (H (φ k) x) * (partialDeriv i (η l (φ k)) - Dv l i) x) 2 μ :=
      bdd_mul ((m1 l (φ k) i).sub ((hv l).2 i).1)
        ((hcc l).comp (hHc (φ k)).continuous).aestronglyMeasurable (.of_forall fun x => hcb l _)
    have hm2 l : AEStronglyMeasurable (fun x => (c l (H (φ k) x) - c l (V x)) * Dv l i x) μ :=
      ((((hcc l).comp (hHc (φ k)).continuous).aestronglyMeasurable).sub
        ((hcc l).comp_aestronglyMeasurable hVm)).mul ((hv l).2 i).1.aestronglyMeasurable
    have e : (partialDeriv i (fun x => f (H (φ k) x)) - fun x => ∑ l, c l (V x) * Dv l i x) =
        ∑ l, ((fun x => c l (H (φ k) x) * (partialDeriv i (η l (φ k)) - Dv l i) x) +
          fun x => (c l (H (φ k) x) - c l (V x)) * Dv l i x) := by
      ext x
      simp only [Pi.sub_apply, hpd, Finset.sum_apply, Pi.add_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [show (partialDeriv i (fun x => f (H (φ k) x)) - fun x => ∑ l, fderiv ℝ f
      (fun l => v l x) (Pi.single l 1) * Dv l i x) = _ from e]
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun l _ => ?_)
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add_left ?_ _)
    exact bdd_mul_le ((m1 l (φ k) i).sub ((hv l).2 i).1).aestronglyMeasurable
      ((hcc l).comp (hHc (φ k)).continuous).aestronglyMeasurable (.of_forall fun x => hcb l _)

/-- The chain rule for a `C¹` function with bounded derivative. -/
private theorem chain_rule (D : C2Domain d) (hd : 0 < d) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {C : ℝ} (hC : ∀ q, ‖fderiv ℝ f q‖ ≤ C)
    {v : Fin n → E d → ℝ} {Dv : Fin n → Fin d → E d → ℝ}
    (hv : ∀ l, IsH1 D.carrier (v l) (Dv l)) :
    IsH1 D.carrier (fun x => f fun l => v l x)
      (fun i x => ∑ l, fderiv ℝ f (fun l => v l x) (Pi.single l 1) * Dv l i x) := by
  have := finite_vol D
  have e : fderiv ℝ (fun q => f q - f 0) = fderiv ℝ f := by
    ext1 q
    exact fderiv_sub_const _
  have h := chain_zero D hd (f := fun q => f q - f 0) (hf.sub contDiff_const) (sub_self _)
    (C := C) (by rwa [e]) hv
  rw [e] at h
  have h0 : MemLp (fun x => f fun l => v l x) 2 (volume.restrict D.carrier) := by
    simpa [Pi.add_def] using h.1.add (memLp_const (f 0))
  refine ⟨h0, fun i => ⟨(h.2 i).1, fun φ hφ => ?_⟩⟩
  have hφc : TestC1 univ φ := ⟨hφ.1.of_le (by simp), hφ.2.1, subset_univ _⟩
  have hφD := partial_memLp hφc i (volume.restrict D.carrier)
  have hz : ∫ x in D.carrier, partialDeriv i φ x = 0 := by
    have hs : ∫ x in D.carrier, partialDeriv i φ x = ∫ x, partialDeriv i φ x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      exact image_eq_zero_of_notMem_tsupport fun h' =>
        hx (hφ.2.2 (tsupport_fderiv_apply_subset ℝ _ h'))
    rw [hs]
    have hi : Integrable (partialDeriv i φ) :=
      (partial_continuous hφc.1 i).integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ _)
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : E d => (1 : ℝ)) (g := φ) (v := EuclideanSpace.single i 1)
      (by simp) (by simp only [one_mul]; exact hi)
      (by simpa using hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1)
      (fun x _ => by fun_prop) (fun x _ => hφc.1.differentiable (by simp) x)
    simpa [partialDeriv] using this
  rw [← (h.2 i).2 φ hφ]
  have hi1 : Integrable (fun x => (f (fun l => v l x) - f 0) * partialDeriv i φ x)
      (volume.restrict D.carrier) := h.1.integrable_mul hφD
  have hi2 : Integrable (partialDeriv i φ) (volume.restrict D.carrier) :=
    hφD.integrable (by norm_num)
  have e2 := integral_add hi1 (hi2.const_mul (f 0))
  rw [integral_const_mul, hz, mul_zero, add_zero] at e2
  exact Eq.trans (integral_congr_ae (.of_forall fun x => by ring)) e2

end Chain

open Chain

/-- Product rule in `H¹`, when the products lie in `L²`. -/
private theorem IsH1.mul (D : C2Domain d) (hd : 0 < d) {f g : E d → ℝ} {Df Dg : Fin d → E d → ℝ}
    (hf : IsH1 D.carrier f Df) (hg : IsH1 D.carrier g Dg)
    (h0 : MemLp (fun x => f x * g x) 2 (volume.restrict D.carrier))
    (h1 : ∀ i, MemLp (fun x => f x * Dg i x + Df i x * g x) 2 (volume.restrict D.carrier)) :
    IsH1 D.carrier (fun x => f x * g x) (fun i x => f x * Dg i x + Df i x * g x) := by
  refine ⟨h0, fun i => ⟨h1 i, fun φ hφ => ?_⟩⟩
  obtain ⟨η, hη, hη0, hη1⟩ := density D hd hf
  have hφc : TestC1 univ φ := ⟨hφ.1.of_le (by simp), hφ.2.1, subset_univ _⟩
  obtain ⟨A, hA⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  obtain ⟨A', hA'⟩ := (partial_continuous hφc.1 i).bounded_above_of_compact_support
    (hφ.2.1.fderiv_apply ℝ _)
  have b1 : MemLp (fun x => partialDeriv i φ x * g x) 2 (volume.restrict D.carrier) :=
    bdd_mul hg.1 (partial_continuous hφc.1 i).aestronglyMeasurable (.of_forall hA')
  have b2 : MemLp (fun x => φ x * Dg i x) 2 (volume.restrict D.carrier) :=
    bdd_mul (hg.2 i).1 hφ.1.continuous.aestronglyMeasurable (.of_forall hA)
  have b3 : MemLp (fun x => φ x * g x) 2 (volume.restrict D.carrier) :=
    bdd_mul hg.1 hφ.1.continuous.aestronglyMeasurable (.of_forall hA)
  have hc n : TestC1 univ (η n) := IsTestFunctionOn.testC1 (hη n)
  have m0 n := test_memLp (hη n) (volume.restrict D.carrier)
  have m1 n := partial_memLp (hc n) i (volume.restrict D.carrier)
  have key n : ∫ x in D.carrier, η n x * (partialDeriv i φ x * g x) =
      -((∫ x in D.carrier, η n x * (φ x * Dg i x)) +
        ∫ x in D.carrier, partialDeriv i (η n) x * (φ x * g x)) := by
    have ht : TestC1 D.carrier (fun x => η n x * φ x) :=
      ⟨(hc n).1.mul hφc.1, hφ.2.1.mul_left, (tsupport_mul_subset_right).trans hφ.2.2⟩
    have h := weak_testC1 D.isOpen hg.1 (hg.2 i).1 (hg.2 i).2 ht
    have e x : partialDeriv i (fun x => η n x * φ x) x =
        η n x * partialDeriv i φ x + partialDeriv i (η n) x * φ x := by
      have := fderiv_fun_mul (((hc n).1.differentiable (by simp)) x)
        ((hφc.1.differentiable (by simp)) x)
      simp only [partialDeriv, this, add_apply, smul_apply, smul_eq_mul]
      ring
    have e1 : ∫ x in D.carrier, g x * partialDeriv i (fun x => η n x * φ x) x =
        (∫ x in D.carrier, η n x * (partialDeriv i φ x * g x)) +
          ∫ x in D.carrier, partialDeriv i (η n) x * (φ x * g x) := by
      refine Eq.trans ?_ (integral_add ((m0 n).integrable_mul b1) ((m1 n).integrable_mul b3))
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [e]
      ring
    have e2 : ∫ x in D.carrier, Dg i x * (η n x * φ x) =
        ∫ x in D.carrier, η n x * (φ x * Dg i x) :=
      integral_congr_ae (.of_forall fun x => by ring)
    rw [e1, e2] at h
    linarith
  have l1 := pair_tendsto m0 hf.1 b1 hη0
  have l2 := (((pair_tendsto m0 hf.1 b2 hη0).add (pair_tendsto m1 (hf.2 i).1 b3 (hη1 i))).neg)
  have h := tendsto_nhds_unique l1 (l2.congr fun n => (key n).symm)
  have e1 : ∫ x in D.carrier, f x * g x * partialDeriv i φ x =
      ∫ x in D.carrier, f x * (partialDeriv i φ x * g x) :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [e1, h]
  congr 1
  refine (integral_add (hf.1.integrable_mul b2) ((hf.2 i).1.integrable_mul b3)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun x => by simp only [Pi.mul_apply]; ring)

/-- Chain rule for a `C¹` function of two variables with bounded derivative. -/
private theorem IsH1.comp₂ (D : C2Domain d) (hd : 0 < d) {B : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ 1 (Function.uncurry B)) {L : ℝ≥0}
    (hL : LipschitzWith L (Function.uncurry B)) {f g : E d → ℝ} {Df Dg : Fin d → E d → ℝ}
    (hf : IsH1 D.carrier f Df) (hg : IsH1 D.carrier g Dg) :
    IsH1 D.carrier (fun x => B (f x) (g x)) (fun i x =>
      fderiv ℝ (Function.uncurry B) (f x, g x) (1, 0) * Df i x +
        fderiv ℝ (Function.uncurry B) (f x, g x) (0, 1) * Dg i x) := by
  let π : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let F : (Fin 2 → ℝ) → ℝ := fun q => Function.uncurry B (π q)
  have hF : ContDiff ℝ 1 F := hB.comp π.contDiff
  have hFd q : fderiv ℝ F q = (fderiv ℝ (Function.uncurry B) (π q)).comp π :=
    ((hB.differentiable (by simp) (π q)).hasFDerivAt.comp q π.hasFDerivAt).fderiv
  have h := chain_rule D hd hF (C := L * ‖π‖) (fun q => by
    rw [hFd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
    (v := ![f, g]) (Dv := ![Df, Dg]) (fun l => by fin_cases l <;> simpa)
  have e0 : π (Pi.single 0 1) = (1, 0) := by simp [π]
  have e1 : π (Pi.single 1 1) = (0, 1) := by simp [π]
  have e x : π (fun l => ![f, g] l x) = (f x, g x) := by simp [π]
  simpa only [hFd, F, e, Fin.sum_univ_two, ContinuousLinearMap.comp_apply, e0, e1,
    Function.uncurry_apply_pair, Matrix.cons_val_zero, Matrix.cons_val_one] using h

namespace Chain

private theorem sq_eLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  have h : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf.aestronglyMeasurable
  rw [h, ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The four fields that enter the tumour source. -/
private def fields (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d) :
    Fin 4 → ℝ → E d → ℝ := ![s.φ, s.σ, s.z, χ.1]

/-- A globally regular function that agrees with the tumour source on a box. -/
private theorem exists_src (P : Model d) (hP : P.Hypotheses) (ρ : ℝ) :
    ∃ (f : (Fin 4 → ℝ) → ℝ) (C : ℝ), 0 ≤ C ∧ ContDiff ℝ 1 f ∧ (∀ q, |f q| ≤ C) ∧
      (∀ q, ‖fderiv ℝ f q‖ ≤ C) ∧
      ∀ q : Fin 4 → ℝ, (∀ l, |q l| ≤ ρ) → f q = P.source (q 0) (q 1) (q 2) (q 3) := by
  let r : ℝ := max ρ 1
  have hr : 0 < r := lt_max_of_lt_right one_pos
  let κ : ContDiffBump (0 : Fin 4 → ℝ) := ⟨r, r + 1, hr, by linarith⟩
  let src (q : Fin 4 → ℝ) : ℝ := P.source (q 0) (q 1) (q 2) (q 3)
  have hap (l : Fin 4) : ContDiff ℝ 1 fun q : Fin 4 → ℝ => q l := contDiff_apply ℝ (fun _ => ℝ) l
  have hp : ContDiff ℝ 1 fun q : Fin 4 → ℝ => P.p (q 1) (q 2) :=
    (hP.p_contDiff.of_le (by norm_num)).comp ((hap 1).prodMk (hap 2))
  have hg : ContDiff ℝ 1 fun q : Fin 4 → ℝ => P.g (q 1) (q 2) :=
    (hP.g_contDiff.of_le (by norm_num)).comp ((hap 1).prodMk (hap 2))
  have hs : ContDiff ℝ 1 src := by
    simp only [src, Model.source]
    exact (((hp.sub (hap 3)).mul (hap 0)).mul
      (contDiff_const.sub ((hap 0).div_const _))).sub ((hap 0).mul hg)
  have hf : ContDiff ℝ 1 fun q => κ q * src q := κ.contDiff.mul hs
  have hc : HasCompactSupport fun q => κ q * src q := κ.hasCompactSupport.mul_right
  obtain ⟨C₁, h₁⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₂, h₂⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  refine ⟨_, max C₁ C₂, ((norm_nonneg _).trans (h₁ 0)).trans (le_max_left _ _), hf,
    fun q => (h₁ q).trans (le_max_left _ _), fun q => (h₂ q).trans (le_max_right _ _),
    fun q hq => ?_⟩
  have : κ q = 1 := by
    refine κ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg hr.le).2 fun l => (hq l).trans (le_max_left _ _)
  simp only [this, one_mul, src]

end Chain

/-- The tumour source has a gradient in `L²(Q)` with a bound uniform over the controls. -/
private theorem source_grad (P : Model d) (hP : P.Hypotheses) (R K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.ControlBound R χ →
      P.IsWeakSolution χ s →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), s.σ y.1 y.2 ≤ K) →
      (∀ i, P.dom.l2Q P.T (s.Dφ i) ≤ ENNReal.ofReal K ∧
        P.dom.l2Q P.T (s.Dσ i) ≤ ENNReal.ofReal K ∧
        P.dom.l2Q P.T (s.Dz i) ≤ ENNReal.ofReal K) →
      ∃ DU : Fin d → ℝ → E d → ℝ, (∀ i, P.dom.IsSliceDeriv P.T i
          (fun t x => P.source (s.φ t x) (s.σ t x) (s.z t x) (χ.1 t x)) (DU i)) ∧
        ∀ i, P.dom.l2Q P.T (DU i) ≤ ENNReal.ofReal C := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  let ρ : ℝ := |P.N| + |K| + 1 + |R|
  let A : ℝ := |K| + |R|
  obtain ⟨f, C, hC, hf, hfb, hfd, hfs⟩ := exists_src P hP ρ
  refine ⟨4 * (C * A), by positivity, fun χ s hχ hs hσ hK => ?_⟩
  obtain ⟨⟨Dχ, hDχ, hDχR⟩, -, hχb⟩ := hχ
  let μ : Measure (ℝ × E d) := volume.restrict (cylinder P.T P.dom.carrier)
  have hμ : μ = (volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.dom.carrier) :=
    cyl_measure _ _
  have := finite_vol P.dom
  have hμf : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  let v := fields χ s
  let Dv : Fin 4 → Fin d → ℝ → E d → ℝ := ![s.Dφ, s.Dσ, s.Dz, Dχ]
  have hv l i : P.dom.IsSliceDeriv P.T i (v l) (Dv l i) := by
    fin_cases l
    · exact hs.φ_grad i
    · exact hs.σ_grad i
    · exact hs.z_grad i
    · exact hDχ i
  have hχL i : P.dom.l2Q P.T (Dχ i) ≤ ENNReal.ofReal |R| := by
    have hm : MemLp (Function.uncurry (Dχ i)) 2 μ := (hDχ i).2.1
    have h1 : P.dom.l2Q P.T (Dχ i) ^ 2 ≤ ENNReal.ofReal |R| ^ 2 := by
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      refine (sq_eLp hm).le.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hDχR))
      refine integral_mono hm.integrable_sq ((hDχ i).1.integrable_sq.add
        (integrable_finsetSum _ fun j _ => (hDχ j).2.1.integrable_sq)) fun y => ?_
      have h2 := Finset.single_le_sum (f := fun j => Dχ j y.1 y.2 ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h3 := sq_nonneg (χ.1 y.1 y.2)
      simp only [Function.uncurry_def] at h2 ⊢
      linarith
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1
  have hDvL l i : eLpNorm (Function.uncurry (Dv l i)) 2 μ ≤ ENNReal.ofReal A := by
    have hKA : ENNReal.ofReal K ≤ ENNReal.ofReal A :=
      ENNReal.ofReal_le_ofReal ((le_abs_self K).trans (le_add_of_nonneg_right (abs_nonneg R)))
    fin_cases l
    · exact (hK i).1.trans hKA
    · exact (hK i).2.1.trans hKA
    · exact (hK i).2.2.trans hKA
    · exact (hχL i).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg K)))
  have hvb : ∀ᵐ y ∂μ, ∀ l, |v l y.1 y.2| ≤ ρ := by
    filter_upwards [hs.φ_bounds, hs.σ_bounds.choose_spec, hσ, hs.z_bounds, hχb]
      with y h1 h2 h3 h4 h5
    have a1 := le_abs_self P.N
    have a2 := le_abs_self K
    have a3 := le_abs_self R
    have b1 := abs_nonneg P.N
    have b2 := abs_nonneg K
    have b3 := abs_nonneg R
    intro l
    fin_cases l
    · change |s.φ y.1 y.2| ≤ ρ
      rw [abs_of_nonneg h1.1]
      simp only [ρ]
      linarith [h1.2]
    · change |s.σ y.1 y.2| ≤ ρ
      rw [abs_of_nonneg h2.1]
      simp only [ρ]
      linarith
    · change |s.z y.1 y.2| ≤ ρ
      rw [abs_of_pos h4.1]
      simp only [ρ]
      linarith [h4.2]
    · change |χ.1 y.1 y.2| ≤ ρ
      simp only [ρ]
      linarith [h5.1]
  let V (y : ℝ × E d) : Fin 4 → ℝ := fun l => v l y.1 y.2
  have hVm : AEStronglyMeasurable V μ :=
    (AEMeasurable.of_eval fun l =>
      (hv l ⟨0, hd⟩).1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hsrc : ∀ᵐ y ∂μ, f (V y) =
      P.source (s.φ y.1 y.2) (s.σ y.1 y.2) (s.z y.1 y.2) (χ.1 y.1 y.2) := by
    filter_upwards [hvb] with y hy
    exact hfs _ hy
  let c (l : Fin 4) (q : Fin 4 → ℝ) : ℝ := fderiv ℝ f q (Pi.single l 1)
  have hcc l : Continuous (c l) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcb l q : |c l q| ≤ C := by
    refine ((fderiv ℝ f q).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hfd q
  have hS : MemLp (Function.uncurry fun t x =>
      P.source (s.φ t x) (s.σ t x) (s.z t x) (χ.1 t x)) 2 μ := by
    refine (memLp_congr_ae ?_).1 (MemLp.of_bound (p := 2)
      (hf.continuous.comp_aestronglyMeasurable hVm) C (.of_forall fun y => hfb _))
    exact hsrc
  have hterm l i : MemLp (fun y => c l (V y) * Function.uncurry (Dv l i) y) 2 μ :=
    bdd_mul (hv l i).2.1 ((hcc l).comp_aestronglyMeasurable hVm) (.of_forall fun y => hcb l _)
  refine ⟨fun i t x => ∑ l, c l (V (t, x)) * Dv l i t x, fun i => ⟨hS, ?_, ?_⟩, fun i => ?_⟩
  · exact memLp_finsetSum _ fun l _ => hterm l i
  · have hsl : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ᵐ x ∂(volume.restrict P.dom.carrier),
        f (V (t, x)) = P.source (s.φ t x) (s.σ t x) (s.z t x) (χ.1 t x) :=
      Measure.ae_ae_of_ae_prod (by rwa [← hμ])
    have hsl1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ l,
        MemLp (v l t) 2 (volume.restrict P.dom.carrier) :=
      ae_all_iff.2 fun l => (slice_nrm P.dom P.T (hv l ⟨0, hd⟩).1).1
    have hsl2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ l j,
        MemLp (Dv l j t) 2 (volume.restrict P.dom.carrier) :=
      ae_all_iff.2 fun l => ae_all_iff.2 fun j => (slice_nrm P.dom P.T (hv l j).2.1).1
    have hsl3 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ l j,
        IsWeakPartialDerivOn P.dom.carrier j (v l t) (Dv l j t) :=
      ae_all_iff.2 fun l => ae_all_iff.2 fun j => (hv l j).2.2
    filter_upwards [hsl, hsl1, hsl2, hsl3] with t h0 h1 h2 h3 φ hφ
    have h := ((chain_rule P.dom hd hf hfd (v := fun l => v l t) (Dv := fun l j => Dv l j t)
      fun l => ⟨h1 l, fun j => ⟨h2 l j, h3 l j⟩⟩).2 i).2 φ hφ
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [h0] with x hx
    rw [← hx]
  · have e : Function.uncurry (fun t x => ∑ l, c l (V (t, x)) * Dv l i t x) =
        ∑ l, fun y => c l (V y) * Function.uncurry (Dv l i) y := by
      ext y
      simp only [Function.uncurry_def, Finset.sum_apply]
    have hle l : eLpNorm (fun y => c l (V y) * Function.uncurry (Dv l i) y) 2 μ ≤
        ENNReal.ofReal (C * A) := by
      rw [ENNReal.ofReal_mul hC]
      exact (bdd_mul_le (hv l i).2.1.aestronglyMeasurable
        ((hcc l).comp_aestronglyMeasurable hVm) (.of_forall fun y => hcb l _)).trans
        (mul_le_mul_right (hDvL l i) _)
    rw [C2Domain.l2Q, e]
    refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum fun l _ => hle l).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace ElasK

private theorem cont_partial {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem supp_partial {f : E d → ℝ} (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialDeriv i f) := hf.fderiv_apply ℝ _

private theorem memLp_partial {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin d) : MemLp (partialDeriv i f) 2 volume :=
  (cont_partial hf i).memLp_of_hasCompactSupport (supp_partial hc i)

/-- Integration by parts. -/
private theorem ibp {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (i : Fin d) :
    ∫ x, f x * partialDeriv i g x = -∫ x, partialDeriv i f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((cont_partial hf i).mul hg.continuous).integrable_of_hasCompactSupport
      (supp_partial hc i).mul_right)
    ((hf.continuous.mul (cont_partial hg i)).integrable_of_hasCompactSupport hc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

private theorem partial_comm {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin d) :
    partialDeriv i (partialDeriv j g) = partialDeriv j (partialDeriv i g) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have h (k l : Fin d) : partialDeriv k (partialDeriv l g) x =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    unfold partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem smooth_partial {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    ContDiff ℝ 1 (partialDeriv i g) :=
  (hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const

/-- Exchange of two derivatives in a product, second factor smooth. -/
private theorem swap_smooth {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (i j : Fin d) :
    ∫ x, partialDeriv j f x * partialDeriv i g x =
      ∫ x, partialDeriv i f x * partialDeriv j g x := by
  have h1 := ibp hf hc (smooth_partial hg i) j
  have h2 := ibp hf hc (smooth_partial hg j) i
  rw [partial_comm hg j i] at h1
  linarith

private theorem pair_tendsto {a b : E d → ℝ} {b' : ℕ → E d → ℝ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) (hb' : ∀ n, MemLp (b' n) 2 volume)
    (h : Tendsto (fun n => eLpNorm (b' n - b) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * b' n x) atTop (𝓝 (∫ x, a x * b x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n => nrm univ a * nrm univ (b' n - b)) atTop (𝓝 (nrm univ a * 0)) := by
    refine Tendsto.const_mul _ ?_
    simpa [nrm, Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h
  rw [mul_zero] at h0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  have i1 : Integrable fun x => a x * b' n x := ha.integrable_mul (hb' n)
  have i2 : Integrable fun x => a x * b x := ha.integrable_mul hb
  rw [← integral_sub i1 i2, Real.norm_eq_abs]
  have h1 := abs_integral_mul_le (Ω := (univ : Set (E d))) (f := a) (g := b' n - b)
    (by simpa using ha) (by simpa using (hb' n).sub hb)
  simpa [mul_sub] using h1

/-- Exchange of two derivatives in a product. -/
private theorem swap {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (i j : Fin d) :
    ∫ x, partialDeriv j f x * partialDeriv i g x =
      ∫ x, partialDeriv i f x * partialDeriv j g x := by
  obtain ⟨φ, hφ, -, hφd⟩ := testC1_approx isOpen_univ (V := univ) ⟨hg, hgc, subset_univ _⟩
  have hm (n : ℕ) (k : Fin d) : MemLp (partialDeriv k (φ n)) 2 volume :=
    memLp_partial ((hφ n).1.of_le (by simp)) (hφ n).2.1 k
  have h1 := pair_tendsto (memLp_partial hf hc j) (memLp_partial hg hgc i) (hm · i) (hφd i)
  have h2 := pair_tendsto (memLp_partial hf hc i) (memLp_partial hg hgc j) (hm · j) (hφd j)
  exact tendsto_nhds_unique (h1.congr fun n => swap_smooth hf hc (hφ n).1 i j) h2

private theorem sum4_congr {f g : Fin d → Fin d → Fin d → Fin d → ℝ}
    (h : ∀ a b i j, f a b i j = g a b i j) :
    ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ a, ∑ b, ∑ i, ∑ j, g a b i j := by
  simp only [h]

/-- The bilinear form of a symmetric tensor depends on the gradients through the symmetric
parts. -/
private theorem bilin {A : Fin d → Fin d → Fin d → Fin d → ℝ} (hA : IsSymmetricTensor A)
    (X Y : Fin d → Fin d → ℝ) : contract (apply4 A (symPart X)) (symPart Y) =
      ∑ α, ∑ β, ∑ i, ∑ j, A α i β j * X β j * Y α i := by
  have hkl (i j k l) : A i j k l = A i j l k := by
    rw [(hA i j k l).2, (hA k l i j).1, ← (hA i j l k).2]
  have h1 (i j) : apply4 A (symPart X) i j = ∑ k, ∑ l, A i j k l * X k l := by
    have e1 : ∑ k, ∑ l, A i j k l * X l k = ∑ k, ∑ l, A i j k l * X k l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hkl]
    have e2 : apply4 A (symPart X) i j =
        (∑ k, ∑ l, A i j k l * X k l + ∑ k, ∑ l, A i j k l * X l k) / 2 := by
      simp only [apply4, symPart, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e2, e1]; ring
  let Z (i j : Fin d) : ℝ := ∑ k, ∑ l, A i j k l * X k l
  have hZ (i j) : Z i j = Z j i :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [(hA i j k l).1]
  have h2 : contract (apply4 A (symPart X)) (symPart Y) = ∑ i, ∑ j, Z i j * Y i j := by
    have e1 : ∑ i, ∑ j, Z i j * Y j i = ∑ i, ∑ j, Z i j * Y i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hZ]
    have e2 : contract (apply4 A (symPart X)) (symPart Y) =
        (∑ i, ∑ j, Z i j * Y i j + ∑ i, ∑ j, Z i j * Y j i) / 2 := by
      simp only [contract, h1, symPart, ← Finset.sum_add_distrib, Finset.sum_div, Z]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e2, e1]; ring
  rw [h2]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Z, Finset.sum_mul]

private theorem contract_sym (X : Fin d → Fin d → ℝ) : contract (symPart X) (symPart X) =
    (∑ i, ∑ j, X i j ^ 2 + ∑ i, ∑ j, X i j * X j i) / 2 := by
  have e1 : ∑ i, ∑ j, X j i ^ 2 = ∑ i, ∑ j, X i j ^ 2 := Finset.sum_comm
  have e2 : contract (symPart X) (symPart X) = (∑ i, ∑ j, X i j ^ 2 + ∑ i, ∑ j, X j i ^ 2 +
      2 * ∑ i, ∑ j, X i j * X j i) / 4 := by
    simp only [contract, symPart, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e2, e1]; ring

/-- The integral over the domain of a function that vanishes outside is the full integral. -/
private theorem full {Ω : Set (E d)} {f : E d → ℝ} (h : ∀ x ∉ Ω, f x = 0) :
    ∫ x in Ω, f x = ∫ x, f x := setIntegral_eq_integral_of_forall_compl_eq_zero h

end ElasK

open ElasK in
/-- Coercivity of the viscosity tensor on fields with compact support in `Ω` (Korn), its
Legendre–Hadamard bound, and its bilinear form on gradients. -/
private theorem elas_coef (P : Model d) (hP : P.Hypotheses) : ∃ θ : ℝ, 0 < θ ∧
    (∀ η : Fin d → E d → ℝ, (∀ α, TestC1 P.dom.carrier (η α)) →
      θ * ∑ α, ∑ i, ∫ x in P.dom.carrier, partialDeriv i (η α) x ^ 2 ≤
        ∫ x in P.dom.carrier, ∑ α, ∑ β, ∑ i, ∑ j,
          P.A α i β j * partialDeriv j (η β) x * partialDeriv i (η α) x) ∧
    (∀ (ξ : Fin d → ℝ) (n : Fin d → ℝ), θ * (∑ α, ξ α ^ 2) * (∑ i, n i ^ 2) ≤
      ∑ α, ∑ β, ∑ i, ∑ j, P.A α i β j * ξ α * ξ β * n i * n j) ∧
    ∀ X Y : Fin d → Fin d → ℝ, contract (apply4 P.A (symPart X)) (symPart Y) =
      ∑ α, ∑ β, ∑ i, ∑ j, P.A α i β j * X β j * Y α i := by
  obtain ⟨c, hc, hpos⟩ := hP.A_posDef
  have hbil := bilin hP.A_symm
  have hpt (X : Fin d → Fin d → ℝ) :
      c / 2 * (∑ i, ∑ j, X i j ^ 2 + ∑ i, ∑ j, X i j * X j i) ≤
        ∑ α, ∑ β, ∑ i, ∑ j, P.A α i β j * X β j * X α i := by
    have := hpos (symPart X) (symPart_symm X)
    rw [contract_sym, hbil] at this
    linarith
  refine ⟨c / 2, by positivity, fun η hη => ?_, fun ξ n => ?_, hbil⟩
  · have hz (α i : Fin d) : ∀ x ∉ P.dom.carrier, partialDeriv i (η α) x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hx ((hη α).2.2 (tsupport_fderiv_apply_subset ℝ _ h))
    have hm (α i : Fin d) : MemLp (partialDeriv i (η α)) 2 volume :=
      memLp_partial (hη α).1 (hη α).2.1 i
    have hi (α i β j : Fin d) :
        Integrable (fun x => partialDeriv i (η α) x * partialDeriv j (η β) x) :=
      (hm α i).integrable_mul (hm β j)
    have hi2 (α i : Fin d) : Integrable (fun x => partialDeriv i (η α) x ^ 2) := by
      simpa [sq] using hi α i α i
    have hdiv : 0 ≤ ∑ α, ∑ i, ∫ x, partialDeriv i (η α) x * partialDeriv α (η i) x := by
      have e : ∑ α, ∑ i, ∫ x, partialDeriv i (η α) x * partialDeriv α (η i) x =
          ∫ x, (∑ α, partialDeriv α (η α) x) ^ 2 := by
        simp only [sq, Finset.sum_mul_sum]
        rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hi α α i i]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_finsetSum _ fun i _ => hi α α i i]
        exact Finset.sum_congr rfl fun i _ =>
          swap (hη α).1 (hη α).2.1 (hη i).1 (hη i).2.1 α i
      rw [e]
      exact integral_nonneg fun x => sq_nonneg _
    rw [full (Ω := P.dom.carrier) (f := fun x => ∑ α, ∑ β, ∑ i, ∑ j,
      P.A α i β j * partialDeriv j (η β) x * partialDeriv i (η α) x)
      fun x hx => by simp [hz _ _ x hx]]
    have e1 (α i : Fin d) : ∫ x in P.dom.carrier, partialDeriv i (η α) x ^ 2 =
        ∫ x, partialDeriv i (η α) x ^ 2 := full fun x hx => by simp [hz _ _ x hx]
    simp only [e1]
    have h1 : Integrable fun x => ∑ α, ∑ i, partialDeriv i (η α) x ^ 2 :=
      integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hi2 α i
    have h2 : Integrable fun x => ∑ α, ∑ i, partialDeriv i (η α) x * partialDeriv α (η i) x :=
      integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hi α i i α
    have h3 : Integrable fun x => ∑ α, ∑ β, ∑ i, ∑ j,
        P.A α i β j * partialDeriv j (η β) x * partialDeriv i (η α) x := by
      refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      simpa only [mul_assoc] using (hi β j α i).const_mul (P.A α i β j)
    have h4 := integral_mono ((h1.add h2).const_mul (c / 2)) h3
      fun x => hpt fun α i => partialDeriv i (η α) x
    simp only [Pi.add_apply] at h4
    rw [integral_const_mul, integral_add h1 h2,
      integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hi2 α i,
      integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hi α i i α] at h4
    simp only [integral_finsetSum _ fun i _ => hi2 _ i,
      integral_finsetSum _ fun i _ => hi _ i i _] at h4
    refine le_trans ?_ h4
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdiv) (by positivity)
  · have h := hpt fun α i => ξ α * n i
    have e1 : ∑ i, ∑ j, (ξ i * n j) ^ 2 = (∑ α, ξ α ^ 2) * ∑ i, n i ^ 2 := by
      simp only [mul_pow, Finset.sum_mul_sum]
    have e2 : ∑ i, ∑ j, ξ i * n j * (ξ j * n i) = (∑ i, ξ i * n i) ^ 2 := by
      simp only [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2] at h
    have e3 := sum4_congr (f := fun α β i j => P.A α i β j * (ξ β * n j) * (ξ α * n i))
      (g := fun α β i j => P.A α i β j * ξ α * ξ β * n i * n j) fun α β i j => by ring
    rw [e3] at h
    refine le_trans ?_ h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
namespace Volt

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- An integral of values in `B (m s)` lies in `B (∫ m)`. -/
private theorem integral_mem {B : ℝ → Set X}
    (hB : ∀ r, 0 ≤ r → IsClosed (B r) ∧ Convex ℝ (B r) ∧ (0 : X) ∈ B r)
    (hs : ∀ r c x, 0 ≤ r → 0 ≤ c → x ∈ B r → c • x ∈ B (c * r))
    {μ : Measure ℝ} {m : ℝ → ℝ} (hm : Continuous m) (hp : ∀ s, 0 < m s) (hi : Integrable m μ)
    {v : ℝ → X} (hv : Integrable v μ) (h : ∀ᵐ s ∂μ, v s ∈ B (m s)) :
    ∫ s, v s ∂μ ∈ B (∫ s, m s ∂μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa using (hB 0 le_rfl).2.2
  have hn : Measurable fun s => (m s).toNNReal := hm.measurable.real_toNNReal
  let ν := μ.withDensity fun s => ((m s).toNNReal : ENNReal)
  let q (s : ℝ) : X := (m s)⁻¹ • v s
  have hmq (s : ℝ) : (m s).toNNReal • q s = v s := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hp s).le, smul_inv_smul₀ (hp s).ne']
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hi.2
  have hνu : ν.real univ = ∫ s, m s ∂μ := by
    have := integral_withDensity_eq_integral_smul (μ := μ) hn fun _ => (1 : ℝ)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hp _).le, smul_eq_mul, mul_one,
      integral_const] at this
    exact this
  have hν0 : ν ≠ 0 := by
    intro h0
    have h1 : ∫ s, m s ∂μ = 0 := by rw [← hνu, h0]; simp
    rw [integral_eq_zero_iff_of_nonneg (fun s => (hp s).le) hi] at h1
    have h2 : ∀ᵐ s ∂μ, False := h1.mono fun s hs => (hp s).ne' hs
    exact hμ (by simpa using h2)
  have : NeZero ν := ⟨hν0⟩
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hqi : Integrable q ν := by
    rw [integrable_withDensity_iff_integrable_smul hn]
    simpa only [hmq] using hv
  have hqB : ∀ᵐ s ∂ν, q s ∈ B 1 := by
    refine hac.ae_le (h.mono fun s hx => ?_)
    have := hs _ (m s)⁻¹ _ (hp s).le (inv_nonneg.2 (hp s).le) hx
    rwa [inv_mul_cancel₀ (hp s).ne'] at this
  have ha := (hB 1 zero_le_one).2.1.average_mem (hB 1 zero_le_one).1 hqB hqi
  have h3 := hs 1 (ν.real univ) _ zero_le_one measureReal_nonneg ha
  rw [measure_smul_average, mul_one, hνu, integral_withDensity_eq_integral_smul hn] at h3
  simpa only [hmq] using h3

private theorem exp_primitive {lam t : ℝ} (hl : lam ≠ 0) (R : ℝ) (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, lam * R * Real.exp (lam * s) = R * (Real.exp (lam * t) - 1) := by
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hl]
  simp only [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
  field_simp

private theorem pow_primitive (A C : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, C * (A * (C * s) ^ n / n.factorial) =
      A * (C * t) ^ (n + 1) / (n + 1).factorial := by
  have h (s : ℝ) : C * (A * (C * s) ^ n / n.factorial) =
      (C ^ (n + 1) * A / n.factorial) * s ^ n := by rw [mul_pow]; ring
  simp only [h]
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul, integral_pow,
    Nat.factorial_succ, mul_pow]
  push_cast
  field_simp
  simp

end Volt

/-- Invariance of a scale of closed convex sets under a linear Volterra equation. -/
private theorem volterra_gauge {T C₁ C₂ C₃ C₄ : ℝ} (hT : 0 < T) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (h₃ : 0 ≤ C₃) (h₄ : 0 ≤ C₄) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (B : ℝ → Set X)
      (S : ℝ → X → X) (F u w : ℝ → X) (u₀ : X),
      (∀ r, 0 ≤ r → IsClosed (B r) ∧ Convex ℝ (B r) ∧ (0 : X) ∈ B r) →
      (∀ r r', 0 ≤ r → r ≤ r' → B r ⊆ B r') →
      (∀ r r' x x', 0 ≤ r → 0 ≤ r' → x ∈ B r → x' ∈ B r' → x + x' ∈ B (r + r')) →
      (∀ r c x, 0 ≤ r → 0 ≤ c → x ∈ B r → c • x ∈ B (c * r)) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (∀ x x', ‖S t x - S t x'‖ ≤ C₁ * ‖x - x'‖) ∧
        S t 0 = 0 ∧ ∀ r, 0 ≤ r → ∀ x ∈ B r, S t x ∈ B (C₂ * r)) →
      (∀ v : ℝ → X, AEStronglyMeasurable v (volume.restrict (Ioo 0 T)) →
        AEStronglyMeasurable (fun t => S t (v t)) (volume.restrict (Ioo 0 T))) →
      AEStronglyMeasurable F (volume.restrict (Ioo 0 T)) →
      (∃ A, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖F t‖ ≤ A) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), F t ∈ B C₃) → u₀ ∈ B C₄ →
      IntegrableOn w (Ioo 0 T) → (∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in Ioc 0 t, w s) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), w t = F t + S t (u t)) →
      (∀ t ∈ Icc 0 T, u t ∈ B M) ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), w t ∈ B M := by
  set lam : ℝ := C₂ + 1 with hlam
  set R : ℝ := C₃ + C₄ + 1 with hR
  have hl0 : 0 < lam := by positivity
  have hR0 : 0 < R := by positivity
  refine ⟨lam * R * Real.exp (lam * T), by positivity, ?_⟩
  intro X _ _ _ B S F u w u₀ hB hmono hadd hsmul hS hSm hFm hFb hFB hu₀ hwi hu hw
  have hset : volume.restrict (Ioo 0 T) = volume.restrict (Ioc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [IntegrableOn] at hwi
  rw [hset] at hS hSm hFm hFb hFB hwi hw ⊢
  let ρ (t : ℝ) : ℝ := R * Real.exp (lam * t)
  have hρ (t : ℝ) : 0 ≤ ρ t := by positivity
  let A : ℝ := ∫ s in Ioc 0 T, ‖w s‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) :
      volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  obtain ⟨AF, hAF⟩ := hFb
  have hFi : Integrable F (volume.restrict (Ioc 0 T)) :=
    Integrable.of_bound hFm AF hAF
  have key (n : ℕ) : ∃ U : ℝ → X, Continuous U ∧ (∀ t ∈ Icc 0 T, U t ∈ B (ρ t)) ∧
      ∀ t ∈ Icc 0 T, ‖U t - u t‖ ≤ A * (C₁ * t) ^ n / n.factorial := by
    induction n with
    | zero =>
      refine ⟨fun _ => u₀, continuous_const, fun t ht => ?_, fun t ht => ?_⟩
      · refine hmono _ _ h₄ ?_ hu₀
        have h1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hl0.le ht.1)
        calc C₄ ≤ R := by linarith
          _ = R * 1 := (mul_one R).symm
          _ ≤ ρ t := mul_le_mul_of_nonneg_left h1 hR0.le
      · rw [hu t ht, sub_add_cancel_left, norm_neg]
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono_measure (hsub ht) (ae_of_all _ fun _ => norm_nonneg _) hwi.norm)
    | succ n ih =>
      obtain ⟨U, hUc, hUB, hUu⟩ := ih
      obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        hUc.continuousOn
      have hSi : Integrable (fun t => S t (U t)) (volume.restrict (Ioc 0 T)) := by
        refine Integrable.of_bound (hSm U hUc.aestronglyMeasurable) (C₁ * b) ?_
        filter_upwards [hS, ae_restrict_mem measurableSet_Ioc] with t h1 h2
        have h3 := h1.1 (U t) 0
        rw [h1.2.1, sub_zero, sub_zero] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (hb t (Ioc_subset_Icc_self h2)) h₁)
      let g (t : ℝ) : X := F t + S t (U t)
      have hgi : Integrable g (volume.restrict (Ioc 0 T)) := hFi.add hSi
      let g' : ℝ → X := (Ioc 0 T).indicator g
      have hg' : Integrable g' := (integrable_indicator_iff measurableSet_Ioc).2 hgi
      have hval {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..t, g' s = ∫ s in Ioc 0 t, g s := by
        rw [intervalIntegral.integral_of_le ht.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        exact indicator_of_mem (Ioc_subset_Ioc_right ht.2 hs) _
      refine ⟨fun t => u₀ + ∫ s in (0 : ℝ)..t, g' s, continuous_const.add
        (intervalIntegral.continuous_primitive (fun a b => hg'.intervalIntegrable) 0),
        fun t ht => ?_, fun t ht => ?_⟩
      · dsimp only
        rw [hval ht]
        let m (s : ℝ) : ℝ := lam * R * Real.exp (lam * s)
        have hmc : Continuous m := by fun_prop
        have hmi : Integrable m (volume.restrict (Ioc 0 t)) :=
          (hmc.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self
        have h1 : ∫ s in Ioc 0 t, g s ∈ B (∫ s in Ioc 0 t, m s) := by
          refine Volt.integral_mem hB hsmul hmc (fun s => by positivity) hmi
            (hgi.mono_measure (hsub ht)) ?_
          refine ae_mono (hsub ht) ?_
          filter_upwards [hS, hFB, ae_restrict_mem measurableSet_Ioc] with s h1 h2 h3
          have h4 := h1.2.2 _ (hρ s) _ (hUB s (Ioc_subset_Icc_self h3))
          have h5 := hadd _ _ _ _ h₃ (mul_nonneg h₂ (hρ s)) h2 h4
          refine hmono _ _ (add_nonneg h₃ (mul_nonneg h₂ (hρ s))) ?_ h5
          have h6 : 1 ≤ Real.exp (lam * s) := Real.one_le_exp (mul_nonneg hl0.le h3.1.le)
          have h7 : C₃ ≤ ρ s := by
            calc C₃ ≤ R := by linarith
              _ = R * 1 := (mul_one R).symm
              _ ≤ ρ s := mul_le_mul_of_nonneg_left h6 hR0.le
          calc C₃ + C₂ * ρ s ≤ ρ s + C₂ * ρ s := by linarith
            _ = m s := by simp only [m, ρ, hlam]; ring
        have hmv : ∫ s in Ioc 0 t, m s = R * (Real.exp (lam * t) - 1) :=
          Volt.exp_primitive hl0.ne' R ht.1
        have h8 : 0 ≤ R * (Real.exp (lam * t) - 1) :=
          mul_nonneg hR0.le (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hl0.le ht.1)))
        rw [hmv] at h1
        refine hmono _ _ (add_nonneg h₄ h8) ?_ (hadd _ _ _ _ h₄ h8 hu₀ h1)
        simp only [ρ]
        linarith
      · dsimp only
        rw [hval ht, hu t ht, add_sub_add_left_eq_sub,
          ← integral_sub (hgi.mono_measure (hsub ht)) (hwi.mono_measure (hsub ht)),
          ← Volt.pow_primitive A C₁ n ht.1]
        refine norm_integral_le_of_norm_le ?_ ?_
        · have hc : Continuous fun s : ℝ => C₁ * (A * (C₁ * s) ^ n / n.factorial) := by fun_prop
          exact (hc.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self
        · refine ae_mono (hsub ht) ?_
          filter_upwards [hS, hw, ae_restrict_mem measurableSet_Ioc] with s h1 h2 h3
          rw [h2]
          simp only [g, add_sub_add_left_eq_sub]
          exact (h1.1 _ _).trans (mul_le_mul_of_nonneg_left (hUu s (Ioc_subset_Icc_self h3)) h₁)
  choose U hU1 hU2 hU3 using key
  have hmem {t : ℝ} (ht : t ∈ Icc 0 T) : u t ∈ B (ρ t) := by
    refine (hB _ (hρ t)).1.mem_of_tendsto (f := fun n => U n t) (b := atTop) ?_
      (Eventually.of_forall fun n => hU2 n t ht)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => A * ((C₁ * t) ^ n / n.factorial)) atTop (𝓝 (A * 0)) :=
      (FloorSemiring.tendsto_pow_div_factorial_atTop (C₁ * t)).const_mul A
    rw [mul_zero] at h0
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hU3 n t ht).trans_eq ?_) h0
    ring
  have hexp {t : ℝ} (ht : t ∈ Icc 0 T) : ρ t ≤ R * Real.exp (lam * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hl0.le)) hR0.le
  have hRT : 0 ≤ R * Real.exp (lam * T) := by positivity
  refine ⟨fun t ht => hmono _ _ (hρ t) ?_ (hmem ht), ?_⟩
  · refine (hexp ht).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left hRT (by linarith)
  · filter_upwards [hS, hFB, hw, ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3 h4
    have ht := Ioc_subset_Icc_self h4
    rw [h3]
    have h5 := h1.2.2 _ (hρ t) _ (hmem ht)
    refine hmono _ _ (add_nonneg h₃ (mul_nonneg h₂ (hρ t))) ?_
      (hadd _ _ _ _ h₃ (mul_nonneg h₂ (hρ t)) h2 h5)
    have h6 : C₂ * ρ t ≤ C₂ * (R * Real.exp (lam * T)) :=
      mul_le_mul_of_nonneg_left (hexp ht) h₂
    have h7 : 1 ≤ Real.exp (lam * T) := Real.one_le_exp (mul_nonneg hl0.le hT.le)
    have h8 : C₃ ≤ R * Real.exp (lam * T) := by nlinarith
    calc C₃ + C₂ * ρ t ≤ R * Real.exp (lam * T) + C₂ * (R * Real.exp (lam * T)) :=
        add_le_add h8 h6
      _ = lam * R * Real.exp (lam * T) := by rw [hlam]; ring

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

namespace Elas1
variable {d : ℕ}

private theorem pair_tendsto {μ : Measure (E d)} {X Y : ℕ → E d → ℝ} {x y : E d → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : ∀ n, MemLp (Y n) 2 μ) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (X n - x) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (Y n - y) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, X n a * Y n a ∂μ) atTop (𝓝 (∫ a, x a * y a ∂μ)) := by
  have e {u v : E d → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      inner ℝ (hv.toLp v) (hu.toLp u) = ∫ a, u a * v a ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with a h h'
    rw [h, h']
    simp
  have t1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX x hx).2 h1
  have t2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Y hY y hy).2 h2
  have := t2.inner (𝕜 := ℝ) t1
  simpa only [e (hX _) (hY _), e hx hy] using this

private theorem test_mem {V Ω : Set (E d)} {η : E d → ℝ} (h : TestC1 V η) :
    MemLp η 2 (volume.restrict Ω) ∧ ∀ i, MemLp (partialDeriv i η) 2 (volume.restrict Ω) :=
  ⟨(h.1.continuous.memLp_of_hasCompactSupport h.2.1).restrict _, fun i =>
    (((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (h.2.1.fderiv_apply ℝ _)).restrict _⟩

private theorem isH1c_congr {V Ω : Set (E d)} {f : E d → ℝ} {Df Dg : Fin d → E d → ℝ}
    (h : IsH1c V Ω f Df) (hg : ∀ i, Df i =ᵐ[volume.restrict Ω] Dg i) : IsH1c V Ω f Dg := by
  obtain ⟨h1, h2, η, h3, h4, h5⟩ := h
  refine ⟨h1, fun i => (memLp_congr_ae (hg i)).1 (h2 i), η, h3, h4, fun i => ?_⟩
  refine (h5 i).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hg i] with x hx
  simp [hx]

private theorem poincare_test {Ω : Set (E d)} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (i : Fin d) {η : E d → ℝ} (h : TestC1 Ω η) :
    ∫ x in Ω, η x * η x ≤
      4 * R ^ 2 * ∫ x in Ω, partialDeriv i η x * partialDeriv i η x := by
  let v := EuclideanSpace.single i (1 : ℝ)
  let ℓ : E d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have hz : ∀ x, x ∉ Ω → η x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (h.2.2 hx')
  have hd : Differentiable ℝ η := h.1.differentiable (by simp)
  have hc : Continuous (partialDeriv i η) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (g : E d → ℝ) (hg : Continuous g) : Integrable (fun x => η x * g x) :=
    (h.1.continuous.mul hg).integrable_of_hasCompactSupport h.2.1.mul_right
  have hℓ : ℓ v = 1 := by simp [ℓ, v, EuclideanSpace.single]
  have hq : Continuous fun x => ℓ x * partialDeriv i η x := ℓ.continuous.mul hc
  have e (x : E d) : fderiv ℝ (fun x => η x * ℓ x) x v = η x + ℓ x * partialDeriv i η x := by
    rw [fderiv_fun_mul (hd x) ℓ.differentiableAt]
    change η x * fderiv ℝ ℓ x v + ℓ x * fderiv ℝ η x v = _
    rw [ℓ.fderiv, hℓ, mul_one]
    rfl
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (E d))) (f := η) (g := fun x => η x * ℓ x) (v := v) ?_ ?_ ?_
    (fun x _ => hd x) (fun x _ => (hd x).mul ℓ.differentiableAt)
  · simp only [e] at key
    have e1 : ∫ x, η x * (η x + ℓ x * partialDeriv i η x) =
        (∫ x, η x * η x) + ∫ x, η x * (ℓ x * partialDeriv i η x) := by
      rw [← integral_add (hi _ h.1.continuous) (hi _ hq)]
      exact integral_congr_ae (.of_forall fun x => by ring)
    have e2 : ∫ x, fderiv ℝ η x v * (η x * ℓ x) = ∫ x, η x * (ℓ x * partialDeriv i η x) :=
      integral_congr_ae (.of_forall fun x => by
        change fderiv ℝ η x v * (η x * ℓ x) = η x * (ℓ x * fderiv ℝ η x v)
        ring)
    rw [e1, e2] at key
    have s1 : ∫ x in Ω, η x * η x = ∫ x, η x * η x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]
    have s2 : ∫ x in Ω, η x * (ℓ x * partialDeriv i η x) =
        ∫ x, η x * (ℓ x * partialDeriv i η x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]
    rw [← s1, ← s2] at key
    have hm := test_mem (Ω := Ω) h
    have a1 := abs_integral_mul_le hm.1 (hm.2 i)
    have hle : |∫ x in Ω, η x * (ℓ x * partialDeriv i η x)| ≤
        R * (nrm Ω η * nrm Ω (partialDeriv i η)) := by
      have m1 : MemLp (fun x => ℓ x * partialDeriv i η x) 2 (volume.restrict Ω) :=
        (hq.memLp_of_hasCompactSupport
          (h.2.1.fderiv_apply ℝ v).mul_left).restrict _
      refine (abs_integral_mul_le hm.1 m1).trans ?_
      have : nrm Ω (fun x => ℓ x * partialDeriv i η x) ≤ R * nrm Ω (partialDeriv i η) := by
        have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (μ := volume.restrict Ω)
          m1.aestronglyMeasurable (g := partialDeriv i η) (c := R) ?_
        · rw [nrm, nrm, ← ENNReal.toReal_ofReal hR, ← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (hm.2 i).eLpNorm_ne_top) hb
        · have hts : ∀ x, x ∉ Ω → partialDeriv i η x = 0 := fun x hx =>
            image_eq_zero_of_notMem_tsupport fun hx' =>
              hx (h.2.2 (tsupport_fderiv_apply_subset ℝ v hx'))
          refine .of_forall fun x => ?_
          by_cases hx : x ∈ Ω
          · rw [norm_mul]
            gcongr
            exact (PiLp.norm_apply_le x i).trans (hΩ x hx)
          · simp [hts x hx]
      calc _ ≤ nrm Ω η * (R * nrm Ω (partialDeriv i η)) := by
            gcongr
            exact ENNReal.toReal_nonneg
        _ = _ := by ring
    have n1 : ∫ x in Ω, η x * η x = nrm Ω η ^ 2 := by
      rw [nrm_sq hm.1]; exact integral_congr_ae (.of_forall fun x => by ring)
    have n2 : ∫ x in Ω, partialDeriv i η x * partialDeriv i η x =
        nrm Ω (partialDeriv i η) ^ 2 := by
      rw [nrm_sq (hm.2 i)]; exact integral_congr_ae (.of_forall fun x => by ring)
    rw [n1, n2]
    rw [n1] at key
    have h3 := (abs_le.1 hle).1
    nlinarith [sq_nonneg (nrm Ω η - 2 * R * nrm Ω (partialDeriv i η))]
  · refine (hi _ hq).congr (.of_forall fun x => ?_)
    change η x * (ℓ x * fderiv ℝ η x v) = fderiv ℝ η x v * (η x * ℓ x)
    ring
  · simp only [e]
    exact hi _ (h.1.continuous.add hq)
  · exact hi _ (h.1.continuous.mul ℓ.continuous)

private theorem poincare {Ω : Set (E d)} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (i : Fin d) {f : E d → ℝ} {Df : Fin d → E d → ℝ}
    (h : IsH1c Ω Ω f Df) : nrm Ω f ≤ 2 * R * nrm Ω (Df i) := by
  obtain ⟨h1, h2, η, h3, h4, h5⟩ := h
  have hm n := test_mem (Ω := Ω) (h3 n)
  have t1 := pair_tendsto (fun n => (hm n).1) (fun n => (hm n).1) h1 h1 h4 h4
  have t2 := pair_tendsto (fun n => (hm n).2 i) (fun n => (hm n).2 i) (h2 i) (h2 i) (h5 i) (h5 i)
  have := le_of_tendsto_of_tendsto' t1 (t2.const_mul (4 * R ^ 2))
    fun n => poincare_test hR hΩ i (h3 n)
  have n1 : ∫ x in Ω, f x * f x = nrm Ω f ^ 2 := by
    rw [nrm_sq h1]; exact integral_congr_ae (.of_forall fun x => by ring)
  have n2 : ∫ x in Ω, Df i x * Df i x = nrm Ω (Df i) ^ 2 := by
    rw [nrm_sq (h2 i)]; exact integral_congr_ae (.of_forall fun x => by ring)
  rw [n1, n2] at this
  have p2 : 0 ≤ nrm Ω (Df i) := ENNReal.toReal_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith [this]

private theorem lim_eq {Ω : Set (E d)} {S : (E d → ℝ) → Prop}
    (hS : ∀ η, S η → MemLp η 2 (volume.restrict Ω) ∧
      ∀ i, MemLp (partialDeriv i η) 2 (volume.restrict Ω))
    {N : Fin d → Fin d → E d → ℝ} {f : Fin d → E d → ℝ}
    (hN : ∀ α i, MemLp (N α i) 2 (volume.restrict Ω)) (hf : ∀ α, MemLp (f α) 2 (volume.restrict Ω))
    (h : ∀ Θ : Fin d → E d → ℝ, (∀ α, S (Θ α)) →
      ∑ α, ∑ i, ∫ x in Ω, N α i x * partialDeriv i (Θ α) x = ∑ α, ∫ x in Ω, f α x * Θ α x)
    {w : Fin d → E d → ℝ} {Dw : Fin d → Fin d → E d → ℝ}
    (hw : ∀ α, MemLp (w α) 2 (volume.restrict Ω))
    (hD : ∀ α i, MemLp (Dw α i) 2 (volume.restrict Ω)) {η : Fin d → ℕ → E d → ℝ}
    (h1 : ∀ α n, S (η α n))
    (h2 : ∀ α, Tendsto (fun n => eLpNorm (η α n - w α) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (h3 : ∀ α i, Tendsto (fun n => eLpNorm (partialDeriv i (η α n) - Dw α i) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∑ α, ∑ i, ∫ x in Ω, N α i x * Dw α i x = ∑ α, ∫ x in Ω, f α x * w α x := by
  have z {g : E d → ℝ} : Tendsto (fun _ : ℕ => eLpNorm (g - g) 2 (volume.restrict Ω)) atTop
      (𝓝 0) := by simp
  have t1 := tendsto_finsetSum Finset.univ fun α (_ : α ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      pair_tendsto (fun _ => hN α i) (fun n => (hS _ (h1 α n)).2 i) (hN α i) (hD α i) z (h3 α i)
  have t2 := tendsto_finsetSum Finset.univ fun α (_ : α ∈ Finset.univ) =>
    pair_tendsto (fun _ => hf α) (fun n => (hS _ (h1 α n)).1) (hf α) (hw α) z (h2 α)
  exact tendsto_nhds_unique (t1.congr fun n => h _ fun α => h1 α n) t2

private theorem memLp_comb {μ : Measure (E d)} (c : Fin d → Fin d → ℝ)
    {g : Fin d → Fin d → E d → ℝ} (h : ∀ i j, MemLp (g i j) 2 μ) :
    MemLp (fun x => ∑ i, ∑ j, c i j * g i j x) 2 μ :=
  memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (h i j).const_mul (c i j)

private theorem coercive_lim (P : Model d) {θ : ℝ}
    (hG : ∀ η : Fin d → E d → ℝ, (∀ α, TestC1 P.dom.carrier (η α)) →
      θ * ∑ α, ∑ i, ∫ x in P.dom.carrier, partialDeriv i (η α) x ^ 2 ≤
        ∫ x in P.dom.carrier, ∑ α, ∑ β, ∑ i, ∑ j,
          P.A α i β j * partialDeriv j (η β) x * partialDeriv i (η α) x)
    {w : Fin d → E d → ℝ} {Dw : Fin d → Fin d → E d → ℝ}
    (hw : ∀ α, IsH1c P.dom.carrier P.dom.carrier (w α) (Dw α)) :
    θ * ∑ α, ∑ i, nrm P.dom.carrier (Dw α i) ^ 2 ≤
      ∑ α, ∑ i, ∫ x in P.dom.carrier, (∑ β, ∑ j, P.A α i β j * Dw β j x) * Dw α i x := by
  have hD α i := (hw α).2.1 i
  choose η h1 h2 h3 using fun α => (hw α).2.2
  have hm α n i := (test_mem (Ω := P.dom.carrier) (h1 α n)).2 i
  -- the bilinear form as a sum of pairings
  have form (X : Fin d → Fin d → E d → ℝ)
      (hX : ∀ α i, MemLp (X α i) 2 (volume.restrict P.dom.carrier)) (α i : Fin d) :
      ∫ x in P.dom.carrier, (∑ β, ∑ j, P.A α i β j * X β j x) * X α i x =
        ∑ β, ∑ j, P.A α i β j * ∫ x in P.dom.carrier, X β j x * X α i x := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by ring)
      · exact fun j _ => ((hX β j).const_mul _).integrable_mul (hX α i)
    · exact fun β _ => integrable_finsetSum _ fun j _ =>
        ((hX β j).const_mul _).integrable_mul (hX α i)
  have form' (n : ℕ) : ∫ x in P.dom.carrier, ∑ α, ∑ β, ∑ i, ∑ j,
      P.A α i β j * partialDeriv j (η β n) x * partialDeriv i (η α n) x =
      ∑ α, ∑ i, ∑ β, ∑ j, P.A α i β j *
        ∫ x in P.dom.carrier, partialDeriv j (η β n) x * partialDeriv i (η α n) x := by
    rw [← Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
      form (fun β j => partialDeriv j (η β n)) (fun β j => hm β n j) α i]
    have hi α i : Integrable (fun x => (∑ β, ∑ j, P.A α i β j * partialDeriv j (η β n) x) *
        partialDeriv i (η α n) x) (volume.restrict P.dom.carrier) :=
      (memLp_comb _ fun β j => hm β n j).integrable_mul (hm α n i)
    rw [← Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun i _ => hi α i,
      ← integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hi α i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_mul]
  have t1 := (tendsto_finsetSum Finset.univ fun α (_ : α ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      pair_tendsto (fun n => hm α n i) (fun n => hm α n i) (hD α i) (hD α i) (h3 α i)
        (h3 α i)).const_mul θ
  have t2 := tendsto_finsetSum Finset.univ fun α (_ : α ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun β (_ : β ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (pair_tendsto (fun n => hm β n j) (fun n => hm α n i) (hD β j) (hD α i) (h3 β j)
        (h3 α i)).const_mul (P.A α i β j)
  have h := le_of_tendsto_of_tendsto' t1 t2 fun n => by
    have := hG (fun α => η α n) fun α => h1 α n
    rw [form'] at this
    simpa only [pow_two] using this
  rw [Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => form Dw hD α i]
  simpa only [nrm_sq (hD _ _), pow_two] using h

private theorem static (P : Model d) (hP : P.Hypotheses) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : Fin d → E d → ℝ) (Dw : Fin d → Fin d → E d → ℝ) (f : Fin d → E d → ℝ)
      (N : Fin d → Fin d → E d → ℝ),
      (∀ α, IsH1c P.dom.carrier P.dom.carrier (w α) (Dw α)) →
      (∀ α, MemLp (f α) 2 (volume.restrict P.dom.carrier)) →
      (∀ α i, MemLp (N α i) 2 (volume.restrict P.dom.carrier)) →
      (∀ Θ : Fin d → E d → ℝ, (∀ α, IsTestFunctionOn P.dom.carrier (Θ α)) →
        ∑ α, ∑ i, ∫ x in P.dom.carrier, ((∑ β, ∑ j, P.A α i β j * Dw β j x) + N α i x) *
          partialDeriv i (Θ α) x = ∑ α, ∫ x in P.dom.carrier, f α x * Θ α x) →
      ∑ α, ∑ i, nrm P.dom.carrier (Dw α i) ≤ C * (∑ α, nrm P.dom.carrier (f α) +
        ∑ α, ∑ i, nrm P.dom.carrier (N α i)) ∧
      ∑ α, nrm P.dom.carrier (w α) ≤ C * (∑ α, nrm P.dom.carrier (f α) +
        ∑ α, ∑ i, nrm P.dom.carrier (N α i)) := by
  obtain ⟨θ, hθ, hG, -, -⟩ := elas_coef P hP
  obtain ⟨R₀, hR₀⟩ := P.dom.isBounded.exists_norm_le
  let R := |R₀|
  have hR : 0 ≤ R := abs_nonneg _
  have hΩ : ∀ x ∈ P.dom.carrier, ‖x‖ ≤ R := fun x hx => (hR₀ x hx).trans (le_abs_self _)
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  let i₀ : Fin d := ⟨0, hd⟩
  have ho := P.dom.isOpen
  let c := d ^ 2 * (2 * R + 1) / θ
  have hc : 0 ≤ c := by positivity
  refine ⟨c + 2 * R * c, by positivity, fun w Dw f N hw hf hN h => ?_⟩
  set Φ := ∑ α, nrm P.dom.carrier (f α)
  set Ψ := ∑ α, ∑ i, nrm P.dom.carrier (N α i)
  set W := ∑ α, ∑ i, nrm P.dom.carrier (Dw α i) with hW
  have n0 (g : E d → ℝ) : 0 ≤ nrm P.dom.carrier g := ENNReal.toReal_nonneg
  have hΦ : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => n0 _
  have hΨ : 0 ≤ Ψ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n0 _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n0 _
  have hD α i := (hw α).2.1 i
  have hWi α i : nrm P.dom.carrier (Dw α i) ≤ W :=
    (Finset.single_le_sum (f := fun i => nrm P.dom.carrier (Dw α i)) (fun _ _ => n0 _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum
        (f := fun α => ∑ i, nrm P.dom.carrier (Dw α i))
        (fun _ _ => Finset.sum_nonneg fun _ _ => n0 _) (Finset.mem_univ α))
  have hAD α i : MemLp (fun x => ∑ β, ∑ j, P.A α i β j * Dw β j x) 2
      (volume.restrict P.dom.carrier) := memLp_comb _ hD
  -- the equation holds for `C¹` tests, then for `w`
  have h' : ∀ Θ : Fin d → E d → ℝ, (∀ α, TestC1 P.dom.carrier (Θ α)) →
      ∑ α, ∑ i, ∫ x in P.dom.carrier, ((∑ β, ∑ j, P.A α i β j * Dw β j x) + N α i x) *
        partialDeriv i (Θ α) x = ∑ α, ∫ x in P.dom.carrier, f α x * Θ α x := fun Θ hΘ => by
    choose φ p1 p2 p3 using fun α => testC1_approx ho (hΘ α)
    have r {g : ℕ → E d → ℝ} (hg : Tendsto (fun n => eLpNorm (g n) 2 volume) atTop (𝓝 0)) :
        Tendsto (fun n => eLpNorm (g n) 2 (volume.restrict P.dom.carrier)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le)
        fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
    exact lim_eq (S := IsTestFunctionOn P.dom.carrier)
      (fun η hη => test_mem (IsTestFunctionOn.testC1 hη))
      (fun α i => (hAD α i).add (hN α i)) hf h (fun α => (test_mem (hΘ α)).1)
      (fun α i => (test_mem (hΘ α)).2 i) p1 (fun α => r (p2 α)) fun α i => r (p3 α i)
  choose η h1 h2 h3 using fun α => (hw α).2.2
  have heq := lim_eq (S := TestC1 P.dom.carrier) (fun η hη => test_mem hη)
    (fun α i => (hAD α i).add (hN α i)) hf h' (fun α => (hw α).1) hD h1 h2 h3
  have hcoer := coercive_lim P hG hw
  have hsplit α i : ∫ x in P.dom.carrier, ((∑ β, ∑ j, P.A α i β j * Dw β j x) + N α i x) *
      Dw α i x = (∫ x in P.dom.carrier, (∑ β, ∑ j, P.A α i β j * Dw β j x) * Dw α i x) +
        ∫ x in P.dom.carrier, N α i x * Dw α i x := by
    simp only [add_mul]
    exact integral_add ((hAD α i).integrable_mul (hD α i)) ((hN α i).integrable_mul (hD α i))
  simp only [Pi.add_apply, hsplit, Finset.sum_add_distrib] at heq
  have hpw α : nrm P.dom.carrier (w α) ≤ 2 * R * nrm P.dom.carrier (Dw α i₀) :=
    poincare hR hΩ i₀ (hw α)
  have e1 : ∑ α, ∫ x in P.dom.carrier, f α x * w α x ≤ Φ * (2 * R * W) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun α _ => (le_abs_self _).trans
      ((abs_integral_mul_le (hf α) (hw α).1).trans ?_)
    gcongr
    · exact n0 _
    · exact (hpw α).trans (by gcongr; exact hWi α i₀)
  have e2 : -(∑ α, ∑ i, ∫ x in P.dom.carrier, N α i x * Dw α i x) ≤ Ψ * W := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => (neg_le_abs _).trans
      ((abs_integral_mul_le (hN α i) (hD α i)).trans ?_)
    gcongr
    · exact n0 _
    · exact hWi α i
  have e3 : W ^ 2 ≤ d ^ 2 * ∑ α, ∑ i, nrm P.dom.carrier (Dw α i) ^ 2 := by
    have a1 : W ^ 2 ≤ d * ∑ α, (∑ i, nrm P.dom.carrier (Dw α i)) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun α => ∑ i, nrm P.dom.carrier (Dw α i))
    have a2 : ∑ α, (∑ i, nrm P.dom.carrier (Dw α i)) ^ 2 ≤
        ∑ α, d * ∑ i, nrm P.dom.carrier (Dw α i) ^ 2 := Finset.sum_le_sum fun α _ => by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i => nrm P.dom.carrier (Dw α i))
    calc W ^ 2 ≤ _ := a1
      _ ≤ d * ∑ α, d * ∑ i, nrm P.dom.carrier (Dw α i) ^ 2 := by gcongr
      _ = _ := by rw [← Finset.mul_sum]; ring
  have e4 : θ * W ^ 2 ≤ d ^ 2 * ((2 * R + 1) * (Φ + Ψ)) * W := by
    calc θ * W ^ 2 ≤ θ * (d ^ 2 * ∑ α, ∑ i, nrm P.dom.carrier (Dw α i) ^ 2) := by gcongr
      _ = d ^ 2 * (θ * ∑ α, ∑ i, nrm P.dom.carrier (Dw α i) ^ 2) := by ring
      _ ≤ d ^ 2 * ((2 * R + 1) * (Φ + Ψ) * W) := by
        have : 0 ≤ (Φ + 2 * R * Ψ) * W := by positivity
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      _ = _ := by ring
  have e5 : W ≤ c * (Φ + Ψ) := by
    rcases hW0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : θ * W ≤ d ^ 2 * ((2 * R + 1) * (Φ + Ψ)) := by
        refine le_of_mul_le_mul_right ?_ h0
        linarith [e4]
      have e : c * (Φ + Ψ) = d ^ 2 * ((2 * R + 1) * (Φ + Ψ)) / θ := by simp only [c]; ring
      rw [e, le_div_iff₀ hθ]
      linarith
  have hs : 0 ≤ Φ + Ψ := by positivity
  constructor
  · refine e5.trans ?_
    gcongr
    have : 0 ≤ 2 * R * c := by positivity
    linarith
  · have : ∑ α, nrm P.dom.carrier (w α) ≤ 2 * R * W := by
      calc _ ≤ ∑ α, 2 * R * nrm P.dom.carrier (Dw α i₀) := Finset.sum_le_sum fun α _ => hpw α
        _ = 2 * R * ∑ α, nrm P.dom.carrier (Dw α i₀) := by rw [Finset.mul_sum]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by positivity)
          exact Finset.single_le_sum (f := fun i => nrm P.dom.carrier (Dw α i))
            (fun _ _ => n0 _) (Finset.mem_univ i₀)
    calc _ ≤ 2 * R * W := this
      _ ≤ 2 * R * (c * (Φ + Ψ)) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ c * (Φ + Ψ) := by positivity
        linarith

private theorem prim_pair (D : C2Domain d) {T : ℝ} {f₀ : E d → ℝ} {g f : ℝ → E d → ℝ}
    (h : D.IsTimePrimitive T f₀ g f) (hf₀ : MemLp f₀ 2 (volume.restrict D.carrier)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {ψ : E d → ℝ} (hψ : MemLp ψ 2 (volume.restrict D.carrier)) :
    ∫ x in D.carrier, f t x * ψ x = (∫ x in D.carrier, f₀ x * ψ x) +
      ∫ s in Ioc 0 t, ∫ x in D.carrier, g s x * ψ x := by
  have h0 := Bridge.finite_dom D
  have h1 : MemLp (Function.uncurry g) 2
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict D.carrier)) := by
    have := h.1
    rw [cyl_measure] at this
    exact this.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (fun s (hs : s ∈ Ioc 0 t) =>
        (⟨hs.1, hs.2.trans_lt ht.2⟩ : s ∈ Ioo 0 T)) le_rfl) le_rfl)
  have h2 : MemLp (fun y : ℝ × E d => ψ y.2) 2
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict D.carrier)) := hψ.comp_snd _
  have hi : Integrable (fun y : ℝ × E d => g y.1 y.2 * ψ y.2)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict D.carrier)) := h1.integrable_mul h2
  have e1 : ∫ x in D.carrier, f t x * ψ x =
      ∫ x in D.carrier, (f₀ x * ψ x + ∫ s in Ioc 0 t, g s x * ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [h.2 t ⟨ht.1.le, ht.2.le⟩] with x hx
    rw [hx, add_mul, integral_mul_const]
  have i1 : Integrable (fun x => f₀ x * ψ x) (volume.restrict D.carrier) := hf₀.integrable_mul hψ
  have i2 : Integrable (fun x => ∫ s in Ioc 0 t, g s x * ψ x) (volume.restrict D.carrier) :=
    hi.integral_prod_right
  rw [e1, integral_add i1 i2]
  congr 1
  exact integral_integral_swap hi.swap

private theorem slice_int (D : C2Domain d) {T : ℝ} {g : ℝ → E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier))) :
    IntegrableOn (fun s => nrm D.carrier (g s)) (Ioo 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  exact (slice_nrm D T hg).2.1.integrable (by norm_num)

private theorem time_pair_le (D : C2Domain d) {T : ℝ} {g : ℝ → E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier))) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {ψ : E d → ℝ} (hψ : MemLp ψ 2 (volume.restrict D.carrier)) :
    |∫ s in Ioc 0 t, ∫ x in D.carrier, g s x * ψ x| ≤
      (∫ s in Ioc 0 t, nrm D.carrier (g s)) * nrm D.carrier ψ := by
  have hs : Ioc 0 t ⊆ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  rw [← integral_mul_const]
  have hi : Integrable (fun s => nrm D.carrier (g s) * nrm D.carrier ψ)
      (volume.restrict (Ioc 0 t)) := ((slice_int D hg).mono_set hs).mul_const _
  refine norm_integral_le_of_norm_le (f := fun s => ∫ x in D.carrier, g s x * ψ x) hi ?_
  have := ae_mono (Measure.restrict_mono hs le_rfl) (slice_nrm D T hg).1
  filter_upwards [this] with s h
  exact abs_integral_mul_le h hψ

private theorem prim_nrm (D : C2Domain d) {T : ℝ} {f₀ : E d → ℝ} {g f : ℝ → E d → ℝ}
    (h : D.IsTimePrimitive T f₀ g f) (hf₀ : MemLp f₀ 2 (volume.restrict D.carrier))
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (f t) ≤
      nrm D.carrier f₀ + ∫ s in Ioc 0 t, nrm D.carrier (g s) := by
  filter_upwards [(slice_nrm D T hf).1, ae_restrict_mem measurableSet_Ioo] with t h1 ht
  have e := prim_pair D h hf₀ ht h1
  have e' : nrm D.carrier (f t) ^ 2 ≤ (nrm D.carrier f₀ +
      ∫ s in Ioc 0 t, nrm D.carrier (g s)) * nrm D.carrier (f t) := by
    rw [nrm_sq h1, add_mul]
    calc _ = ∫ x in D.carrier, f t x * f t x := integral_congr_ae (.of_forall fun x => by ring)
      _ ≤ _ := by
        rw [e]
        exact add_le_add ((le_abs_self _).trans (abs_integral_mul_le hf₀ h1))
          ((le_abs_self _).trans (time_pair_le D h.1 ht h1))
  have h0 : 0 ≤ nrm D.carrier (f t) := ENNReal.toReal_nonneg
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    exact add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg)
  · exact le_of_mul_le_mul_right (by rwa [← pow_two]) h2

private theorem prim_grad_nrm (D : C2Domain d) {T : ℝ} {f₀ Df₀ : E d → ℝ} {g f : ℝ → E d → ℝ}
    {Dg Df : ℝ → E d → ℝ} {j : Fin d}
    (h : D.IsTimePrimitive T f₀ g f) (hf₀ : MemLp f₀ 2 (volume.restrict D.carrier))
    (hD₀ : MemLp Df₀ 2 (volume.restrict D.carrier)) (hw₀ : IsWeakPartialDerivOn D.carrier j f₀ Df₀)
    (hf : D.IsSliceDeriv T j f Df) (hg : D.IsSliceDeriv T j g Dg) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (Df t) ≤
      nrm D.carrier Df₀ + ∫ s in Ioc 0 t, nrm D.carrier (Dg s) := by
  filter_upwards [(slice_nrm D T hf.1).1, (slice_nrm D T hf.2.1).1, hf.2.2,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 ht
  have hI : 0 ≤ ∫ s in Ioc 0 t, nrm D.carrier (Dg s) :=
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  have h0 : 0 ≤ nrm D.carrier Df₀ := ENNReal.toReal_nonneg
  obtain ⟨G, hG, hG', hGn⟩ := weak_of_bound D.isOpen h1 (add_nonneg h0 hI) (i := j) fun η hη => by
    have hm := test_mem (Ω := D.carrier) (IsTestFunctionOn.testC1 hη)
    rw [prim_pair D h hf₀ ht (hm.2 j), hw₀ η hη]
    have e : ∫ s in Ioc 0 t, ∫ x in D.carrier, g s x * partialDeriv j η x =
        ∫ s in Ioc 0 t, -∫ x in D.carrier, Dg s x * η x := by
      refine integral_congr_ae ?_
      have := ae_mono (Measure.restrict_mono
        (fun s (hs : s ∈ Ioc 0 t) => (⟨hs.1, hs.2.trans_lt ht.2⟩ : s ∈ Ioo 0 T)) le_rfl) hg.2.2
      filter_upwards [this] with s hs
      exact hs η hη
    rw [e, integral_neg, add_mul, ← neg_add, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_integral_mul_le hD₀ hm.1)
      (time_pair_le D hg.2.1 ht hm.1))
  have := weak_unique D.isOpen h2 hG h3 hG'
  rw [nrm, eLpNorm_congr_ae this]
  exact hGn

private theorem nrm_sum_abs {Ω : Set (E d)} {g : Fin d → Fin d → E d → ℝ} {f : E d → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ k l, MemLp (g k l) 2 (volume.restrict Ω))
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (h : ∀ x, |f x| ≤ c * ∑ k, ∑ l, |g k l x|) :
    MemLp f 2 (volume.restrict Ω) ∧ nrm Ω f ≤ c * ∑ k, ∑ l, nrm Ω (g k l) := by
  have hg' k l : MemLp (fun x => |g k l x|) 2 (volume.restrict Ω) := (hg k l).norm
  have hs : MemLp (fun x => ∑ k, ∑ l, |g k l x|) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ => hg' k l
  have hb : ∀ᵐ x ∂(volume.restrict Ω), ‖f x‖ ≤ c * ‖∑ k, ∑ l, |g k l x|‖ :=
    .of_forall fun x => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        abs_nonneg _)]
      exact h x
  refine ⟨hs.of_le_mul hf hb, ?_⟩
  have e1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf hb 2
  have e2 : (eLpNorm (fun x => ∑ k, ∑ l, |g k l x|) 2 (volume.restrict Ω)).toReal ≤
      ∑ k, ∑ l, nrm Ω (g k l) := by
    have a1 : eLpNorm (fun x => ∑ k, ∑ l, |g k l x|) 2 (volume.restrict Ω) ≤
        ∑ k, ∑ l, eLpNorm (g k l) 2 (volume.restrict Ω) := by
      have b1 : (fun x => ∑ k, ∑ l, |g k l x|) = ∑ k, ∑ l, fun x => |g k l x| := by
        ext x; simp
      rw [b1]
      refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun k _ => ?_)
      refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun l _ => ?_)
      exact (eLpNorm_norm (g k l) (hg k l).aestronglyMeasurable).le
    have a2 k : ∑ l, eLpNorm (g k l) 2 (volume.restrict Ω) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun l _ => (hg k l).eLpNorm_ne_top
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => a2 k) a1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_sum fun k _ => a2 k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.toReal_sum fun l _ => (hg k l).eLpNorm_ne_top]
    rfl
  calc nrm Ω f ≤ (ENNReal.ofReal c * eLpNorm (fun x => ∑ k, ∑ l, |g k l x|) 2
        (volume.restrict Ω)).toReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.eLpNorm_ne_top) e1
    _ = c * (eLpNorm (fun x => ∑ k, ∑ l, |g k l x|) 2 (volume.restrict Ω)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
    _ ≤ _ := by gcongr

private theorem contract_symm (N G : Fin d → Fin d → ℝ) (hN : ∀ i j, N i j = N j i) :
    contract N (symPart G) = ∑ i, ∑ j, N i j * G i j := by
  have h1 : contract N (symPart G) =
      (∑ i, ∑ j, N i j * G i j) / 2 + (∑ i, ∑ j, N i j * G j i) / 2 := by
    simp only [contract, symPart, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, N i j * G j i = ∑ i, ∑ j, N i j * G i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hN]
  rw [h1, h2]
  ring

/-- The estimate of the velocity by the displacement at almost every time. -/
private theorem slice_est (P : Model d) (hP : P.Hypotheses) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.IsWeakSolution χ s →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)),
        ∑ i, ∑ j, nrm P.dom.carrier (s.Dw i j t) ≤
          C₁ + C₂ * ∑ i, ∑ j, nrm P.dom.carrier (s.Du i j t) ∧
        ∑ i, nrm P.dom.carrier (fun x => s.w t x i) ≤
          C₁ + C₂ * ∑ i, ∑ j, nrm P.dom.carrier (s.Du i j t) := by
  obtain ⟨c, hc, hst⟩ := static P hP
  obtain ⟨-, -, -, -, hform⟩ := elas_coef P hP
  obtain ⟨b₀, hb₀⟩ := hP.B_bounded
  let b := |b₀|
  let F := ∑ i, (P.dom.linftyL2 P.T (fun t x => P.f t x i)).toReal
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hb : 0 ≤ b := abs_nonneg _
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  let i₀ : Fin d := ⟨0, hd⟩
  have ho := P.dom.isOpen
  refine ⟨c * F, c * (d ^ 2 * b), by positivity, by positivity, fun χ s hs => ?_⟩
  have f1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i,
      MemLp (fun x => P.f t x i) 2 (volume.restrict P.dom.carrier) ∧
      nrm P.dom.carrier (fun x => P.f t x i) ≤
        (P.dom.linftyL2 P.T (fun t x => P.f t x i)).toReal := ae_all_iff.2 fun i => by
    filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Ioo 0 P.T))
      (fun t => eLpNorm (fun x => P.f t x i) 2 (volume.restrict P.dom.carrier))] with t ht
    exact ⟨ht.trans_lt (hP.f_bounded i), ENNReal.toReal_mono (hP.f_bounded i).ne ht⟩
  have f2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i j,
      MemLp (s.Du i j t) 2 (volume.restrict P.dom.carrier) ∧
      MemLp (s.Dw i j t) 2 (volume.restrict P.dom.carrier) ∧
      IsWeakPartialDerivOn P.dom.carrier j (fun x => s.w t x i) (s.Dw i j t) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      filter_upwards [(slice_nrm _ _ (hs.u_grad i j).2.1).1, (slice_nrm _ _ (hs.w_grad i j).2.1).1,
        (hs.w_grad i j).2.2] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
  filter_upwards [f1, f2, hs.w_dirichlet, hs.u_eq, (slice_nrm _ _ (hs.φ_grad i₀).1).1,
    (slice_nrm _ _ (hs.z_grad i₀).1).1] with t hf hD hdir heq hφ hz
  -- the velocity is a limit of test functions
  have hw α : IsH1c P.dom.carrier P.dom.carrier (fun x => s.w t x α) (fun j => s.Dw α j t) := by
    obtain ⟨Df, hDf⟩ := memH10On_isH1c (hdir α)
    exact isH1c_congr hDf fun j => weak_unique ho (hDf.2.1 j) (hD α j).2.1
      ((hDf.isH1 ho).2 j).2 (hD α j).2.2
  -- the elastic part of the stress
  let N (α i : Fin d) (x : E d) : ℝ := apply4 (P.B (s.φ t x) (s.z t x)) (strain s.Du t x) α i
  have hN α i : MemLp (N α i) 2 (volume.restrict P.dom.carrier) ∧ nrm P.dom.carrier (N α i) ≤
      b * ∑ k, ∑ l, nrm P.dom.carrier (s.Du k l t) := by
    refine nrm_sum_abs hb (fun k l => (hD k l).1) ?_ fun x => ?_
    · have hm k l : AEMeasurable (fun x => P.B (s.φ t x) (s.z t x) α i k l)
          (volume.restrict P.dom.carrier) :=
        (hP.B_contDiff α i k l).continuous.measurable.comp_aemeasurable
          (hφ.aestronglyMeasurable.aemeasurable.prodMk hz.aestronglyMeasurable.aemeasurable)
      have hu k l := (hD k l).1.aestronglyMeasurable.aemeasurable
      exact (Finset.aemeasurable_fun_sum _ fun k _ => Finset.aemeasurable_fun_sum _ fun l _ =>
        (hm k l).mul (((hu k l).add (hu l k)).div_const 2)).aestronglyMeasurable
    · have h1 : |N α i x| ≤ ∑ k, ∑ l, b * ((|s.Du k l t x| + |s.Du l k t x|) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        refine mul_le_mul ((hb₀ _ _ _ _ _ _).trans (le_abs_self _)) ?_ (abs_nonneg _) hb
        rw [strain, abs_div, abs_two]
        gcongr
        exact abs_add_le _ _
      refine h1.trans (le_of_eq ?_)
      have h2 : ∑ k, ∑ l, |s.Du l k t x| = ∑ k, ∑ l, |s.Du k l t x| := Finset.sum_comm
      simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, h2]
      ring
  have hNs (x : E d) (i j : Fin d) : N i j x = N j i x :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [(hP.B_symm _ _ i j k l).1]
  have hAD α i : MemLp (fun x => ∑ β, ∑ j, P.A α i β j * s.Dw β j t x) 2
      (volume.restrict P.dom.carrier) := memLp_comb _ fun β j => (hD β j).2.1
  have key := hst (fun α x => s.w t x α) (fun α i => s.Dw α i t) (fun α x => P.f t x α) N hw
    (fun α => (hf α).1) (fun α i => (hN α i).1) fun Θ hΘ => by
      have hm α := test_mem (Ω := P.dom.carrier) (IsTestFunctionOn.testC1 (hΘ α))
      have i1 α i : Integrable (fun x => ((∑ β, ∑ j, P.A α i β j * s.Dw β j t x) + N α i x) *
          partialDeriv i (Θ α) x) (volume.restrict P.dom.carrier) :=
        ((hAD α i).add (hN α i).1).integrable_mul ((hm α).2 i)
      have i2 α : Integrable (fun x => P.f t x α * Θ α x) (volume.restrict P.dom.carrier) :=
        (hf α).1.integrable_mul (hm α).1
      rw [← integral_finsetSum _ fun α _ => i2 α, ← heq Θ hΘ,
        Finset.sum_congr rfl fun α _ => (integral_finsetSum _ fun i _ => i1 α i).symm,
        ← integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => i1 α i]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have e0 : contract (apply4 P.A (strain s.Dw t x) +
          apply4 (P.B (s.φ t x) (s.z t x)) (strain s.Du t x))
            (symPart fun i j => partialDeriv j (Θ i) x) =
          contract (apply4 P.A (symPart fun i j => s.Dw i j t x))
            (symPart fun i j => partialDeriv j (Θ i) x) +
          contract (fun i j => N i j x) (symPart fun i j => partialDeriv j (Θ i) x) := by
        simp only [contract, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => add_mul _ _ _
      change _ = contract _ _
      rw [e0, hform, contract_symm _ _ (hNs x), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun β _ => Finset.sum_mul _ _ _
  set U := ∑ k, ∑ l, nrm P.dom.carrier (s.Du k l t)
  have hU : 0 ≤ U :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have g1 : ∑ α, nrm P.dom.carrier (fun x => P.f t x α) ≤ F :=
    Finset.sum_le_sum fun α _ => (hf α).2
  have g2 : ∑ α, ∑ i, nrm P.dom.carrier (N α i) ≤ d ^ 2 * (b * U) := by
    calc _ ≤ ∑ _α : Fin d, ∑ _i : Fin d, b * U :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => (hN α i).2
      _ = _ := by simp; ring
  have g3 : c * (∑ α, nrm P.dom.carrier (fun x => P.f t x α) +
      ∑ α, ∑ i, nrm P.dom.carrier (N α i)) ≤ c * F + c * (d ^ 2 * b) * U := by
    calc _ ≤ c * (F + d ^ 2 * (b * U)) := by gcongr
      _ = _ := by ring
  exact ⟨key.1.trans g3, key.2.trans g3⟩

end Elas1

variable {d : ℕ}

/-- `H¹` bound for the displacement and the velocity. -/
private theorem elasticity_H1 (P : Model d) (hP : P.Hypotheses) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.IsWeakSolution χ s →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i,
        nrm P.dom.carrier (fun x => s.u t x i) ≤ C ∧ nrm P.dom.carrier (fun x => s.w t x i) ≤ C ∧
        ∀ j, nrm P.dom.carrier (s.Du i j t) ≤ C ∧ nrm P.dom.carrier (s.Dw i j t) ≤ C := by
  obtain ⟨C₁, C₂, h1, h2, hest⟩ := Elas1.slice_est P hP
  have hT := hP.T_pos
  choose hu0 Du₀ D2 hDu₀ _ using fun i => (hP.u₀_mem i).1
  let a := ∑ i, ∑ j, nrm P.dom.carrier (Du₀ i j)
  let u0 := ∑ i, nrm P.dom.carrier (fun x => P.u₀ x i)
  have n0 (g : E d → ℝ) : 0 ≤ nrm P.dom.carrier g := ENNReal.toReal_nonneg
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n0 _
  have hu : 0 ≤ u0 := Finset.sum_nonneg fun _ _ => n0 _
  let Φ₀ := (a + C₁ * P.T) * Real.exp (C₂ * P.T)
  have hΦ₀ : 0 ≤ Φ₀ := by positivity
  let V := C₁ + C₂ * Φ₀
  have hV : 0 ≤ V := by positivity
  refine ⟨Φ₀ + V + u0 + P.T * V, by positivity, fun χ s hs => ?_⟩
  let W (t : ℝ) := ∑ i, ∑ j, nrm P.dom.carrier (s.Dw i j t)
  let Φ (t : ℝ) := a + ∫ τ in Ioc 0 t, W τ
  have hWi : IntegrableOn W (Ioo 0 P.T) := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => Elas1.slice_int P.dom (hs.w_grad i j).2.1
  have hWi' : IntegrableOn W (Icc 0 P.T) := (integrableOn_Icc_iff_integrableOn_Ioo).2 hWi
  have hW0 t : 0 ≤ W t := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => n0 _
  have hΦ0 t : 0 ≤ Φ t := add_nonneg ha (integral_nonneg hW0)
  have hΦc : ContinuousOn Φ (Icc 0 P.T) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive hWi')
  have hΦi : IntegrableOn Φ (Icc 0 P.T) := hΦc.integrableOn_Icc
  -- the gradient of the displacement is bounded by `Φ`
  have hU : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)),
      ∑ i, ∑ j, nrm P.dom.carrier (s.Du i j t) ≤ Φ t := by
    have := ae_all_iff.2 fun i => ae_all_iff.2 fun j => Elas1.prim_grad_nrm P.dom (hs.u_time i)
      (hu0 i) (hDu₀ i j).1 (hDu₀ i j).2 (hs.u_grad i j) (hs.w_grad i j)
    filter_upwards [this, ae_restrict_mem measurableSet_Ioo] with t ht htT
    have hi i j : Integrable (fun τ => nrm P.dom.carrier (s.Dw i j τ))
        (volume.restrict (Ioc 0 t)) := (Elas1.slice_int P.dom (hs.w_grad i j).2.1).mono_set
          fun τ hτ => ⟨hτ.1, hτ.2.trans_lt htT.2⟩
    have e : Φ t = ∑ i, ∑ j, (nrm P.dom.carrier (Du₀ i j) +
        ∫ τ in Ioc 0 t, nrm P.dom.carrier (s.Dw i j τ)) := by
      simp only [Φ, a, W, Finset.sum_add_distrib]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      congr 1
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
    rw [e]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
  have hWΦ : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), W t ≤ C₁ + C₂ * Φ t := by
    filter_upwards [hest χ s hs, hU] with t h3 h4
    exact h3.1.trans (by gcongr)
  have hG : ∀ t ∈ Icc 0 P.T, Φ t ≤ (a + C₁ * P.T) * Real.exp (C₂ * t) := by
    refine MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral h2 hΦi (fun t _ => hΦ0 t)
      fun t ht => ?_
    have hsub : Ioc 0 t ⊆ Icc 0 P.T := fun τ hτ => ⟨hτ.1.le, hτ.2.trans ht.2⟩
    have m1 : ∫ τ in Ioc 0 t, W τ ≤ ∫ τ in Ioc 0 t, (C₁ + C₂ * Φ τ) := by
      refine setIntegral_mono_ae_restrict (hWi'.mono_set hsub)
        (Integrable.add (integrable_const _) ((hΦi.mono_set hsub).const_mul C₂)) ?_
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hWΦ
    have m2 : ∫ τ in Ioc 0 t, (C₁ + C₂ * Φ τ) = C₁ * t + C₂ * ∫ τ in Ioc 0 t, Φ τ := by
      rw [integral_add (integrable_const _) ((hΦi.mono_set hsub).const_mul C₂),
        integral_const_mul]
      simp [ht.1, mul_comm]
    rw [intervalIntegral.integral_of_le ht.1]
    have m3 : C₁ * t ≤ C₁ * P.T := by gcongr; exact ht.2
    change a + _ ≤ _
    linarith
  have hG' : ∀ t ∈ Icc 0 P.T, Φ t ≤ Φ₀ := fun t ht => (hG t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 h2))
      (by positivity))
  have hall : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)),
      ∑ i, ∑ j, nrm P.dom.carrier (s.Du i j t) ≤ Φ₀ ∧ W t ≤ V ∧
        ∑ i, nrm P.dom.carrier (fun x => s.w t x i) ≤ V := by
    filter_upwards [hest χ s hs, hU, ae_restrict_mem measurableSet_Ioo] with t h3 h4 ht
    have h5 := h4.trans (hG' t ⟨ht.1.le, ht.2.le⟩)
    have h6 : C₁ + C₂ * ∑ i, ∑ j, nrm P.dom.carrier (s.Du i j t) ≤ V :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 h2)
    exact ⟨h5, h3.1.trans h6, h3.2.trans h6⟩
  have hwi i : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), nrm P.dom.carrier (fun x => s.w t x i) ≤ V := by
    filter_upwards [hall] with t h3
    exact (Finset.single_le_sum (f := fun i => nrm P.dom.carrier (fun x => s.w t x i))
      (fun _ _ => n0 _) (Finset.mem_univ i)).trans h3.2.2
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  have hui := ae_all_iff.2 fun i => Elas1.prim_nrm P.dom (hs.u_time i) (hu0 i)
    (hs.u_grad i ⟨0, hd⟩).1
  filter_upwards [hall, hui, ae_all_iff.2 hwi, ae_restrict_mem measurableSet_Ioo]
    with t h3 h4 h5 ht i
  have two {f : Fin d → Fin d → ℝ} (hf : ∀ i j, 0 ≤ f i j) (i j : Fin d) :
      f i j ≤ ∑ i, ∑ j, f i j :=
    (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, f i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))
  have hTV : 0 ≤ P.T * V := by positivity
  refine ⟨?_, (h5 i).trans (by linarith), fun j => ⟨?_, ?_⟩⟩
  · have q1 : nrm P.dom.carrier (fun x => P.u₀ x i) ≤ u0 :=
      Finset.single_le_sum (f := fun i => nrm P.dom.carrier (fun x => P.u₀ x i))
        (fun _ _ => n0 _) (Finset.mem_univ i)
    have hsub : Ioc 0 t ⊆ Ioo 0 P.T := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have q2 : ∫ τ in Ioc 0 t, nrm P.dom.carrier (fun x => s.w τ x i) ≤ P.T * V := by
      calc _ ≤ ∫ _τ in Ioc 0 t, V := setIntegral_mono_ae_restrict
            ((Elas1.slice_int P.dom (hs.w_grad i ⟨0, hd⟩).1).mono_set hsub)
            (integrable_const _) (ae_mono (Measure.restrict_mono hsub le_rfl) (hwi i))
        _ = t * V := by simp [ht.1.le]
        _ ≤ _ := by gcongr; exact ht.2.le
    linarith [h4 i]
  · exact (two (f := fun i j => nrm P.dom.carrier (s.Du i j t)) (fun _ _ => n0 _) i j).trans
      (by linarith [h3.1])
  · exact (two (f := fun i j => nrm P.dom.carrier (s.Dw i j t)) (fun _ _ => n0 _) i j).trans
      (by linarith [h3.2.1])
end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2
variable {d : ℕ} {Ω : Set (E d)}

/-- `L²(Ω)`. -/
private noncomputable abbrev H (Ω : Set (E d)) := Lp ℝ 2 (volume.restrict Ω)

/-- Indices of the components of a field and of its gradient. -/
private abbrev Idx (d : ℕ) := Fin d ⊕ (Fin d × Fin d)

/-- Pairs of a vector field and a matrix field in `L²(Ω)`. -/
private noncomputable abbrev Y (Ω : Set (E d)) := PiLp 2 (fun _ : Idx d => H Ω)

/-- The components of a vector field and of its gradient. -/
private noncomputable def pack (η : Fin d → E d → ℝ) : Idx d → E d → ℝ :=
  Sum.elim η fun p => partialDeriv p.2 (η p.1)

/-- `y` is represented by a test field and its gradient. -/
private def IsTestRep (P : (E d → ℝ) → Prop) (y : Y Ω) : Prop :=
  ∃ η : Fin d → E d → ℝ, (∀ α, P (η α)) ∧ ∀ c, (y c : E d → ℝ) =ᵐ[volume.restrict Ω] pack η c

private theorem pd_add {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d) :
    partialDeriv i (f + g) = partialDeriv i f + partialDeriv i g := by
  funext x
  simp only [partialDeriv, Pi.add_apply]
  rw [fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  rfl

private theorem pd_smul {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (i : Fin d) :
    partialDeriv i (c • f) = c • partialDeriv i f := by
  funext x
  simp only [partialDeriv, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable one_ne_zero x)]
  rfl

private theorem tadd {V : Set (E d)} {f g : E d → ℝ} (hf : TestC1 V f) (hg : TestC1 V g) :
    TestC1 V (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

private theorem tsmul {V : Set (E d)} {f : E d → ℝ} (hf : TestC1 V f) (c : ℝ) :
    TestC1 V (c • f) :=
  ⟨hf.1.const_smul c, hf.2.1.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c f)).trans hf.2.2⟩

private theorem tmem {V : Set (E d)} {f : E d → ℝ} (hf : TestC1 V f) :
    MemLp f 2 (volume.restrict Ω) :=
  (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1).restrict _

private theorem tmem_pd {V : Set (E d)} {f : E d → ℝ} (hf : TestC1 V f) (i : Fin d) :
    MemLp (partialDeriv i f) 2 (volume.restrict Ω) :=
  (((hf.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hf.2.1.fderiv_apply ℝ _)).restrict _

private theorem pack_memLp {V : Set (E d)} {η : Fin d → E d → ℝ} (h : ∀ α, TestC1 V (η α))
    (c : Idx d) : MemLp (pack η c) 2 (volume.restrict Ω) := by
  rcases c with α | ⟨α, i⟩
  · exact tmem (h α)
  · exact tmem_pd (h α) i

/-- The pairs that come from test fields. -/
private noncomputable def testSub (Ω : Set (E d)) : Submodule ℝ (Y Ω) where
  carrier := {y | IsTestRep (TestC1 Ω) y}
  zero_mem' := ⟨0, fun _ => ⟨contDiff_const, .zero, by simp⟩, fun c => by
    have h0 : pack (0 : Fin d → E d → ℝ) c = 0 := by
      rcases c with α | ⟨α, i⟩ <;> funext x <;> simp [pack, partialDeriv]
    rw [h0]
    exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro a b ⟨η, h1, h2⟩ ⟨ζ, h3, h4⟩
    refine ⟨η + ζ, fun α => tadd (h1 α) (h3 α), fun c => ?_⟩
    have h0 : pack (η + ζ) c = pack η c + pack ζ c := by
      rcases c with α | ⟨α, i⟩
      · rfl
      · exact pd_add (h1 α).1 (h3 α).1 i
    rw [h0]
    exact (Lp.coeFn_add _ _).trans ((h2 c).add (h4 c))
  smul_mem' := by
    rintro r a ⟨η, h1, h2⟩
    refine ⟨r • η, fun α => tsmul (h1 α) r, fun c => ?_⟩
    have h0 : pack (r • η) c = r • pack η c := by
      rcases c with α | ⟨α, i⟩
      · rfl
      · exact pd_smul (h1 α).1 r i
    rw [h0]
    exact (Lp.coeFn_smul _ _).trans ((h2 c).const_smul r)

/-- `H¹₀(Ω)` vector fields with their gradients. -/
private noncomputable def X (Ω : Set (E d)) : Submodule ℝ (Y Ω) := (testSub Ω).topologicalClosure

private theorem isClosed_X : IsClosed (X Ω : Set (Y Ω)) := Submodule.isClosed_topologicalClosure _

private instance : CompleteSpace (X Ω) := isClosed_X.completeSpace_coe

/-- The element of `Y Ω` given by a test field. -/
private theorem exists_testRep {V : Set (E d)} {η : Fin d → E d → ℝ} (h : ∀ α, TestC1 V (η α)) :
    ∃ y : Y Ω, ∀ c, (y c : E d → ℝ) =ᵐ[volume.restrict Ω] pack η c :=
  ⟨WithLp.toLp 2 fun c => (pack_memLp h c).toLp _, fun c => (pack_memLp h c).coeFn_toLp⟩

private theorem tendsto_Y {y : ℕ → Y Ω} {z : Y Ω}
    (h : ∀ c, Tendsto (fun n => y n c) atTop (𝓝 (z c))) :
    Tendsto y atTop (𝓝 z) := by
  have h1 : Tendsto (fun n => WithLp.ofLp (y n)) atTop (𝓝 (WithLp.ofLp z)) := tendsto_pi_nhds.2 h
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h1

private theorem mem_X_iff {y : Y Ω} : y ∈ X Ω ↔
    ∀ α, IsH1c Ω Ω (y (.inl α)) (fun j => y (.inr (α, j))) := by
  constructor
  · intro h α
    have h' : y ∈ closure (testSub Ω : Set (Y Ω)) := h
    obtain ⟨z, hz, hl⟩ := mem_closure_iff_seq_limit.1 h'
    choose η h1 h2 using hz
    have h3 c : Tendsto (fun n => eLpNorm (pack (η n) c - (y c : E d → ℝ)) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
      have h4 : Tendsto (fun n => z n c) atTop (𝓝 (y c)) :=
        ((PiLp.continuous_apply 2 _ c).tendsto y).comp hl
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h4 |>.congr fun n => ?_
      exact eLpNorm_congr_ae ((h2 n c).sub .rfl)
    exact ⟨Lp.memLp _, fun j => Lp.memLp _, fun n => η n α, fun n => h1 n α, h3 (.inl α),
      fun j => h3 (.inr (α, j))⟩
  · intro h
    choose h1 h2 η h3 h4 h5 using h
    choose z hz using fun n => exists_testRep (Ω := Ω) (η := fun α => η α n) fun α => h3 α n
    refine mem_closure_iff_seq_limit.2 ⟨z, fun n => ⟨_, fun α => h3 α n, hz n⟩, tendsto_Y ?_⟩
    intro c
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
    have h6 : Tendsto (fun n => eLpNorm (pack (fun α => η α n) c - (y c : E d → ℝ)) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
      rcases c with α | ⟨α, i⟩
      · exact h4 α
      · exact h5 α i
    exact h6.congr fun n => eLpNorm_congr_ae ((hz n c).symm.sub .rfl)

private theorem inner_H (f g : H Ω) : inner ℝ f g = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])

private theorem inner_Y (y z : Y Ω) : inner ℝ y z = ∑ α, inner ℝ (y (.inl α)) (z (.inl α)) +
    ∑ α, ∑ i, inner ℝ (y (.inr (α, i))) (z (.inr (α, i))) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem nrm_eq (f : H Ω) : nrm Ω f = ‖f‖ := (Lp.norm_def f).symm

private theorem nrm_congr {f g : E d → ℝ} (h : f =ᵐ[volume.restrict Ω] g) : nrm Ω f = nrm Ω g := by
  rw [nrm, nrm, eLpNorm_congr_ae h]

private theorem isH1_congr {f f' : E d → ℝ} {Df : Fin d → E d → ℝ} (h : IsH1 Ω f Df)
    (e : f =ᵐ[volume.restrict Ω] f') : IsH1 Ω f' Df :=
  ⟨h.1.ae_eq e, fun i => ⟨(h.2 i).1, fun φ hφ => by
    rw [← (h.2 i).2 φ hφ]
    exact integral_congr_ae (e.symm.mono fun x hx => by simp only [hx])⟩⟩

/-- A closed condition that holds on smooth test fields holds on `X Ω`. -/
private theorem X_induction (hΩ : IsOpen Ω) {S : Set (Y Ω)} (hS : IsClosed S)
    (h : ∀ y : Y Ω, IsTestRep (IsTestFunctionOn Ω) y → y ∈ S) {y : Y Ω} (hy : y ∈ X Ω) :
    y ∈ S := by
  refine closure_minimal (fun z hz => ?_) hS hy
  obtain ⟨η, h1, h2⟩ := hz
  choose φ h3 h4 h5 using fun α => testC1_approx hΩ (h1 α)
  choose w hw using fun n => exists_testRep (Ω := Ω) (η := fun α => φ α n)
    fun α => UniformEstimates.IsTestFunctionOn.testC1 (h3 α n)
  refine hS.mem_of_tendsto (tendsto_Y (y := w) fun c => ?_)
    (.of_forall fun n => h _ ⟨_, fun α => h3 α n, hw n⟩)
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have h6 : Tendsto (fun n => eLpNorm (pack (fun α => φ α n) c - pack η c) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
    rcases c with α | ⟨α, i⟩
    · exact h4 α
    · exact h5 α i
  exact h6.congr fun n => eLpNorm_congr_ae ((hw n c).symm.sub (h2 c).symm)

/-- The components of the viscosity operator. -/
private noncomputable def compA (A : Fin d → Fin d → Fin d → Fin d → ℝ) (Ω : Set (E d)) :
    Idx d → Y Ω →L[ℝ] H Ω
  | .inl _ => 0
  | .inr p => ∑ β, ∑ j, A p.1 p.2 β j •
      (PiLp.proj 2 (fun _ : Idx d => H Ω) (Sum.inr (β, j)) : Y Ω →L[ℝ] H Ω)

/-- The viscosity operator on pairs. -/
private noncomputable def opA (A : Fin d → Fin d → Fin d → Fin d → ℝ) (Ω : Set (E d))
    : Y Ω →L[ℝ] Y Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx d => H Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (compA A Ω))

private theorem opA_inl (A : Fin d → Fin d → Fin d → Fin d → ℝ) (y : Y Ω) (α : Fin d) :
    opA A Ω y (.inl α) = 0 := by
  simp [opA, compA]

private theorem opA_inr (A : Fin d → Fin d → Fin d → Fin d → ℝ) (y : Y Ω) (α i : Fin d) :
    opA A Ω y (.inr (α, i)) = ∑ β, ∑ j, A α i β j • y (.inr (β, j)) := by
  simp [opA, compA]

/-- The bilinear form as an integral. -/
private theorem inner_opA (A : Fin d → Fin d → Fin d → Fin d → ℝ) (y : Y Ω) {z : Y Ω}
    {η : Fin d → E d → ℝ} (hη : ∀ α, TestC1 Ω (η α))
    (hz : ∀ c, (z c : E d → ℝ) =ᵐ[volume.restrict Ω] pack η c) :
    inner ℝ (opA A Ω y) z = ∫ x in Ω, ∑ α, ∑ β, ∑ i, ∑ j,
      A α i β j * (y (.inr (β, j)) : E d → ℝ) x * partialDeriv i (η α) x := by
  have hI α β i j : Integrable (fun x => A α i β j * (y (.inr (β, j)) : E d → ℝ) x *
      partialDeriv i (η α) x) (volume.restrict Ω) := by
    simp only [mul_assoc]
    exact ((Lp.memLp _).integrable_mul (tmem_pd (hη α) i)).const_mul _
  rw [inner_Y]
  simp only [opA_inl, inner_zero_left, Finset.sum_const_zero, zero_add, opA_inr, sum_inner,
    inner_smul_left, RCLike.conj_to_real]
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => integrable_finsetSum _
    fun i _ => integrable_finsetSum _ fun j _ => hI α β i j]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => integrable_finsetSum _
    fun i _ => integrable_finsetSum _ fun j _ => hI α β i j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI α β i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI α β i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_H, ← integral_const_mul]
  refine integral_congr_ae ((hz (.inr (α, i))).mono fun x hx => ?_)
  simp only [hx]
  simp only [pack, Sum.elim_inr]
  ring

/-- The load as an integral. -/
private theorem inner_load (y : Y Ω) {z : Y Ω} {η : Fin d → E d → ℝ} (hη : ∀ α, TestC1 Ω (η α))
    (hz : ∀ c, (z c : E d → ℝ) =ᵐ[volume.restrict Ω] pack η c) :
    inner ℝ y z = ∫ x in Ω, (∑ α, (y (.inl α) : E d → ℝ) x * η α x +
      ∑ α, ∑ i, (y (.inr (α, i)) : E d → ℝ) x * partialDeriv i (η α) x) := by
  have h1 α : Integrable (fun x => (y (.inl α) : E d → ℝ) x * η α x) (volume.restrict Ω) :=
    (Lp.memLp _).integrable_mul (tmem (hη α))
  have h2 α i : Integrable (fun x => (y (.inr (α, i)) : E d → ℝ) x * partialDeriv i (η α) x)
      (volume.restrict Ω) := (Lp.memLp _).integrable_mul (tmem_pd (hη α) i)
  rw [inner_Y, integral_add (integrable_finsetSum _ fun α _ => h1 α)
    (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => h2 α i),
    integral_finsetSum _ fun α _ => h1 α,
    integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => h2 α i]
  congr 1
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_H]
    exact integral_congr_ae ((hz (.inl α)).mono fun x hx => by simp only [hx]; rfl)
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ fun i _ => h2 α i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_H]
    exact integral_congr_ae ((hz (.inr (α, i))).mono fun x hx => by simp only [hx]; rfl)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2
variable {d : ℕ} {Ω : Set (E d)}

/-- Poincaré inequality on a bounded set. -/
private theorem poincare (hb : Bornology.IsBounded Ω) (i : Fin d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ η : E d → ℝ, TestC1 Ω η →
      ∫ x in Ω, η x ^ 2 ≤ C * ∫ x in Ω, partialDeriv i η x ^ 2 := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨4 * R ^ 2, by positivity, fun η hη => ?_⟩
  have hz x (hx : x ∉ Ω) : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hη.2.2 h)
  have hz' x (hx : x ∉ Ω) : partialDeriv i η x = 0 := by
    have h1 : x ∉ tsupport (fderiv ℝ η) := fun h => hx (hη.2.2 (tsupport_fderiv_subset ℝ h))
    simp [partialDeriv, image_eq_zero_of_notMem_tsupport h1]
  have hc : Continuous η := hη.1.continuous
  have hc' : Continuous (partialDeriv i η) :=
    (hη.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' : HasCompactSupport (partialDeriv i η) := hη.2.1.fderiv_apply ℝ _
  have hxi : Continuous fun x : E d => x i := by fun_prop
  have hq {f : E d → ℝ} (h : HasCompactSupport f) : HasCompactSupport fun x => f x ^ 2 :=
    h.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have i1 : Integrable fun x => η x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hq hη.2.1)
  have i2 : Integrable fun x => partialDeriv i η x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hq hs')
  have i3 : Integrable fun x : E d => x i * (2 * η x * partialDeriv i η x) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.mul_left (f := fun x : E d => x i)
        (HasCompactSupport.mul_left (f := fun x => 2 * η x) hs'))
  have i4 : Integrable fun x : E d => x i * η x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.mul_left (f := fun x : E d => x i) (hq hη.2.1))
  have hdx x : HasFDerivAt (fun x : E d => x i) (EuclideanSpace.proj i : E d →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt
  have hsq x : fderiv ℝ (fun x => η x ^ 2) x (EuclideanSpace.single i 1) =
      2 * η x * partialDeriv i η x := by
    have h1 := ((hη.1.differentiable one_ne_zero x).hasFDerivAt).pow 2
    rw [h1.fderiv]
    simp [partialDeriv]
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x : E d => x i) (g := fun x => η x ^ 2) (v := EuclideanSpace.single i 1)
    (by simpa [(hdx _).fderiv] using i1) (by simpa only [hsq] using i3)
    i4 (fun x _ => (hdx x).differentiableAt)
    (fun x _ => (hη.1.differentiable one_ne_zero x).pow 2)
  have hp1 : (EuclideanSpace.proj i : E d →L[ℝ] ℝ) (EuclideanSpace.single i 1) = 1 := by simp
  simp only [hsq, (hdx _).fderiv, hp1, one_mul] at h1
  have h2 : ∫ x, η x ^ 2 ≤ ∫ x, (1 / 2 * η x ^ 2 + 2 * R ^ 2 * partialDeriv i η x ^ 2) := by
    rw [← neg_neg (∫ x, η x ^ 2), ← h1, ← integral_neg]
    refine integral_mono i3.neg ((i1.const_mul _).add (i2.const_mul _)) fun x => ?_
    by_cases hx : x ∈ Ω
    · have h3 : x i ^ 2 ≤ R ^ 2 := by
        have h4 : |x i| ≤ R := (PiLp.norm_apply_le x i).trans (hR x hx)
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
      dsimp only
      nlinarith [sq_nonneg (η x + 2 * x i * partialDeriv i η x),
        mul_le_mul_of_nonneg_right h3 (sq_nonneg (partialDeriv i η x))]
    · simp [hz x hx, hz' x hx]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz' x hx]]
  linarith

private theorem coercive (P : Model d) (hP : P.Hypotheses) : ∃ c : ℝ, 0 < c ∧
    ∀ y ∈ X P.dom.carrier, c * ‖y‖ * ‖y‖ ≤ inner ℝ (opA P.A P.dom.carrier y) y := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  obtain ⟨θ, hθ, hc, -, -⟩ := elas_coef P hP
  obtain ⟨Cp, hCp, hp⟩ := poincare P.dom.isBounded (⟨0, hd⟩ : Fin d)
  refine ⟨θ / (1 + Cp), by positivity, fun y hy => ?_⟩
  refine X_induction P.dom.isOpen (S := {y | θ / (1 + Cp) * ‖y‖ * ‖y‖ ≤
    inner ℝ (opA P.A P.dom.carrier y) y}) (isClosed_le (by fun_prop) (by fun_prop)) ?_ hy
  rintro z ⟨η, h1, h2⟩
  have h3 α : TestC1 P.dom.carrier (η α) := UniformEstimates.IsTestFunctionOn.testC1 (h1 α)
  have h4 : inner ℝ (opA P.A P.dom.carrier z) z = ∫ x in P.dom.carrier, ∑ α, ∑ β, ∑ i, ∑ j,
      P.A α i β j * partialDeriv j (η β) x * partialDeriv i (η α) x := by
    rw [inner_opA _ _ h3 h2]
    refine integral_congr_ae ?_
    filter_upwards [eventually_countable_forall.2 fun c => h2 c] with x hx
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hx (.inr (β, j))]
    rfl
  have hn c : ‖z c‖ ^ 2 = ∫ x in P.dom.carrier, pack η c x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_H]
    exact integral_congr_ae ((h2 c).mono fun x hx => by simp only [hx]; ring)
  have h5 : ‖z‖ ^ 2 ≤ (1 + Cp) * ∑ α, ∑ i, ∫ x in P.dom.carrier, partialDeriv i (η α) x ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hn]
    have h6 : ∑ α, ∫ x in P.dom.carrier, pack η (.inl α) x ^ 2 ≤
        ∑ α, Cp * ∑ i, ∫ x in P.dom.carrier, partialDeriv i (η α) x ^ 2 := by
      refine Finset.sum_le_sum fun α _ => (hp _ (h3 α)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCp
      exact Finset.single_le_sum (f := fun i => ∫ x in P.dom.carrier, partialDeriv i (η α) x ^ 2)
        (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ _)
    rw [← Finset.mul_sum] at h6
    have h7 : ∑ α, ∑ i, ∫ x in P.dom.carrier, pack η (.inr (α, i)) x ^ 2 =
        ∑ α, ∑ i, ∫ x in P.dom.carrier, partialDeriv i (η α) x ^ 2 := rfl
    rw [h7]
    linarith
  change θ / (1 + Cp) * ‖z‖ * ‖z‖ ≤ inner ℝ (opA P.A P.dom.carrier z) z
  rw [h4]
  refine le_trans ?_ (hc η h3)
  rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hθ.le
  linarith

private theorem exists_op (P : Model d) (hP : P.Hypotheses) :
    ∃ Sol : Y P.dom.carrier →L[ℝ] X P.dom.carrier,
      (∀ (y : Y P.dom.carrier) (w : X P.dom.carrier),
        inner ℝ (opA P.A P.dom.carrier (Sol y)) (w : Y P.dom.carrier) =
          inner ℝ y (w : Y P.dom.carrier)) ∧
      ∀ (y v : Y P.dom.carrier), v ∈ X P.dom.carrier →
        (∀ z, IsTestRep (IsTestFunctionOn P.dom.carrier) z →
          inner ℝ (opA P.A P.dom.carrier v) z = inner ℝ y z) → v = Sol y := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  obtain ⟨c, hc, hco⟩ := coercive P hP
  let Ω := P.dom.carrier
  let L : X Ω →ₗ[ℝ] X Ω →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => inner ℝ (opA P.A Ω v) (w : Y Ω))
    (fun a b w => by simp [inner_add_left]) (fun r a w => by simp [inner_smul_left])
    (fun a b w => by simp [inner_add_right]) (fun r a w => by simp [inner_smul_right])
  let B : X Ω →L[ℝ] X Ω →L[ℝ] ℝ := L.mkContinuous₂ ‖opA P.A Ω‖ fun v w =>
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((opA P.A Ω).le_opNorm _) (norm_nonneg _))
  have hBa (v w : X Ω) : B v w = inner ℝ (opA P.A Ω v) (w : Y Ω) := rfl
  have hB : IsCoercive B := ⟨c, hc, fun v => hco v v.2⟩
  let Q := hB.continuousLinearEquivOfBilin
  let Sol : Y Ω →L[ℝ] X Ω := (Q.symm : X Ω →L[ℝ] X Ω) ∘L (X Ω).orthogonalProjectionOnto
  have hpr (y : Y Ω) (w : X Ω) : inner ℝ ((X Ω).orthogonalProjectionOnto y) w =
      inner ℝ y (w : Y Ω) := by
    rw [real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
  have hS (y : Y Ω) (w : X Ω) : inner ℝ (opA P.A Ω (Sol y)) (w : Y Ω) = inner ℝ y (w : Y Ω) := by
    rw [← hBa, ← hB.continuousLinearEquivOfBilin_apply, ← hpr]
    congr 1
    exact Q.apply_symm_apply _
  refine ⟨Sol, hS, fun y v hv h => ?_⟩
  · have h1 : ∀ z ∈ X Ω, inner ℝ (opA P.A Ω v) z = inner ℝ y z := fun z hz =>
      X_induction P.dom.isOpen (S := {z | inner ℝ (opA P.A Ω v) z = inner ℝ y z})
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun z hz => h z hz) hz
    have h2 : (X Ω).orthogonalProjectionOnto y = Q ⟨v, hv⟩ := by
      refine hB.unique_continuousLinearEquivOfBilin fun w => ?_
      rw [hpr, hBa, h1 _ w.2]
    have h3 : Sol y = ⟨v, hv⟩ := by
      change Q.symm ((X Ω).orthogonalProjectionOnto y) = _
      rw [h2, Q.symm_apply_apply]
    rw [h3]

private theorem op_H2 (P : Model d) (hP : P.Hypotheses)
    (Sol : Y P.dom.carrier →L[ℝ] X P.dom.carrier)
    (hS : ∀ (y : Y P.dom.carrier) (w : X P.dom.carrier),
      inner ℝ (opA P.A P.dom.carrier (Sol y)) (w : Y P.dom.carrier) =
        inner ℝ y (w : Y P.dom.carrier)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Y P.dom.carrier) (DG : Fin d → Fin d → Fin d → E d → ℝ),
        (∀ α i, IsH1 P.dom.carrier (y (.inr (α, i))) (DG α i)) →
        ∃ D2 : Fin d → Fin d → Fin d → E d → ℝ,
          (∀ α i, IsH1 P.dom.carrier ((Sol y : Y P.dom.carrier) (.inr (α, i))) (D2 α i)) ∧
          ∀ α i j, nrm P.dom.carrier (D2 α i j) ≤
            C * (‖y‖ + ∑ α, ∑ i, ∑ j, nrm P.dom.carrier (DG α i j)) := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  obtain ⟨θ, hθ, hG, hLH, -⟩ := elas_coef P hP
  obtain ⟨C, hC, hreg⟩ := reg_H2 P.dom hd (fun α β i j => P.A α i β j) P.dom.carrier (.inr rfl)
    (C₀ := 0) hθ (fun η hη => by simpa using hG η hη) hLH
  refine ⟨C * (1 + (d + d ^ 2) * (1 + ‖Sol‖)), by positivity, fun y DG hDG => ?_⟩
  have hx := mem_X_iff.1 (Sol y).2
  obtain ⟨D2, h1, h2⟩ := hreg (fun α => (Sol y : Y P.dom.carrier) (.inl α))
    (fun α i => (Sol y : Y P.dom.carrier) (.inr (α, i))) (fun α => y (.inl α))
    (fun α i => y (.inr (α, i))) DG hx (fun α => Lp.memLp _) hDG fun η hη => by
      let z : Y P.dom.carrier := WithLp.toLp 2 fun c => ((pack_memLp hη c).toLp _ : H P.dom.carrier)
      have hz : ∀ c, (z c : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier] pack η c := fun c =>
        (pack_memLp hη c).coeFn_toLp
      have hzX : z ∈ X P.dom.carrier := subset_closure ⟨η, hη, hz⟩
      have := hS y ⟨z, hzX⟩
      rwa [inner_opA _ _ hη hz, inner_load _ hη hz] at this
  refine ⟨D2, h1, fun α i j => (h2 α i j).trans ?_⟩
  simp only [nrm_eq]
  have hle (u : Y P.dom.carrier) c : ‖u c‖ ≤ ‖u‖ := PiLp.norm_apply_le u c
  have hSy : ‖(Sol y : Y P.dom.carrier)‖ ≤ ‖Sol‖ * ‖y‖ := Sol.le_opNorm y
  have s1 (u : Y P.dom.carrier) : ∑ α, ‖u (.inl α)‖ ≤ d * ‖u‖ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => hle u (.inl α)
  have s2 (u : Y P.dom.carrier) : ∑ α, ∑ i, ‖u (.inr (α, i))‖ ≤ d ^ 2 * ‖u‖ := by
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => hle u (.inr (α, i))).trans (le_of_eq ?_)
    simp [sq, mul_assoc]
  have hD0 : 0 ≤ ∑ α, ∑ i, ∑ j, nrm P.dom.carrier (DG α i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      ENNReal.toReal_nonneg
  set S := ∑ α, ∑ i, ∑ j, nrm P.dom.carrier (DG α i j)
  have a1 := s1 y
  have a2 := s2 y
  have a3 := (s1 (Sol y)).trans (mul_le_mul_of_nonneg_left hSy (Nat.cast_nonneg d))
  have a4 := (s2 (Sol y)).trans (mul_le_mul_of_nonneg_left hSy (sq_nonneg (d : ℝ)))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have a5 : 0 ≤ (d + d ^ 2 : ℝ) * (1 + ‖Sol‖) * S := by positivity
  have a6 : 0 ≤ ‖y‖ := norm_nonneg _
  nlinarith

/-- The solution operator of the static problem. -/
private theorem exists_sol (P : Model d) (hP : P.Hypotheses) :
    ∃ Sol : Y P.dom.carrier →L[ℝ] X P.dom.carrier,
      (∀ (y v : Y P.dom.carrier), v ∈ X P.dom.carrier →
        (∀ z, IsTestRep (IsTestFunctionOn P.dom.carrier) z →
          inner ℝ (opA P.A P.dom.carrier v) z = inner ℝ y z) → v = Sol y) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Y P.dom.carrier) (DG : Fin d → Fin d → Fin d → E d → ℝ),
        (∀ α i, IsH1 P.dom.carrier (y (.inr (α, i))) (DG α i)) →
        ∃ D2 : Fin d → Fin d → Fin d → E d → ℝ,
          (∀ α i, IsH1 P.dom.carrier ((Sol y : Y P.dom.carrier) (.inr (α, i))) (D2 α i)) ∧
          ∀ α i j, nrm P.dom.carrier (D2 α i j) ≤
            C * (‖y‖ + ∑ α, ∑ i, ∑ j, nrm P.dom.carrier (DG α i j)) := by
  obtain ⟨Sol, h1, h2⟩ := exists_op P hP
  exact ⟨Sol, h2, op_H2 P hP Sol h1⟩

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2
variable {d : ℕ} {Ω : Set (E d)}

/-- Multiplication by a bounded function. -/
private theorem exists_mul {b : E d → ℝ} (hb : AEStronglyMeasurable b (volume.restrict Ω)) {c : ℝ}
    (hc : ∀ x, |b x| ≤ c) : ∃ M : H Ω →L[ℝ] H Ω,
      (∀ v : H Ω, (M v : E d → ℝ) =ᵐ[volume.restrict Ω] fun x => b x * v x) ∧
        ∀ v, ‖M v‖ ≤ c * ‖v‖ := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hm : MemLp b ∞ (volume.restrict Ω) := memLp_top_of_bound hb c (.of_forall hc)
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict Ω) ∞ 2 2 (hm.toLp b)
  have h1 (v : H Ω) : (M v : E d → ℝ) =ᵐ[volume.restrict Ω] fun x => b x * v x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hm.toLp b) v,
      hm.coeFn_toLp] with x h2 h3
    change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 (hm.toLp b) v : E d → ℝ) x = _
    rw [h2, h3]
    rfl
  refine ⟨M, h1, fun v => ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h1 v] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

/-- A family of continuous maps that is measurable at every point is measurable along measurable
functions. -/
private theorem aesm_comp {X' Z : Type*} [NormedAddCommGroup X'] [NormedAddCommGroup Z]
    {μ : Measure ℝ} {S : ℝ → X' → Z} (hc : ∀ᵐ t ∂μ, Continuous (S t))
    (hS : ∀ x, AEStronglyMeasurable (fun t => S t x) μ) {v : ℝ → X'}
    (hv : AEStronglyMeasurable v μ) : AEStronglyMeasurable (fun t => S t (v t)) μ := by
  obtain ⟨v', hv', e⟩ := hv
  suffices h : AEStronglyMeasurable (fun t => S t (v' t)) μ from
    h.congr (e.mono fun t ht => by simp only [ht])
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n t => S t (hv'.approx n t))
    (fun n => ?_) (hc.mono fun t ht => (ht.tendsto _).comp (hv'.tendsto_approx t))
  have h1 : (fun t => S t (hv'.approx n t)) = fun t => ∑ c ∈ (hv'.approx n).range,
      ((hv'.approx n) ⁻¹' {c}).indicator (fun t => S t c) t := by
    funext t
    rw [Finset.sum_eq_single (hv'.approx n t)]
    · rw [indicator_of_mem (by simp)]
    · intro c _ hct
      exact indicator_of_notMem (by simpa using fun h => hct h.symm) _
    · intro h
      exact absurd (SimpleFunc.mem_range_self _ t) h
  rw [h1]
  exact Finset.aestronglyMeasurable_fun_sum _ fun c _ =>
    (hS c).indicator ((hv'.approx n).measurableSet_preimage _)

/-- Multiplication by a bounded function on the cylinder depends measurably on time. -/
private theorem aesm_mul (D : C2Domain d) {T : ℝ} {b : ℝ → E d → ℝ}
    (hb : AEStronglyMeasurable (Function.uncurry b) (volume.restrict (cylinder T D.carrier)))
    {c : ℝ} (hc : ∀ t x, |b t x| ≤ c) {M : ℝ → H D.carrier →L[ℝ] H D.carrier}
    (hM : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : H D.carrier,
      (M t v : E d → ℝ) =ᵐ[volume.restrict D.carrier] fun x => b t x * v x)
    {v : ℝ → H D.carrier} (hv : AEStronglyMeasurable v (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun t => M t (v t)) (volume.restrict (Ioo 0 T)) := by
  refine aesm_comp (S := fun t => M t) (.of_forall fun t => (M t).continuous) (fun x => ?_) hv
  have hx : MemLp (Function.uncurry fun (_ : ℝ) y => (x : E d → ℝ) y) 2
      (volume.restrict (cylinder T D.carrier)) := by
    rw [cyl_measure]
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    exact (Lp.memLp x).comp_snd _
  have hf : MemLp (Function.uncurry fun t y => b t y * (x : E d → ℝ) y) 2
      (volume.restrict (cylinder T D.carrier)) :=
    hx.of_le_mul (c := c) (hb.mul hx.aestronglyMeasurable) (.of_forall fun y => by
      simp only [Function.uncurry, norm_mul]
      exact mul_le_mul_of_nonneg_right (hc _ _) (norm_nonneg _))
  obtain ⟨F, h1, h2, -⟩ := Bridge.curry D T hf
  refine h1.aestronglyMeasurable.congr ?_
  filter_upwards [h2, hM] with t h3 h4
  exact Lp.ext (h3.trans (h4 x).symm)

/-- The element with given components. -/
private theorem exists_traj (D : C2Domain d) {T : ℝ} {f : Idx d → ℝ → E d → ℝ}
    (hf : ∀ c, MemLp (Function.uncurry (f c)) 2 (volume.restrict (cylinder T D.carrier))) :
    ∃ y : ℝ → Y D.carrier, MemLp y 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ c, (y t c : E d → ℝ) =ᵐ[volume.restrict D.carrier]
        f c t) ∧
      ∀ t ∈ Icc 0 T, ∀ c, ((∫ s in Ioc 0 t, y s) c : E d → ℝ) =ᵐ[volume.restrict D.carrier]
        fun x => ∫ s in Ioc 0 t, f c s x := by
  choose Z h1 h2 _ using fun c => Bridge.curry D T (hf c)
  have h3 : MemLp (fun t => (WithLp.toLp 2 fun c => Z c t : Y D.carrier)) 2
      (volume.restrict (Ioo 0 T)) := .of_eval_piLp h1
  refine ⟨_, h3, ae_all_iff.2 h2, fun t ht c => ?_⟩
  have h4 : IntegrableOn (fun t => (WithLp.toLp 2 fun c => Z c t : Y D.carrier)) (Ioc 0 t) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    refine (h3.integrable (by norm_num)).mono_measure ?_
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  have h5 : (∫ s in Ioc 0 t, (WithLp.toLp 2 fun c => Z c s : Y D.carrier)) c =
      ∫ s in Ioc 0 t, Z c s :=
    ((PiLp.proj 2 (fun _ : Idx d => H D.carrier) c : Y D.carrier →L[ℝ] H D.carrier
      ).integral_comp_comm h4).symm
  rw [h5]
  exact Bridge.bochner_ae D (hf c) (h1 c) (h2 c) (Ioc_subset_Ioc_right ht.2)

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2
variable {d : ℕ} {Ω : Set (E d)}

/-- The closed `H²` ball, through pairings with derivatives of test functions. -/
private def h2ball (Ω : Set (E d)) (r : ℝ) : Set (X Ω) :=
  {x | ‖x‖ ≤ r ∧ ∀ (i j k : Fin d) (ψ : E d → ℝ), IsTestFunctionOn Ω ψ →
    |∫ y in Ω, ((x : Y Ω) (.inr (i, j)) : E d → ℝ) y * partialDeriv k ψ y| ≤ r * nrm Ω ψ}

private theorem test_pd_mem {ψ : E d → ℝ} (h : IsTestFunctionOn Ω ψ) (k : Fin d) :
    MemLp (partialDeriv k ψ) 2 (volume.restrict Ω) :=
  (((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (h.2.1.fderiv_apply ℝ _)).restrict _

private theorem pair_eq {ψ : E d → ℝ} (h : IsTestFunctionOn Ω ψ) (k : Fin d) (f : H Ω) :
    ∫ y in Ω, f y * partialDeriv k ψ y = inner ℝ f ((test_pd_mem h k).toLp _) := by
  rw [inner_H]
  exact integral_congr_ae ((test_pd_mem h k).coeFn_toLp.mono fun x hx => by simp only [hx])

private theorem h2ball_zero {r : ℝ} (hr : 0 ≤ r) : (0 : X Ω) ∈ h2ball Ω r := by
  refine ⟨by simpa using hr, fun i j k ψ hψ => ?_⟩
  rw [pair_eq hψ k]
  have h : 0 ≤ nrm Ω ψ := ENNReal.toReal_nonneg
  simpa using mul_nonneg hr h

private theorem h2ball_mono {r r' : ℝ} (h : r ≤ r') : h2ball Ω r ⊆ h2ball Ω r' := fun _ hx =>
  ⟨hx.1.trans h, fun i j k ψ hψ => (hx.2 i j k ψ hψ).trans
    (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg)⟩

private theorem h2ball_add {r r' : ℝ} {x x' : X Ω} (h : x ∈ h2ball Ω r) (h' : x' ∈ h2ball Ω r') :
    x + x' ∈ h2ball Ω (r + r') := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.1 h'.1), fun i j k ψ hψ => ?_⟩
  have h1 := h.2 i j k ψ hψ
  have h2 := h'.2 i j k ψ hψ
  rw [pair_eq hψ k] at h1 h2 ⊢
  have e : ((x + x' : X Ω) : Y Ω) (.inr (i, j)) =
    (x : Y Ω) (.inr (i, j)) + (x' : Y Ω) (.inr (i, j)) := rfl
  rw [e, inner_add_left, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem h2ball_smul {r c : ℝ} (hc : 0 ≤ c) {x : X Ω} (h : x ∈ h2ball Ω r) :
    c • x ∈ h2ball Ω (c * r) := by
  refine ⟨?_, fun i j k ψ hψ => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h.1 hc
  have h1 := h.2 i j k ψ hψ
  rw [pair_eq hψ k] at h1 ⊢
  have e : ((c • x : X Ω) : Y Ω) (.inr (i, j)) = c • (x : Y Ω) (.inr (i, j)) := rfl
  rw [e, inner_smul_left, abs_mul, mul_assoc, RCLike.conj_to_real, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h1 hc

private theorem h2ball_convex (r : ℝ) : Convex ℝ (h2ball Ω r) := by
  intro x hx y hy a b ha hb hab
  have := h2ball_add (h2ball_smul ha hx) (h2ball_smul hb hy)
  rwa [← add_mul, hab, one_mul] at this

private theorem h2ball_closed (r : ℝ) : IsClosed (h2ball Ω r) := by
  have e : h2ball Ω r = {x | ‖x‖ ≤ r} ∩ ⋂ (i : Fin d), ⋂ (j : Fin d), ⋂ (k : Fin d),
      ⋂ (ψ : E d → ℝ), ⋂ (_ : IsTestFunctionOn Ω ψ),
        {x : X Ω | |∫ y in Ω, ((x : Y Ω) (.inr (i, j)) : E d → ℝ) y * partialDeriv k ψ y| ≤
          r * nrm Ω ψ} := by
    ext x
    simp only [h2ball, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun ψ =>
      isClosed_iInter fun hψ => ?_)
  simp only [pair_eq hψ k]
  have hc : Continuous fun x : X Ω => (x : Y Ω) (.inr (i, j)) :=
    (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
  exact isClosed_le (by fun_prop) continuous_const

private theorem mem_h2ball {x : X Ω} {r : ℝ} (hx : ‖x‖ ≤ r) {D2 : Fin d → Fin d → Fin d → E d → ℝ}
    (h : ∀ i j, IsH1 Ω ((x : Y Ω) (.inr (i, j))) (D2 i j)) (hn : ∀ i j k, nrm Ω (D2 i j k) ≤ r) :
    x ∈ h2ball Ω r := by
  refine ⟨hx, fun i j k ψ hψ => ?_⟩
  have hm : MemLp ψ 2 (volume.restrict Ω) :=
    (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1).restrict _
  rw [((h i j).2 k).2 ψ hψ, abs_neg]
  exact (abs_integral_mul_le ((h i j).2 k).1 hm).trans
    (mul_le_mul_of_nonneg_right (hn i j k) ENNReal.toReal_nonneg)

private theorem exists_of_h2ball (hΩ : IsOpen Ω) {x : X Ω} {r : ℝ} (hr : 0 ≤ r)
    (h : x ∈ h2ball Ω r) :
    ∃ D2 : Fin d → Fin d → Fin d → E d → ℝ,
      (∀ i j, IsH1 Ω ((x : Y Ω) (.inr (i, j))) (D2 i j)) ∧ ∀ i j k, nrm Ω (D2 i j k) ≤ r := by
  choose D2 h1 h2 h3 using fun i j k => weak_of_bound hΩ (i := k)
    (Lp.memLp ((x : Y Ω) (.inr (i, j)))) hr (h.2 i j k)
  exact ⟨D2, fun i j => ⟨Lp.memLp _, fun k => ⟨h1 i j k, h2 i j k⟩⟩, h3⟩

/-! ### The elastic load -/

/-- The components of the load `-𝔹 ε(v)`. -/
private noncomputable def compN (M : Fin d → Fin d → Fin d → Fin d → H Ω →L[ℝ] H Ω) :
    Idx d → Y Ω →L[ℝ] H Ω
  | .inl _ => 0
  | .inr p => ∑ k, ∑ l, (M p.1 p.2 k l).comp ((-1 / 2 : ℝ) •
      ((PiLp.proj 2 (fun _ : Idx d => H Ω) (Sum.inr (k, l)) : Y Ω →L[ℝ] H Ω) +
        (PiLp.proj 2 (fun _ : Idx d => H Ω) (Sum.inr (l, k)) : Y Ω →L[ℝ] H Ω)))

/-- The load `-𝔹 ε(v)` as an operator on pairs. -/
private noncomputable def opN (M : Fin d → Fin d → Fin d → Fin d → H Ω →L[ℝ] H Ω) : Y Ω →L[ℝ] Y Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx d => H Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (compN M))

private theorem opN_inl (M : Fin d → Fin d → Fin d → Fin d → H Ω →L[ℝ] H Ω) (y : Y Ω) (α : Fin d) :
    opN M y (.inl α) = 0 := by
  simp [opN, compN]

private theorem opN_inr (M : Fin d → Fin d → Fin d → Fin d → H Ω →L[ℝ] H Ω) (y : Y Ω) (α i : Fin d)
    :
    opN M y (.inr (α, i)) = ∑ k, ∑ l, M α i k l ((-1 / 2 : ℝ) •
      (y (.inr (k, l)) + y (.inr (l, k)))) := by
  simp [opN, compN]

private theorem norm_le_sum (y : Y Ω) : ‖y‖ ≤ ∑ c, ‖y c‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

private theorem norm_half (y : Y Ω) (k l : Fin d) :
    ‖(-1 / 2 : ℝ) • (y (.inr (k, l)) + y (.inr (l, k)))‖ ≤ ‖y‖ := by
  rw [norm_smul]
  have h1 := norm_add_le (y (.inr (k, l))) (y (.inr (l, k)))
  have h2 := PiLp.norm_apply_le y (Sum.inr (k, l))
  have h3 := PiLp.norm_apply_le y (Sum.inr (l, k))
  have h4 : ‖(-1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h4]
  linarith

private theorem opN_norm (M : Fin d → Fin d → Fin d → Fin d → H Ω →L[ℝ] H Ω) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ α i k l v, ‖M α i k l v‖ ≤ c * ‖v‖) (y : Y Ω) :
    ‖opN M y‖ ≤ d ^ 4 * c * ‖y‖ := by
  refine (norm_le_sum _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [opN_inl, opN_inr, norm_zero, Finset.sum_const_zero, zero_add]
  have h1 α i k l : ‖M α i k l ((-1 / 2 : ℝ) • (y (.inr (k, l)) + y (.inr (l, k))))‖ ≤
      c * ‖y‖ := (hM _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (norm_half y k l) hc)
  have h2 : ∑ α : Fin d, ∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d, c * ‖y‖ = d ^ 4 * c * ‖y‖ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← h2]
  exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
      h1 α i k l))

private theorem nrm_add_le {f g : E d → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) : nrm Ω (fun x => f x + g x) ≤ nrm Ω f + nrm Ω g := by
  rw [nrm, nrm, nrm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

private theorem nrm_mul_le {b f : E d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hb : AEStronglyMeasurable b (volume.restrict Ω)) (h : ∀ x, |b x| ≤ c)
    (hf : MemLp f 2 (volume.restrict Ω)) : MemLp (fun x => b x * f x) 2 (volume.restrict Ω) ∧
      nrm Ω (fun x => b x * f x) ≤ c * nrm Ω f := by
  have h1 : ∀ᵐ x ∂(volume.restrict Ω), ‖b x * f x‖ ≤ c * ‖f x‖ := .of_forall fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
  refine ⟨hf.of_le_mul (hb.mul hf.aestronglyMeasurable) h1, ?_⟩
  rw [nrm, nrm, ← ENNReal.toReal_ofReal_mul _ _ hc]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hb.mul hf.aestronglyMeasurable) h1 2)

private theorem weak_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ}
    {Df : ι → Fin d → E d → ℝ} (h : ∀ a ∈ s, IsH1 Ω (f a) (Df a)) :
    IsH1 Ω (fun x => ∑ a ∈ s, f a x) (fun j x => ∑ a ∈ s, Df a j x) := by
  refine ⟨memLp_finsetSum _ fun a ha => (h a ha).1, fun j =>
    ⟨memLp_finsetSum _ fun a ha => ((h a ha).2 j).1, fun φ hφ => ?_⟩⟩
  have hφm : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict _
  have i1 : ∀ a ∈ s, Integrable (fun x => f a x * partialDeriv j φ x) (volume.restrict Ω) :=
    fun a ha => (h a ha).1.integrable_mul (test_pd_mem hφ j)
  have i2 : ∀ a ∈ s, Integrable (fun x => Df a j x * φ x) (volume.restrict Ω) :=
    fun a ha => ((h a ha).2 j).1.integrable_mul hφm
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a ha => ((h a ha).2 j).2 φ hφ

private theorem weak_smul {f : E d → ℝ} {Df : Fin d → E d → ℝ} (h : IsH1 Ω f Df) (c : ℝ) :
    IsH1 Ω (fun x => c * f x) (fun j x => c * Df j x) := by
  refine ⟨h.1.const_mul c, fun j => ⟨(h.2 j).1.const_mul c, fun φ hφ => ?_⟩⟩
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, (h.2 j).2 φ hφ, mul_neg]

private theorem weak_add {f g : E d → ℝ} {Df Dg : Fin d → E d → ℝ} (h : IsH1 Ω f Df)
    (h' : IsH1 Ω g Dg) : IsH1 Ω (fun x => f x + g x) (fun j x => Df j x + Dg j x) := by
  simpa [Fin.sum_univ_two] using weak_sum (Ω := Ω) (Finset.univ : Finset (Fin 2))
    (f := ![f, g]) (Df := ![Df, Dg]) (by
      intro a _
      fin_cases a
      · exact h
      · exact h')

/-- Product of a bounded nonlinear coefficient and an `H¹` function. -/
private theorem mul_grad (D : C2Domain d) (hd : d = 2 ∨ d = 3) {B : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ 1 (Function.uncurry B)) {L : ℝ≥0}
    (hL : LipschitzWith L (Function.uncurry B)) {c : ℝ} (hc : ∀ a b, |B a b| ≤ c) {K : ℝ}
    (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ : E d → ℝ) (Dφ : Fin d → E d → ℝ) (D2φ : Fin d → Fin d → E d → ℝ) (z : E d → ℝ)
      (Dz : Fin d → E d → ℝ) (D2z : Fin d → Fin d → E d → ℝ),
      IsH1 D.carrier φ Dφ → (∀ i, IsH1 D.carrier (Dφ i) (D2φ i)) →
      IsH1 D.carrier z Dz → (∀ i, IsH1 D.carrier (Dz i) (D2z i)) →
      (∀ i, nrm D.carrier (Dφ i) ≤ K ∧ nrm D.carrier (Dz i) ≤ K ∧
        ∀ j, nrm D.carrier (D2φ i j) ≤ K ∧ nrm D.carrier (D2z i j) ≤ K) →
      ∀ (e : E d → ℝ) (De : Fin d → E d → ℝ) (r : ℝ), 0 ≤ r → IsH1 D.carrier e De →
        nrm D.carrier e ≤ r → (∀ j, nrm D.carrier (De j) ≤ r) →
        ∃ DG : Fin d → E d → ℝ, IsH1 D.carrier (fun x => B (φ x) (z x) * e x) DG ∧
          ∀ j, nrm D.carrier (DG j) ≤ C * r := by
  have hd0 : 0 < d := by omega
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 0)
  obtain ⟨Cs, hCs, hS⟩ := sobolev_L4 D hd
  let Λ : ℝ := Cs * (K + d * K)
  have hΛ : 0 ≤ Λ := by positivity
  refine ⟨c + 2 * L * Λ * (Cs * (1 + d)), by positivity, ?_⟩
  intro φ Dφ D2φ z Dz D2z hφ hDφ hz hDz hKb e De r hr he her hDer
  let μ := volume.restrict D.carrier
  have h4 {f : E d → ℝ} {Df : Fin d → E d → ℝ} {R : ℝ} (hf : IsH1 D.carrier f Df)
      (h0 : nrm D.carrier f ≤ R) (h1 : ∀ j, nrm D.carrier (Df j) ≤ R) :
      MemLp f 4 μ ∧ (eLpNorm f 4 μ).toReal ≤ Cs * (R + d * R) := by
    refine ⟨(hS f Df hf).1, (hS f Df hf).2.trans (mul_le_mul_of_nonneg_left ?_ hCs)⟩
    refine add_le_add h0 ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => h1 j
  have hφ4 i := h4 (hDφ i) (hKb i).1 fun j => ((hKb i).2.2 j).1
  have hz4 i := h4 (hDz i) (hKb i).2.1 fun j => ((hKb i).2.2 j).2
  have he4 := h4 he her hDer
  have hb := IsH1.comp₂ D hd0 hB hL hφ hz
  let B1 (x : E d) := fderiv ℝ (Function.uncurry B) (φ x, z x) (1, 0)
  let B2 (x : E d) := fderiv ℝ (Function.uncurry B) (φ x, z x) (0, 1)
  let Db (i : Fin d) (x : E d) := B1 x * Dφ i x + B2 x * Dz i x
  have hpair : AEStronglyMeasurable (fun x => (φ x, z x)) μ :=
    hφ.1.aestronglyMeasurable.prodMk hz.1.aestronglyMeasurable
  have hfd : Continuous (fderiv ℝ (Function.uncurry B)) := hB.continuous_fderiv one_ne_zero
  have hfb (p v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : |fderiv ℝ (Function.uncurry B) p v| ≤ L := by
    refine ((fderiv ℝ (Function.uncurry B) p).le_opNorm v).trans ?_
    refine (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hL) hv (norm_nonneg _) L.coe_nonneg).trans ?_
    rw [mul_one]
  have hB1m : AEStronglyMeasurable B1 μ :=
    (hfd.clm_apply continuous_const).comp_aestronglyMeasurable hpair
  have hB2m : AEStronglyMeasurable B2 μ :=
    (hfd.clm_apply continuous_const).comp_aestronglyMeasurable hpair
  have hB1 x : |B1 x| ≤ L := hfb _ _ (by simp [Prod.norm_def])
  have hB2 x : |B2 x| ≤ L := hfb _ _ (by simp [Prod.norm_def])
  have mul4 {b f : E d → ℝ} (hbm : AEStronglyMeasurable b μ) (hbb : ∀ x, |b x| ≤ L)
      (hf : MemLp f 4 μ) : MemLp (fun x => b x * f x) 4 μ ∧
        (eLpNorm (fun x => b x * f x) 4 μ).toReal ≤ L * (eLpNorm f 4 μ).toReal := by
    have h1 : ∀ᵐ x ∂μ, ‖b x * f x‖ ≤ L * ‖f x‖ := .of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbb x) (norm_nonneg _)
    refine ⟨hf.of_le_mul (hbm.mul hf.aestronglyMeasurable) h1, ?_⟩
    rw [← ENNReal.toReal_ofReal_mul _ _ L.coe_nonneg]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hbm.mul hf.aestronglyMeasurable) h1 4)
  have hDb i : MemLp (Db i) 4 μ ∧ (eLpNorm (Db i) 4 μ).toReal ≤ 2 * L * Λ := by
    have h1 := mul4 hB1m hB1 (hφ4 i).1
    have h2 := mul4 hB2m hB2 (hz4 i).1
    refine ⟨h1.1.add h2.1, ?_⟩
    have h3 : (eLpNorm (Db i) 4 μ).toReal ≤ (eLpNorm (fun x => B1 x * Dφ i x) 4 μ).toReal +
        (eLpNorm (fun x => B2 x * Dz i x) 4 μ).toReal := by
      rw [← ENNReal.toReal_add h1.1.eLpNorm_ne_top h2.1.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.1.eLpNorm_ne_top, h2.1.eLpNorm_ne_top⟩)
        (eLpNorm_add_le (by norm_num))
    have h4' := mul_le_mul_of_nonneg_left (hφ4 i).2 L.coe_nonneg
    have h5 := mul_le_mul_of_nonneg_left (hz4 i).2 L.coe_nonneg
    have h6 := h1.2
    have h7 := h2.2
    change _ ≤ 2 * (L : ℝ) * (Cs * (K + d * K))
    linarith
  have hT : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have hDbe i : MemLp (fun x => Db i x * e x) 2 μ ∧
      nrm D.carrier (fun x => Db i x * e x) ≤ 2 * L * Λ * (Cs * (1 + d)) * r := by
    have h1 : MemLp (fun x => Db i x * e x) 2 μ := (hDb i).1.mul he4.1
    refine ⟨h1, ?_⟩
    have h2 : eLpNorm (fun x => Db i x * e x) 2 μ ≤ eLpNorm (Db i) 4 μ * eLpNorm e 4 μ :=
      eLpNorm_smul_le_mul_eLpNorm (f := e) (φ := Db i) (hDb i).1.aestronglyMeasurable
        he4.1.aestronglyMeasurable
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hDb i).1.eLpNorm_ne_top
      he4.1.eLpNorm_ne_top) h2
    rw [ENNReal.toReal_mul] at h3
    refine h3.trans ((mul_le_mul (hDb i).2 he4.2 ENNReal.toReal_nonneg (by positivity)).trans
      (le_of_eq (by ring)))
  have hBm : AEStronglyMeasurable (fun x => B (φ x) (z x)) μ := hb.1.aestronglyMeasurable
  have hBDe i := nrm_mul_le (Ω := D.carrier) hc0 hBm (fun x => hc _ _) (he.2 i).1
  have h0 := (nrm_mul_le (Ω := D.carrier) hc0 hBm (fun x => hc _ _) he.1).1
  refine ⟨_, IsH1.mul D hd0 hb he h0 fun i => (hBDe i).1.add (hDbe i).1, fun j => ?_⟩
  refine (nrm_add_le (hBDe j).1 (hDbe j).1).trans ?_
  have h7 := (hBDe j).2.trans (mul_le_mul_of_nonneg_left (hDer j) hc0)
  have h8 := (hDbe j).2
  linarith

/-- The components of the load as functions. -/
private theorem opN_rep {b : Fin d → Fin d → Fin d → Fin d → E d → ℝ}
    {M : Fin d → Fin d → Fin d → Fin d → H Ω →L[ℝ] H Ω}
    (hM : ∀ α i k l v, (M α i k l v : E d → ℝ) =ᵐ[volume.restrict Ω]
      fun x => b α i k l x * v x) (y : Y Ω) (α i : Fin d) :
    (opN M y (.inr (α, i)) : E d → ℝ) =ᵐ[volume.restrict Ω] fun x => ∑ k, ∑ l,
      b α i k l x * ((-1 / 2) * ((y (.inr (k, l)) : E d → ℝ) x +
        (y (.inr (l, k)) : E d → ℝ) x)) := by
  rw [opN_inr]
  have h3 k l : (M α i k l ((-1 / 2 : ℝ) • (y (.inr (k, l)) + y (.inr (l, k)))) : E d → ℝ)
      =ᵐ[volume.restrict Ω] fun x => b α i k l x * ((-1 / 2) *
        ((y (.inr (k, l)) : E d → ℝ) x + (y (.inr (l, k)) : E d → ℝ) x)) := by
    filter_upwards [hM α i k l ((-1 / 2 : ℝ) • (y (.inr (k, l)) + y (.inr (l, k)))),
      Lp.coeFn_smul (-1 / 2 : ℝ) (y (.inr (k, l)) + y (.inr (l, k))),
      Lp.coeFn_add (y (.inr (k, l))) (y (.inr (l, k)))] with x a1 a2 a3
    rw [a1, a2, Pi.smul_apply, a3, Pi.add_apply, smul_eq_mul]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun k => Lp.coeFn_finsetSum (Finset.univ : Finset (Fin d))
    fun l => M α i k l ((-1 / 2 : ℝ) • (y (.inr (k, l)) + y (.inr (l, k)))),
    ae_all_iff.2 fun k => ae_all_iff.2 (h3 k)] with x a1 a2
  simp only [Finset.sum_apply, a1, a2]

/-- The load of an `H²` field has an `L²` gradient. -/
private theorem opN_grad (P : Model d) (hP : P.Hypotheses) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ : E d → ℝ) (Dφ : Fin d → E d → ℝ) (D2φ : Fin d → Fin d → E d → ℝ) (z : E d → ℝ)
      (Dz : Fin d → E d → ℝ) (D2z : Fin d → Fin d → E d → ℝ),
      IsH1 P.dom.carrier φ Dφ → (∀ i, IsH1 P.dom.carrier (Dφ i) (D2φ i)) →
      IsH1 P.dom.carrier z Dz → (∀ i, IsH1 P.dom.carrier (Dz i) (D2z i)) →
      (∀ i, nrm P.dom.carrier (Dφ i) ≤ K ∧ nrm P.dom.carrier (Dz i) ≤ K ∧
        ∀ j, nrm P.dom.carrier (D2φ i j) ≤ K ∧ nrm P.dom.carrier (D2z i j) ≤ K) →
      ∀ M : Fin d → Fin d → Fin d → Fin d → H P.dom.carrier →L[ℝ] H P.dom.carrier,
        (∀ α i k l v, (M α i k l v : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier]
          fun x => P.B (φ x) (z x) α i k l * v x) →
      ∀ (y : Y P.dom.carrier) (D2 : Fin d → Fin d → Fin d → E d → ℝ) (r : ℝ), ‖y‖ ≤ r →
        (∀ i j, IsH1 P.dom.carrier (y (.inr (i, j))) (D2 i j)) →
        (∀ i j k, nrm P.dom.carrier (D2 i j k) ≤ r) →
        ∃ DG : Fin d → Fin d → Fin d → E d → ℝ,
          (∀ α i, IsH1 P.dom.carrier (opN M y (.inr (α, i))) (DG α i)) ∧
          ∀ α i j, nrm P.dom.carrier (DG α i j) ≤ C * r := by
  obtain ⟨c, hc⟩ := hP.B_bounded
  choose L hL using hP.B_lipschitz
  choose C hC hmain using fun α i k l => mul_grad P.dom hP.dim (B := fun a b => P.B a b α i k l)
    ((hP.B_contDiff α i k l).of_le (by norm_num)) (hL α i k l) (fun a b => hc a b α i k l) hK
  have hle α i k l : C α i k l ≤ ∑ α, ∑ i, ∑ k, ∑ l, C α i k l := by
    refine (Finset.single_le_sum (f := fun l => C α i k l) (fun _ _ => hC _ _ _ _)
      (Finset.mem_univ l)).trans ?_
    refine (Finset.single_le_sum (f := fun k => ∑ l, C α i k l)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hC _ _ _ _) (Finset.mem_univ k)).trans ?_
    refine (Finset.single_le_sum (f := fun i => ∑ k, ∑ l, C α i k l)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC _ _ _ _)
      (Finset.mem_univ i)).trans ?_
    exact Finset.single_le_sum (f := fun α => ∑ i, ∑ k, ∑ l, C α i k l)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hC _ _ _ _) (Finset.mem_univ α)
  set C' := ∑ α, ∑ i, ∑ k, ∑ l, C α i k l
  have hC' : 0 ≤ C' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC _ _ _ _
  refine ⟨d ^ 2 * C', by positivity, ?_⟩
  intro φ Dφ D2φ z Dz D2z hφ hDφ hz hDz hKb M hM y D2 r hy hD2 hr2
  have hr : 0 ≤ r := (norm_nonneg _).trans hy
  let e k l (x : E d) : ℝ := (-1 / 2) * ((y (.inr (k, l)) : E d → ℝ) x +
    (y (.inr (l, k)) : E d → ℝ) x)
  let De k l j (x : E d) : ℝ := (-1 / 2) * (D2 k l j x + D2 l k j x)
  have he k l : IsH1 P.dom.carrier (e k l) (De k l) := weak_smul (weak_add (hD2 k l) (hD2 l k)) _
  have hhalf {f g : E d → ℝ} (hf : MemLp f 2 (volume.restrict P.dom.carrier))
      (hg : MemLp g 2 (volume.restrict P.dom.carrier)) (h1 : nrm P.dom.carrier f ≤ r)
      (h2 : nrm P.dom.carrier g ≤ r) :
      nrm P.dom.carrier (fun x => (-1 / 2) * (f x + g x)) ≤ r := by
    have h3 := (nrm_mul_le (Ω := P.dom.carrier) (b := fun _ => (-1 / 2 : ℝ)) (c := 1 / 2)
      (by norm_num) aestronglyMeasurable_const (fun _ => by norm_num [abs_div]) (hf.add hg)).2
    have h4 := nrm_add_le hf hg
    have h5 : nrm P.dom.carrier (fun x => (-1 / 2) * (f + g) x) =
      nrm P.dom.carrier (fun x => (-1 / 2) * (f x + g x)) := rfl
    have h6 : nrm P.dom.carrier (f + g) = nrm P.dom.carrier (fun x => f x + g x) := rfl
    linarith
  have hyc c : nrm P.dom.carrier (y c) ≤ r := by
    rw [nrm_eq]; exact (PiLp.norm_apply_le y c).trans hy
  have hen k l : nrm P.dom.carrier (e k l) ≤ r :=
    hhalf (hD2 k l).1 (hD2 l k).1 (hyc _) (hyc _)
  have hDen k l j : nrm P.dom.carrier (De k l j) ≤ r :=
    hhalf ((hD2 k l).2 j).1 ((hD2 l k).2 j).1 (hr2 _ _ _) (hr2 _ _ _)
  choose DG h1 h2 using fun α i k l => hmain α i k l φ Dφ D2φ z Dz D2z hφ hDφ hz hDz hKb (e k l)
    (De k l) r hr (he k l) (hen k l) (hDen k l)
  refine ⟨fun α i j x => ∑ k, ∑ l, DG α i k l j x, fun α i => ?_, fun α i j => ?_⟩
  · refine isH1_congr (weak_sum _ fun k _ => weak_sum _ fun l _ => h1 α i k l) ?_
    exact (opN_rep hM y α i).symm
  · have hm k l : MemLp (DG α i k l j) 2 (volume.restrict P.dom.carrier) := ((h1 α i k l).2 j).1
    have hs {ι : Type} (s : Finset ι) (f : ι → E d → ℝ)
        (hf : ∀ a, MemLp (f a) 2 (volume.restrict P.dom.carrier)) :
        nrm P.dom.carrier (fun x => ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, nrm P.dom.carrier (f a) := by
      have h3 : (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, f a := by
        funext x; rw [Finset.sum_apply]
      simp only [nrm]
      rw [h3, ← ENNReal.toReal_sum fun a _ => (hf a).eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun a _ => (hf a).eLpNorm_ne_top)
        (eLpNorm_sum_le (by norm_num))
    refine (hs _ (fun k x => ∑ l, DG α i k l j x) fun k => memLp_finsetSum _ fun l _ =>
      hm k l).trans ?_
    refine (Finset.sum_le_sum fun k _ => (hs _ (fun l => DG α i k l j) (hm k)).trans
      (Finset.sum_le_sum fun l _ => (h2 α i k l j).trans
        (mul_le_mul_of_nonneg_right (hle α i k l) hr))).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Elas2

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace Elas2

private theorem isH1c_congr {V Ω : Set (E d)} {f f' : E d → ℝ} {Df Df' : Fin d → E d → ℝ}
    (h : IsH1c V Ω f Df) (e : f =ᵐ[volume.restrict Ω] f')
    (e' : ∀ i, Df i =ᵐ[volume.restrict Ω] Df' i) : IsH1c V Ω f' Df' := by
  obtain ⟨h0, h1, η, h2, h3, h4⟩ := h
  exact ⟨h0.ae_eq e, fun i => (h1 i).ae_eq (e' i), η, h2,
    h3.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub e),
    fun i => (h4 i).congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub (e' i))⟩

/-- The initial displacement as an element of an `H²` ball. -/
private theorem exists_u0 (P : Model d) (hP : P.Hypotheses) :
    ∃ (x₀ : X P.dom.carrier) (C : ℝ), 0 ≤ C ∧
      (∀ α, ((x₀ : Y P.dom.carrier) (.inl α) : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier]
        fun x => P.u₀ x α) ∧ x₀ ∈ h2ball P.dom.carrier C := by
  choose hm Du D2u h1 h2 using fun α => (hP.u₀_mem α).1
  choose Df hf using fun α => memH10On_isH1c (hP.u₀_mem α).2
  let y : Y P.dom.carrier := WithLp.toLp 2 fun c => match c with
    | .inl α => (hm α).toLp _
    | .inr p => (h1 p.1 p.2).1.toLp _
  have hy0 α : (y (.inl α) : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier] fun x => P.u₀ x α :=
    (hm α).coeFn_toLp
  have hy1 α j : (y (.inr (α, j)) : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier] Du α j :=
    (h1 α j).1.coeFn_toLp
  have hyX : y ∈ X P.dom.carrier := mem_X_iff.2 fun α =>
    isH1c_congr (hf α) (hy0 α).symm fun j => (weak_unique P.dom.isOpen ((hf α).2.1 j) (h1 α j).1
      (((hf α).isH1 P.dom.isOpen).2 j).2 (h1 α j).2).trans (hy1 α j).symm
  have hn i j k : 0 ≤ nrm P.dom.carrier (D2u i j k) := ENNReal.toReal_nonneg
  have hS : 0 ≤ ∑ i, ∑ j, ∑ k, nrm P.dom.carrier (D2u i j k) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _ _
  refine ⟨⟨y, hyX⟩, ‖y‖ + ∑ i, ∑ j, ∑ k, nrm P.dom.carrier (D2u i j k), by positivity, hy0,
    mem_h2ball (D2 := D2u) (le_add_of_nonneg_right hS) (fun i j => ?_) fun i j k => ?_⟩
  · exact isH1_congr ⟨(h1 i j).1, fun k => h2 i j k⟩ (hy1 i j).symm
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    refine (Finset.single_le_sum (f := fun k => nrm P.dom.carrier (D2u i j k))
      (fun _ _ => hn _ _ _) (Finset.mem_univ k)).trans ?_
    refine (Finset.single_le_sum (f := fun j => ∑ k, nrm P.dom.carrier (D2u i j k))
      (fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _ _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, nrm P.dom.carrier (D2u i j k))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _ _)
      (Finset.mem_univ i)

private theorem memLp_of_linfty (D : C2Domain d) (T : ℝ) {f : ℝ → E d → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry f) (volume.restrict (cylinder T D.carrier)))
    (h : D.linftyL2 T f < ⊤) :
    MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier)) := by
  have hsq {γ : Type _} [MeasurableSpace γ] {m : Measure γ} {g : γ → ℝ}
      (hg : AEStronglyMeasurable g m) : eLpNorm g 2 m ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂m := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hg
  rw [cyl_measure] at hm ⊢
  have h1 : eLpNorm (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod
      (volume.restrict D.carrier)) ^ 2 < ⊤ := by
    rw [hsq hm, lintegral_prod _ (hm.eNorm.pow_const 2)]
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∫⁻ x in D.carrier,
        ‖Function.uncurry f (t, x)‖ₑ ^ 2 ≤ D.linftyL2 T f ^ 2 := by
      filter_upwards [hm.prodMk_left, ae_le_essSup
        (f := fun t => eLpNorm (f t) 2 (volume.restrict D.carrier))] with t h3 h4
      rw [← hsq h3]
      exact pow_le_pow_left' h4 2
    refine (lintegral_mono_ae h2).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top h) (by simp)
  exact (ENNReal.pow_lt_top_iff.1 h1).resolve_right two_ne_zero

/-- The body force as an `L²`-valued function. -/
private theorem exists_load (P : Model d) (hP : P.Hypotheses) :
    ∃ (A : ℝ) (y : ℝ → Y P.dom.carrier), 0 ≤ A ∧ MemLp y 2 (volume.restrict (Ioo 0 P.T)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ‖y t‖ ≤ A ∧ (∀ α i, y t (.inr (α, i)) = 0) ∧
        ∀ α, (y t (.inl α) : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier] fun x => P.f t x α := by
  have hf α : MemLp (Function.uncurry fun t x => P.f t x α) 2
      (volume.restrict (cylinder P.T P.dom.carrier)) :=
    memLp_of_linfty P.dom P.T (hP.f_measurable α) (hP.f_bounded α)
  obtain ⟨y, h1, h2, -⟩ := exists_traj P.dom (T := P.T)
    (f := Sum.elim (fun α t x => P.f t x α) fun _ _ _ => 0) (by
      rintro (α | p)
      · exact hf α
      · exact MemLp.zero)
  refine ⟨∑ α, (P.dom.linftyL2 P.T fun t x => P.f t x α).toReal, y,
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, h1, ?_⟩
  have h3 α := (linftyL2_le_iff P.dom P.T (hf α) ENNReal.toReal_nonneg).1
    (le_of_eq (ENNReal.ofReal_toReal (hP.f_bounded α).ne).symm)
  filter_upwards [h2, ae_all_iff.2 h3] with t h4 h5
  have h6 α i : y t (.inr (α, i)) = 0 := Lp.ext ((h4 (.inr (α, i))).trans
    (Lp.coeFn_zero _ _ _).symm)
  refine ⟨(norm_le_sum _).trans ?_, h6, fun α => h4 (.inl α)⟩
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h6, norm_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← nrm_eq, nrm_congr (h4 (.inl α))]
  exact h5 α

/-- The elastic coefficients as multiplication operators that depend measurably on time. -/
private theorem exists_coef (P : Model d) (hP : P.Hypotheses) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ a b i j k l, |P.B a b i j k l| ≤ c) {φ z : ℝ → E d → ℝ}
    (hφ : AEStronglyMeasurable (Function.uncurry φ) (volume.restrict (cylinder P.T P.dom.carrier)))
    (hz : AEStronglyMeasurable (Function.uncurry z)
      (volume.restrict (cylinder P.T P.dom.carrier))) :
    ∃ M : ℝ → Fin d → Fin d → Fin d → Fin d → H P.dom.carrier →L[ℝ] H P.dom.carrier,
      (∀ t α i k l v, ‖M t α i k l v‖ ≤ c * ‖v‖) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ α i k l v, (M t α i k l v : E d → ℝ)
        =ᵐ[volume.restrict P.dom.carrier] fun x => P.B (φ t x) (z t x) α i k l * v x) ∧
      ∀ v : ℝ → Y P.dom.carrier, AEStronglyMeasurable v (volume.restrict (Ioo 0 P.T)) →
        AEStronglyMeasurable (fun t => opN (M t) (v t)) (volume.restrict (Ioo 0 P.T)) := by
  classical
  let b (t : ℝ) α i k l (x : E d) := P.B (φ t x) (z t x) α i k l
  have hbm α i k l : AEStronglyMeasurable (Function.uncurry fun t x => b t α i k l x)
      (volume.restrict (cylinder P.T P.dom.carrier)) :=
    (hP.B_contDiff α i k l).continuous.comp_aestronglyMeasurable (hφ.prodMk hz)
  have hbt : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ α i k l,
      AEStronglyMeasurable (b t α i k l) (volume.restrict P.dom.carrier) := by
    refine ae_all_iff.2 fun α => ae_all_iff.2 fun i => ae_all_iff.2 fun k =>
      ae_all_iff.2 fun l => ?_
    have h := hbm α i k l
    rw [cyl_measure] at h
    exact h.prodMk_left
  let M (t : ℝ) α i k l : H P.dom.carrier →L[ℝ] H P.dom.carrier :=
    if h : AEStronglyMeasurable (b t α i k l) (volume.restrict P.dom.carrier) then
      (exists_mul h fun x => hc _ _ α i k l).choose else 0
  have h1 t α i k l v : ‖M t α i k l v‖ ≤ c * ‖v‖ := by
    by_cases h : AEStronglyMeasurable (b t α i k l) (volume.restrict P.dom.carrier)
    · have e : M t α i k l = _ := dite_eq_left h
      rw [e]
      exact (exists_mul h fun x => hc _ _ α i k l).choose_spec.2 v
    · have e : M t α i k l = _ := dite_eq_right h
      rw [e]
      simpa using mul_nonneg hc0 (norm_nonneg v)
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ α i k l v, (M t α i k l v : E d → ℝ)
      =ᵐ[volume.restrict P.dom.carrier] fun x => b t α i k l x * v x := by
    filter_upwards [hbt] with t h α i k l v
    have e : M t α i k l = _ := dite_eq_left (h α i k l)
    rw [e]
    exact (exists_mul (h α i k l) fun x => hc _ _ α i k l).choose_spec.1 v
  refine ⟨M, h1, h2, fun v hv => ?_⟩
  have hcoord c' : AEStronglyMeasurable (fun t => opN (M t) (v t) c')
      (volume.restrict (Ioo 0 P.T)) := by
    rcases c' with α | ⟨α, i⟩
    · simp only [opN_inl]
      exact aestronglyMeasurable_const
    · simp only [opN_inr]
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun l _ => ?_
      have k1 : Continuous fun y : Y P.dom.carrier => y (.inr (k, l)) :=
        PiLp.continuous_apply 2 _ _
      have k2 : Continuous fun y : Y P.dom.carrier => y (.inr (l, k)) :=
        PiLp.continuous_apply 2 _ _
      have hc' : Continuous fun y : Y P.dom.carrier =>
          (-1 / 2 : ℝ) • (y (.inr (k, l)) + y (.inr (l, k))) := by fun_prop
      exact aesm_mul P.dom (hbm α i k l) (fun t x => hc _ _ α i k l)
        (M := fun t => M t α i k l) (h2.mono fun t h => h α i k l)
        (hc'.comp_aestronglyMeasurable hv)
  have e : (fun t => opN (M t) (v t)) = fun t => ∑ c',
      (WithLp.toLp 2 (Pi.single c' (opN (M t) (v t) c')) : Y P.dom.carrier) := by
    funext t
    rw [← WithLp.toLp_sum, Finset.univ_sum_single]
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum _ fun c' _ =>
    ((PiLp.continuous_toLp 2 _).comp (continuous_single c')).comp_aestronglyMeasurable (hcoord c')

/-- The momentum balance as an equation between functionals on `H¹₀`. -/
private theorem weak_eq (P : Model d) (hP : P.Hypotheses) {vw vu vf : Y P.dom.carrier}
    {M : Fin d → Fin d → Fin d → Fin d → H P.dom.carrier →L[ℝ] H P.dom.carrier}
    {φ z : E d → ℝ} {w' u' : Fin d → Fin d → E d → ℝ} {f : E d → Fin d → ℝ}
    (hw : ∀ α j, (vw (.inr (α, j)) : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier] w' α j)
    (hu : ∀ α j, (vu (.inr (α, j)) : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier] u' α j)
    (hf : ∀ α, (vf (.inl α) : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier] fun x => f x α)
    (hf0 : ∀ α i, vf (.inr (α, i)) = 0)
    (hM : ∀ α i k l v, (M α i k l v : E d → ℝ) =ᵐ[volume.restrict P.dom.carrier]
      fun x => P.B (φ x) (z x) α i k l * v x)
    (heq : ∀ Θ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn P.dom.carrier (Θ i)) →
      ∫ x in P.dom.carrier, contract (apply4 P.A (symPart fun i j => w' i j x) +
          apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x))
        (symPart fun i j => partialDeriv j (Θ i) x) =
      ∫ x in P.dom.carrier, ∑ i, f x i * Θ i x) {y : Y P.dom.carrier}
    (hy : IsTestRep (IsTestFunctionOn P.dom.carrier) y) :
    inner ℝ (opA P.A P.dom.carrier vw) y = inner ℝ (vf + opN M vu) y := by
  obtain ⟨η, h1, h2⟩ := hy
  obtain ⟨-, -, -, -, hA⟩ := elas_coef P hP
  have h3 α : TestC1 P.dom.carrier (η α) := UniformEstimates.IsTestFunctionOn.testC1 (h1 α)
  rw [inner_add_left, inner_opA _ _ h3 h2, inner_load vf h3 h2, inner_load (opN M vu) h3 h2]
  have i1 : Integrable (fun x => ∑ α, ∑ β, ∑ i, ∑ j, P.A α i β j *
      (vw (.inr (β, j)) : E d → ℝ) x * partialDeriv i (η α) x) (volume.restrict P.dom.carrier) :=
    integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => integrable_finsetSum _
      fun i _ => integrable_finsetSum _ fun j _ => by
        simp only [mul_assoc]
        exact ((Lp.memLp _).integrable_mul (tmem_pd (h3 α) i)).const_mul _
  have i3 : Integrable (fun x => ∑ α, (opN M vu (.inl α) : E d → ℝ) x * η α x +
      ∑ α, ∑ i, (opN M vu (.inr (α, i)) : E d → ℝ) x * partialDeriv i (η α) x)
      (volume.restrict P.dom.carrier) :=
    (integrable_finsetSum _ fun α _ => (Lp.memLp _).integrable_mul (tmem (h3 α))).add
      (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ =>
        (Lp.memLp _).integrable_mul (tmem_pd (h3 α) i))
  rw [← sub_eq_iff_eq_add, ← integral_sub i1 i3]
  refine Eq.trans ?_ ((heq η h1).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun α => ae_all_iff.2 (hw α),
      ae_all_iff.2 fun α => ae_all_iff.2 (hu α),
      ae_all_iff.2 fun α => ae_all_iff.2 (opN_rep hM vu α),
      Lp.coeFn_zero ℝ 2 (volume.restrict P.dom.carrier)] with x a1 a2 a3 a4
    have e1 : contract (apply4 P.A (symPart fun i j => w' i j x) +
        apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x))
          (symPart fun i j => partialDeriv j (η i) x) =
        contract (apply4 P.A (symPart fun i j => w' i j x))
          (symPart fun i j => partialDeriv j (η i) x) +
        contract (apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x))
          (symPart fun i j => partialDeriv j (η i) x) := by
      simp only [contract, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have e2 : contract (apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x))
          (symPart fun i j => partialDeriv j (η i) x) =
        ∑ α, ∑ i, apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x) α i *
          partialDeriv i (η α) x := by
      have hs i j : apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x) i j =
          apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x) j i := by
        simp only [apply4]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          rw [(hP.B_symm _ _ i j k l).1]
      generalize apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x) = S at hs
      have e4 : contract S (symPart fun i j => partialDeriv j (η i) x) =
          (∑ i, ∑ j, S i j * partialDeriv j (η i) x) / 2 +
            (∑ i, ∑ j, S i j * partialDeriv i (η j) x) / 2 := by
        simp only [contract, symPart, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have e5 : ∑ i, ∑ j, S i j * partialDeriv i (η j) x =
          ∑ i, ∑ j, S i j * partialDeriv j (η i) x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]
      rw [e4, e5]
      ring
    have e3 α i : (opN M vu (.inr (α, i)) : E d → ℝ) x =
        -apply4 (P.B (φ x) (z x)) (symPart fun i j => u' i j x) α i := by
      rw [a3 α i]
      simp only [apply4, symPart, ← Finset.sum_neg_distrib, a2]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, hA]
    simp only [a1, opN_inl, a4, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, e3,
      neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  · refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hf, Lp.coeFn_zero ℝ 2 (volume.restrict P.dom.carrier)]
      with x a1 a2
    simp only [a1, hf0, a2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

end Elas2

open Elas2 in
/-- `H²` bound for the displacement and the velocity. -/
private theorem elasticity_H2 (P : Model d) (hP : P.Hypotheses) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.IsWeakSolution χ s →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i, nrm P.dom.carrier (s.Dφ i t) ≤ K ∧
        nrm P.dom.carrier (s.Dz i t) ≤ K ∧ ∀ j, nrm P.dom.carrier (s.D2φ i j t) ≤ K ∧
          nrm P.dom.carrier (s.D2z i j t) ≤ K) →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i j, ∃ D2u D2w : Fin d → E d → ℝ,
        IsH1 P.dom.carrier (s.Du i j t) D2u ∧ IsH1 P.dom.carrier (s.Dw i j t) D2w ∧
        ∀ k, nrm P.dom.carrier (D2u k) ≤ C ∧ nrm P.dom.carrier (D2w k) ≤ C := by
  have hO : IsOpen P.dom.carrier := P.dom.isOpen
  have i₀ : Fin d := ⟨0, by rcases hP.dim with h | h <;> omega⟩
  obtain ⟨Sol, hU, Creg, hCreg, hreg⟩ := exists_sol P hP
  obtain ⟨c, hc⟩ := hP.B_bounded
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 0 i₀ i₀ i₀ i₀)
  obtain ⟨CN, hCN, hN⟩ := opN_grad P hP (abs_nonneg K)
  obtain ⟨x₀, C₄, hC₄, hx₀, hx₀g⟩ := exists_u0 P hP
  obtain ⟨A, yf, hA, hyf, hyf'⟩ := exists_load P hP
  let n : ℝ := d ^ 4 * c
  have hn0 : 0 ≤ n := by positivity
  have hSn : 0 ≤ ‖Sol‖ := norm_nonneg Sol
  obtain ⟨M, hM, hvol⟩ := volterra_gauge (C₁ := ‖Sol‖ * n)
    (C₂ := ‖Sol‖ * n + Creg * (n + d ^ 3 * CN)) (C₃ := ‖Sol‖ * A + Creg * A) (C₄ := C₄) hP.T_pos
    (by positivity) (by positivity) (by positivity) hC₄
  refine ⟨M, hM, fun χ s hs hK => ?_⟩
  -- slices of the solution
  have hφS := ae_all_iff.2 fun i => (hs.φ_grad i).2.2
  have hzS := ae_all_iff.2 fun i => (hs.z_grad i).2.2
  have hφSS := ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hs.φ_hess i j).2.2
  have hzSS := ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hs.z_hess i j).2.2
  have mφ := (slice_nrm P.dom P.T (hs.φ_grad i₀).1).1
  have mz := (slice_nrm P.dom P.T (hs.z_grad i₀).1).1
  have mDφ := ae_all_iff.2 fun i => (slice_nrm P.dom P.T (hs.φ_grad i).2.1).1
  have mDz := ae_all_iff.2 fun i => (slice_nrm P.dom P.T (hs.z_grad i).2.1).1
  have mD2φ := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    (slice_nrm P.dom P.T (hs.φ_hess i j).2.1).1
  have mD2z := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    (slice_nrm P.dom P.T (hs.z_hess i j).2.1).1
  have mu := ae_all_iff.2 fun α => (slice_nrm P.dom P.T (hs.u_grad α i₀).1).1
  have mDu := ae_all_iff.2 fun α => ae_all_iff.2 fun j =>
    (slice_nrm P.dom P.T (hs.u_grad α j).2.1).1
  have mw := ae_all_iff.2 fun α => (slice_nrm P.dom P.T (hs.w_grad α i₀).1).1
  have mDw := ae_all_iff.2 fun α => ae_all_iff.2 fun j =>
    (slice_nrm P.dom P.T (hs.w_grad α j).2.1).1
  have hDuS := ae_all_iff.2 fun α => ae_all_iff.2 fun j => (hs.u_grad α j).2.2
  have hDwS := ae_all_iff.2 fun α => ae_all_iff.2 fun j => (hs.w_grad α j).2.2
  obtain ⟨Mt, hM1, hM2, hM3⟩ := exists_coef P hP hc0 hc (hs.φ_grad i₀).1.aestronglyMeasurable
    (hs.z_grad i₀).1.aestronglyMeasurable
  -- trajectories
  obtain ⟨yw, hw1, hw2, hw3⟩ := exists_traj P.dom (T := P.T)
    (f := Sum.elim (fun α t x => s.w t x α) fun p => s.Dw p.1 p.2) (by
      rintro (α | p)
      · exact (hs.w_grad α i₀).1
      · exact (hs.w_grad p.1 p.2).2.1)
  let Q : Y P.dom.carrier →L[ℝ] X P.dom.carrier := (X P.dom.carrier).orthogonalProjectionOnto
  let W (t : ℝ) : X P.dom.carrier := Q (yw t)
  let U (t : ℝ) : X P.dom.carrier := x₀ + ∫ s in Ioc 0 t, W s
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) P.T)) := ⟨by simp⟩
  have hWi : IntegrableOn W (Ioo 0 P.T) := Q.integrable_comp (hw1.integrable (by norm_num))
  have hWX : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), (W t : Y P.dom.carrier) = yw t := by
    filter_upwards [hw2, hs.w_dirichlet, mDw, hDwS] with t a1 a2 a3 a4
    have h1 : yw t ∈ X P.dom.carrier := mem_X_iff.2 fun α => by
      obtain ⟨Df, hDf⟩ := memH10On_isH1c (a2 α)
      exact isH1c_congr hDf (a1 (.inl α)).symm fun j => (weak_unique hO (hDf.2.1 j) (a3 α j)
        ((hDf.isH1 hO).2 j).2 (a4 α j)).trans (a1 (.inr (α, j))).symm
    exact congrArg Subtype.val
      ((X P.dom.carrier).orthogonalProjectionOnto_mem_subspace_eq_self ⟨yw t, h1⟩)
  have hIoc {t : ℝ} (ht : t ∈ Icc 0 P.T) :
      volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioo 0 P.T) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  have hU0 : ∀ t ∈ Icc 0 P.T, ∀ α, ((U t : Y P.dom.carrier) (.inl α) : E d → ℝ)
      =ᵐ[volume.restrict P.dom.carrier] fun x => s.u t x α := by
    intro t ht α
    have h1 : ((∫ s in Ioc 0 t, W s : X P.dom.carrier) : Y P.dom.carrier) =
        ∫ s in Ioc 0 t, yw s := by
      have h2 := (X P.dom.carrier).subtypeL.integral_comp_comm
        (Integrable.mono_measure hWi (hIoc ht))
      refine h2.symm.trans (integral_congr_ae (ae_mono (hIoc ht) hWX))
    have h3 : (U t : Y P.dom.carrier) (.inl α) = (x₀ : Y P.dom.carrier) (.inl α) +
        (∫ s in Ioc 0 t, yw s) (.inl α) := by
      rw [← h1]; rfl
    rw [h3]
    filter_upwards [Lp.coeFn_add ((x₀ : Y P.dom.carrier) (.inl α))
      ((∫ s in Ioc 0 t, yw s) (.inl α)), hx₀ α, hw3 t ht (.inl α), (hs.u_time α).2 t ht]
      with x a1 a2 a3 a4
    rw [a1, Pi.add_apply, a2, a3, a4]
    rfl
  have hU1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ α j,
      ((U t : Y P.dom.carrier) (.inr (α, j)) : E d → ℝ)
        =ᵐ[volume.restrict P.dom.carrier] s.Du α j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, mDu, hDuS] with t ht a1 a2 α j
    have h1 := isH1_congr ((mem_X_iff.1 (U t).2 α).isH1 hO) (hU0 t (Ioo_subset_Icc_self ht) α)
    exact weak_unique hO (h1.2 j).1 (a1 α j) (h1.2 j).2 (a2 α j)
  have hEq : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), W t = Sol (yf t) + Sol (opN (Mt t) (U t)) := by
    filter_upwards [hWX, hw2, hU1, hyf', hM2, hs.u_eq] with t a1 a2 a3 a4 a5 a6
    rw [← map_add]
    refine Subtype.ext ?_
    refine congrArg Subtype.val ?_
    have h1 := hU (yf t + opN (Mt t) (U t)) (W t) (W t).2 fun y hy =>
      weak_eq P hP (w' := fun α j => s.Dw α j t) (u' := fun α j => s.Du α j t)
        (fun α j => by rw [a1]; exact a2 (.inr (α, j))) a3 a4.2.2 a4.2.1 a5 a6 hy
    exact Subtype.ext h1
  have hgS : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ r, 0 ≤ r → ∀ x ∈ h2ball P.dom.carrier r,
      Sol (opN (Mt t) x) ∈
        h2ball P.dom.carrier ((‖Sol‖ * n + Creg * (n + d ^ 3 * CN)) * r) := by
    filter_upwards [hφS, hzS, hφSS, hzSS, mφ, mz, mDφ, mDz, mD2φ, mD2z, hM2, hK]
      with t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 r hr x hx
    obtain ⟨D2, h1, h2⟩ := exists_of_h2ball hO hr hx
    have hxr : ‖(x : Y P.dom.carrier)‖ ≤ r := hx.1
    obtain ⟨DG, h3, h4⟩ := hN (s.φ t) (fun i => s.Dφ i t) (fun i j => s.D2φ i j t) (s.z t)
      (fun i => s.Dz i t) (fun i j => s.D2z i j t) ⟨a5, fun i => ⟨a7 i, a1 i⟩⟩
      (fun i => ⟨a7 i, fun j => ⟨a9 i j, a3 i j⟩⟩) ⟨a6, fun i => ⟨a8 i, a2 i⟩⟩
      (fun i => ⟨a8 i, fun j => ⟨a10 i j, a4 i j⟩⟩)
      (fun i => ⟨(a12 i).1.trans (le_abs_self K), (a12 i).2.1.trans (le_abs_self K), fun j =>
        ⟨((a12 i).2.2 j).1.trans (le_abs_self K), ((a12 i).2.2 j).2.trans (le_abs_self K)⟩⟩)
      (Mt t) a11 x D2 r hxr h1 h2
    obtain ⟨D2', h5, h6⟩ := hreg (opN (Mt t) x) DG h3
    have h7 : ‖opN (Mt t) (x : Y P.dom.carrier)‖ ≤ n * r :=
      (opN_norm _ hc0 (hM1 t) _).trans (mul_le_mul_of_nonneg_left hxr hn0)
    have h8 : ‖Sol (opN (Mt t) x)‖ ≤ ‖Sol‖ * n * r := (Sol.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left h7 hSn).trans (le_of_eq (by ring)))
    have h9 : ∑ α, ∑ i, ∑ j, nrm P.dom.carrier (DG α i j) ≤ d ^ 3 * CN * r := by
      refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum
        fun j _ => h4 α i j).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h10 : 0 ≤ Creg * (n + d ^ 3 * CN) * r := by positivity
    have h11 : 0 ≤ ‖Sol‖ * n * r := by positivity
    refine mem_h2ball (h8.trans (by linarith)) h5 fun i j k => (h6 i j k).trans ?_
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h7 h9) hCreg
    linarith
  have hF : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)),
      Sol (yf t) ∈ h2ball P.dom.carrier (‖Sol‖ * A + Creg * A) := by
    filter_upwards [hyf'] with t a1
    have h0 α i : IsH1 P.dom.carrier (yf t (.inr (α, i)) : E d → ℝ) fun _ _ => 0 := by
      rw [a1.2.1 α i]
      refine isH1_congr (f := fun _ => 0) ⟨MemLp.zero, fun j => ⟨MemLp.zero, fun φ _ => ?_⟩⟩
        (Lp.coeFn_zero _ _ _).symm
      simp
    obtain ⟨D2', h5, h6⟩ := hreg (yf t) (fun _ _ _ _ => 0) h0
    have h7 : ‖Sol (yf t)‖ ≤ ‖Sol‖ * A :=
      (Sol.le_opNorm _).trans (mul_le_mul_of_nonneg_left a1.1 hSn)
    have h8 : 0 ≤ Creg * A := by positivity
    have h9 : 0 ≤ ‖Sol‖ * A := by positivity
    refine mem_h2ball (h7.trans (by linarith)) h5 fun i j k => (h6 i j k).trans ?_
    have h10 : nrm P.dom.carrier (fun _ : E d => (0 : ℝ)) = 0 := by simp [nrm]
    simp only [h10, Finset.sum_const_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left a1.1 hCreg).trans (by linarith)
  obtain ⟨g1, g2⟩ := hvol (X P.dom.carrier) (h2ball P.dom.carrier)
    (fun t x => Sol (opN (Mt t) x)) (fun t => Sol (yf t)) U W x₀
    (fun r hr => ⟨h2ball_closed r, h2ball_convex r, h2ball_zero hr⟩)
    (fun r r' _ h => h2ball_mono h) (fun r r' x x' _ _ h h' => h2ball_add h h')
    (fun r a x _ ha h => h2ball_smul ha h)
    (hgS.mono fun t ht => ⟨fun x x' => by
      rw [← map_sub, ← map_sub]
      refine (Sol.le_opNorm _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (opN_norm _ hc0 (hM1 t) _) hSn, by simp, ht⟩)
    (fun v hv => Sol.continuous.comp_aestronglyMeasurable
      (hM3 _ (continuous_subtype_val.comp_aestronglyMeasurable hv)))
    (Sol.continuous.comp_aestronglyMeasurable hyf.aestronglyMeasurable)
    ⟨‖Sol‖ * A, hyf'.mono fun t ht =>
      (Sol.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht.1 hSn)⟩
    hF hx₀g hWi (fun t _ => rfl) hEq
  filter_upwards [g2, hWX, hw2, hU1, ae_restrict_mem measurableSet_Ioo] with t a1 a2 a3 a4 a5 i j
  obtain ⟨D2u, h1, h2⟩ := exists_of_h2ball hO hM (g1 t (Ioo_subset_Icc_self a5))
  obtain ⟨D2w, h3, h4⟩ := exists_of_h2ball hO hM a1
  refine ⟨D2u i j, D2w i j, isH1_congr (h1 i j) (a4 i j), isH1_congr (h3 i j) ?_,
    fun k => ⟨h2 i j k, h4 i j k⟩⟩
  rw [a2]
  exact a3 (.inr (i, j))

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

/-- The tumour density solves a Neumann problem whose source is bounded uniformly over the
controls. -/
private theorem phi_source (P : Model d) (hP : P.Hypotheses) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.ControlBound R χ →
      P.IsWeakSolution χ s →
      IsParab P.dom P.T P.φ₀ s.φ s.φt s.Dφ
        (fun t x => P.source (s.φ t x) (s.σ t x) (s.z t x) (χ.1 t x)) ∧
      ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
        |P.source (s.φ y.1 y.2) (s.σ y.1 y.2) (s.z y.1 y.2) (χ.1 y.1 y.2)| ≤ C := by
  obtain ⟨cp, hcp, hp⟩ := hP.p_bounds
  obtain ⟨cg, hcg, hg⟩ := hP.g_bounds
  have hN := hP.N_pos
  refine ⟨(cp + |R|) * P.N + P.N * cg, by positivity, fun χ s hχ hs => ?_⟩
  obtain ⟨⟨Dχ, hDχ, -⟩, -, hb⟩ := hχ
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  let i₀ : Fin d := ⟨0, hd⟩
  have hbound : ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
      |P.source (s.φ y.1 y.2) (s.σ y.1 y.2) (s.z y.1 y.2) (χ.1 y.1 y.2)| ≤
        (cp + |R|) * P.N + P.N * cg := by
    filter_upwards [hs.φ_bounds, hb] with y h1 h2
    have hp' := hp (s.σ y.1 y.2) (s.z y.1 y.2)
    have hg' := hg (s.σ y.1 y.2) (s.z y.1 y.2)
    have e1 : |P.p (s.σ y.1 y.2) (s.z y.1 y.2) - χ.1 y.1 y.2| ≤ cp + |R| := by
      refine (abs_sub _ _).trans (add_le_add ?_ (h2.1.trans (le_abs_self R)))
      rw [abs_of_nonneg hp'.1]
      exact hp'.2
    have e2 : |s.φ y.1 y.2| ≤ P.N := by rw [abs_of_nonneg h1.1]; exact h1.2
    have e3 : |1 - s.φ y.1 y.2 / P.N| ≤ 1 := by
      have a1 : 0 ≤ s.φ y.1 y.2 / P.N := div_nonneg h1.1 hN.le
      have a2 : s.φ y.1 y.2 / P.N ≤ 1 := (div_le_one hN).2 h1.2
      rw [abs_le]
      constructor <;> linarith
    have e4 : |P.g (s.σ y.1 y.2) (s.z y.1 y.2)| ≤ cg := by rw [abs_of_nonneg hg'.1]; exact hg'.2
    rw [Model.source]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]
      calc _ ≤ (cp + |R|) * P.N * 1 := by gcongr
        _ = _ := mul_one _
    · rw [abs_mul]
      gcongr
  have hfin : IsFiniteMeasure (volume.restrict (cylinder P.T P.dom.carrier)) := by
    have h1 : IsFiniteMeasure (volume.restrict P.dom.carrier) :=
      ⟨by simpa using P.dom.isBounded.measure_lt_top (μ := volume)⟩
    have h2 : IsFiniteMeasure (volume.restrict (Ioo 0 P.T)) := ⟨by simp⟩
    rw [cyl_measure]
    infer_instance
  have hmφ := (hs.φ_grad i₀).1.aestronglyMeasurable.aemeasurable
  have hmσ := (hs.σ_grad i₀).1.aestronglyMeasurable.aemeasurable
  have hmz := (hs.z_grad i₀).1.aestronglyMeasurable.aemeasurable
  have hmχ := (hDχ i₀).1.aestronglyMeasurable.aemeasurable
  have hmp : AEMeasurable (fun y : ℝ × E d => P.p (s.σ y.1 y.2) (s.z y.1 y.2))
      (volume.restrict (cylinder P.T P.dom.carrier)) :=
    hP.p_contDiff.continuous.measurable.comp_aemeasurable (hmσ.prodMk hmz)
  have hmg : AEMeasurable (fun y : ℝ × E d => P.g (s.σ y.1 y.2) (s.z y.1 y.2))
      (volume.restrict (cylinder P.T P.dom.carrier)) :=
    hP.g_contDiff.continuous.measurable.comp_aemeasurable (hmσ.prodMk hmz)
  refine ⟨⟨hs.φ_time, hs.φ_grad, ?_, hs.φ_eq⟩, hbound⟩
  refine MemLp.of_bound ?_ ((cp + |R|) * P.N + P.N * cg) hbound
  exact ((((hmp.sub hmχ).mul hmφ).mul (aemeasurable_const.sub (hmφ.div_const P.N))).sub
    (hmφ.mul hmg)).aestronglyMeasurable

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}

namespace ZSrc

/-- The source of the damage equation. -/
private noncomputable def srcF (P : Model d) (s : State d) (t : ℝ) (x : E d) : ℝ :=
  P.ι t x - P.Ψ (x, s.φ t x, strain s.Du t x) - (P.beta (s.z t x) + P.perturb (s.z t x))

private theorem finite_cyl (D : C2Domain d) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (cylinder T D.carrier)) := by
  have := Bridge.finite_dom D
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  rw [cyl_measure]
  infer_instance

private theorem beta_lip (P : Model d) (hP : P.Hypotheses) {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : r₂ < 1) : ∃ K, LipschitzOnWith K P.beta (Icc r₁ r₂) := by
  have h : ContDiffOn ℝ 1 P.beta (Ioo 0 1) :=
    hP.βhat_contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hs : Icc r₁ r₂ ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨h₁.trans_le hx.1, hx.2.trans_lt h₂⟩
  exact (h.mono hs).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

private theorem bdd_of_lip {f : ℝ → ℝ} {K : ℝ≥0} {r₁ r₂ : ℝ}
    (h : LipschitzOnWith K f (Icc r₁ r₂)) : ∃ C, 0 ≤ C ∧ ∀ r ∈ Icc r₁ r₂, |f r| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun r hr => (hC r hr).trans (le_max_left _ _)⟩

private theorem strain_meas {μ : Measure (ℝ × E d)} (Du : Fin d → Fin d → ℝ → E d → ℝ)
    (h : ∀ i j, AEStronglyMeasurable (Function.uncurry (Du i j)) μ) :
    AEMeasurable (fun y : ℝ × E d => strain Du y.1 y.2) μ := by
  refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
  exact ((h i j).aemeasurable.add (h j i).aemeasurable).div_const 2

private theorem psi_meas (P : Model d) (hP : P.Hypotheses) {χ} {s : State d}
    (hs : P.IsWeakSolution χ s) :
    AEStronglyMeasurable (fun y : ℝ × E d => P.Ψ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2))
      (volume.restrict (cylinder P.T P.dom.carrier)) := by
  classical
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  let S : Set (E d × ℝ × (Fin d → Fin d → ℝ)) := P.dom.carrier ×ˢ univ
  have hS : MeasurableSet S := P.dom.isOpen.measurableSet.prod MeasurableSet.univ
  have h0 : Measurable (S.piecewise P.Ψ fun _ => 0) :=
    hP.Ψ_contDiffOn.continuousOn.measurable_piecewise continuousOn_const hS
  have hG : AEMeasurable (fun y : ℝ × E d => (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2))
      (volume.restrict (cylinder P.T P.dom.carrier)) :=
    measurable_snd.aemeasurable.prodMk
      ((hs.φ_grad ⟨0, hd⟩).1.aestronglyMeasurable.aemeasurable.prodMk
        (strain_meas _ fun i j => (hs.u_grad i j).2.1.aestronglyMeasurable))
  refine (h0.comp_aemeasurable hG).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (P.dom.measurableSet_cylinder P.T)] with y hy
  exact piecewise_eq_of_mem S P.Ψ _ (show _ ∈ S from ⟨hy.2, mem_univ _⟩)

/-- The source is bounded and the damage solves the Neumann problem with this source. -/
private theorem base (P : Model d) (hP : P.Hypotheses) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₂ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.IsWeakSolution χ s →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
        r₁ ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ r₂) →
      IsParab P.dom P.T P.z₀ s.z s.zt s.Dz (srcF P s) ∧
        ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), |srcF P s y.1 y.2| ≤ C := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  obtain ⟨Kβ, hβ⟩ := beta_lip P hP h₁ h₂
  obtain ⟨Cβ, hCβ0, hCβ⟩ := bdd_of_lip hβ
  obtain ⟨Kπ, hπ⟩ := hP.perturb_lipschitz
  obtain ⟨Cπ, hCπ0, hCπ⟩ := bdd_of_lip (hπ.lipschitzOnWith (s := Icc r₁ r₂))
  obtain ⟨CΨ, hCΨ⟩ := hP.Ψ_bounded
  let Q : Measure (ℝ × E d) := volume.restrict (cylinder P.T P.dom.carrier)
  let Cι : ℝ := (eLpNorm (Function.uncurry P.ι) ⊤ Q).toReal
  have hCι0 : 0 ≤ Cι := ENNReal.toReal_nonneg
  have hι : ∀ᵐ y ∂Q, |P.ι y.1 y.2| ≤ Cι := by
    have h := ae_le_eLpNormEssSup (f := Function.uncurry P.ι) (μ := Q)
    filter_upwards [h] with y hy
    have hf := hP.ι_memLp_top.eLpNorm_ne_top
    rw [← eLpNorm_exponent_top hP.ι_memLp_top.aestronglyMeasurable] at hy
    have := ENNReal.toReal_mono hf hy
    simpa [Function.uncurry] using this
  refine ⟨Cι + |CΨ| + (Cβ + Cπ), add_nonneg (add_nonneg hCι0 (abs_nonneg _))
    (add_nonneg hCβ0 hCπ0), fun χ s hs hz => ?_⟩
  have := finite_cyl P.dom P.T
  have hQ : ∀ᵐ y ∂Q, y ∈ cylinder P.T P.dom.carrier :=
    ae_restrict_mem (P.dom.measurableSet_cylinder P.T)
  have hb : ∀ᵐ y ∂Q, |srcF P s y.1 y.2| ≤ Cι + |CΨ| + (Cβ + Cπ) := by
    filter_upwards [hι, hz, hQ] with y h3 h4 h5
    have h6 := (hCΨ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2) ⟨h5.2, mem_univ _⟩).trans
      (le_abs_self _)
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h3 h6))
      ((abs_add_le _ _).trans (add_le_add (hCβ _ h4) (hCπ _ h4))))
  have hzm : AEStronglyMeasurable (Function.uncurry s.z) Q :=
    (hs.z_grad ⟨0, hd⟩).1.aestronglyMeasurable
  have hπm : MemLp (Function.uncurry fun t x => P.perturb (s.z t x)) 2 Q := by
    refine MemLp.of_bound (hπ.continuous.comp_aestronglyMeasurable hzm) Cπ ?_
    filter_upwards [hz] with y h4
    exact hCπ _ h4
  have hβm : MemLp (Function.uncurry fun t x => P.beta (s.z t x)) 2 Q := hs.beta_memLp
  have hιm : MemLp (Function.uncurry fun t x =>
      P.ι t x - P.Ψ (x, s.φ t x, strain s.Du t x)) 2 Q := by
    refine MemLp.of_bound (hP.ι_memLp_top.aestronglyMeasurable.sub (psi_meas P hP hs))
      (Cι + |CΨ|) ?_
    filter_upwards [hι, hQ] with y h3 h5
    have h6 := (hCΨ (y.2, s.φ y.1 y.2, strain s.Du y.1 y.2) ⟨h5.2, mem_univ _⟩).trans
      (le_abs_self _)
    exact (abs_sub _ _).trans (add_le_add h3 h6)
  have hF : MemLp (Function.uncurry (srcF P s)) 2 Q := hιm.sub (hβm.add hπm)
  refine ⟨⟨hs.z_time, hs.z_grad, hF, ?_⟩, hb⟩
  filter_upwards [hs.z_eq, (slice_nrm P.dom P.T hπm).1, (slice_nrm P.dom P.T hβm).1,
    (slice_nrm P.dom P.T hιm).1, (slice_nrm P.dom P.T hs.z_time.1).1,
    ae_all_iff.2 fun i => (slice_nrm P.dom P.T (hs.z_grad i).2.1).1]
    with t e hπt hβt hιt hzt hDt η hη
  have hη2 : MemLp η 2 (volume.restrict P.dom.carrier) :=
    (hη.1.continuous.memLp_of_hasCompactSupport hη.2.1).restrict _
  have hηD i : MemLp (partialDeriv i η) 2 (volume.restrict P.dom.carrier) :=
    (((hη.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hη.2.1.fderiv_apply ℝ _)).restrict _
  have i1 : Integrable (fun x => s.zt t x * η x + ∑ i, s.Dz i t x * partialDeriv i η x)
      (volume.restrict P.dom.carrier) :=
    (hzt.integrable_mul hη2).add (integrable_finsetSum _ fun i _ => (hDt i).integrable_mul (hηD i))
  have i2 : Integrable (fun x => P.beta (s.z t x) * η x) (volume.restrict P.dom.carrier) :=
    hβt.integrable_mul hη2
  have i3 : Integrable (fun x => P.perturb (s.z t x) * η x) (volume.restrict P.dom.carrier) :=
    hπt.integrable_mul hη2
  have i4 : Integrable (fun x => (P.ι t x - P.Ψ (x, s.φ t x, strain s.Du t x)) * η x)
      (volume.restrict P.dom.carrier) := hιt.integrable_mul hη2
  have e1 := e η hη
  have e0 := integral_add (i1.add i2) i3
  simp only [Pi.add_apply] at e0
  rw [e0, integral_add i1 i2] at e1
  have e2 : ∫ x in P.dom.carrier, srcF P s t x * η x =
      (∫ x in P.dom.carrier, (P.ι t x - P.Ψ (x, s.φ t x, strain s.Du t x)) * η x) -
        ((∫ x in P.dom.carrier, P.beta (s.z t x) * η x) +
          ∫ x in P.dom.carrier, P.perturb (s.z t x) * η x) := by
    have e3 := integral_sub i4 (i2.add i3)
    simp only [Pi.add_apply] at e3
    rw [← integral_add i2 i3, ← e3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [srcF]
    ring
  rw [e2]
  linarith

/-! ### Primitives in time -/

section Prim

variable (D : C2Domain d) (T : ℝ)

private theorem ae_left {p : ℝ × E d → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), p y) :
    ∀ᵐ x ∂(volume.restrict D.carrier), ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), p (t, x) := by
  have := Bridge.finite_dom D
  rw [cyl_measure] at h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

private theorem ae_snd {q : E d → Prop} (h : ∀ᵐ x ∂(volume.restrict D.carrier), q x) :
    ∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), q y.2 := by
  rw [cyl_measure]
  exact Measure.quasiMeasurePreserving_snd.ae h

private theorem ae_shift {r : ℝ} (hr : 0 ≤ r) {p : ℝ × E d → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), p y) :
    ∀ᵐ y ∂(volume.restrict (cylinder (T - r) D.carrier)), p (y.1 + r, y.2) ∧ p y := by
  rw [ae_restrict_iff' (D.measurableSet_cylinder T)] at h
  rw [ae_restrict_iff' (D.measurableSet_cylinder _)]
  have h1 : ∀ᵐ y : ℝ × E d, (y.1 + r, y.2) ∈ cylinder T D.carrier → p (y.1 + r, y.2) :=
    ((measurePreserving_add_right (volume : Measure ℝ) r).prod
      (MeasurePreserving.id (volume : Measure (E d)))).quasiMeasurePreserving.ae h
  filter_upwards [h, h1] with y h2 h3 hy
  obtain ⟨⟨h4, h5⟩, h6⟩ := hy
  exact ⟨h3 ⟨⟨by simp only; linarith, by simp only; linarith⟩, h6⟩,
    h2 ⟨⟨h4, by linarith⟩, h6⟩⟩

private theorem ae_eq_of_slices {f g : ℝ × E d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (cylinder T D.carrier)))
    (hg : AEStronglyMeasurable g (volume.restrict (cylinder T D.carrier)))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict D.carrier),
      f (t, x) = g (t, x)) : f =ᵐ[volume.restrict (cylinder T D.carrier)] g := by
  have := Bridge.finite_dom D
  rw [cyl_measure] at hf hg ⊢
  have h1 : hf.mk f =ᵐ[(volume.restrict (Ioo 0 T)).prod (volume.restrict D.carrier)] hg.mk g := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable)).2 ?_
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hg.ae_eq_mk]
      with t h2 h3 h4
    filter_upwards [h2, h3, h4] with x h5 h6 h7
    rw [← h6, ← h7, h5]
  exact hf.ae_eq_mk.trans (h1.trans hg.ae_eq_mk.symm)

variable {D T}

private theorem slice_int {g : ℝ → E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier))) :
    ∀ᵐ x ∂(volume.restrict D.carrier), IntegrableOn (fun s => g s x) (Ioo 0 T) := by
  have := Bridge.finite_dom D
  have := finite_cyl D T
  have h := hg.integrable one_le_two
  rw [cyl_measure] at h
  exact h.prod_left_ae

private theorem prim_meas {g : ℝ → E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier))) :
    AEStronglyMeasurable (fun y : ℝ × E d => ∫ s in Ioc 0 y.1, g s y.2)
      (volume.restrict (cylinder T D.carrier)) := by
  let G := hg.aestronglyMeasurable.mk (Function.uncurry g)
  have hG : StronglyMeasurable G := hg.aestronglyMeasurable.stronglyMeasurable_mk
  let S : Set ((ℝ × E d) × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have h1 : StronglyMeasurable (S.indicator fun p : (ℝ × E d) × ℝ => G (p.2, p.1.2)) :=
    (hG.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS
  refine ⟨_, h1.integral_prod_right' (ν := (volume : Measure ℝ)), ?_⟩
  filter_upwards [ae_snd D T (ae_left D T hg.aestronglyMeasurable.ae_eq_mk),
    ae_restrict_mem (D.measurableSet_cylinder T)] with y h2 h3
  have hsub : Ioc 0 y.1 ⊆ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt h3.1.2⟩
  have h4 : ∀ᵐ s ∂(volume.restrict (Ioc 0 y.1)), g s y.2 = G (s, y.2) :=
    ae_restrict_of_ae_restrict_of_subset hsub h2
  rw [integral_congr_ae h4, ← integral_indicator measurableSet_Ioc]
  rfl

/-- The increments of a primitive in time. -/
private theorem prim_diff {f g : ℝ → E d → ℝ} {f₀ : E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier)))
    (h : ∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)),
      f y.1 y.2 = f₀ y.2 + ∫ s in Ioc 0 y.1, g s y.2) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ y ∂(volume.restrict (cylinder (T - r) D.carrier)),
      IntegrableOn (fun s => g s y.2) (Ioc y.1 (y.1 + r)) ∧
        f (y.1 + r) y.2 - f y.1 y.2 = ∫ s in Ioc y.1 (y.1 + r), g s y.2 := by
  filter_upwards [ae_shift D T hr h, ae_snd D (T - r) (slice_int hg),
    ae_restrict_mem (D.measurableSet_cylinder (T - r))] with y h1 h2 h3
  have h4 : 0 < y.1 := h3.1.1
  have h5 : y.1 + r < T := by have := h3.1.2; linarith
  have i1 : IntegrableOn (fun s => g s y.2) (Ioc y.1 (y.1 + r)) :=
    h2.mono_set fun s hs => ⟨h4.trans hs.1, hs.2.trans_lt h5⟩
  have i2 : IntegrableOn (fun s => g s y.2) (Ioc 0 y.1) :=
    h2.mono_set fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  refine ⟨i1, ?_⟩
  have h6 := h1.1
  rw [h6, h1.2, ← Ioc_union_Ioc_eq_Ioc h4.le (by linarith : y.1 ≤ y.1 + r),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i2 i1]
  ring

private theorem short_mem {g : ℝ → E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier))) {t : ℝ}
    (ht : t < T) : MemLp (fun p : E d × ℝ => g p.2 p.1) 2
      ((volume.restrict D.carrier).prod (volume.restrict (Ioc 0 t))) := by
  have := Bridge.finite_dom D
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht⟩
  have h1 : MemLp (Function.uncurry g) 2
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict D.carrier)) := by
    rw [cyl_measure] at hg
    exact hg.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  exact h1.comp_measurePreserving Measure.measurePreserving_swap

private theorem sq_integral_le {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (h1 : IntegrableOn f (Ioc 0 t))
    (h2 : IntegrableOn (fun s => f s ^ 2) (Ioc 0 t)) :
    (∫ s in Ioc 0 t, f s) ^ 2 ≤ t * ∫ s in Ioc 0 t, f s ^ 2 := by
  set I := ∫ s in Ioc 0 t, f s with hI
  have h3 : 0 ≤ ∫ s in Ioc 0 t, (t * f s - I) ^ 2 := integral_nonneg fun s => sq_nonneg _
  have h4 : ∫ s in Ioc 0 t, (t * f s - I) ^ 2 =
      t ^ 2 * (∫ s in Ioc 0 t, f s ^ 2) - 2 * t * I * I + t * I ^ 2 := by
    have h5 : ∀ s, (t * f s - I) ^ 2 = t ^ 2 * f s ^ 2 - 2 * t * I * f s + I ^ 2 := fun s => by ring
    simp only [h5]
    have h6 : IntegrableOn (fun s => t ^ 2 * f s ^ 2 - 2 * t * I * f s) (Ioc 0 t) :=
      (h2.const_mul _).sub (h1.const_mul _)
    rw [integral_add h6 (integrable_const _),
      integral_sub (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, ← hI]
    simp [ht.le]
  rw [h4] at h3
  have h7 : 0 ≤ t * (t * (∫ s in Ioc 0 t, f s ^ 2) - I ^ 2) := by nlinarith
  have := nonneg_of_mul_nonneg_right h7 ht
  linarith

private theorem prim_memLp {g : ℝ → E d → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier))) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    MemLp (fun x => ∫ s in Ioc 0 t, g s x) 2 (volume.restrict D.carrier) := by
  have := Bridge.finite_dom D
  have h1 := short_mem hg ht.2
  have h2 : AEStronglyMeasurable (fun x => ∫ s in Ioc 0 t, g s x) (volume.restrict D.carrier) :=
    h1.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq h2]
  have h3 := (h1.integrable_sq).integral_prod_left.const_mul t
  refine h3.mono' (h2.pow 2) ?_
  filter_upwards [(h1.integrable one_le_two).prod_right_ae, h1.integrable_sq.prod_right_ae]
    with x h4 h5
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le ht.1 h4 h5

/-- Weak derivatives commute with primitives in time. -/
private theorem prim_weak {u w Du Dw : ℝ → E d → ℝ} {u₀ D₀ : E d → ℝ} {j : Fin d}
    (hu : D.IsTimePrimitive T u₀ w u) (hD : D.IsSliceDeriv T j u Du)
    (hw : D.IsSliceDeriv T j w Dw) (hu₀ : MemLp u₀ 2 (volume.restrict D.carrier))
    (hD₀ : MemLp D₀ 2 (volume.restrict D.carrier)) (h₀ : IsWeakPartialDerivOn D.carrier j u₀ D₀) :
    ∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)),
      Du y.1 y.2 = D₀ y.2 + ∫ s in Ioc 0 y.1, Dw s y.2 := by
  have := Bridge.finite_dom D
  refine ae_eq_of_slices D T (f := Function.uncurry Du) hD.2.1.aestronglyMeasurable
    (AEStronglyMeasurable.add ?_ (prim_meas hw.2.1)) ?_
  · rw [cyl_measure]
    exact hD₀.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  filter_upwards [hD.2.2, (slice_nrm D T hD.2.1).1, ae_restrict_mem measurableSet_Ioo]
    with t h1 h2 ht
  refine weak_unique D.isOpen (f := u t) h2 (hD₀.add (prim_memLp hw.2.1 ht)) h1 fun φ hφ => ?_
  have hφ2 : MemLp φ 2 (volume.restrict D.carrier) :=
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict _
  have hφD : MemLp (partialDeriv j φ) 2 (volume.restrict D.carrier) :=
    (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)).restrict _
  have key {g : ℝ → E d → ℝ} {ψ : E d → ℝ}
      (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder T D.carrier)))
      (hψ : MemLp ψ 2 (volume.restrict D.carrier)) :
      ∫ x in D.carrier, (∫ s in Ioc 0 t, g s x) * ψ x =
        ∫ s in Ioc 0 t, ∫ x in D.carrier, g s x * ψ x := by
    simp only [← integral_mul_const]
    exact integral_integral_swap ((short_mem hg ht.2).integrable_mul (hψ.comp_fst _))
  have e1 : ∫ x in D.carrier, u t x * partialDeriv j φ x =
      (∫ x in D.carrier, u₀ x * partialDeriv j φ x) +
        ∫ x in D.carrier, (∫ s in Ioc 0 t, w s x) * partialDeriv j φ x := by
    have i1 : Integrable (fun x => u₀ x * partialDeriv j φ x) (volume.restrict D.carrier) :=
      hu₀.integrable_mul hφD
    have i2 : Integrable (fun x => (∫ s in Ioc 0 t, w s x) * partialDeriv j φ x)
      (volume.restrict D.carrier) := (prim_memLp hw.1 ht).integrable_mul hφD
    rw [← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [hu.2 t ⟨ht.1.le, ht.2.le⟩] with x hx
    rw [hx, add_mul]
  have e2 : ∫ x in D.carrier, (D₀ + fun x => ∫ s in Ioc 0 t, Dw s x) x * φ x =
      (∫ x in D.carrier, D₀ x * φ x) +
        ∫ x in D.carrier, (∫ s in Ioc 0 t, Dw s x) * φ x := by
    have i1 : Integrable (fun x => D₀ x * φ x) (volume.restrict D.carrier) :=
      hD₀.integrable_mul hφ2
    have i2 : Integrable (fun x => (∫ s in Ioc 0 t, Dw s x) * φ x)
      (volume.restrict D.carrier) := (prim_memLp hw.2.1 ht).integrable_mul hφ2
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, add_mul]
  have e3 : ∫ s in Ioc 0 t, ∫ x in D.carrier, w s x * partialDeriv j φ x =
      -∫ s in Ioc 0 t, ∫ x in D.carrier, Dw s x * φ x := by
    rw [← integral_neg]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hw.2.2] with s h4 hs
    exact h4 ⟨hs.1, hs.2.trans_lt ht.2⟩ φ hφ
  rw [e1, h₀ φ hφ, key hw.1 hφD, e3]
  refine Eq.trans ?_ (congrArg Neg.neg e2).symm
  rw [key hw.2.1 hφ2]
  ring

end Prim

private theorem strain_diff (Du : Fin d → Fin d → ℝ → E d → ℝ) (t t' : ℝ) (x : E d) :
    ‖strain Du t' x - strain Du t x‖ ≤ ∑ i, ∑ j, |Du i j t' x - Du i j t x| := by
  have h0 i j : |Du i j t' x - Du i j t x| ≤ ∑ i, ∑ j, |Du i j t' x - Du i j t x| :=
    (Finset.single_le_sum (f := fun j => |Du i j t' x - Du i j t x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |Du i j t' x - Du i j t x|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hS : 0 ≤ ∑ i, ∑ j, |Du i j t' x - Du i j t x| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg hS).2 fun i => (pi_norm_le_iff_of_nonneg hS).2 fun j => ?_
  have h1 := h0 i j
  have h2 := h0 j i
  rw [abs_le] at h1 h2
  change |(Du i j t' x + Du j i t' x) / 2 - (Du i j t x + Du j i t x) / 2| ≤ _
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ZSrc

/-- The damage solves a Neumann problem with a bounded source. -/
private theorem z_source₀ (P : Model d) (hP : P.Hypotheses) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₂ < 1)
    :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.IsWeakSolution χ s →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
        r₁ ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ r₂) →
      ∃ F : ℝ → E d → ℝ, IsParab P.dom P.T P.z₀ s.z s.zt s.Dz F ∧
        ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), |F y.1 y.2| ≤ C := by
  obtain ⟨C, hC, h⟩ := ZSrc.base P hP h₁ h₂
  exact ⟨C, hC, fun χ s hs hz => ⟨_, h χ s hs hz⟩⟩

/-- Time increments of the source of the damage equation. -/
private theorem z_source (P : Model d) (hP : P.Hypotheses) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₂ < 1)
    (K : ℝ) : ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
    ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d), P.IsWeakSolution χ s →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)),
        r₁ ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ r₂) →
      P.dom.l2Q P.T s.φt ≤ ENNReal.ofReal K →
      (∀ i j, P.dom.l2Q P.T (s.Dw i j) ≤ ENNReal.ofReal K) →
      ∃ F b : ℝ → E d → ℝ, IsParab P.dom P.T P.z₀ s.z s.zt s.Dz F ∧
        (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), |F y.1 y.2| ≤ C) ∧
        MemLp (Function.uncurry b) 2 (volume.restrict (cylinder P.T P.dom.carrier)) ∧
        P.dom.l2Q P.T b ≤ ENNReal.ofReal C ∧
        ∀ h ∈ Ioo 0 P.T, ∀ᵐ y ∂(volume.restrict (cylinder (P.T - h) P.dom.carrier)),
          |F (y.1 + h) y.2 - F y.1 y.2| ≤ (∫ s in Ioc y.1 (y.1 + h), b s y.2) +
            L * |s.z (y.1 + h) y.2 - s.z y.1 y.2| := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  obtain ⟨C₀, hC₀, hbase⟩ := ZSrc.base P hP h₁ h₂
  obtain ⟨Kβ, hβ⟩ := ZSrc.beta_lip P hP h₁ h₂
  obtain ⟨Kπ, hπ⟩ := hP.perturb_lipschitz
  obtain ⟨CΨ, hCΨ, hΨ⟩ := hP.Ψ_lipschitz
  obtain ⟨ι₀, ιt, hι₀, hιt, hι⟩ := hP.ι_H1
  choose hu₀ hu₀0 using hP.u₀_mem
  choose hu₀L D₀ D2₀ hD₀ hD2₀ using hu₀
  let Q : Measure (ℝ × E d) := volume.restrict (cylinder P.T P.dom.carrier)
  let N : ℝ := (eLpNorm (Function.uncurry ιt) 2 Q).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  let A : ℝ := N + CΨ * (|K| + ∑ _i : Fin d, ∑ _j : Fin d, |K|)
  have hA : 0 ≤ A := by positivity
  refine ⟨C₀ + A, Kβ + Kπ, by positivity, by positivity, fun χ s hs hz hφt hDw => ?_⟩
  obtain ⟨hF, hFb⟩ := hbase χ s hs hz
  have mφ : MemLp (fun y : ℝ × E d => |s.φt y.1 y.2|) 2 Q := hs.φ_time.1.abs
  have mw i j : MemLp (fun y : ℝ × E d => |s.Dw i j y.1 y.2|) 2 Q := (hs.w_grad i j).2.1.abs
  have mι : MemLp (fun y : ℝ × E d => |ιt y.1 y.2|) 2 Q := hιt.abs
  have mwi i : MemLp (fun y : ℝ × E d => ∑ j, |s.Dw i j y.1 y.2|) 2 Q :=
    memLp_finsetSum _ fun j _ => mw i j
  have mww : MemLp (fun y : ℝ × E d => ∑ i, ∑ j, |s.Dw i j y.1 y.2|) 2 Q :=
    memLp_finsetSum _ fun i _ => mwi i
  have mS : MemLp (fun y : ℝ × E d => CΨ * (|s.φt y.1 y.2| + ∑ i, ∑ j, |s.Dw i j y.1 y.2|)) 2 Q :=
    (mφ.add mww).const_mul CΨ
  refine ⟨_, fun t x => |ιt t x| + CΨ * (|s.φt t x| + ∑ i, ∑ j, |s.Dw i j t x|), hF, ?_,
    mι.add mS, ?_, fun h hh => ?_⟩
  · filter_upwards [hFb] with y hy
    linarith
  · have habs {f : ℝ × E d → ℝ} (hf : MemLp f 2 Q) {c : ℝ}
        (h : eLpNorm f 2 Q ≤ ENNReal.ofReal c) :
        eLpNorm (fun y => |f y|) 2 Q ≤ ENNReal.ofReal |c| := by
      have e : eLpNorm (fun y => |f y|) 2 Q = eLpNorm f 2 Q :=
        eLpNorm_norm f hf.aestronglyMeasurable
      rw [e]
      exact h.trans (ENNReal.ofReal_le_ofReal (le_abs_self c))
    have b1 : eLpNorm (fun y : ℝ × E d => |ιt y.1 y.2|) 2 Q ≤ ENNReal.ofReal N := by
      have e : eLpNorm (fun y : ℝ × E d => |ιt y.1 y.2|) 2 Q =
          eLpNorm (Function.uncurry ιt) 2 Q := eLpNorm_norm _ hιt.aestronglyMeasurable
      rw [e, ENNReal.ofReal_toReal hιt.eLpNorm_ne_top]
    have b2 : eLpNorm (fun y : ℝ × E d => |s.φt y.1 y.2|) 2 Q ≤ ENNReal.ofReal |K| :=
      habs hs.φ_time.1 hφt
    have b3 i j : eLpNorm (fun y : ℝ × E d => |s.Dw i j y.1 y.2|) 2 Q ≤ ENNReal.ofReal |K| :=
      habs (hs.w_grad i j).2.1 (hDw i j)
    have b4 i : eLpNorm (fun y : ℝ × E d => ∑ j, |s.Dw i j y.1 y.2|) 2 Q ≤
        ENNReal.ofReal (∑ _j : Fin d, |K|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      have := eLpNorm_sum_le (s := Finset.univ) (f := fun j (y : ℝ × E d) => |s.Dw i j y.1 y.2|)
        (μ := Q) (p := 2) (by norm_num)
      refine le_trans (le_of_eq ?_) (this.trans (Finset.sum_le_sum fun j _ => b3 i j))
      congr 1
      ext y
      simp
    have b5 : eLpNorm (fun y : ℝ × E d => ∑ i, ∑ j, |s.Dw i j y.1 y.2|) 2 Q ≤
        ENNReal.ofReal (∑ _i : Fin d, ∑ _j : Fin d, |K|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _]
      have := eLpNorm_sum_le (s := Finset.univ)
        (f := fun i (y : ℝ × E d) => ∑ j, |s.Dw i j y.1 y.2|) (μ := Q) (p := 2) (by norm_num)
      refine le_trans (le_of_eq ?_) (this.trans (Finset.sum_le_sum fun i _ => b4 i))
      congr 1
      ext y
      simp
    have b6 : eLpNorm (fun y : ℝ × E d =>
        CΨ * (|s.φt y.1 y.2| + ∑ i, ∑ j, |s.Dw i j y.1 y.2|)) 2 Q ≤
        ENNReal.ofReal (CΨ * (|K| + ∑ _i : Fin d, ∑ _j : Fin d, |K|)) := by
      have e : eLpNorm (fun y : ℝ × E d =>
          CΨ * (|s.φt y.1 y.2| + ∑ i, ∑ j, |s.Dw i j y.1 y.2|)) 2 Q =
          ENNReal.ofReal CΨ * eLpNorm (fun y : ℝ × E d =>
            |s.φt y.1 y.2| + ∑ i, ∑ j, |s.Dw i j y.1 y.2|) 2 Q := by
        have := eLpNorm_const_smul CΨ (fun y : ℝ × E d =>
          |s.φt y.1 y.2| + ∑ i, ∑ j, |s.Dw i j y.1 y.2|) 2 Q
        rw [Real.eNorm_of_nonneg hCΨ.le] at this
        exact this
      rw [e, ENNReal.ofReal_mul hCΨ.le, ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
      gcongr
      exact (eLpNorm_add_le (by norm_num)).trans (add_le_add b2 b5)
    have b7 : eLpNorm (fun y : ℝ × E d => |ιt y.1 y.2| +
        CΨ * (|s.φt y.1 y.2| + ∑ i, ∑ j, |s.Dw i j y.1 y.2|)) 2 Q ≤ ENNReal.ofReal A := by
      rw [ENNReal.ofReal_add hN (by positivity)]
      exact (eLpNorm_add_le (by norm_num)).trans (add_le_add b1 b6)
    exact b7.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · have pι := ZSrc.prim_diff hιt hι hh.1.le
    have hφ : ∀ᵐ y ∂Q, s.φ y.1 y.2 = P.φ₀ y.2 + ∫ r in Ioc 0 y.1, s.φt r y.2 := by
      refine ZSrc.ae_eq_of_slices P.dom P.T (f := Function.uncurry s.φ)
        (hs.φ_grad ⟨0, hd⟩).1.aestronglyMeasurable
        (AEStronglyMeasurable.add ?_ (ZSrc.prim_meas hs.φ_time.1)) ?_
      · have := Bridge.finite_dom P.dom
        rw [cyl_measure]
        exact hP.φ₀_mem.1.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hs.φ_time.2 t ⟨ht.1.le, ht.2.le⟩
    have pφ := ZSrc.prim_diff hs.φ_time.1 hφ hh.1.le
    have pw : ∀ᵐ y ∂(volume.restrict (cylinder (P.T - h) P.dom.carrier)), ∀ i j,
        IntegrableOn (fun r => s.Dw i j r y.2) (Ioc y.1 (y.1 + h)) ∧
          s.Du i j (y.1 + h) y.2 - s.Du i j y.1 y.2 =
            ∫ r in Ioc y.1 (y.1 + h), s.Dw i j r y.2 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => ZSrc.prim_diff (hs.w_grad i j).2.1
        (ZSrc.prim_weak (hs.u_time i) (hs.u_grad i j) (hs.w_grad i j) (hu₀L i) (hD₀ i j).1
          (hD₀ i j).2) hh.1.le
    filter_upwards [pι, pφ, pw, ZSrc.ae_shift P.dom P.T hh.1.le hz,
      ae_restrict_mem (P.dom.measurableSet_cylinder (P.T - h))] with y q1 q2 q3 q4 q5
    have habs {f : ℝ → ℝ} : |∫ r in Ioc y.1 (y.1 + h), f r| ≤ ∫ r in Ioc y.1 (y.1 + h), |f r| :=
      abs_integral_le_integral_abs
    have iw i : IntegrableOn (fun r => ∑ j, |s.Dw i j r y.2|) (Ioc y.1 (y.1 + h)) :=
      integrable_finsetSum _ fun j _ => (q3 i j).1.abs
    have iww : IntegrableOn (fun r => ∑ i, ∑ j, |s.Dw i j r y.2|) (Ioc y.1 (y.1 + h)) :=
      integrable_finsetSum _ fun i _ => iw i
    have iS : IntegrableOn (fun r => CΨ * (|s.φt r y.2| + ∑ i, ∑ j, |s.Dw i j r y.2|))
        (Ioc y.1 (y.1 + h)) := (q2.1.abs.add iww).const_mul CΨ
    have e1 : ∫ r in Ioc y.1 (y.1 + h), (|ιt r y.2| +
        CΨ * (|s.φt r y.2| + ∑ i, ∑ j, |s.Dw i j r y.2|)) =
        (∫ r in Ioc y.1 (y.1 + h), |ιt r y.2|) + CΨ * ((∫ r in Ioc y.1 (y.1 + h), |s.φt r y.2|) +
          ∑ i, ∑ j, ∫ r in Ioc y.1 (y.1 + h), |s.Dw i j r y.2|) := by
      rw [integral_add q1.1.abs iS, integral_const_mul, integral_add q2.1.abs iww,
        integral_finsetSum _ fun i _ => iw i]
      simp only [integral_finsetSum _ fun j _ => (q3 _ j).1.abs]
    have c1 : |P.ι (y.1 + h) y.2 - P.ι y.1 y.2| ≤ ∫ r in Ioc y.1 (y.1 + h), |ιt r y.2| := by
      rw [q1.2]; exact habs
    have c2 : |s.φ (y.1 + h) y.2 - s.φ y.1 y.2| ≤ ∫ r in Ioc y.1 (y.1 + h), |s.φt r y.2| := by
      rw [q2.2]; exact habs
    have c3 : ‖strain s.Du (y.1 + h) y.2 - strain s.Du y.1 y.2‖ ≤
        ∑ i, ∑ j, ∫ r in Ioc y.1 (y.1 + h), |s.Dw i j r y.2| := by
      refine (ZSrc.strain_diff s.Du y.1 (y.1 + h) y.2).trans
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
      rw [(q3 i j).2]; exact habs
    have c4 := (hΨ y.2 q5.2 (s.φ (y.1 + h) y.2) (s.φ y.1 y.2) (strain s.Du (y.1 + h) y.2)
      (strain s.Du y.1 y.2)).trans (mul_le_mul_of_nonneg_left (add_le_add c2 c3) hCΨ.le)
    have c5 := hβ.dist_le_mul _ q4.1 _ q4.2
    have c6 := hπ.dist_le_mul (s.z (y.1 + h) y.2) (s.z y.1 y.2)
    simp only [Real.dist_eq] at c5 c6
    rw [e1]
    simp only [ZSrc.srcF]
    rw [abs_le] at c1 c4 c5 c6 ⊢
    constructor <;> nlinarith [c1.1, c1.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Main
variable {d : ℕ}

private theorem ae_isH1 (D : C2Domain d) {T : ℝ} {f : ℝ → E d → ℝ} {Df : Fin d → ℝ → E d → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier)))
    (h : ∀ i, D.IsSliceDeriv T i f (Df i)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsH1 D.carrier (f t) (fun i => Df i t) := by
  have h1 := (slice_nrm D T hf).1
  have h2 := ae_all_iff.2 fun i => (slice_nrm D T (h i).2.1).1
  have h3 := ae_all_iff.2 fun i => (h i).2.2
  filter_upwards [h1, h2, h3] with t a b c
  exact ⟨a, fun i => ⟨b i, c i⟩⟩

/-- A pointwise bound gives a bound of the slice norms. -/
private theorem linfty_of_bound (D : C2Domain d) (T : ℝ) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → E d → ℝ, MemLp (Function.uncurry f) 2 (volume.restrict (cylinder T D.carrier)) →
      (∀ᵐ y ∂(volume.restrict (cylinder T D.carrier)), |f y.1 y.2| ≤ K) →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (f t) ≤ C := by
  refine ⟨((volume.restrict D.carrier) univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal K).toReal,
    ENNReal.toReal_nonneg, fun f hfm hf => ?_⟩
  have hs := (slice_nrm D T hfm).1
  have hfin : (volume.restrict D.carrier) univ < ⊤ := by
    simpa using D.isBounded.measure_lt_top
  rw [cyl_measure] at hf
  filter_upwards [Measure.ae_ae_of_ae_prod hf, hs] with t ht hm
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    hfin.ne) ENNReal.ofReal_ne_top) ?_
  exact eLpNorm_le_of_ae_bound hm.aestronglyMeasurable (by simpa using ht)

private theorem int_mul {μ : Measure (E d)} {f g : E d → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

private theorem test_memLp {U Ω : Set (E d)} {η : E d → ℝ} (hη : IsTestFunctionOn U η) :
    MemLp η 2 (volume.restrict Ω) ∧ ∀ i, MemLp (partialDeriv i η) 2 (volume.restrict Ω) :=
  ⟨(hη.1.continuous.memLp_of_hasCompactSupport hη.2.1).restrict _, fun _ =>
    (((hη.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hη.2.1.fderiv_apply ℝ _)).restrict _⟩

/-- The equation at a fixed time as a Neumann problem. -/
private theorem slice_neumann (D : C2Domain d) {T : ℝ} {f₀ : E d → ℝ} {f ft : ℝ → E d → ℝ}
    {Df : Fin d → ℝ → E d → ℝ} {F : ℝ → E d → ℝ} (h : IsParab D T f₀ f ft Df F) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ η, IsTestFunctionOn univ η →
      ∫ x in D.carrier, ∑ i, Df i t x * partialDeriv i η x =
        ∫ x in D.carrier, (F t x - ft t x) * η x := by
  have h1 := (slice_nrm D T h.time.1).1
  have h2 := (slice_nrm D T h.rhs).1
  have h3 := ae_all_iff.2 fun i => (slice_nrm D T (h.grad i).2.1).1
  filter_upwards [h.eq, h1, h2, h3] with t e a b c η hη
  obtain ⟨hη2, hηD⟩ := test_memLp (Ω := D.carrier) hη
  have e1 := e η hη
  rw [integral_add (int_mul a hη2)
    (integrable_finsetSum _ fun i _ => int_mul (c i) (hηD i))] at e1
  simp only [sub_mul]
  rw [integral_sub (int_mul b hη2) (int_mul a hη2)]
  linarith

private theorem isH1_sub {Ω : Set (E d)} {f g : E d → ℝ} {Df Dg : Fin d → E d → ℝ}
    (hf : IsH1 Ω f Df) (hg : IsH1 Ω g Dg) :
    IsH1 Ω (fun x => f x - g x) (fun i x => Df i x - Dg i x) := by
  refine ⟨hf.1.sub hg.1, fun i => ⟨(hf.2 i).1.sub (hg.2 i).1, fun φ hφ => ?_⟩⟩
  obtain ⟨hφ2, hφD⟩ := test_memLp (Ω := Ω) hφ
  simp only [sub_mul]
  rw [integral_sub (int_mul hf.1 (hφD i)) (int_mul hg.1 (hφD i)),
    integral_sub (int_mul (hf.2 i).1 hφ2) (int_mul (hg.2 i).1 hφ2),
    (hf.2 i).2 φ hφ, (hg.2 i).2 φ hφ]
  ring

private theorem nrm_sub_le {Ω : Set (E d)} {f g : E d → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    nrm Ω (fun x => f x - g x) ≤ nrm Ω f + nrm Ω g := by
  rw [nrm, nrm, nrm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (by norm_num))

private theorem tendsto_pairing {Ω : Set (E d)} {η : ℕ → E d → ℝ} {f v : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω))
    (hη : ∀ n, MemLp (η n) 2 (volume.restrict Ω))
    (h : Tendsto (fun n => eLpNorm (η n - v) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, f x * η n x) atTop (𝓝 (∫ x in Ω, f x * v x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => nrm Ω f * nrm Ω (η n - v)) atTop (𝓝 0) := by
    simpa [nrm] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul (nrm Ω f)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  rw [← integral_sub (int_mul hf (hη n)) (int_mul hf hv), Real.norm_eq_abs]
  simpa [mul_sub] using abs_integral_mul_le hf ((hη n).sub hv)

/-- Testing the equation at a fixed time with the solution bounds the gradient. -/
private theorem slice_grad (D : C2Domain d) (hd : 0 < d) {v g : E d → ℝ} {Dv : Fin d → E d → ℝ}
    (hv : IsH1 D.carrier v Dv) (hg : MemLp g 2 (volume.restrict D.carrier))
    (h : ∀ η, IsTestFunctionOn univ η → ∫ x in D.carrier, ∑ i, Dv i x * partialDeriv i η x =
      ∫ x in D.carrier, g x * η x) (i : Fin d) :
    nrm D.carrier (Dv i) ≤ nrm D.carrier g + nrm D.carrier v := by
  obtain ⟨η, hη, h0, h1⟩ := density D hd hv
  have l1 := tendsto_pairing hg hv.1 (fun n => (test_memLp (hη n)).1) h0
  have l2 := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_pairing (hv.2 j).1 (hv.2 j).1 (fun n => (test_memLp (hη n)).2 j) (h1 j)
  have e : ∑ j, ∫ x in D.carrier, Dv j x * Dv j x = ∫ x in D.carrier, g x * v x := by
    refine tendsto_nhds_unique l2 (l1.congr fun n => ?_)
    rw [← h _ (hη n), integral_finsetSum _ fun j _ =>
      int_mul (hv.2 j).1 ((test_memLp (hη n)).2 j)]
  have e2 : nrm D.carrier (Dv i) ^ 2 ≤ nrm D.carrier g * nrm D.carrier v := by
    calc nrm D.carrier (Dv i) ^ 2 ≤ ∑ j, nrm D.carrier (Dv j) ^ 2 :=
          Finset.single_le_sum (f := fun j => nrm D.carrier (Dv j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ = ∑ j, ∫ x in D.carrier, Dv j x * Dv j x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [nrm_sq (hv.2 j).1]
          simp only [pow_two]
      _ ≤ _ := by rw [e]; exact (le_abs_self _).trans (abs_integral_mul_le hg hv.1)
  have a := Half.nrm_nonneg D.carrier g
  have b := Half.nrm_nonneg D.carrier v
  have c := Half.nrm_nonneg D.carrier (Dv i)
  nlinarith [mul_nonneg a b]

/-- `L²(0, T)` norm of an affine combination of slice norms. -/
private theorem affine_bound {T c c₀ K : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀)
    (hK : 0 ≤ K) (a : Fin d → ℝ → ℝ) (ha : ∀ i, MemLp (a i) 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ i, eLpNorm (a i) 2 (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal K) :
    MemLp (fun t => c * (c₀ + ∑ i, a i t)) 2 (volume.restrict (Ioo 0 T)) ∧
      eLpNorm (fun t => c * (c₀ + ∑ i, a i t)) 2 (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (c * (√T * c₀ + d * K)) := by
  have h0 : MemLp (fun _ : ℝ => c₀) 2 (volume.restrict (Ioo 0 T)) := memLp_const _
  have h1 : MemLp (fun t => ∑ i, a i t) 2 (volume.restrict (Ioo 0 T)) :=
    memLp_finsetSum _ fun i _ => ha i
  refine ⟨(h0.add h1).const_mul c, ?_⟩
  have e0 : eLpNorm (fun _ : ℝ => c₀) 2 (volume.restrict (Ioo 0 T)) =
      ENNReal.ofReal (√T * c₀) := by
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    rw [Real.eNorm_eq_ofReal hc₀, mul_comm, Real.sqrt_eq_rpow,
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hT (by norm_num)]
    norm_num
  have e1 : eLpNorm (fun t => ∑ i, a i t) 2 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (d * K) := by
    have h2 : (fun t => ∑ i, a i t) = ∑ i, a i := by ext t; simp
    rw [h2]
    refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have e2 : (fun t => c * (c₀ + ∑ i, a i t)) =
      c • ((fun _ : ℝ => c₀) + fun t => ∑ i, a i t) := by
    ext t; simp
  rw [e2, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc, ENNReal.ofReal_mul hc]
  gcongr
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), e0]
  gcongr

/-- Regularity of a bounded solution of the parabolic Neumann problem at almost every time. -/
private theorem slice_H2 (D : C2Domain d) (hd : 0 < d) (T Mt Bf B₀ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f₀ : E d → ℝ) (f ft : ℝ → E d → ℝ) (Df : Fin d → ℝ → E d → ℝ)
      (F : ℝ → E d → ℝ) (D2f : Fin d → Fin d → ℝ → E d → ℝ), IsParab D T f₀ f ft Df F →
      (∀ i j, D.IsSliceDeriv T j (Df i) (D2f i j)) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (ft t) ≤ Mt) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (F t) ≤ B₀) →
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), nrm D.carrier (f t) ≤ Bf) →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i, nrm D.carrier (Df i t) ≤ A ∧
        ∀ j, nrm D.carrier (D2f i j t) ≤ A := by
  obtain ⟨C, hC, hN⟩ := neumann_H2 D hd
  refine ⟨max (|B₀| + |Mt| + |Bf|) (C * (|B₀| + |Mt| + |Bf| + d * (|B₀| + |Mt| + |Bf|))),
    le_max_of_le_left (by positivity), fun f₀ f ft Df F D2f h h2 b1 b2 b3 => ?_⟩
  have m1 := ae_isH1 D (h.grad ⟨0, hd⟩).1 h.grad
  have m2 := ae_all_iff.2 fun i => ae_isH1 D (h2 i ⟨0, hd⟩).1 (h2 i)
  filter_upwards [m1, m2, slice_neumann D h, (slice_nrm D T h.time.1).1, (slice_nrm D T h.rhs).1,
    b1, b2, b3] with t a1 a2 e c1 c2 d1 d2 d3
  have hg : MemLp (fun x => F t x - ft t x) 2 (volume.restrict D.carrier) := c2.sub c1
  have hgn : nrm D.carrier (fun x => F t x - ft t x) ≤ |B₀| + |Mt| :=
    (nrm_sub_le c2 c1).trans (add_le_add (d2.trans (le_abs_self _)) (d1.trans (le_abs_self _)))
  have hv : nrm D.carrier (f t) ≤ |Bf| := d3.trans (le_abs_self _)
  have hD i : nrm D.carrier (Df i t) ≤ |B₀| + |Mt| + |Bf| :=
    (slice_grad D hd a1 hg e i).trans (add_le_add hgn hv)
  refine fun i => ⟨le_max_of_le_left (hD i), fun j => le_max_of_le_right ?_⟩
  refine (hN _ _ _ _ a1 a2 hg e i j).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine add_le_add (add_le_add hgn hv) ((Finset.sum_le_sum fun i _ => hD i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Main

namespace Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates
variable {d : ℕ}
open Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.Main

/-- The energy bound, uniform over a bounded set of controls. -/
private theorem energy_main (P : Model d) (hP : P.Hypotheses) (hρ3 : ContDiff ℝ 3 P.dom.ρ) (R : ℝ) :
    ∃ C : ℝ, ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d),
      P.ControlBound R χ →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ χ.2 y.1 y.2) →
      P.IsWeakSolution χ s →
        P.EnergyBound C s ∧
          ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), s.σ y.1 y.2 ≤ C := by
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  have hT := hP.T_pos
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨Cσ, hCσ, hσ⟩ := sigma_bounds P hP R
  obtain ⟨Cψ, hCψ, hψ⟩ := sigma_dt P hP R Cσ
  obtain ⟨CF, hCF, hF⟩ := phi_source P hP R
  obtain ⟨Mφ, hMφ, hφ0⟩ := parab_energy P.dom hT hP.φ₀_mem.1 CF
  obtain ⟨r₁, r₂, hr₁, -, hr₂, hsep⟩ :=
    WantedExt.Biology.CancerGenomics.LactateDamageControlWanted.weakSolution_damage_separation
      P hP R
  obtain ⟨CZ, hCZ, hZ⟩ := z_source₀ P hP hr₁ hr₂
  obtain ⟨Mz, hMz, hz0⟩ := parab_energy P.dom hT hP.z₀_mem.1 CZ
  obtain ⟨CU, hCU, hU⟩ := source_grad P hP R (Cσ + Mφ + Mz)
  obtain ⟨MB, hMB, hB⟩ := parab_B P.dom hT hP.φ₀_mem CF CU
  obtain ⟨CE, hCE, hE⟩ := elasticity_H1 P hP
  have hsT : 0 ≤ √P.T := Real.sqrt_nonneg _
  obtain ⟨CY, L, hCY, hL, hY⟩ := z_source P hP hr₁ hr₂ (√P.T * MB + √P.T * CE)
  obtain ⟨MA, hMA, hA⟩ := parab_A P.dom hT hP.z₀_mem CY CY L
  obtain ⟨BF, hBF, hbF⟩ := linfty_of_bound P.dom P.T CF
  obtain ⟨BY, hBY, hbY⟩ := linfty_of_bound P.dom P.T CY
  obtain ⟨Bφ, hBφ, hbφ⟩ := linfty_of_bound P.dom P.T P.N
  obtain ⟨Bz, hBz, hbz⟩ := linfty_of_bound P.dom P.T 1
  obtain ⟨Bσ, hBσ, hbσ⟩ := linfty_of_bound P.dom P.T Cσ
  obtain ⟨Aφ, hAφ, hHφ⟩ := slice_H2 P.dom hd P.T MB Bφ BF
  obtain ⟨Az, hAz, hHz⟩ := slice_H2 P.dom hd P.T MA Bz BY
  obtain ⟨C3, hC3, hH3⟩ := neumann_H3 P.dom hd hρ3
  obtain ⟨CH, hCH, hH⟩ := elasticity_H2 P hP (Aφ + Az)
  let c₀ : ℝ := (BF + MB) + Bφ + d * Aφ + d * (d * Aφ)
  have hc₀ : 0 ≤ c₀ := by positivity
  let CT : ℝ := C3 * (√P.T * c₀ + d * (CU + MB))
  have hCT : 0 ≤ CT := by positivity
  let S₀ : ℝ := Cσ + Cψ + Mφ + Mz + MB + CE + MA + Bφ + Bz + Bσ + Aφ + Az + CH + CT
  have hS₀ : 0 ≤ S₀ := by positivity
  let C : ℝ := (1 + √P.T) * S₀
  have hC1 : S₀ ≤ C := le_mul_of_one_le_left hS₀ (by linarith)
  have up {c : ℝ} (hc : c ≤ S₀) : ENNReal.ofReal c ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (hc.trans hC1)
  have upT {c : ℝ} (hc : c ≤ S₀) : ENNReal.ofReal (√P.T * c) ≤ ENNReal.ofReal C := by
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hc hsT).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hS₀
  refine ⟨C, fun χ s hχ hχ₂ hs => ?_⟩
  -- lactate
  obtain ⟨sσ, sDσ⟩ := hσ χ s hχ hχ₂ hs
  have mσ := (hs.σ_grad i₀).1
  have mφ := (hs.φ_grad i₀).1
  have mz := (hs.z_grad i₀).1
  obtain ⟨Mσ, hMσ⟩ := hs.σ_bounds
  have lσ := hbσ s.σ mσ (by
    filter_upwards [sσ, hMσ] with y a b
    rw [abs_of_nonneg b.1]; exact a)
  have lφ := hbφ s.φ mφ (by
    filter_upwards [hs.φ_bounds] with y a
    rw [abs_of_nonneg a.1]; exact a.2)
  have lz := hbz s.z mz (by
    filter_upwards [hs.z_bounds] with y a
    rw [abs_of_nonneg a.1.le]; exact a.2.le)
  -- tumour density
  obtain ⟨pφ, bφ⟩ := hF χ s hχ hs
  have eDφ := hφ0 _ _ _ _ pφ bφ
  have hzs := hsep χ s hχ hs
  obtain ⟨F₀, pz₀, bz₀⟩ := hZ χ s hs hzs
  have eDz := hz0 _ _ _ _ pz₀ bz₀
  obtain ⟨DU, hDU, bDU⟩ := hU χ s hχ hs (sσ.mono fun y a => a.trans (by linarith)) fun i =>
    ⟨(eDφ i).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (sDσ i).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (eDz i).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  obtain ⟨lφt, Dφt, hDφt, bDφt⟩ := hB _ _ _ _ _ pφ bφ hDU bDU
  have mφt := hs.φ_time.1
  have mzt := hs.z_time.1
  have qφt := l2Q_le_of_linftyL2 P.dom P.T mφt hMB lφt
  have sφt := (linftyL2_le_iff P.dom P.T mφt hMB).1 lφt
  have sFφ := hbF _ pφ.rhs bφ
  have sHφ := hHφ _ _ _ _ _ _ pφ hs.φ_hess sφt sFφ lφ
  -- displacement in `H¹`
  have sE := hE χ s hs
  have qDw i j : P.dom.l2Q P.T (s.Dw i j) ≤ ENNReal.ofReal (√P.T * CE) :=
    l2Q_le_of_linftyL2 P.dom P.T (hs.w_grad i j).2.1 hCE
      ((linftyL2_le_iff P.dom P.T (hs.w_grad i j).2.1 hCE).2
        (sE.mono fun t a => ((a i).2.2 j).2))
  -- damage
  have hsTM : 0 ≤ √P.T * MB := by positivity
  have hsTE : 0 ≤ √P.T * CE := by positivity
  obtain ⟨F, b, pz, bz, mb, bb, hdiff⟩ := hY χ s hs hzs
    (qφt.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    fun i j => (qDw i j).trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨lzt, Dzt, hDzt, bDzt⟩ := hA _ _ _ _ _ pz bz mb bb hdiff
  have szt := (linftyL2_le_iff P.dom P.T mzt hMA).1 lzt
  have sHz := hHz _ _ _ _ _ _ pz hs.z_hess szt (hbY _ pz.rhs bz) lz
  -- displacement in `H²`
  have sH := hH χ s hs (by
    filter_upwards [sHφ, sHz] with t a b i
    exact ⟨(a i).1.trans (by linarith), (b i).1.trans (by linarith), fun j =>
      ⟨((a i).2 j).trans (by linarith), ((b i).2 j).trans (by linarith)⟩⟩)
  have hm : MemLp (fun _ : ℝ => CH) 2 (volume.restrict (Ioo 0 P.T)) := memLp_const _
  have exu i j k := lift_deriv P.dom P.T (hs.u_grad i j).2.1 k hm (by
    filter_upwards [sH] with t a
    obtain ⟨D2u, D2w, h1, h2, h3⟩ := a i j
    exact ⟨D2u k, (h1.2 k).1, (h1.2 k).2, (h3 k).1⟩)
  have exw i j k := lift_deriv P.dom P.T (hs.w_grad i j).2.1 k hm (by
    filter_upwards [sH] with t a
    obtain ⟨D2u, D2w, h1, h2, h3⟩ := a i j
    exact ⟨D2w k, (h2.2 k).1, (h2.2 k).2, (h3 k).2⟩)
  choose D2u hD2u bD2u using exu
  choose D2w hD2w bD2w using exw
  -- third derivatives of the density
  obtain ⟨mm, bm⟩ := affine_bound (d := d) hT.le hC3 hc₀ (add_nonneg hCU hMB)
    (fun i t => nrm P.dom.carrier (DU i t) + nrm P.dom.carrier (Dφt i t))
    (fun i => (slice_nrm P.dom P.T (hDU i).2.1).2.1.add
      (slice_nrm P.dom P.T (hDφt i).2.1).2.1) (fun i => by
      refine (eLpNorm_add_le (by norm_num)).trans ?_
      rw [ENNReal.ofReal_add hCU hMB, (slice_nrm P.dom P.T (hDU i).2.1).2.2,
        (slice_nrm P.dom P.T (hDφt i).2.1).2.2]
      exact add_le_add (bDU i) (bDφt i))
  have s3 : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i j k, ∃ g : E d → ℝ,
      MemLp g 2 (volume.restrict P.dom.carrier) ∧
      IsWeakPartialDerivOn P.dom.carrier k (s.D2φ i j t) g ∧ nrm P.dom.carrier g ≤
        C3 * (c₀ + ∑ i, (nrm P.dom.carrier (DU i t) + nrm P.dom.carrier (Dφt i t))) := by
    filter_upwards [ae_isH1 P.dom mφ hs.φ_grad,
      ae_all_iff.2 fun i => ae_isH1 P.dom (hs.φ_hess i i₀).1 (hs.φ_hess i),
      ae_isH1 P.dom pφ.rhs hDU, ae_isH1 P.dom mφt hDφt, slice_neumann P.dom pφ, sφt, sFφ, sHφ, lφ]
      with t a1 a2 a3 a4 e b1 b2 b3 b4 i j k
    obtain ⟨D3, h1, h2⟩ := hH3 _ _ _ _ _ a1 a2 (isH1_sub a3 a4) e
    refine ⟨D3 i j k, ((h1 i j).2 k).1, ((h1 i j).2 k).2, (h2 i j k).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hC3
    have u1 := (nrm_sub_le a3.1 a4.1).trans (add_le_add b2 b1)
    have u2 : ∑ i, nrm P.dom.carrier (fun x => DU i t x - Dφt i t x) ≤
        ∑ i, (nrm P.dom.carrier (DU i t) + nrm P.dom.carrier (Dφt i t)) :=
      Finset.sum_le_sum fun i _ => nrm_sub_le (a3.2 i).1 (a4.2 i).1
    have u3 : ∑ i, nrm P.dom.carrier (s.Dφ i t) ≤ d * Aφ :=
      (Finset.sum_le_sum fun i _ => (b3 i).1).trans (by simp)
    have u4 : ∑ i, ∑ j, nrm P.dom.carrier (s.D2φ i j t) ≤ d * (d * Aφ) :=
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (b3 i).2 j).trans (by simp)
    simp only [c₀]
    linarith
  have ex3 i j k := lift_deriv P.dom P.T (hs.φ_hess i j).2.1 k mm (s3.mono fun t a => a i j k)
  choose D3φ hD3φ bD3φ using ex3
  -- conclusion
  have li {f : ℝ → E d → ℝ} {c : ℝ}
      (hf : MemLp (Function.uncurry f) 2 (volume.restrict (cylinder P.T P.dom.carrier)))
      (hc : 0 ≤ c) (hle : c ≤ S₀)
      (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), nrm P.dom.carrier (f t) ≤ c) :
      P.dom.linftyL2 P.T f ≤ ENNReal.ofReal C ∧ P.dom.l2Q P.T f ≤ ENNReal.ofReal C := by
    have h1 := (linftyL2_le_iff P.dom P.T hf hc).2 h
    exact ⟨h1.trans (up hle), (l2Q_le_of_linftyL2 P.dom P.T hf hc h1).trans (upT hle)⟩
  refine ⟨⟨Dφt, D3φ, Dzt, D2u, D2w, hDφt, hD3φ, hDzt, hD2u, hD2w, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have a := li mφ hBφ (by simp only [S₀]; linarith) lφ
    refine ⟨a.2, (li mφt hMB (by simp only [S₀]; linarith) sφt).2, a.1, fun i => ?_⟩
    have b := li (hs.φ_grad i).2.1 hAφ (by simp only [S₀]; linarith) (sHφ.mono fun t c => (c i).1)
    refine ⟨b.2, (bDφt i).trans (up (by simp only [S₀]; linarith)), b.1, fun j =>
      ⟨(li (hs.φ_hess i j).2.1 hAφ (by simp only [S₀]; linarith)
        (sHφ.mono fun t c => (c i).2 j)).1, fun k => ?_⟩⟩
    exact (l2Q_le_of_slice P.dom P.T (hD3φ i j k).2.1 (bD3φ i j k)).trans
      (bm.trans (up (by simp only [S₀, CT]; linarith)))
  · have a := li mσ hBσ (by simp only [S₀]; linarith) lσ
    refine ⟨a.1, a.2, fun i => (sDσ i).trans (up (by simp only [S₀]; linarith)),
      fun ψ h1 h2 h3 => (hψ χ s hχ hs sσ sDσ ψ h1 h2 h3).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hC1) (Real.sqrt_nonneg _)
    simp only [S₀]; linarith
  · intro i
    refine ⟨(li (hs.u_grad i i₀).1 hCE (by simp only [S₀]; linarith)
        (sE.mono fun t c => (c i).1)).1,
      (li (hs.w_grad i i₀).1 hCE (by simp only [S₀]; linarith)
        (sE.mono fun t c => (c i).2.1)).1, fun j =>
      ⟨(li (hs.u_grad i j).2.1 hCE (by simp only [S₀]; linarith)
        (sE.mono fun t c => ((c i).2.2 j).1)).1,
      (li (hs.w_grad i j).2.1 hCE (by simp only [S₀]; linarith)
        (sE.mono fun t c => ((c i).2.2 j).2)).1, fun k =>
      ⟨(li (hD2u i j k).2.1 hCH (by simp only [S₀]; linarith) (bD2u i j k)).1,
        (li (hD2w i j k).2.1 hCH (by simp only [S₀]; linarith) (bD2w i j k)).1⟩⟩⟩
  · have a := li mz hBz (by simp only [S₀]; linarith) lz
    refine ⟨a.2, (li mzt hMA (by simp only [S₀]; linarith) szt).2, a.1, fun i => ?_⟩
    have b := li (hs.z_grad i).2.1 hAz (by simp only [S₀]; linarith) (sHz.mono fun t c => (c i).1)
    exact ⟨b.2, (bDzt i).trans (up (by simp only [S₀]; linarith)), b.1, fun j =>
      (li (hs.z_hess i j).2.1 hAz (by simp only [S₀]; linarith)
        (sHz.mono fun t c => (c i).2 j)).1⟩
  · filter_upwards [sσ] with y a
    refine a.trans (le_trans ?_ hC1)
    simp only [S₀]; linarith

end Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates

end

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LactateDamageControlWanted

/-- **Energy estimate and lactate bound for the lactate–damage system**, a consequence of
Theorem 2.6 (i)–(ii) of Cavalleri and Miranville, which the source states for bounded `C²`
domains; this statement assumes a `C³` defining function `ρ` of the domain `Ω` (`hρ3`). Let the
model `P` satisfy the hypotheses (H1)–(H9) (`Model.Hypotheses`). For every `R` there is a
constant `C` such that every weak solution `s` (`Model.IsWeakSolution`) for a control `χ` with
`Model.ControlBound R χ` (a bounded set of `U`) and `χ₂ ≥ 0` almost everywhere in `Q` has the
regularity `φ ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²) ∩ L²(0, T; H³)`, `u ∈ W^{1,∞}(0, T; H²)`,
`z ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²)` with every norm of the estimate (2.27) at most `C`
(`Model.EnergyBound C s`), and its lactate satisfies `σ ≤ C` almost everywhere in `Q`.

The hypothesis `χ₂ ≥ 0` is added to the printed wording of Theorem 2.6 (i)–(ii), whose parts
begin "For every `χ ∈ U`" and "For every `χ ∈ U_R`". The bound `σ ≤ C`, uniform over these
controls, is stated in addition to the estimate (2.27); Definition 2.5 reads `0 ≤ σ ≤ M` with
`M = M(M₀, S*)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 2.6 (i)–(ii), estimate (2.27), and Definition 2.5. -/
public theorem weakSolution_energyBound {d : ℕ} (P : Model d) (hP : P.Hypotheses)
    (hρ3 : ContDiff ℝ 3 P.dom.ρ) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d),
      P.ControlBound R χ →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ χ.2 y.1 y.2) →
      P.IsWeakSolution χ s →
        P.EnergyBound C s ∧ ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), s.σ y.1 y.2 ≤ C :=
  fun R =>
    Domains.Biology.CancerGenomics.LactateDamageControl.UniformEstimates.energy_main P hP hρ3 R

end WantedExt.Biology.CancerGenomics.LactateDamageControlWanted
