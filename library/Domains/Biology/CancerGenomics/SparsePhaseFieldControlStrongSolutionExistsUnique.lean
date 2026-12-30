/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SparsePhaseFieldControl
import Domains.Biology.CancerGenomics.BoundaryDrugInjectionDecay
import all Domains.Biology.CancerGenomics.BoundaryDrugInjectionTumourDecay
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import MathlibExt.Analysis.ODE.GronwallIntegral
import all MathlibExt.Analysis.PDE.InteriorH2Regularity
import MathlibExt.Analysis.PDE.NeumannCylinder
import all MathlibExt.Analysis.PDE.PoissonDirichlet
import MathlibExt.MeasureTheory.Integral.YoungConvolution

/-!
# Strong solutions of the viscous Cahn–Hilliard tumour system

Under assumptions (A1)–(A5), the state system of
`Domains.Biology.CancerGenomics.SparsePhaseFieldControl` has a strong solution
for every control with components in `L^∞(Q)`, and strong solutions are unique almost everywhere on
`Q`.

## Main results

* `WantedExt.Biology.CancerGenomics.SparsePhaseFieldControlWanted.strongSolution_existsUnique`:
  existence and uniqueness of strong solutions under (A1)–(A5).

## Structure of the proof

* Neumann regularity. A boundary point of `Ω` has a smooth chart that straightens the boundary with
  the normal direction orthogonal to the tangential ones; even reflection turns the weak Neumann
  problem into a divergence-form equation on `ℝ³` with Lipschitz coefficients. Difference quotients
  give second derivatives in `L²`, and the Fourier inversion formula gives a representative that is
  continuous on `Ω̄` with `sup |v| ≤ C (R^(3/2) ‖v‖ + R^(-1/2) (‖v‖ + ‖Δv‖))` for all `R ≥ 1`.
* Spectral basis. The resolvent of the Neumann Laplacian on `L²(Ω)` is compact and self-adjoint, so
  `L²(Ω)` has a countable orthonormal basis of eigenvectors.
* Linear theory. In this basis the heat equation with a right-hand side in `L²(0, T; L²(Ω))` and
  initial value in `H¹(Ω)` is solved coordinatewise; the energy identities are proved for
  `L²(Ω)`-valued trajectories.
* Truncated system. With `F₁'`, `F₂'` and the arguments of the proliferation term truncated, the
  system has a solution by a fixed-point argument.
* Uniform estimates. Energy estimates and time differences bound `∂ₜφ` and `Δφ` in
  `L^∞(0, T; L²(Ω))`; the smoothing estimate for the heat semigroup bounds `μ` and `σ` in `L^∞(Q)`;
  comparison with constants separates `φ` from `±1`. All bounds are independent of the truncation,
  so a solution of a suitable truncated system solves the original one.
* Uniqueness. The difference of two strong solutions satisfies a Grönwall inequality for a weighted
  sum of squared `L²(Ω)` norms.

## Lemmas from the private scope of other modules

`import all` gives access to private lemmas of three modules, which are used here instead of being
restated: the density of `C_c^∞(ℝⁿ)` in `H¹(Ω)` and the chain rule in `H¹(Ω)` from
`Domains.Biology.CancerGenomics.BoundaryDrugInjectionTumourDecay`, the difference-quotient and
mollification lemmas from `MathlibExt.Analysis.PDE.InteriorH2Regularity`, and the uniqueness of weak
partial derivatives from `MathlibExt.Analysis.PDE.PoissonDirichlet`.

## References

* J. Sprekels and F. Tröltzsch, "Second-order sufficient conditions in the sparse optimal control
  of a phase field tumor growth model with logarithmic potential", *ESAIM: Control Optim. Calc.
  Var.* 30 (2024), 13, <https://doi.org/10.1051/cocv/2023084>. Locators follow the preprint
  arXiv:2306.06389v1: Theorem 2.2 with (2.4)–(2.8).
-/

set_option linter.style.longFile 9700

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (IsH1)
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (exists_smooth_approx)

namespace Domains.Biology.CancerGenomics.StrongSolution

variable {n : ℕ} {Ω K : Set (E n)}

/-- Data of a folded chart. -/
private structure Fold (Ω K : Set (E n)) (T : E n → E n) (q : E n → E n →L[ℝ] E n) (c L : ℝ≥0) :
    Prop where
  compact : IsCompact K
  lip : LipschitzOnWith L T K
  map_le : Measure.map T (volume.restrict K) ≤ (c : ℝ≥0∞) • volume.restrict Ω
  deriv : ∀ᵐ y ∂volume.restrict K, HasFDerivAt T (q y) y
  q_meas : ∀ j i, AEStronglyMeasurable (fun y => q y (EuclideanSpace.single j 1) i)
    (volume.restrict K)
  q_bdd : ∀ᵐ y ∂volume.restrict K, ∀ j i, |q y (EuclideanSpace.single j 1) i| ≤ L

variable {T : E n → E n} {q : E n → E n →L[ℝ] E n} {c L : ℝ≥0}

private theorem Fold.aemeas (h : Fold Ω K T q c L) : AEMeasurable T (volume.restrict K) :=
  h.lip.continuousOn.aemeasurable h.compact.measurableSet

private theorem Fold.memLp_comp (h : Fold Ω K T q c L) {g : E n → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) : MemLp (g ∘ T) 2 (volume.restrict K) ∧
      eLpNorm (g ∘ T) 2 (volume.restrict K) ≤
        (c : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm g 2 (volume.restrict Ω) := by
  have h1 : MemLp g 2 (Measure.map T (volume.restrict K)) :=
    hg.of_measure_le_smul (by simp) h.map_le
  refine ⟨(memLp_map_measure_iff h1.aestronglyMeasurable h.aemeas).1 h1, ?_⟩
  rw [← eLpNorm_map_measure h1.aestronglyMeasurable h.aemeas]
  refine (eLpNorm_mono_measure g h.map_le).trans ?_
  by_cases hc : (c : ℝ≥0∞) = 0
  · simp [hc]
  · rw [eLpNorm_smul_measure_of_ne_zero hc]
    simp

/-- `L²` convergence passes to pairings. -/
private theorem tendsto_pair {f : ℕ → E n → ℝ} {g φ : E n → ℝ} (hf : ∀ k, MemLp (f k) 2 volume)
    (hg : MemLp g 2 volume) (hφ : MemLp φ 2 volume)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f k x * φ x) atTop (𝓝 (∫ x, g x * φ x)) := by
  have hI (k : ℕ) : Integrable (fun x => f k x * φ x) := (hf k).integrable_mul hφ
  refine tendsto_integral_of_L1 _ (hg.integrable_mul hφ).aestronglyMeasurable
    (Eventually.of_forall hI) ?_
  have hb (k : ℕ) : ∫⁻ x, ‖f k x * φ x - g x * φ x‖ₑ ≤
      eLpNorm φ 2 volume * eLpNorm (f k - g) 2 volume := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hφ.aestronglyMeasurable
      ((hf k).sub hg).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm (hφ.aestronglyMeasurable.smul
      ((hf k).sub hg).aestronglyMeasurable)] at this
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) this
    simp [mul_sub, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hb
  simpa using ENNReal.Tendsto.const_mul h (Or.inr hφ.eLpNorm_ne_top)

/-- Product of a Lipschitz cut-off with a pulled-back smooth function is Lipschitz. -/
private theorem lipschitz_mul_comp (h : Fold Ω K T q c L) {κ φ : E n → ℝ} {Cκ : ℝ≥0}
    (hκ : LipschitzWith Cκ κ) (hκK : ∀ x, x ∉ K → κ x = 0) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : ∃ C, LipschitzWith C (fun x => κ x * φ (T x)) := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨Lφ, hLφ⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  obtain ⟨M', hM'⟩ := h.compact.exists_bound_of_continuousOn hκ.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨(M * Cκ + max M' 0 * (Lφ * L)).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have h1 : |κ x - κ y| ≤ Cκ * dist x y := hκ.dist_le_mul x y
  have key : ∀ x y : E n, y ∈ K → |κ x * φ (T x) - κ y * φ (T y)| ≤
      M * |κ x - κ y| + max M' 0 * (Lφ * L) * dist x y := by
    intro x y hy
    by_cases hx : x ∈ K
    · have h2 : |φ (T x) - φ (T y)| ≤ Lφ * (L * dist x y) :=
        (hLφ.dist_le_mul _ _).trans (by gcongr; exact h.lip.dist_le_mul x hx y hy)
      have h3 : |κ y| ≤ max M' 0 := (hM' y hy).trans (le_max_left _ _)
      calc |κ x * φ (T x) - κ y * φ (T y)|
        _ = |(κ x - κ y) * φ (T x) + κ y * (φ (T x) - φ (T y))| := by ring_nf
        _ ≤ |κ x - κ y| * |φ (T x)| + |κ y| * |φ (T x) - φ (T y)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ |κ x - κ y| * M + max M' 0 * (Lφ * (L * dist x y)) := by
          gcongr; exact hM _
        _ = _ := by ring
    · rw [hκK x hx]
      have : |0 * φ (T x) - κ y * φ (T y)| = |0 - κ y| * |φ (T y)| := by
        rw [← abs_mul]; ring_nf
      rw [this, mul_comm M]
      have := mul_le_mul_of_nonneg_left (hM (T y)) (abs_nonneg (0 - κ y))
      rw [Real.norm_eq_abs] at this
      have h4 : 0 ≤ max M' 0 * (Lφ * L) * dist x y := by positivity
      linarith
  have fin : ∀ x y : E n, |κ x - κ y| ≤ Cκ * dist x y → y ∈ K → |κ x * φ (T x) - κ y * φ (T y)| ≤
      (M * Cκ + max M' 0 * (Lφ * L)) * dist x y := by
    intro x y hh hy
    refine (key x y hy).trans ?_
    have := mul_le_mul_of_nonneg_left hh hM0
    linarith
  by_cases hy : y ∈ K
  · exact fin x y h1 hy
  by_cases hx : x ∈ K
  · rw [abs_sub_comm, dist_comm]
    exact fin y x (by rw [abs_sub_comm, dist_comm]; exact h1) hx
  · rw [hκK x hx, hκK y hy]
    have : 0 ≤ (M * Cκ + max M' 0 * (Lφ * L)) * dist x y := by positivity
    simpa using this

/-- The gradient of the pull-back `v ∘ T`, in terms of the gradient `Dv`. -/
private noncomputable def pullGrad (T : E n → E n) (q : E n → E n →L[ℝ] E n)
    (Dv : Fin n → E n → ℝ) (j : Fin n) (y : E n) : ℝ :=
  ∑ i, Dv i (T y) * q y (EuclideanSpace.single j 1) i

private theorem memLp_indicator_mul (h : Fold Ω K T q c L) {κ g : E n → ℝ} {B : ℝ}
    (hκm : AEStronglyMeasurable κ (volume.restrict K)) (hκ : ∀ᵐ y ∂volume.restrict K, |κ y| ≤ B)
    (hκ0 : ∀ x, x ∉ K → κ x = 0) (hg : MemLp g 2 (volume.restrict K)) :
    MemLp (fun y => κ y * g y) 2 volume ∧
      eLpNorm (fun y => κ y * g y) 2 volume ≤
        ENNReal.ofReal B * eLpNorm g 2 (volume.restrict K) := by
  have hi : (fun y => κ y * g y) = K.indicator (fun y => κ y * g y) := by
    funext y
    by_cases hy : y ∈ K
    · simp [hy]
    · simp [hy, hκ0 y hy]
  have hle : ∀ᵐ y ∂volume.restrict K, ‖κ y * g y‖ ≤ B * ‖g y‖ := by
    filter_upwards [hκ] with y hy
    rw [norm_mul]
    gcongr
    exact hy
  have hm : MemLp (fun y => κ y * g y) 2 (volume.restrict K) :=
    MemLp.of_le_mul hg (hκm.mul hg.aestronglyMeasurable) hle
  rw [hi]
  refine ⟨(memLp_indicator_iff_restrict h.compact.measurableSet.nullMeasurableSet).2 hm, ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict h.compact.measurableSet.nullMeasurableSet]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hκm.mul hg.aestronglyMeasurable) hle 2

private theorem pullGrad_memLp (h : Fold Ω K T q c L) {Dv : Fin n → E n → ℝ}
    (hD : ∀ i, MemLp (Dv i) 2 (volume.restrict Ω)) (j : Fin n) :
    MemLp (pullGrad T q Dv j) 2 (volume.restrict K) := by
  refine memLp_finsetSum _ fun i _ => ?_
  have h1 := (h.memLp_comp (hD i)).1
  refine MemLp.of_le_mul (c := (L : ℝ)) h1 (h1.aestronglyMeasurable.mul (h.q_meas j i)) ?_
  filter_upwards [h.q_bdd] with y hy
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hy j i) (norm_nonneg _)

private theorem pair_conv (h : Fold Ω K T q c L) {m φ : E n → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict K)) (hB : ∀ᵐ y ∂volume.restrict K, |m y| ≤ B)
    (hm0 : ∀ x, x ∉ K → m x = 0) {g : E n → ℝ} {gk : ℕ → E n → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) (hgk : ∀ k, MemLp (gk k) 2 (volume.restrict Ω))
    (hlim : Tendsto (fun k => eLpNorm (gk k - g) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hφ : MemLp φ 2 volume) :
    Tendsto (fun k => ∫ y, m y * gk k (T y) * φ y) atTop (𝓝 (∫ y, m y * g (T y) * φ y)) := by
  refine tendsto_pair (fun k => (memLp_indicator_mul h hm hB hm0 (h.memLp_comp (hgk k)).1).1)
    (memLp_indicator_mul h hm hB hm0 (h.memLp_comp hg).1).1 hφ ?_
  have hb (k : ℕ) : eLpNorm ((fun y => m y * gk k (T y)) - fun y => m y * g (T y)) 2 volume ≤
      ENNReal.ofReal B * ((c : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm (gk k - g) 2 (volume.restrict Ω)) := by
    have h1 := h.memLp_comp ((hgk k).sub hg)
    have h2 := (memLp_indicator_mul h hm hB hm0 h1.1).2
    refine le_trans (le_of_eq ?_) (h2.trans (by gcongr; exact h1.2))
    congr 1
    funext y
    simp [mul_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hb
  have h3 : Tendsto (fun k => (ENNReal.ofReal B * (c : ℝ≥0∞) ^ (1 / 2 : ℝ)) *
      eLpNorm (gk k - g) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)))
  simpa [mul_assoc] using h3

private theorem clm_apply_eq_sum (A : E n →L[ℝ] ℝ) (w : E n) :
    A w = ∑ i, A (EuclideanSpace.single i 1) * w i := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w).symm
  conv_lhs => rw [hw]
  simp [mul_comm]

private theorem lineDeriv_mul_pull (h : Fold Ω K T q c L) {κ φ : E n → ℝ} {Cκ : ℝ≥0}
    (hκ : LipschitzWith Cκ κ) (hκK : tsupport κ ⊆ K) (hφ : ContDiff ℝ ∞ φ) (j : Fin n) :
    ∀ᵐ y, lineDeriv ℝ (fun y => κ y * φ (T y)) y (EuclideanSpace.single j 1) =
      lineDeriv ℝ κ y (EuclideanSpace.single j 1) * φ (T y) +
        ∑ i, (κ y * q y (EuclideanSpace.single j 1) i) * partialDeriv i φ (T y) := by
  filter_upwards [hκ.ae_differentiableAt, (ae_restrict_iff' h.compact.measurableSet).1 h.deriv]
    with y h1 h2
  by_cases hy : y ∈ tsupport κ
  · have h3 : HasFDerivAt (fun y => φ (T y)) ((fderiv ℝ φ (T y)).comp (q y)) y :=
      ((hφ.differentiable (by simp)) (T y)).hasFDerivAt.comp y (h2 (hκK hy))
    have h4 : HasFDerivAt (fun y => κ y * φ (T y)) _ y := h1.hasFDerivAt.mul h3
    rw [(h4.hasLineDerivAt _).lineDeriv, h1.lineDeriv_eq_fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    rw [clm_apply_eq_sum (fderiv ℝ φ (T y)), add_comm, Finset.mul_sum, mul_comm (φ (T y))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv]
    ring
  · have hz : κ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have hz' : (fun y => κ y * φ (T y)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hz] with x hx
      simp [hx]
    rw [hz.lineDeriv_eq, hz'.lineDeriv_eq]
    simp [hz.self_of_nhds, lineDeriv]

/-- A Lipschitz cut-off times a pull-back of an `H¹(Ω)` function lies in `H¹(ℝⁿ)`. -/
private theorem weakDeriv_mul_pull (h : Fold Ω K T q c L) (hΩ : IsSmoothBoundedDomain Ω)
    {κ : E n → ℝ} {Cκ : ℝ≥0} (hκ : LipschitzWith Cκ κ) (hκK : tsupport κ ⊆ K) {v : E n → ℝ}
    {Dv : Fin n → E n → ℝ} (hv : IsH1 Ω v Dv) (j : Fin n) :
    MemLp (fun y => κ y * v (T y)) 2 volume ∧
    MemLp (fun y => lineDeriv ℝ κ y (EuclideanSpace.single j 1) * v (T y) +
        ∑ i, (κ y * q y (EuclideanSpace.single j 1) i) * Dv i (T y)) 2 volume ∧
    IsWeakPartialDerivOn univ j (fun y => κ y * v (T y)) (fun y =>
      lineDeriv ℝ κ y (EuclideanSpace.single j 1) * v (T y) +
        ∑ i, (κ y * q y (EuclideanSpace.single j 1) i) * Dv i (T y)) := by
  obtain ⟨φ, hφ, hφv, hφD⟩ := exists_smooth_approx hΩ hv
  have hκ0 : ∀ x, x ∉ K → κ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hκK h')
  have hd0 : ∀ x, x ∉ K → lineDeriv ℝ κ x (EuclideanSpace.single j 1) = 0 := fun x hx => by
    have hz : κ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h' => hx (hκK h')
    rw [hz.lineDeriv_eq]
    simp [lineDeriv]
  obtain ⟨M, hM⟩ := h.compact.exists_bound_of_continuousOn hκ.continuous.continuousOn
  have hκm : AEStronglyMeasurable κ (volume.restrict K) := hκ.continuous.aestronglyMeasurable
  have hκB : ∀ᵐ y ∂volume.restrict K, |κ y| ≤ M :=
    ae_restrict_of_forall_mem h.compact.measurableSet hM
  have hdm : AEStronglyMeasurable (fun y => lineDeriv ℝ κ y (EuclideanSpace.single j 1))
      (volume.restrict K) := (measurable_lineDeriv hκ.continuous).aestronglyMeasurable
  have hdB : ∀ᵐ y ∂volume.restrict K, |lineDeriv ℝ κ y (EuclideanSpace.single j 1)| ≤ Cκ :=
    ae_of_all _ fun y => by
      simpa using norm_lineDeriv_le_of_lipschitz ℝ hκ (x₀ := y) (v := EuclideanSpace.single j 1)
  have hqm (i : Fin n) : AEStronglyMeasurable (fun y => κ y * q y (EuclideanSpace.single j 1) i)
      (volume.restrict K) := hκm.mul (h.q_meas j i)
  have hqB (i : Fin n) : ∀ᵐ y ∂volume.restrict K,
      |κ y * q y (EuclideanSpace.single j 1) i| ≤ M * L := by
    filter_upwards [hκB, h.q_bdd] with y h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 (h2 j i) (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hq0 (i : Fin n) : ∀ x, x ∉ K → κ x * q x (EuclideanSpace.single j 1) i = 0 := fun x hx => by
    simp [hκ0 x hx]
  have hφ2 (k : ℕ) : MemLp (φ k) 2 (volume.restrict Ω) :=
    ((hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2).restrict _
  have hφD2 (k : ℕ) (i : Fin n) : MemLp (partialDeriv i (φ k)) 2 (volume.restrict Ω) := by
    have h1 : Continuous (partialDeriv i (φ k)) :=
      ((hφ k).1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (h1.memLp_of_hasCompactSupport ((hφ k).2.fderiv_apply ℝ _)).restrict _
  have hW := (memLp_indicator_mul h hκm hκB hκ0 (h.memLp_comp hv.1).1).1
  have hV := (memLp_indicator_mul h hdm hdB hd0 (h.memLp_comp hv.1).1).1
  have hQ (i : Fin n) :=
    (memLp_indicator_mul h (hqm i) (hqB i) (hq0 i) (h.memLp_comp (hv.2 i).1).1).1
  refine ⟨hW, hV.add (memLp_finsetSum _ fun i _ => hQ i), fun ψ hψ => ?_⟩
  have hψ2 : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hψD : MemLp (partialDeriv j ψ) 2 volume :=
    (((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.fderiv_apply ℝ _))
  obtain ⟨Cψ, hCψ⟩ := hψ.1.lipschitzWith_of_hasCompactSupport hψ.2.1 (by simp)
  simp only [Measure.restrict_univ]
  have hsplit {a : E n → ℝ} {b : Fin n → E n → ℝ} (ha : MemLp a 2 volume)
      (hb : ∀ i, MemLp (b i) 2 volume) : ∫ y, (a y + ∑ i, b i y) * ψ y =
        (∫ y, a y * ψ y) + ∑ i, ∫ y, b i y * ψ y := by
    simp only [add_mul, Finset.sum_mul]
    refine (integral_add (f := fun y => a y * ψ y) (g := fun y => ∑ i, b i y * ψ y)
      (ha.integrable_mul hψ2)
      (integrable_finsetSum _ fun i _ => (hb i).integrable_mul hψ2)).trans ?_
    congr 1
    exact integral_finsetSum _ fun i _ => (hb i).integrable_mul hψ2
  have hk (k : ℕ) : ∫ y, κ y * φ k (T y) * partialDeriv j ψ y =
      -((∫ y, lineDeriv ℝ κ y (EuclideanSpace.single j 1) * φ k (T y) * ψ y) +
        ∑ i, ∫ y, (κ y * q y (EuclideanSpace.single j 1) i) *
          partialDeriv i (φ k) (T y) * ψ y) := by
    obtain ⟨C, hC⟩ := lipschitz_mul_comp h hκ hκ0 (hφ k).1 (hφ k).2
    have h1 := hC.integral_lineDeriv_mul_eq (μ := volume) hCψ hψ.2.1 (EuclideanSpace.single j 1)
    rw [← hsplit (a := fun y => lineDeriv ℝ κ y (EuclideanSpace.single j 1) * φ k (T y))
      (b := fun i y => (κ y * q y (EuclideanSpace.single j 1) i) * partialDeriv i (φ k) (T y))
      (memLp_indicator_mul h hdm hdB hd0 (h.memLp_comp (hφ2 k)).1).1 fun i =>
      (memLp_indicator_mul h (hqm i) (hqB i) (hq0 i) (h.memLp_comp (hφD2 k i)).1).1]
    have h2 : (∫ y, lineDeriv ℝ (fun y => κ y * φ k (T y)) y (EuclideanSpace.single j 1) * ψ y) =
        ∫ y, (lineDeriv ℝ κ y (EuclideanSpace.single j 1) * φ k (T y) +
          ∑ i, (κ y * q y (EuclideanSpace.single j 1) i) * partialDeriv i (φ k) (T y)) * ψ y := by
      refine integral_congr_ae ?_
      filter_upwards [lineDeriv_mul_pull h hκ hκK (hφ k).1 j] with y hy
      rw [hy]
    rw [← h2, h1, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [((hψ.1.differentiable (by simp)) y).lineDeriv_eq_fderiv, map_neg, partialDeriv]
    ring
  have hl := pair_conv h hκm hκB hκ0 hv.1 hφ2 hφv hψD
  have hr := ((pair_conv h hdm hdB hd0 hv.1 hφ2 hφv hψ2).add (tendsto_finsetSum Finset.univ
    fun i _ => pair_conv h (hqm i) (hqB i) (hq0 i) (hv.2 i).1 (fun k => hφD2 k i) (hφD i) hψ2)).neg
  have := tendsto_nhds_unique hl (hr.congr fun k => (hk k).symm)
  rw [this]
  congr 1
  exact (hsplit hV hQ).symm

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

namespace Domains.Biology.CancerGenomics.StrongSolution

/-- A folded chart of `Ω` around `x₀`, with the coefficients of the transformed Laplacian. -/
private structure LChart (Ω : Set (E 3)) (x₀ : E 3) (r : ℝ) (T : E 3 → E 3)
    (q : E 3 → E 3 →L[ℝ] E 3)
    (c L : ℝ≥0) (a : Fin 3 → Fin 3 → E 3 → ℝ) (J : E 3 → ℝ) (A θ : ℝ) (U : Set (E 3))
    (s : E 3 → E 3) : Prop where
  r_pos : 0 < r
  fold : Fold Ω (Metric.closedBall 0 r) T q c L
  a_lip : ∀ i j x y, |a i j x - a i j y| ≤ A * ‖x - y‖
  a_bdd : ∀ i j x, |a i j x| ≤ A
  θ_pos : 0 < θ
  ell : ∀ x (ξ : Fin 3 → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j
  J_meas : AEStronglyMeasurable J (volume.restrict (Metric.closedBall 0 r))
  J_bdd : ∀ᵐ y ∂volume.restrict (Metric.closedBall (0 : E 3) r), |J y| ≤ A
  key : ∀ (Dv : Fin 3 → E 3 → ℝ) (w : E 3 → ℝ), (∀ i, MemLp (Dv i) 2 (volume.restrict Ω)) →
    MemLp w 2 (volume.restrict Ω) →
    (∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x in Ω, ∑ i, Dv i x * partialDeriv i ψ x = -∫ x in Ω, w x * ψ x) →
    ∀ η : E 3 → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Metric.ball 0 r →
      ∫ y, ∑ i, ∑ j, a i j y * pullGrad T q Dv j y * partialDeriv i η y =
        -∫ y, J y * w (T y) * η y
  U_open : IsOpen U
  mem_U : x₀ ∈ U
  s_cont : ContinuousOn s (closure Ω ∩ U)
  s_mem : ∀ x ∈ closure Ω ∩ U, s x ∈ Metric.ball 0 (r / 2)
  T_s : ∀ x ∈ closure Ω ∩ U, T (s x) = x
end Domains.Biology.CancerGenomics.StrongSolution

end

section

namespace Domains.Biology.CancerGenomics.StrongSolution

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (dq dq_memLp dq_ibp weakPartial_of_bounded_dq test_limit forward_bound strong_of_ae_contraction
  mollify mollify_tendsto partial_mollify integral_square dq_compact dq_smooth partial_dq
  dq_weakPartial lpNorm_pair)

variable {n : ℕ}

private theorem mollify_le (B : ContDiffBump (0 : E n)) {v : E n → ℝ} (hv : MemLp v 2) :
    eLpNorm (mollify B v) 2 volume ≤ eLpNorm v 2 volume := by
  have hK : eLpNorm (B.normed volume) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm B.continuous_normed.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm B.integrable_normed]
    simp only [Real.norm_of_nonneg (B.nonneg_normed _), ContDiffBump.integral_normed,
      ENNReal.ofReal_one]
  have hy := YoungConvolution.eLpNorm_convolution_le
    (B.continuous_normed (μ := volume)).aestronglyMeasurable hv.aestronglyMeasurable
    (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, hK, one_mul] at hy
  exact hy

private theorem mollify_smooth (B : ContDiffBump (0 : E n)) {v : E n → ℝ} (hv : MemLp v 2) :
    ContDiff ℝ ∞ (mollify B v) :=
  B.hasCompactSupport_normed.contDiff_convolution_left _
        B.contDiff_normed (hv.locallyIntegrable (by norm_num))

set_option maxHeartbeats 1000000 in
-- several convolution estimates in one proof
/-- `C_c^∞(ℝⁿ)` is dense in `H¹(ℝⁿ)`. -/
private theorem exists_test_approx {v : E n → ℝ} {Dv : Fin n → E n → ℝ}
    (hv : MemLp v 2) (hDv : ∀ i, MemLp (Dv i) 2)
    (hw : ∀ i, IsWeakPartialDerivOn Set.univ i v (Dv i)) :
    ∃ φ : ℕ → E n → ℝ, (∀ m, IsTestFunctionOn Set.univ (φ m)) ∧
      Tendsto (fun m => eLpNorm (φ m - v) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => eLpNorm (partialDeriv i (φ m) - Dv i) 2 volume) atTop (𝓝 0) := by
  let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hr m : 0 < r m := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let B (m : ℕ) : ContDiffBump (0 : E n) := ⟨r m / 2, r m, half_pos (hr m), half_lt_self (hr m)⟩
  have hratio m : (B m).rOut ≤ 2 * (B m).rIn := by dsimp [B]; linarith
  have hlim : Tendsto (fun m => (B m).rOut) atTop (𝓝 0) := hr0
  let η₀ : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη₀ : ContDiff ℝ ∞ η₀ := η₀.contDiff
  let η (m : ℕ) (x : E n) : ℝ := η₀ (r m • x)
  have hηs m : ContDiff ℝ ∞ (η m) := hη₀.comp (contDiff_const_smul _)
  have hηc m : HasCompactSupport (η m) :=
    η₀.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ (hr m).ne')
  have hη1 m x : ‖η m x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg η₀.nonneg]; exact η₀.le_one
  have hηlim x : Tendsto (fun m => η m x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m => r m • x) atTop (𝓝 0) := by simpa using hr0.smul_const x
    have h2 := (η₀.continuous.tendsto (0 : E n)).comp h1
    have h3 : η₀ (0 : E n) = 1 := η₀.one_of_mem_closedBall (by simp [η₀])
    rwa [h3] at h2
  obtain ⟨C, hC⟩ := (η₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hη₀.continuous_fderiv (by simp))
  have hηD (i : Fin n) m x : ‖partialDeriv i (η m) x‖ ≤ r m * C := by
    have hc : fderiv ℝ (η m) x = r m • fderiv ℝ η₀ (r m • x) := by
      have h := (hη₀.differentiable (by simp) (r m • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (r m))
      have h' := h.fderiv
      change fderiv ℝ (η₀ ∘ (fun y => r m • y)) x = _
      refine h'.trans ?_
      ext y; simp
    rw [partialDeriv, hc]
    calc _ ≤ ‖r m • fderiv ℝ η₀ (r m • x)‖ * ‖(EuclideanSpace.single i (1 : ℝ) : E n)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = r m * ‖fderiv ℝ η₀ (r m • x)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hr m).le]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC _) (hr m).le
  have hηmul {g : E n → ℝ} (hg : MemLp g 2) m : MemLp (fun x => η m x * g x) 2 :=
    hg.of_le_mul (c := 1) ((hηs m).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hη1 m x) (norm_nonneg _))
  have hηle {g : E n → ℝ} (hg : MemLp g 2) m :
      eLpNorm (fun x => η m x * g x) 2 volume ≤ eLpNorm g 2 volume := by
    refine eLpNorm_mono (hηmul hg m).aestronglyMeasurable fun x => ?_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hη1 m x)
  have hηT {g : E n → ℝ} (hg : MemLp g 2) :
      Tendsto (fun m => eLpNorm ((fun x => η m x * g x) - g) 2 volume) atTop (𝓝 0) :=
    strong_of_ae_contraction hg (hηmul hg) (fun m => hηle hg m)
      (.of_forall fun x => by simpa using (hηlim x).mul_const (g x))
  have hws m := mollify_smooth (B m) hv
  have hwm m : MemLp (mollify (B m) v) 2 :=
    (mollify_le (B m) hv).trans_lt hv.eLpNorm_lt_top
  have hdm m i : MemLp (mollify (B m) (Dv i)) 2 :=
    (mollify_le (B m) (hDv i)).trans_lt (hDv i).eLpNorm_lt_top
  have hmain {g : E n → ℝ} (hg : MemLp g 2) (hgm : ∀ m, MemLp (mollify (B m) g) 2) :
      Tendsto (fun m => eLpNorm ((fun x => η m x * (mollify (B m) g) x) - g) 2 volume) atTop
        (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (mollify_tendsto hlim hratio hg).add (hηT hg)) (fun _ => bot_le)
      fun m => ?_
    have he : ((fun x => η m x * (mollify (B m) g) x) - g) =
        (fun x => η m x * (mollify (B m) g - g) x) + ((fun x => η m x * g x) - g) := by
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [he]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hηle ((hgm m).sub hg) m) le_rfl)
  refine ⟨fun m x => η m x * mollify (B m) v x, fun m => ⟨(hηs m).mul (hws m),
    (hηc m).mul_right, Set.subset_univ _⟩, hmain hv hwm, fun i => ?_⟩
  have hpd m : partialDeriv i (fun x => η m x * mollify (B m) v x) =
      (fun x => η m x * mollify (B m) (Dv i) x) +
        fun x => partialDeriv i (η m) x * mollify (B m) v x := by
    ext x
    have h := (((hηs m).differentiable (by simp) x).hasFDerivAt.mul
      ((hws m).differentiable (by simp) x).hasFDerivAt).fderiv
    have hp := congrFun (partial_mollify (B m) hv i (hw i)) x
    rw [partialDeriv] at hp
    rw [partialDeriv]
    change fderiv ℝ (η m * mollify (B m) v) x _ = _
    rw [h]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Pi.add_apply, hp, partialDeriv]
    ring
  have hcη m : Continuous fun x => partialDeriv i (η m) x * mollify (B m) v x :=
    (((hηs m).continuous_fderiv (by simp)).clm_apply continuous_const).mul (hws m).continuous
  have hsmall : Tendsto (fun m => eLpNorm (fun x => partialDeriv i (η m) x *
      mollify (B m) v x) 2 volume) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m => ENNReal.ofReal (r m * C) * eLpNorm v 2 volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => ENNReal.ofReal (r m * C)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal (hr0.mul_const C)
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hv.eLpNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun m => ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := r m * C) (g := mollify (B m) v)
      (hcη m).aestronglyMeasurable (.of_forall fun x => ?_) 2).trans
        (by gcongr; exact mollify_le _ hv)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hηD i m x) (norm_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hmain (hDv i) (fun m => hdm m i)).add hsmall) (fun _ => bot_le)
      fun m => ?_
  beta_reduce
  rw [hpd, add_sub_right_comm]
  exact eLpNorm_add_le (by norm_num)

private theorem partial_mul {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin n) : partialDeriv i (fun x => f x * g x) =
      fun x => f x * partialDeriv i g x + partialDeriv i f x * g x := by
  ext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [partialDeriv]
  change fderiv ℝ (f * g) x _ = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
  ring

private theorem partial_scale {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (i : Fin n) :
    partialDeriv i (fun x => f (r • x)) = fun x => r * partialDeriv i f (r • x) := by
  ext x
  have h := ((hf.differentiable (by simp) (r • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul r)).fderiv
  change fderiv ℝ (f ∘ (fun y => r • y)) x _ = _
  refine (congrArg (fun T : E n →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) h).trans ?_
  simp [partialDeriv]

private theorem partial_smooth {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private noncomputable def rad (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private theorem rad_pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

private theorem rad_lim : Tendsto rad atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private noncomputable def bumpSeq (n m : ℕ) : ContDiffBump (0 : E n) :=
  ⟨rad m / 2, rad m, half_pos (rad_pos m), half_lt_self (rad_pos m)⟩

private noncomputable def cutBump (n : ℕ) : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩

private theorem scale_smooth {ζ : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (r : ℝ) :
    ContDiff ℝ ∞ (fun x => ζ (r • x)) := hζ.comp (contDiff_const_smul _)

private theorem mollify_mem (B : ContDiffBump (0 : E n)) {g : E n → ℝ} (hg : MemLp g 2) :
    MemLp (mollify B g) 2 := (mollify_le B hg).trans_lt hg.eLpNorm_lt_top

-- terms with a derivative on the cutoff vanish in the limit
private theorem cut_small {ζ g : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hg : MemLp g 2) {c : ℕ → ℝ} (hc0 : ∀ m, 0 ≤ c m) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (fun x => c m * ζ (rad m • x) * mollify (bumpSeq n m) g x) 2 volume)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hζc.exists_bound_of_continuous hζ.continuous
  have h0 : Tendsto (fun m => ENNReal.ofReal (c m * C) * eLpNorm g 2 volume) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => ENNReal.ofReal (c m * C)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hc.mul_const C)
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hg.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
    fun m => ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := c m * C) (g := mollify (bumpSeq n m) g)
    ((continuous_const.mul (scale_smooth hζ _).continuous).mul
      (mollify_smooth _ hg).continuous).aestronglyMeasurable
    (.of_forall fun x => ?_) 2).trans (by gcongr; exact mollify_le _ hg)
  change ‖c m * ζ (rad m • x) * mollify (bumpSeq n m) g x‖ ≤ _
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hc0 m)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) (hc0 m)) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
-- several mollification estimates in one proof
private theorem cut_main {g : E n → ℝ} (hg : MemLp g 2) :
    Tendsto (fun m => eLpNorm ((fun x => cutBump n (rad m • x) *
      mollify (bumpSeq n m) g x) - g) 2 volume) atTop (𝓝 0) := by
  have h3 : cutBump n (0 : E n) = 1 := (cutBump n).one_of_mem_closedBall (by simp [cutBump])
  generalize cutBump n = ζ at h3 ⊢
  have hη₀ : ContDiff ℝ ∞ ζ := ζ.contDiff
  have hη1 m x : ‖ζ (rad m • x : E n)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ζ.nonneg]; exact ζ.le_one
  have hηlim (x : E n) : Tendsto (fun m => ζ (rad m • x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m => rad m • x) atTop (𝓝 0) := by simpa using rad_lim.smul_const x
    have h2 := (ζ.continuous.tendsto (0 : E n)).comp h1
    rwa [h3] at h2
  have hηmul {g : E n → ℝ} (hg : MemLp g 2) m : MemLp (fun x => ζ (rad m • x) * g x) 2 :=
    hg.of_le_mul (c := 1) ((scale_smooth hη₀ _).continuous.aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hη1 m x) (norm_nonneg _))
  have hηle {g : E n → ℝ} (hg : MemLp g 2) m :
      eLpNorm (fun x => ζ (rad m • x) * g x) 2 volume ≤ eLpNorm g 2 volume := by
    refine eLpNorm_mono (hηmul hg m).aestronglyMeasurable fun x => ?_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hη1 m x)
  have hηT : Tendsto (fun m => eLpNorm ((fun x => ζ (rad m • x) * g x) - g) 2 volume)
      atTop (𝓝 0) :=
    strong_of_ae_contraction hg (hηmul hg) (fun m => hηle hg m)
      (.of_forall fun x => by simpa using (hηlim x).mul_const (g x))
  have hmo := mollify_tendsto (B := bumpSeq n) rad_lim
    (fun m => by dsimp [bumpSeq]; linarith) hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hmo.add hηT) (fun _ => bot_le) fun m => ?_
  have he : ((fun x => ζ (rad m • x) * mollify (bumpSeq n m) g x) - g) =
      (fun x => ζ (rad m • x) * (mollify (bumpSeq n m) g - g) x) +
        ((fun x => ζ (rad m • x) * g x) - g) := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [he]
  exact (eLpNorm_add_le (by norm_num)).trans
    (add_le_add (hηle ((mollify_mem _ hg).sub hg) m) le_rfl)

private theorem partial_add {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin n) : partialDeriv i (fun x => f x + g x) =
      fun x => partialDeriv i f x + partialDeriv i g x := by
  ext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.add
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun T : E n →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) h

-- second derivatives of a scaled cutoff times a smooth function
private theorem cut_dd {η w wi wj wij : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hw : ContDiff ℝ ∞ w)
    (hwi : ContDiff ℝ ∞ wi) (r : ℝ) (i j : Fin n) (h1 : partialDeriv i w = wi)
    (h2 : partialDeriv j w = wj) (h3 : partialDeriv j wi = wij) :
    partialDeriv j (partialDeriv i (fun x => η (r • x) * w x)) =
      fun x => η (r • x) * wij x + (r * partialDeriv j η (r • x) * wi x +
        (r * partialDeriv i η (r • x) * wj x +
          r ^ 2 * partialDeriv j (partialDeriv i η) (r • x) * w x)) := by
  have hs1 := partial_smooth hη i
  have e2 : ContDiff ℝ ∞ fun x => r * partialDeriv i η (r • x) :=
    contDiff_const.mul (scale_smooth hs1 r)
  have e4 : partialDeriv j (fun x => r * partialDeriv i η (r • x)) =
      fun x => r ^ 2 * partialDeriv j (partialDeriv i η) (r • x) := by
    rw [partial_mul contDiff_const (scale_smooth hs1 r), partial_scale hs1]
    ext x
    simp only [partialDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply]
    ring
  rw [partial_mul (scale_smooth hη r) hw, partial_scale hη, h1,
    partial_add ((scale_smooth hη r).mul hwi) (e2.mul hw),
    partial_mul (scale_smooth hη r) hwi, partial_mul e2 hw, e4, partial_scale hη, h2, h3]
  ext x
  ring

/-- `C_c^∞(ℝⁿ)` is dense in `H²(ℝⁿ)`. -/
private theorem exists_test_approx2 {v : E n → ℝ} {Dv : Fin n → E n → ℝ}
    {D2v : Fin n → Fin n → E n → ℝ}
    (hv : MemLp v 2) (hDv : ∀ i, MemLp (Dv i) 2) (hD2v : ∀ i j, MemLp (D2v i j) 2)
    (hw : ∀ i, IsWeakPartialDerivOn Set.univ i v (Dv i))
    (hw2 : ∀ i j, IsWeakPartialDerivOn Set.univ j (Dv i) (D2v i j)) :
    ∃ φ : ℕ → E n → ℝ, (∀ m, IsTestFunctionOn Set.univ (φ m)) ∧
      Tendsto (fun m => eLpNorm (φ m - v) 2 volume) atTop (𝓝 0) ∧
      ∀ i j, Tendsto (fun m => eLpNorm (partialDeriv j (partialDeriv i (φ m)) - D2v i j) 2
        volume) atTop (𝓝 0) := by
  have hη₀ : ContDiff ℝ ∞ (cutBump n) := (cutBump n).contDiff
  refine ⟨fun m x => cutBump n (rad m • x) * mollify (bumpSeq n m) v x, fun m =>
    ⟨(scale_smooth hη₀ _).mul (mollify_smooth _ hv),
    ((cutBump n).hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero _ (rad_pos m).ne')).mul_right,
    Set.subset_univ _⟩, cut_main hv, fun i j => ?_⟩
  have hs1 i := partial_smooth hη₀ i
  have hc1 i : HasCompactSupport (partialDeriv i (cutBump n)) :=
    (cutBump n).hasCompactSupport.fderiv_apply ℝ _
  have hc2 : HasCompactSupport (partialDeriv j (partialDeriv i (cutBump n))) :=
    (hc1 i).fderiv_apply ℝ _
  have hrr : Tendsto (fun m => rad m ^ 2) atTop (𝓝 0) := by simpa using rad_lim.pow 2
  have t1 := cut_main (hD2v i j)
  have t2 := cut_small (hs1 j) (hc1 j) (hDv i) (fun m => (rad_pos m).le) rad_lim
  have t3 := cut_small (hs1 i) (hc1 i) (hDv j) (fun m => (rad_pos m).le) rad_lim
  have t4 := cut_small (partial_smooth (hs1 i) j) hc2 hv (fun m => sq_nonneg (rad m)) hrr
  have t := t1.add (t2.add (t3.add t4))
  simp only [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le)
    fun m => ?_
  beta_reduce
  rw [cut_dd hη₀ (mollify_smooth _ hv) (mollify_smooth _ (hDv i)) (rad m) i j
    (partial_mollify _ hv i (hw i)) (partial_mollify _ hv j (hw j))
    (partial_mollify _ (hDv i) j (hw2 i j))]
  set A := fun x => cutBump n (rad m • x) * mollify (bumpSeq n m) (D2v i j) x
  set A2 := fun x => rad m * partialDeriv j (cutBump n) (rad m • x) *
    mollify (bumpSeq n m) (Dv i) x
  set A3 := fun x => rad m * partialDeriv i (cutBump n) (rad m • x) *
    mollify (bumpSeq n m) (Dv j) x
  set A4 := fun x => rad m ^ 2 * partialDeriv j (partialDeriv i (cutBump n)) (rad m • x) *
    mollify (bumpSeq n m) v x
  change eLpNorm ((A + (A2 + (A3 + A4))) - D2v i j) 2 volume ≤ _
  rw [add_sub_right_comm]
  have i1 := eLpNorm_add_le (f := A - D2v i j) (g := A2 + (A3 + A4)) (μ := volume) (p := 2)
    (by norm_num)
  have i2 := eLpNorm_add_le (f := A2) (g := A3 + A4) (μ := volume) (p := 2) (by norm_num)
  have i3 := eLpNorm_add_le (f := A3) (g := A4) (μ := volume) (p := 2) (by norm_num)
  exact i1.trans (add_le_add le_rfl (i2.trans (add_le_add le_rfl i3)))

private theorem int_mul {f g : E n → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => f x * g x) := hf.integrable_mul hg

private theorem abs_pair {g v : E n → ℝ} (hg : MemLp g 2) (hv : MemLp v 2) :
    |∫ x, g x * v x| ≤ (eLpNorm g 2 volume).toReal * (eLpNorm v 2 volume).toReal := by
  simpa only [toReal_eLpNorm] using lpNorm_pair hg hv

private theorem pair_abs {g v : E n → ℝ} (hg : MemLp g 2) (hv : MemLp v 2) :
    ∫ x, |g x| * |v x| ≤ (eLpNorm g 2 volume).toReal * (eLpNorm v 2 volume).toReal := by
  have h := (le_abs_self _).trans (abs_pair hg.norm hv.norm)
  have e {f : E n → ℝ} (hf : MemLp f 2) :
      eLpNorm (fun x => |f x|) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_norm f hf.aestronglyMeasurable
  simpa only [Real.norm_eq_abs, e hg, e hv] using h

private theorem absorb {X : Fin n → ℝ} {θ K : ℝ} (hθ : 0 < θ) (hX : ∀ i, 0 ≤ X i)
    (hK : 0 ≤ K) (h : θ * ∑ i, X i ^ 2 ≤ (∑ i, X i) * K) (i : Fin n) : X i ≤ n * K / θ := by
  set S := ∑ i, X i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hX i
  have hi : X i ≤ S := Finset.single_le_sum (fun i _ => hX i) (Finset.mem_univ i)
  have hc : S ^ 2 ≤ n * ∑ i, X i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := X)
  refine hi.trans ?_
  rw [le_div_iff₀ hθ]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  have h1 : θ * S ^ 2 ≤ n * (S * K) := by
    calc θ * S ^ 2 ≤ θ * (n * ∑ i, X i ^ 2) := by gcongr
      _ = n * (θ * ∑ i, X i ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h2 : S * (S * θ) ≤ S * (n * K) := by linarith
  exact le_of_mul_le_mul_left h2 h0

set_option maxHeartbeats 2000000 in
-- one long energy estimate
/-- Whole-space `H²` regularity for divergence-form equations with Lipschitz coefficients. -/
private theorem h2_of_lipschitz (a : Fin n → Fin n → E n → ℝ) {L M θ : ℝ}
    (hL : ∀ i j x y, |a i j x - a i j y| ≤ L * ‖x - y‖) (hM : ∀ i j x, |a i j x| ≤ M)
    (hθ : 0 < θ)
    (hell : ∀ x (ξ : Fin n → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : E n → ℝ) (DW : Fin n → E n → ℝ) (F : E n → ℝ)
      (G : Fin n → E n → ℝ) (DG : Fin n → Fin n → E n → ℝ), MemLp W 2 → Integrable W →
      (∀ i, MemLp (DW i) 2 ∧ Integrable (DW i) ∧ IsWeakPartialDerivOn Set.univ i W (DW i)) →
      MemLp F 2 → (∀ i, MemLp (G i) 2 ∧ Integrable (G i)) →
      (∀ i j, MemLp (DG i j) 2 ∧ IsWeakPartialDerivOn Set.univ j (G i) (DG i j)) →
      (∀ ψ, IsTestFunctionOn Set.univ ψ →
        ∫ x, ∑ i, ∑ j, a i j x * DW j x * partialDeriv i ψ x =
          ∫ x, (F x * ψ x + ∑ i, G i x * partialDeriv i ψ x)) →
      ∃ D2W : Fin n → Fin n → E n → ℝ, ∀ i j, MemLp (D2W i j) 2 ∧
        IsWeakPartialDerivOn Set.univ j (DW i) (D2W i j) ∧
        (eLpNorm (D2W i j) 2 volume).toReal ≤ C * ((eLpNorm F 2 volume).toReal +
          ∑ i, (eLpNorm (DW i) 2 volume).toReal +
          ∑ i, ∑ j, (eLpNorm (DG i j) 2 volume).toReal) := by
  refine ⟨n * (1 + |L|) / θ, by positivity, fun W DW F G DG hW hWi hDW hF hG hDG heq => ?_⟩
  set KF := (eLpNorm F 2 volume).toReal with hKF
  set KD := ∑ i, (eLpNorm (DW i) 2 volume).toReal with hKD
  set KG := ∑ i, ∑ j, (eLpNorm (DG i j) 2 volume).toReal with hKG
  have hKF0 : 0 ≤ KF := ENNReal.toReal_nonneg
  have hKD0 : 0 ≤ KD := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hKG0 : 0 ≤ KG := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ENNReal.toReal_nonneg
  have hac i j : Continuous (a i j) := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (hL i j x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L)
      (norm_nonneg _))
  let Φ (i : Fin n) (x : E n) : ℝ := ∑ j, a i j x * DW j x
  have haD {g : E n → ℝ} (hg : MemLp g 2) (i j) {t : E n} :
      MemLp (fun x => a i j (x + t) * g x) 2 :=
    hg.of_le_mul (c := M)
      (((hac i j).comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM i j _) (norm_nonneg _))
  have hΦ i : MemLp (Φ i) 2 := by
    refine memLp_finsetSum _ fun j _ => ?_
    simpa using haD (hDW j).1 i j (t := 0)
  have hD {ψ : E n → ℝ} (hψ : IsTestFunctionOn Set.univ ψ) (i : Fin n) :
      MemLp (partialDeriv i ψ) 2 :=
    ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψ.2.1.fderiv_apply ℝ _)
  have h2 {ψ : E n → ℝ} (hψ : IsTestFunctionOn Set.univ ψ) : MemLp ψ 2 :=
    hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  -- the equation, with sums outside the integrals
  have heq' ψ (hψ : IsTestFunctionOn Set.univ ψ) : ∑ i, ∫ x, Φ i x * partialDeriv i ψ x =
      (∫ x, F x * ψ x) + ∑ i, ∫ x, G i x * partialDeriv i ψ x := by
    rw [← integral_finsetSum _ fun i _ => int_mul (hΦ i) (hD hψ i),
      ← integral_finsetSum _ fun i _ => int_mul (hG i).1 (hD hψ i),
      ← integral_add (int_mul hF (h2 hψ)) (integrable_finsetSum _ fun i _ =>
        int_mul (hG i).1 (hD hψ i)), ← heq ψ hψ]
    simp only [Φ, Finset.sum_mul]
  -- the bound on difference quotients
  have key (k : Fin n) {h : ℝ} (hh : h ≠ 0) (i : Fin n) :
      (eLpNorm (dq k h (DW i)) 2 volume).toReal ≤ n * (1 + |L|) / θ * (KF + KD + KG) := by
    let v := dq k h W
    let Dv i := dq k h (DW i)
    let P i := dq k h (Φ i) - dq k h (G i)
    have hv : MemLp v 2 := dq_memLp k h hW
    have hDv i : MemLp (Dv i) 2 := dq_memLp k h (hDW i).1
    have hvw i : IsWeakPartialDerivOn Set.univ i v (Dv i) :=
      dq_weakPartial hW (hDW i).1 i k h (hDW i).2.2
    have hP i : MemLp (P i) 2 := (dq_memLp k h (hΦ i)).sub (dq_memLp k h (hG i).1)
    have hdF : MemLp (dq k h F) 2 := dq_memLp k h hF
    have hvi : Integrable v :=
      ((hWi.comp_add_right (h • EuclideanSpace.single k 1)).sub hWi).div_const h
    have hweak ψ (hψ : IsTestFunctionOn Set.univ ψ) :
        ∑ i, ∫ x, P i x * partialDeriv i ψ x = ∫ x, dq k h F x * ψ x := by
      have ht : IsTestFunctionOn Set.univ (dq k (-h) ψ) :=
        ⟨dq_smooth _ _ hψ.1, dq_compact _ _ hψ.2.1, Set.subset_univ _⟩
      have h0 := heq' _ ht
      simp only [partial_dq _ _ _ hψ.1] at h0
      have h1 i : ∫ x, P i x * partialDeriv i ψ x =
          -(∫ x, Φ i x * dq k (-h) (partialDeriv i ψ) x) +
            ∫ x, G i x * dq k (-h) (partialDeriv i ψ) x := by
        simp only [P, Pi.sub_apply, sub_mul]
        rw [integral_sub (int_mul (dq_memLp k h (hΦ i)) (hD hψ i))
          (int_mul (dq_memLp k h (hG i).1) (hD hψ i)), dq_ibp k h (hΦ i) (hD hψ i),
          dq_ibp k h (hG i).1 (hD hψ i)]
        ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, h0,
        dq_ibp k h hF (h2 hψ)]
      ring
    obtain ⟨φ, hφ, hφv, hφD⟩ := exists_test_approx hv hDv hvw
    have hE : (∑ i, ∫ x, P i x * Dv i x) = ∫ x, dq k h F x * v x := by
      have := test_limit (U := Set.univ) (F := P) (g := dq k h F) (v := v) (Dv := Dv)
        (by simpa using hP) (by simpa using hdF) (by simpa using hweak) (by simpa using hv)
        (by simpa using hDv) hφ (by simpa using hφv) (by simpa using hφD)
      simpa using this
    let X i := (eLpNorm (Dv i) 2 volume).toReal
    have hX i : 0 ≤ X i := ENNReal.toReal_nonneg
    have hS : X k ≤ ∑ i, X i := Finset.single_le_sum (fun i _ => hX i) (Finset.mem_univ k)
    -- right-hand side
    have hR : (∫ x, dq k h F x * v x) ≤ KF * ∑ i, X i := by
      rw [dq_ibp k h hF hv, ← integral_neg]
      have h1 : (∫ x, -(F x * dq k (-h) v x)) ≤ KF * (eLpNorm (dq k (-h) v) 2 volume).toReal := by
        rw [integral_neg]
        exact (neg_le_abs _).trans (abs_pair hF (dq_memLp k (-h) hv))
      have h3 := forward_bound (V := Set.univ) (U := Set.univ) isOpen_univ hvi hv (hDv k) k
        (hvw k) (neg_ne_zero.mpr hh) (by simp)
      rw [Measure.restrict_univ] at h3
      exact h1.trans (mul_le_mul_of_nonneg_left (h3.trans hS) hKF0)
    let t : E n := h • EuclideanSpace.single k 1
    have hda i j x : |dq k h (a i j) x| ≤ |L| := by
      rw [dq, abs_div, div_le_iff₀ (abs_pos.mpr hh)]
      refine (hL i j _ _).trans ?_
      rw [add_sub_cancel_left, norm_smul]
      simpa using mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg h)
    have hpt x : θ * ∑ i, Dv i x ^ 2 ≤ ∑ i, P i x * Dv i x +
        ∑ i, (∑ j, |L| * (|DW j x| * |Dv i x|) + |dq k h (G i) x| * |Dv i x|) := by
      refine (hell (x + t) fun i => Dv i x).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hΦe : dq k h (Φ i) x = ∑ j, (a i j (x + t) * Dv j x + dq k h (a i j) x * DW j x) := by
        simp only [dq, Φ, Dv, t]
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
        ring
      have hPe : P i x * Dv i x = ∑ j, a i j (x + t) * Dv i x * Dv j x +
          ∑ j, dq k h (a i j) x * DW j x * Dv i x - dq k h (G i) x * Dv i x := by
        simp only [P, Pi.sub_apply, hΦe, sub_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hPe]
      have h1 : -(∑ j, dq k h (a i j) x * DW j x * Dv i x) ≤
          ∑ j, |L| * (|DW j x| * |Dv i x|) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hda i j x) (by positivity)
      have h3 : dq k h (G i) x * Dv i x ≤ |dq k h (G i) x| * |Dv i x| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith
    have hdG i : MemLp (dq k h (G i)) 2 := dq_memLp k h (hG i).1
    have ii {f g : E n → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
        Integrable (fun x => |f x| * |g x|) := int_mul hf.norm hg.norm
    have hsq i : Integrable (fun x => Dv i x ^ 2) := (hDv i).integrable_sq
    have i1 : Integrable (fun x => ∑ i, P i x * Dv i x) :=
      integrable_finsetSum _ fun i _ => int_mul (hP i) (hDv i)
    have i2 i : Integrable (fun x => ∑ j, |L| * (|DW j x| * |Dv i x|)) :=
      integrable_finsetSum _ fun j _ => (ii (hDW j).1 (hDv i)).const_mul |L|
    have i3 i : Integrable (fun x => ∑ j, |L| * (|DW j x| * |Dv i x|) +
        |dq k h (G i) x| * |Dv i x|) := (i2 i).add (ii (hdG i) (hDv i))
    have i4 : Integrable (fun x => ∑ i, (∑ j, |L| * (|DW j x| * |Dv i x|) +
        |dq k h (G i) x| * |Dv i x|)) := integrable_finsetSum _ fun i _ => i3 i
    have hint := integral_mono ((integrable_finsetSum _ fun i _ => hsq i).const_mul θ)
      (i1.add i4) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hsq i, integral_add i1 i4,
      integral_finsetSum _ fun i _ => int_mul (hP i) (hDv i), hE,
      integral_finsetSum _ fun i _ => i3 i] at hint
    have hsqX i : ∫ x, Dv i x ^ 2 = X i ^ 2 := integral_square (hDv i)
    simp only [hsqX] at hint
    have hlast i : ∫ x, (∑ j, |L| * (|DW j x| * |Dv i x|) + |dq k h (G i) x| * |Dv i x|) ≤
        (|L| * KD + KG) * X i := by
      rw [integral_add (i2 i) (ii (hdG i) (hDv i)),
        integral_finsetSum _ fun j _ => (ii (hDW j).1 (hDv i)).const_mul |L|, add_mul]
      simp only [integral_const_mul]
      refine add_le_add ?_ ?_
      · rw [← Finset.mul_sum, mul_assoc, hKD, Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => pair_abs (hDW j).1 (hDv i))
          (abs_nonneg L)
      · refine (pair_abs (hdG i) (hDv i)).trans (mul_le_mul_of_nonneg_right ?_ (hX i))
        have h3 := forward_bound (V := Set.univ) (U := Set.univ) isOpen_univ (hG i).2 (hG i).1
          (hDG i k).1 k (hDG i k).2 hh (by simp)
        rw [Measure.restrict_univ] at h3
        refine h3.trans ?_
        refine (Finset.single_le_sum (f := fun j => (eLpNorm (DG i j) 2 volume).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)).trans ?_
        exact Finset.single_le_sum (f := fun i => ∑ j, (eLpNorm (DG i j) 2 volume).toReal)
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have hfin : θ * ∑ i, X i ^ 2 ≤ (∑ i, X i) * ((1 + |L|) * (KF + KD + KG)) := by
      have h4 := hint.trans (add_le_add hR (Finset.sum_le_sum fun i _ => hlast i))
      rw [← Finset.mul_sum, ← add_mul] at h4
      refine h4.trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => hX i)
      have := abs_nonneg L
      nlinarith [mul_nonneg this hKF0, mul_nonneg this hKG0]
    refine (absorb hθ hX (by positivity) hfin i).trans (le_of_eq ?_)
    ring
  -- weak limits
  let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr m : r m ≠ 0 := by dsimp [r]; positivity
  have hB : 0 ≤ n * (1 + |L|) / θ * (KF + KD + KG) := by positivity
  have hex i j := weakPartial_of_bounded_dq (V := Set.univ) (hDW i).2.1 (hDW i).1 j hr0 hr hB
    (fun m => by
      rw [Measure.restrict_univ,
        ← ENNReal.ofReal_toReal (dq_memLp j (r m) (hDW i).1).eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (key j (hr m) i))
  choose D2W h1 h3 h4 using hex
  refine ⟨D2W, fun i j => ⟨by simpa using h1 i j, h3 i j, ?_⟩⟩
  exact ENNReal.toReal_le_of_le_ofReal hB (by simpa using h4 i j)

end Domains.Biology.CancerGenomics.StrongSolution

end

section

namespace Domains.Biology.CancerGenomics.StrongSolution

open MeasureTheory Filter Topology SchwartzMap
open scoped ContDiff ENNReal NNReal FourierTransform LineDeriv
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (integral_square)

private theorem pair_le {g v : E 3 → ℝ} (hg : MemLp g 2) (hv : MemLp v 2) :
    ∫ x, g x * v x ≤ (eLpNorm g 2 volume).toReal * (eLpNorm v 2 volume).toReal :=
  (le_abs_self _).trans (abs_pair hg hv)

private noncomputable def kern (R : ℝ) (x : E 3) : ℝ := (1 + ‖R⁻¹ • x‖ ^ 2)⁻¹

private theorem kern_cont (R : ℝ) : Continuous (kern R) := by
  unfold kern
  exact Continuous.inv₀ (by fun_prop) fun x => by positivity

private theorem kern_sq_int : Integrable fun x : E 3 => ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := E 3) (μ := volume) (r := 4)
    (by simp; norm_num)
  refine h.congr (.of_forall fun x => ?_)
  have h0 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  beta_reduce
  rw [show (-4 / 2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h0.le, Real.rpow_natCast, inv_pow]

private theorem kern_mem {R : ℝ} (hR : 0 < R) : MemLp (kern R) 2 := by
  rw [memLp_two_iff_integrable_sq (kern_cont R).aestronglyMeasurable]
  exact kern_sq_int.comp_smul (R := R⁻¹) (inv_ne_zero hR.ne')

private theorem kern_norm {R : ℝ} (hR : 0 < R) :
    (eLpNorm (kern R) 2 volume).toReal = R ^ (3 / 2 : ℝ) * (eLpNorm (kern 1) 2 volume).toReal := by
  have h1 := integral_square (kern_mem hR)
  have h2 := integral_square (kern_mem one_pos)
  have h3 : ∫ x, kern R x ^ 2 = R ^ 3 * ∫ x, kern 1 x ^ 2 := by
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E 3))
      (fun x => kern 1 x ^ 2) hR.le
    simpa [kern] using this
  rw [h1, h2] at h3
  have h4 : R ^ (3 : ℕ) = (R ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (R ^ (3 / 2 : ℝ)), ← Real.rpow_mul hR.le, ← Real.rpow_natCast]
    norm_num
  rw [h4, ← mul_pow] at h3
  exact (sq_eq_sq₀ ENNReal.toReal_nonneg (by positivity)).mp h3

private theorem fourier_dd (f : 𝓢(E 3, ℂ)) (m ξ : E 3) :
    ‖𝓕 (∂_{m} (∂_{m} f)) ξ‖ = (2 * Real.pi) ^ 2 * inner ℝ ξ m ^ 2 * ‖𝓕 f ξ‖ := by
  have ht : (inner ℝ · m : E 3 → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq, fourier_lineDerivOp_eq]
  simp only [smul_apply, smulLeftCLM_apply_apply ht, norm_smul, norm_mul, Complex.norm_I,
    Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [← sq_abs (inner ℝ ξ m)]
  ring

private theorem schwartz_sup (f : 𝓢(E 3, ℂ)) {R : ℝ} (hR : 0 < R) (x : E 3) :
    ‖f x‖ ≤ (eLpNorm (kern 1) 2 volume).toReal * (R ^ (3 / 2 : ℝ) *
      (eLpNorm f 2 volume).toReal + R ^ (-(1 / 2) : ℝ) * ∑ j : Fin 3,
      (eLpNorm (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
        𝓢(E 3, ℂ)) 2 volume).toReal) := by
  let D (j : Fin 3) : 𝓢(E 3, ℂ) :=
    ∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f)
  have hP (g : 𝓢(E 3, ℂ)) : (eLpNorm (fun ξ => ‖𝓕 g ξ‖) 2 volume).toReal =
      (eLpNorm g 2 volume).toReal := by
    rw [eLpNorm_norm _ (𝓕 g).continuous.aestronglyMeasurable]
    have := norm_fourier_toL2_eq g
    rwa [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at this
  have hM (g : 𝓢(E 3, ℂ)) : MemLp (fun ξ => ‖𝓕 g ξ‖) 2 := ((𝓕 g).memLp 2 volume).norm
  have h1 : ‖f x‖ ≤ ∫ ξ, ‖𝓕 f ξ‖ := by
    have h : f x = 𝓕⁻ (𝓕 f) x := by simp
    rw [h, fourierInv_coe, Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp [Circle.norm_smul]
  have hk0 ξ : 0 < kern R ξ := by unfold kern; positivity
  have h2 ξ : ‖𝓕 f ξ‖ ≤ kern R ξ * ‖𝓕 f ξ‖ +
      ∑ j, (R ^ 2)⁻¹ * (kern R ξ * ‖𝓕 (D j) ξ‖) := by
    have h3 : ∑ j, ‖𝓕 (D j) ξ‖ = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ := by
      simp only [D, fourier_dd, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
      simp [EuclideanSpace.inner_single_right]
    have h4 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
    have h5 : kern R ξ * (1 + (R ^ 2)⁻¹ * ‖ξ‖ ^ 2) = 1 := by
      have : ‖R⁻¹ • ξ‖ ^ 2 = (R ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow]
      unfold kern
      rw [this]
      exact inv_mul_cancel₀ (by positivity)
    rw [← Finset.mul_sum, ← Finset.mul_sum, h3]
    calc ‖𝓕 f ξ‖ = kern R ξ * (1 + (R ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ := by rw [h5, one_mul]
      _ ≤ kern R ξ * (1 + (R ^ 2)⁻¹ * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖ := by
        gcongr
        · exact (hk0 ξ).le
        · exact le_mul_of_one_le_left (by positivity) h4
      _ = _ := by ring
  have hI (g : 𝓢(E 3, ℂ)) : Integrable (fun ξ => kern R ξ * ‖𝓕 g ξ‖) :=
    (kern_mem hR).integrable_mul (hM g)
  have h6 := h1.trans (integral_mono (𝓕 f).integrable.norm
    ((hI f).add (integrable_finsetSum _ fun j _ => (hI (D j)).const_mul (R ^ 2)⁻¹)) h2)
  simp only [Pi.add_apply] at h6
  rw [integral_add (hI f) (integrable_finsetSum _ fun j _ => (hI (D j)).const_mul (R ^ 2)⁻¹),
    integral_finsetSum _ fun j _ => (hI (D j)).const_mul (R ^ 2)⁻¹] at h6
  simp only [integral_const_mul] at h6
  have h7 (g : 𝓢(E 3, ℂ)) := pair_le (kern_mem hR) (hM g)
  simp only [hP, kern_norm hR] at h7
  set c := (eLpNorm (kern 1) 2 volume).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have h8 : R ^ (-(1 / 2) : ℝ) = (R ^ 2)⁻¹ * R ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    norm_num
  refine h6.trans ((add_le_add (h7 f) (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h7 (D j)) (by positivity))).trans (le_of_eq ?_))
  rw [h8, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem test_sup {φ : E 3 → ℝ} (hφ : IsTestFunctionOn Set.univ φ) {R : ℝ} (hR : 0 < R)
    (x : E 3) : |φ x| ≤ (eLpNorm (kern 1) 2 volume).toReal * (R ^ (3 / 2 : ℝ) *
      (eLpNorm φ 2 volume).toReal + R ^ (-(1 / 2) : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      (eLpNorm (partialDeriv j (partialDeriv i φ)) 2 volume).toReal) := by
  have hc : HasCompactSupport (fun x => (φ x : ℂ)) := hφ.2.1.comp_left (g := Complex.ofReal) rfl
  have hs : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ.1
  let f : 𝓢(E 3, ℂ) := hc.toSchwartzMap hs
  have hf x : f x = φ x := rfl
  have hsm {g : E 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) : ContDiff ℝ ∞ (partialDeriv i g) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hder {g : 𝓢(E 3, ℂ)} {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hg : ∀ x, g x = ψ x)
      (j : Fin 3) y : (∂_{EuclideanSpace.single j (1 : ℝ)} g : 𝓢(E 3, ℂ)) y =
        partialDeriv j ψ y := by
    rw [lineDerivOp_apply_eq_fderiv]
    have h1 : (g : E 3 → ℂ) = Complex.ofRealCLM ∘ ψ := funext hg
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hψ.differentiable (by simp) y).hasFDerivAt).fderiv
    rw [h1, h2]
    rfl
  have hD j y : (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f) :
      𝓢(E 3, ℂ)) y = partialDeriv j (partialDeriv j φ) y :=
    hder (hsm hφ.1 j) (hder hφ.1 hf j) j y
  have hn {g : 𝓢(E 3, ℂ)} {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hg : ∀ x, g x = ψ x) :
      eLpNorm g 2 volume = eLpNorm ψ 2 volume :=
    eLpNorm_congr_norm_ae g.continuous.aestronglyMeasurable
      hψ.continuous.aestronglyMeasurable (.of_forall fun y => by rw [hg]; simp)
  have h := schwartz_sup f hR x
  rw [hf, Complex.norm_real, Real.norm_eq_abs, hn hφ.1 hf] at h
  refine h.trans ?_
  have hR' := Real.rpow_nonneg hR.le (-(1 / 2) : ℝ)
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => ?_) hR')) ENNReal.toReal_nonneg
  rw [hn (hsm (hsm hφ.1 j) j) (hD j)]
  exact Finset.single_le_sum
    (f := fun k => (eLpNorm (partialDeriv k (partialDeriv j φ)) 2 volume).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)

/-- Agmon-type sup bound: a function in `H²(ℝ³)` has a continuous representative `W'` with
`|W'| ≤ C (R^{3/2} ‖W‖₂ + R^{-1/2} ‖D²W‖₂)` for every `R ≥ 1`. -/
private theorem sup_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : E 3 → ℝ) (DW : Fin 3 → E 3 → ℝ)
    (D2W : Fin 3 → Fin 3 → E 3 → ℝ), MemLp W 2 →
    (∀ i, MemLp (DW i) 2 ∧ IsWeakPartialDerivOn Set.univ i W (DW i)) →
    (∀ i j, MemLp (D2W i j) 2 ∧ IsWeakPartialDerivOn Set.univ j (DW i) (D2W i j)) →
    ∃ W' : E 3 → ℝ, Continuous W' ∧ W =ᵐ[volume] W' ∧ ∀ R ≥ 1, ∀ x, |W' x| ≤
      C * (R ^ (3 / 2 : ℝ) * (eLpNorm W 2 volume).toReal + R ^ (-(1 / 2) : ℝ) *
        ∑ i, ∑ j, (eLpNorm (D2W i j) 2 volume).toReal) := by
  set C := (eLpNorm (kern 1) 2 volume).toReal with hCdef
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  refine ⟨C, hC, fun W DW D2W hW hDW hD2W => ?_⟩
  obtain ⟨φ, hφ, hφW, hφD⟩ := exists_test_approx2 hW (fun i => (hDW i).1)
    (fun i j => (hD2W i j).1) (fun i => (hDW i).2) (fun i j => (hD2W i j).2)
  have hsm {g : E 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) : ContDiff ℝ ∞ (partialDeriv i g) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hm m : MemLp (φ m) 2 := (hφ m).1.continuous.memLp_of_hasCompactSupport (hφ m).2.1
  have hmD m i j : MemLp (partialDeriv j (partialDeriv i (φ m))) 2 :=
    (hsm (hsm (hφ m).1 i) j).continuous.memLp_of_hasCompactSupport
      (((hφ m).2.1.fderiv_apply ℝ _).fderiv_apply ℝ _)
  let p m := (eLpNorm (φ m - W) 2 volume).toReal
  let q m i j := (eLpNorm (partialDeriv j (partialDeriv i (φ m)) - D2W i j) 2 volume).toReal
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hφW
    rwa [ENNReal.toReal_zero] at h
  have hq0 i j : Tendsto (fun m => q m i j) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hφD i j)
    rwa [ENNReal.toReal_zero] at h
  have tri {f g k : E 3 → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (hk : MemLp k 2) :
      (eLpNorm (f - g) 2 volume).toReal ≤ (eLpNorm (f - k) 2 volume).toReal +
        (eLpNorm (g - k) 2 volume).toReal := by
    have h : f - g = (f - k) - (g - k) := by abel
    rw [h, ← ENNReal.toReal_add (hf.sub hk).eLpNorm_ne_top (hg.sub hk).eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hf.sub hk).eLpNorm_ne_top,
      (hg.sub hk).eLpNorm_ne_top⟩) (eLpNorm_sub_le (by norm_num))
  have tri2 {f g : E 3 → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
      (eLpNorm f 2 volume).toReal ≤ (eLpNorm (f - g) 2 volume).toReal +
        (eLpNorm g 2 volume).toReal := by
    rw [← ENNReal.toReal_add (hf.sub hg).eLpNorm_ne_top hg.eLpNorm_ne_top]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hf.sub hg).eLpNorm_ne_top,
      hg.eLpNorm_ne_top⟩) ?_
    simpa using eLpNorm_add_le (f := f - g) (g := g) (p := 2) (μ := volume) (by norm_num)
  let e m := C * (p m + ∑ i, ∑ j, q m i j)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa using (hp0.add (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => hq0 i j)).const_mul C
  have hcau m l x : |φ m x - φ l x| ≤ e m + e l := by
    have ht : IsTestFunctionOn Set.univ (φ m - φ l) :=
      ⟨(hφ m).1.sub (hφ l).1, (hφ m).2.1.sub (hφ l).2.1, Set.subset_univ _⟩
    have h := test_sup ht one_pos x
    have hsub {f g : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
        partialDeriv i (f - g) = partialDeriv i f - partialDeriv i g := by
      ext y
      have := ((hf.differentiable (by simp) y).hasFDerivAt.sub
        (hg.differentiable (by simp) y).hasFDerivAt).fderiv
      exact congrArg (fun T : E 3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) this
    simp only [Real.one_rpow, one_mul, hsub (hφ m).1 (hφ l).1,
      hsub (hsm (hφ m).1 _) (hsm (hφ l).1 _)] at h
    refine h.trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h1 := tri (hm m) (hm l) hW
    have h2 : ∑ i, ∑ j, (eLpNorm (partialDeriv j (partialDeriv i (φ m)) -
        partialDeriv j (partialDeriv i (φ l))) 2 volume).toReal ≤
        ∑ i, ∑ j, q m i j + ∑ i, ∑ j, q l i j := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        tri (hmD m i j) (hmD l i j) (hD2W i j).1
    linarith
  have hlimex x : ∃ y, Tendsto (fun m => φ m x) atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := (he0.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    exact ⟨N, fun m hm => by
      rw [Real.dist_eq]
      linarith [hcau m N x, hN m hm, hN N le_rfl]⟩
  choose W' hW' using hlimex
  have hu m x : |φ m x - W' x| ≤ e m := by
    have h1 : Tendsto (fun l => |φ m x - φ l x|) atTop (𝓝 |φ m x - W' x|) :=
      (tendsto_const_nhds.sub (hW' x)).abs
    have h2 : Tendsto (fun l => e m + e l) atTop (𝓝 (e m)) := by
      simpa using tendsto_const_nhds.add he0
    exact le_of_tendsto_of_tendsto' h1 h2 fun l => hcau m l x
  have hunif : TendstoUniformly φ W' atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [he0.eventually (gt_mem_nhds hε)] with m hm x
    rw [dist_comm, Real.dist_eq]
    exact (hu m x).trans_lt hm
  refine ⟨W', hunif.continuous (.of_forall fun m => (hφ m).1.continuous), ?_, fun R hR x => ?_⟩
  · obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hφW
      ).exists_seq_tendsto_ae
    filter_upwards [hae] with x hx
    exact tendsto_nhds_unique hx ((hW' x).comp hns.tendsto_atTop)
  · have hR0 : 0 < R := one_pos.trans_le hR
    have hb m : |φ m x| ≤ C * (R ^ (3 / 2 : ℝ) * (p m + (eLpNorm W 2 volume).toReal) +
        R ^ (-(1 / 2) : ℝ) * ∑ i, ∑ j, (q m i j + (eLpNorm (D2W i j) 2 volume).toReal)) := by
      refine (test_sup (hφ m) hR0 x).trans ?_
      gcongr
      · exact tri2 (hm m) hW
      · exact tri2 (hmD m _ _) (hD2W _ _).1
    refine le_of_tendsto_of_tendsto' (hW' x).abs ?_ hb
    have hz := ((hp0.add_const (eLpNorm W 2 volume).toReal).const_mul (R ^ (3 / 2 : ℝ))).add
      ((tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
        (hq0 i j).add_const (eLpNorm (D2W i j) 2 volume).toReal).const_mul
          (R ^ (-(1 / 2) : ℝ)))
    simpa only [zero_add] using hz.const_mul C

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.StrongSolution

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Smooth inverse function theorem on an open set. -/
private theorem exists_smooth_openPartialHomeomorph {U : Set V} (hU : IsOpen U) {f : V → V}
    (hf : ContDiffOn ℝ ∞ f U) {x : V} (hx : x ∈ U) (L : V ≃L[ℝ] V)
    (hL : HasFDerivAt f (L : V →L[ℝ] V) x) :
    ∃ e : OpenPartialHomeomorph V V, x ∈ e.source ∧ e.source ⊆ U ∧ (∀ y, e y = f y) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  let e₀ := hfx.toOpenPartialHomeomorph f hL (by simp)
  have he₀ : (e₀ : V → V) = f := hfx.toOpenPartialHomeomorph_coe hL (by simp)
  have hxe : x ∈ e₀.source := hfx.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  let S : Set V := U ∩ fderiv ℝ f ⁻¹' range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V)
  have hS : IsOpen S := hcont.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hxS : x ∈ S := ⟨hx, ⟨L, hL.fderiv.symm⟩⟩
  refine ⟨e₀.restrOpen S hS, ?_, ?_, fun y => ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hxe, hxS⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]; exact fun y hy => hy.2.1
  · exact congrFun he₀ y
  · intro y hy
    set e := e₀.restrOpen S hS
    have hmem : e.symm y ∈ e.source := e.map_target hy
    rw [OpenPartialHomeomorph.restrOpen_source] at hmem
    obtain ⟨M, hM⟩ := hmem.2.2
    have hd : HasFDerivAt e (M : V →L[ℝ] V) (e.symm y) := by
      have h1 : (e : V → V) = f := he₀
      rw [h1, hM]
      exact ((hf.contDiffAt (hU.mem_nhds hmem.2.1)).differentiableAt (by simp)).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ e (e.symm y) := by
      have h1 : (e : V → V) = f := he₀
      rw [h1]
      exact hf.contDiffAt (hU.mem_nhds hmem.2.1)
    exact (e.contDiffAt_symm hy hd hc).contDiffWithinAt

/-- The map `w ↦ w + (c - 1) ⟪ν, w⟫ ν`. -/
private noncomputable def stretchL (ν : V) (c : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + (c - 1) • (innerSL ℝ ν).smulRight ν

omit [CompleteSpace V] in
private theorem stretchL_apply (ν : V) (c : ℝ) (w : V) : stretchL ν c w = w +
    ((c - 1) * ⟪ν, w⟫) • ν := by
  simp [stretchL, smul_smul]

/-- `stretchL` as an equivalence when `c ≠ 0` and `‖ν‖ = 1`. -/
private noncomputable def stretch {ν : V} (hν : ‖ν‖ = 1) {c : ℝ} (hc : c ≠ 0) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse (stretchL ν c) (stretchL ν c⁻¹)
    (fun w => by
      have h1 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
      simp only [stretchL_apply, inner_add_right, inner_smul_right, h1, add_assoc, ← add_smul]
      rw [add_eq_left]
      have : (c - 1) * ⟪ν, w⟫ + (c⁻¹ - 1) * (⟪ν, w⟫ + (c - 1) * ⟪ν, w⟫ * 1) = 0 := by
        field_simp; ring
      rw [this, zero_smul])
    (fun w => by
      have h1 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
      simp only [stretchL_apply, inner_add_right, inner_smul_right, h1, add_assoc, ← add_smul]
      rw [add_eq_left]
      have : (c⁻¹ - 1) * ⟪ν, w⟫ + (c - 1) * (⟪ν, w⟫ + (c⁻¹ - 1) * ⟪ν, w⟫ * 1) = 0 := by
        field_simp; ring
      rw [this, zero_smul])

omit [CompleteSpace V] in
private theorem coe_stretch {ν : V} (hν : ‖ν‖ = 1) {c : ℝ} (hc : c ≠ 0) :
    (stretch hν hc : V →L[ℝ] V) = stretchL ν c := rfl

/-- Projection onto the orthogonal complement of the unit vector `ν`. -/
private noncomputable def projL (ν : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (innerSL ℝ ν).smulRight ν

omit [CompleteSpace V] in
private theorem projL_apply (ν w : V) : projL ν w = w - ⟪ν, w⟫ • ν := by simp [projL]

omit [CompleteSpace V] in
private theorem inner_projL {ν : V} (hν : ‖ν‖ = 1) (w : V) : ⟪ν, projL ν w⟫ = 0 := by
  simp [projL_apply, inner_sub_right, inner_smul_right, hν]

omit [CompleteSpace V] in
private theorem projL_eq {ν w : V} (h : ⟪ν, w⟫ = 0) : projL ν w = w := by simp [projL_apply, h]

omit [CompleteSpace V] in
private theorem projL_nu {ν : V} (hν : ‖ν‖ = 1) : projL ν ν = 0 := by
  simp [projL_apply, hν]

omit [CompleteSpace V] in
private theorem norm_projL_add {ν : V} (hν : ‖ν‖ = 1) (y : V) {s : ℝ} (hs : |s| ≤ |⟪ν, y⟫|) :
    ‖projL ν y + s • ν‖ ≤ ‖y‖ := by
  have key (t : ℝ) : ‖projL ν y + t • ν‖ ^ 2 = ‖projL ν y‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm, inner_projL hν, norm_smul, hν]
    simp
  have hy : projL ν y + ⟪ν, y⟫ • ν = y := by simp [projL_apply]
  have h1 := key ⟪ν, y⟫
  rw [hy] at h1
  have h2 : s ^ 2 ≤ ⟪ν, y⟫ ^ 2 := sq_le_sq.mpr hs
  exact le_of_sq_le_sq (by rw [key, h1]; linarith) (norm_nonneg _)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem hasDerivAt_line [NormedSpace ℝ V] (y v : V) :
    HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem hasDerivAt_comp_line [NormedSpace ℝ V] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} {L : V →L[ℝ] F} {y : V} (hf : HasFDerivAt f L y) (v : V) :
    HasDerivAt (fun s : ℝ => f (y + s • v)) (L v) 0 := by
  have h1 := hasDerivAt_line y v
  generalize hc : (fun s : ℝ => y + s • v) = c at h1
  have hc0 : c 0 = y := by rw [← hc]; simp
  have h2 : HasFDerivAt f L (c 0) := by rw [hc0]; exact hf
  have h3 : (fun s : ℝ => f (y + s • v)) = f ∘ c := by rw [← hc]; rfl
  rw [h3]
  exact h2.comp_hasDerivAt (0 : ℝ) h1

private theorem exists_chart_of_defining {ρ : V → ℝ} (hρ : ContDiff ℝ ∞ ρ) {x₀ : V} (h0 : ρ x₀ = 0)
    (hd : fderiv ℝ ρ x₀ ≠ 0) :
    ∃ (ν : V) (Φ : OpenPartialHomeomorph V V) (r : ℝ), ‖ν‖ = 1 ∧ 0 < r ∧
      Φ.source = ball 0 r ∧ Φ 0 = x₀ ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ y ∈ Φ.source, (ρ (Φ y) < 0 ↔ ⟪ν, y⟫ < 0)) ∧
      (∀ y ∈ Φ.source, ⟪ν, y⟫ = 0 → ∀ w, ⟪ν, w⟫ = 0 →
        ⟪fderiv ℝ Φ y w, fderiv ℝ Φ y ν⟫ = 0) := by
  let N : V → V := fun x => (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ ρ x)
  have hN : ContDiff ℝ ∞ N :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
      (hρ.fderiv_right (m := ∞) (by simp))
  have hNi (x w : V) : ⟪N x, w⟫ = fderiv ℝ ρ x w := by
    simp [N, InnerProductSpace.toDual_symm_apply]
  have hN0 : N x₀ ≠ 0 := by
    intro h; apply hd; ext w; rw [← hNi, h]; simp
  set a : ℝ := ‖N x₀‖ with ha
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mpr hN0
  let ν : V := a⁻¹ • N x₀
  have hapos : 0 < a := norm_pos_iff.mpr hN0
  have hν : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hapos, ← ha]
    exact inv_mul_cancel₀ ha0
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hNν : N x₀ = a • ν := by simp [ν, smul_smul, ha0]
  have hρd (x : V) : HasFDerivAt ρ (fderiv ℝ ρ x) x :=
    (hρ.differentiable (by simp) x).hasFDerivAt
  -- the straightening map
  let G : V → V := fun x => projL ν (x - x₀) + ρ x • ν
  have hG : ContDiff ℝ ∞ G :=
    ((projL ν).contDiff.comp (contDiff_id.sub contDiff_const)).add (hρ.smul contDiff_const)
  have hGν (x : V) : ⟪ν, G x⟫ = ρ x := by
    simp only [G, inner_add_right, inner_projL hν, inner_smul_right, hνν]; ring
  have hG0 : G x₀ = 0 := by simp [G, h0]
  have hGd : HasFDerivAt G ((stretch hν ha0 : V ≃L[ℝ] V) : V →L[ℝ] V) x₀ := by
    have h1 : HasFDerivAt G (projL ν ∘L (ContinuousLinearMap.id ℝ V) +
        (fderiv ℝ ρ x₀).smulRight ν) x₀ :=
      ((projL ν).hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).add
        ((hρd x₀).smul_const ν)
    convert h1 using 1
    ext w
    simp only [coe_stretch, stretchL_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, projL_apply, ← hNi, hNν, inner_smul_left]
    simp only [conj_trivial]
    module
  obtain ⟨e, hxe, -, heG, hes⟩ := exists_smooth_openPartialHomeomorph isOpen_univ
    hG.contDiffOn (mem_univ x₀) _ hGd
  let g : V → V := e.symm
  have hgx : g 0 = x₀ := by
    have := e.left_inv hxe
    rwa [heG, hG0] at this
  have h0t : (0 : V) ∈ e.target := by
    have := e.map_source hxe
    rwa [heG, hG0] at this
  have hρg {z : V} (hz : z ∈ e.target) : ρ (g z) = ⟪ν, z⟫ := by
    rw [← hGν, ← heG]; exact congrArg _ (e.right_inv hz)
  -- the chart
  let U : Set V := projL ν ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (projL ν).continuous
  have h0U : (0 : V) ∈ U := by simp only [U, mem_preimage, map_zero]; exact h0t
  let Ψ : V → V := fun y => g (projL ν y) + ⟪ν, y⟫ • N (g (projL ν y))
  have hgp : ContDiffOn ℝ ∞ (fun y => g (projL ν y)) U :=
    hes.comp (projL ν).contDiff.contDiffOn fun y hy => hy
  have hΨ : ContDiffOn ℝ ∞ Ψ U :=
    hgp.add (((innerSL ℝ ν).contDiff.contDiffOn).smul (hN.comp_contDiffOn hgp))
  have hΨ0 : Ψ 0 = x₀ := by simp [Ψ, hgx]
  have hgd : HasFDerivAt g ((stretch hν (inv_ne_zero ha0) : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := by
    have hd1 : HasFDerivAt e ((stretch hν ha0 : V ≃L[ℝ] V) : V →L[ℝ] V) (e.symm 0) := by
      have h1 : (e : V → V) = G := funext heG
      rw [h1, show e.symm 0 = x₀ from hgx]; exact hGd
    have := e.hasFDerivAt_symm h0t hd1
    convert this using 1
    exact ContinuousLinearMap.ext fun w => rfl
  have hgpd : HasFDerivAt (fun y => g (projL ν y))
      (stretchL ν a⁻¹ ∘L projL ν) 0 := by
    have h1 : HasFDerivAt g (stretchL ν a⁻¹) (projL ν 0) := by rw [map_zero]; exact hgd
    exact h1.comp 0 (projL ν).hasFDerivAt
  have hΨd : HasFDerivAt Ψ ((stretch hν ha0 : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := by
    have hNd : HasFDerivAt N (fderiv ℝ N (g (projL ν 0))) (g (projL ν 0)) :=
      (hN.differentiable (by simp) _).hasFDerivAt
    have hNg : HasFDerivAt (fun y => N (g (projL ν y)))
        (fderiv ℝ N (g (projL ν 0)) ∘L (stretchL ν a⁻¹ ∘L projL ν)) 0 :=
      HasFDerivAt.comp (g := N) (f := fun y => g (projL ν y)) 0 hNd hgpd
    have hin : HasFDerivAt (fun y => ⟪ν, y⟫) (innerSL ℝ ν) (0 : V) := (innerSL ℝ ν).hasFDerivAt
    have h2 : HasFDerivAt (fun y => ⟪ν, y⟫ • N (g (projL ν y)))
        (⟪ν, (0 : V)⟫ • (fderiv ℝ N (g (projL ν 0)) ∘L (stretchL ν a⁻¹ ∘L projL ν)) +
          (innerSL ℝ ν).smulRight (N (g (projL ν 0)))) 0 := hin.smul hNg
    have h3 := hgpd.add h2
    refine h3.congr_fderiv ?_
    rw [inner_zero_right, zero_smul, zero_add, map_zero, hgx, hNν, coe_stretch]
    ext w
    change stretchL ν a⁻¹ (projL ν w) + ⟪ν, w⟫ • a • ν = stretchL ν a w
    rw [stretchL_apply, stretchL_apply, inner_projL hν, projL_apply]
    module
  obtain ⟨f, h0f, hfU, hfΨ, hfs⟩ := exists_smooth_openPartialHomeomorph hU hΨ h0U _ hΨd
  -- positivity of the normal derivative
  let q : V → ℝ := fun y => ⟪N (Ψ y), N (g (projL ν y))⟫
  have hq : ContinuousOn q U :=
    (hN.continuous.comp_continuousOn hΨ.continuousOn).inner
      (hN.continuous.comp_continuousOn hgp.continuousOn)
  have hq0 : 0 < q 0 := by
    simp only [q, hΨ0, map_zero, hgx, real_inner_self_eq_norm_sq]
    positivity
  have hopen : IsOpen (f.source ∩ q ⁻¹' Ioi 0) :=
    (hq.mono hfU).isOpen_inter_preimage f.open_source isOpen_Ioi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨h0f, hq0⟩
  have hsrc : (f.restrOpen (ball 0 r) isOpen_ball).source = ball 0 r := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr fun y hy => (hball hy).1
  have hcoe : ((f.restrOpen (ball 0 r) isOpen_ball : OpenPartialHomeomorph V V) : V → V) = Ψ :=
    funext hfΨ
  have hbU : ball (0 : V) r ⊆ U := fun y hy => hfU (hball hy).1
  have hΨz {y : V} (hy : y ∈ U) (h : ⟪ν, y⟫ = 0) : ρ (Ψ y) = 0 := by
    simp only [Ψ, h, zero_smul, add_zero]
    rw [hρg hy, inner_projL hν]
  refine ⟨ν, f.restrOpen (ball 0 r) isOpen_ball, r, hν, hr, hsrc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoe, hΨ0]
  · rw [hsrc, hcoe]; exact hΨ.mono hbU
  · have : (f.restrOpen (ball 0 r) isOpen_ball).target ⊆ f.target := by
      intro z hz
      have h1 := (f.restrOpen (ball 0 r) isOpen_ball).map_target hz
      rw [OpenPartialHomeomorph.restrOpen_source] at h1
      have h2 := f.map_source h1.1
      have h3 := (f.restrOpen (ball 0 r) isOpen_ball).right_inv hz
      exact h3 ▸ h2
    exact hfs.mono this
  · intro y hy
    rw [hsrc] at hy
    rw [hcoe]
    set t : ℝ := ⟪ν, y⟫ with ht
    set p : V := g (projL ν y) with hp
    let k : ℝ → ℝ := fun s => ρ (p + s • N p)
    have hkd (s : ℝ) : HasDerivAt k ⟪N (p + s • N p), N p⟫ s := by
      have h1 : HasDerivAt (fun s : ℝ => p + s • N p) (N p) s := by
        simpa using ((hasDerivAt_id s).smul_const (N p)).const_add p
      rw [hNi]
      exact (hρd _).comp_hasDerivAt s h1
    have hpos (s : ℝ) (hs : s ∈ Icc (-|t|) |t|) : 0 < ⟪N (p + s • N p), N p⟫ := by
      have hmem : projL ν y + s • ν ∈ ball (0 : V) r := by
        rw [mem_ball_zero_iff] at hy ⊢
        exact (norm_projL_add hν y (abs_le.mpr hs)).trans_lt hy
      have h1 : projL ν (projL ν y + s • ν) = projL ν y := by
        rw [map_add, map_smul, projL_nu hν, projL_eq (inner_projL hν y)]; simp
      have h2 : ⟪ν, projL ν y + s • ν⟫ = s := by
        rw [inner_add_right, inner_projL hν, inner_smul_right, hνν]; ring
      have h3 := (hball hmem).2
      simpa only [q, Ψ, mem_preimage, mem_Ioi, h1, h2, ← hp] using h3
    have hmono : StrictMonoOn k (Icc (-|t|) |t|) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun s _ => (hkd s).continuousAt.continuousWithinAt)
        (fun s hs => by rw [(hkd s).deriv]; exact hpos s (interior_subset hs))
    have hk0 : k 0 = 0 := by
      simp only [k, zero_smul, add_zero, hp]
      rw [hρg (hbU hy), inner_projL hν]
    have hkt : k t = ρ (Ψ y) := rfl
    rw [← hkt]
    conv_lhs => rw [← hk0]
    exact hmono.lt_iff_lt ⟨neg_abs_le t, le_abs_self t⟩
      ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
  · intro y hy hy0 w hw
    rw [hsrc] at hy
    rw [hcoe]
    have hdΨ : HasFDerivAt Ψ (fderiv ℝ Ψ y) y :=
      ((hΨ.contDiffAt (hU.mem_nhds (hbU hy))).differentiableAt (by simp)).hasFDerivAt
    have hcomp (v : V) : HasDerivAt (fun s : ℝ => Ψ (y + s • v)) (fderiv ℝ Ψ y v) 0 :=
      hasDerivAt_comp_line hdΨ v
    have hyp : projL ν y = y := projL_eq hy0
    have hΨy : Ψ y = g y := by simp [Ψ, hy0, hyp]
    have hn : fderiv ℝ Ψ y ν = N (Ψ y) := by
      have h1 : (fun s : ℝ => Ψ (y + s • ν)) = fun s : ℝ => g y + s • N (g y) := by
        funext s
        have h2 : projL ν (y + s • ν) = y := by rw [map_add, map_smul, projL_nu hν, hyp]; simp
        have h3 : ⟪ν, y + s • ν⟫ = s := by
          rw [inner_add_right, hy0, inner_smul_right, hνν]; ring
        simp only [Ψ, h2, h3]
      have h4 := hcomp ν
      rw [h1] at h4
      have h5 : HasDerivAt (fun s : ℝ => g y + s • N (g y)) (N (g y)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (N (g y))).const_add (g y)
      rw [h4.unique h5, hΨy]
    have ht : fderiv ℝ ρ (Ψ y) (fderiv ℝ Ψ y w) = 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ρ (Ψ (y + s • w)))
          (fderiv ℝ ρ (Ψ y) (fderiv ℝ Ψ y w)) 0 :=
        hasDerivAt_comp_line (f := fun z => ρ (Ψ z))
          (L := fderiv ℝ ρ (Ψ y) ∘L fderiv ℝ Ψ y) ((hρd (Ψ y)).comp y hdΨ) w
      have hev : ∀ᶠ s : ℝ in 𝓝 0, y + s • w ∈ ball (0 : V) r :=
        (hasDerivAt_line y w).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa using hy))
      have h3 : (fun s : ℝ => ρ (Ψ (y + s • w))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with s hs
        exact hΨz (hbU hs) (by rw [inner_add_right, hy0, inner_smul_right, hw]; ring)
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h3)
    rw [hn, real_inner_comm, hNi, ht]

end

private theorem exists_boundary_chart {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {x₀ : E 3}
    (hx : x₀ ∈ frontier Ω) :
    ∃ (ν : E 3) (Φ : OpenPartialHomeomorph (E 3) (E 3)) (r : ℝ), ‖ν‖ = 1 ∧ 0 < r ∧
      Φ.source = Metric.ball 0 r ∧ Φ 0 = x₀ ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ y ∈ Φ.source, (Φ y ∈ Ω ↔ inner ℝ ν y < 0)) ∧
      (∀ y ∈ Φ.source, inner ℝ ν y = 0 → ∀ w, inner ℝ ν w = 0 →
        inner ℝ (fderiv ℝ Φ y w) (fderiv ℝ Φ y ν) = 0) := by
  obtain ⟨ρ, hρ, rfl, hd⟩ := h.exists_definingFunction
  have ho : IsOpen {x | ρ x < 0} := isOpen_lt hρ.continuous continuous_const
  rw [ho.frontier_eq] at hx
  have h1 : ρ x₀ ≤ 0 := closure_lt_subset_le hρ.continuous continuous_const hx.1
  have h2 : ¬ρ x₀ < 0 := hx.2
  have h0 : ρ x₀ = 0 := le_antisymm h1 (not_lt.mp h2)
  exact exists_chart_of_defining hρ h0 (hd x₀ h0)

/-- Interior version: a translated ball inside `Ω`. -/
private theorem exists_interior_chart {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {x₀ : E 3}
    (hx : x₀ ∈ Ω) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball (0 : E 3) r, x₀ + y ∈ Ω := by
  obtain ⟨ρ, hρ, rfl, -⟩ := h.exists_definingFunction
  have ho : IsOpen {x | ρ x < 0} := isOpen_lt hρ.continuous continuous_const
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho x₀ hx
  exact ⟨r, hr, fun y hy => hb (by simpa [mem_ball_iff_norm] using hy)⟩

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

namespace Domains.Biology.CancerGenomics.StrongSolution.K1

/-- Interior points have a local chart, given by a translation. -/
private theorem exists_interior {Ω : Set (E 3)} (ho : IsOpen Ω) {x₀ : E 3} (hx : x₀ ∈ Ω) :
    ∃ r T q c L a J A θ U s, LChart Ω x₀ r T q c L a J A θ U s := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho x₀ hx
  have hmp : MeasurePreserving (fun y : E 3 => x₀ + y) volume volume :=
    measurePreserving_add_left volume x₀
  have hK : ∀ y ∈ closedBall (0 : E 3) (r / 2), x₀ + y ∈ Ω := fun y hy => hb (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall_zero_iff] at hy
    linarith)
  refine ⟨r / 2, fun y => x₀ + y, fun _ => ContinuousLinearMap.id ℝ _, 1, 1,
    fun i j _ => if i = j then 1 else 0, fun _ => 1, 1, 1, ball x₀ (r / 4), fun x => x - x₀,
    ⟨by positivity, ⟨isCompact_closedBall _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, one_pos, ?_, ?_, ?_, ?_,
      isOpen_ball, mem_ball_self (by positivity), ?_, ?_, ?_⟩⟩
  · exact (LipschitzWith.of_dist_le_mul fun x y => by simp).lipschitzOnWith
  · rw [ENNReal.coe_one, one_smul]
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply hmp.measurable hs, Measure.restrict_apply (hmp.measurable hs),
      Measure.restrict_apply hs,
      ← hmp.measure_preimage (hs.inter ho.measurableSet).nullMeasurableSet]
    exact measure_mono fun y hy => ⟨hy.1, hK y hy.2⟩
  · exact ae_of_all _ fun y => (hasFDerivAt_id y).const_add x₀
  · exact fun j i => aestronglyMeasurable_const
  · refine ae_of_all _ fun y j i => ?_
    by_cases h : i = j <;> simp [h]
  · intro i j x y
    simp
  · intro i j x
    split_ifs <;> simp
  · intro x ξ
    simp [Finset.sum_ite_eq, sq]
  · exact aestronglyMeasurable_const
  · exact ae_of_all _ fun y => by simp
  · intro Dv w hDv hw heq η hη hηt
    have hηc : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / 2))
        ((subset_tsupport _).trans (hηt.trans ball_subset_closedBall))
    let ψ (x : E 3) : ℝ := η (x - x₀)
    have hψ : ContDiff ℝ ∞ ψ := hη.comp (contDiff_id.sub contDiff_const)
    have hψc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subRight x₀)
    have hd (i : Fin 3) (x : E 3) : partialDeriv i ψ x = partialDeriv i η (x - x₀) := by
      have h1 : HasFDerivAt ψ ((fderiv ℝ η (x - x₀)).comp (ContinuousLinearMap.id ℝ _)) x :=
        ((hη.differentiable (by simp)) (x - x₀)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const x₀)
      rw [partialDeriv, h1.fderiv]
      rfl
    have h0 : ∀ y, x₀ + y ∉ Ω → η y = 0 ∧ ∀ i, partialDeriv i η y = 0 := fun y hy => by
      have h1 : y ∉ tsupport η := fun h => hy (hK y (ball_subset_closedBall (hηt h)))
      refine ⟨image_eq_zero_of_notMem_tsupport h1, fun i => ?_⟩
      have hz : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp h1
      simp [partialDeriv, hz.fderiv_eq]
    have e1 := heq ψ hψ hψc
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_] at e1
    · rw [← hmp.integral_comp (MeasurableEquiv.addLeft x₀).measurableEmbedding
          (fun x => ∑ i, Dv i x * partialDeriv i ψ x),
        ← hmp.integral_comp (MeasurableEquiv.addLeft x₀).measurableEmbedding
          (fun x => w x * ψ x)] at e1
      simp only [hd, add_sub_cancel_left, ψ] at e1
      simp only [one_mul]
      rw [← e1]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [pullGrad, Finset.sum_ite_eq]
    · have := (h0 (x - x₀) (by simpa using hx)).1
      simp [ψ, this]
    · have := (h0 (x - x₀) (by simpa using hx)).2
      simp [hd, this]
  · exact (continuous_id.sub continuous_const).continuousOn
  · intro x hx
    have := hx.2
    rw [mem_ball, dist_eq_norm] at this
    rw [mem_ball_zero_iff]
    linarith
  · intro x _
    simp
end Domains.Biology.CancerGenomics.StrongSolution.K1

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

namespace Domains.Biology.CancerGenomics.StrongSolution.K2

/-- Gluing Lipschitz functions across a hyperplane. -/
private theorem lip_glue {F : Type*} [NormedAddCommGroup F] {K : Set (E 3)} (hK : Convex ℝ K)
    {ν : E 3}
    {g₁ g₂ : E 3 → F} {C₁ C₂ : ℝ≥0} (h₁ : LipschitzOnWith C₁ g₁ K) (h₂ : LipschitzOnWith C₂ g₂ K)
    (hag : ∀ y ∈ K, inner ℝ ν y = 0 → g₁ y = g₂ y) :
    LipschitzOnWith (C₁ + C₂) (fun y => if inner ℝ ν y < 0 then g₁ y else g₂ y) K := by
  have cross : ∀ x ∈ K, ∀ y ∈ K, inner ℝ ν x < 0 → 0 ≤ inner ℝ ν y →
      dist (g₁ x) (g₂ y) ≤ (C₁ + C₂ : ℝ) * dist x y := by
    intro x hx y hy h1 h2
    set t : ℝ := -inner ℝ ν x / (inner ℝ ν y - inner ℝ ν x) with ht
    have hd : 0 < inner ℝ ν y - inner ℝ ν x := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    set m : E 3 := x + t • (y - x) with hm
    have hmK : m ∈ K := hK.add_smul_sub_mem hx hy ⟨ht0, ht1⟩
    have hm0 : inner ℝ ν m = 0 := by
      rw [hm, inner_add_right, inner_smul_right, inner_sub_right, ht]
      field_simp
      ring
    have d1 : dist x m ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, hm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht0, norm_sub_rev x y]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have d2 : dist m y ≤ dist x y := by
      have : m - y = (1 - t) • (x - y) := by rw [hm]; module
      rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    calc dist (g₁ x) (g₂ y) ≤ dist (g₁ x) (g₁ m) + dist (g₂ m) (g₂ y) := by
          rw [← hag m hmK hm0]; exact dist_triangle _ _ _
      _ ≤ C₁ * dist x m + C₂ * dist m y :=
          add_le_add (h₁.dist_le_mul x hx m hmK) (h₂.dist_le_mul m hmK y hy)
      _ ≤ C₁ * dist x y + C₂ * dist x y := by gcongr
      _ = _ := by ring
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [NNReal.coe_add]
  have p1 : 0 ≤ (C₁ : ℝ) * dist x y := by positivity
  have p2 : 0 ≤ (C₂ : ℝ) * dist x y := by positivity
  by_cases h1 : inner ℝ ν x < 0 <;> by_cases h2 : inner ℝ ν y < 0
  · simp only [h1, h2, ite_true]
    linarith [h₁.dist_le_mul x hx y hy]
  · simp only [h1, h2, ite_true, ite_false]
    exact cross x hx y hy h1 (not_lt.1 h2)
  · simp only [h1, h2, ite_true, ite_false]
    rw [dist_comm, dist_comm x y]
    exact cross y hy x hx h2 (not_lt.1 h1)
  · simp only [h1, h2, ite_false]
    linarith [h₂.dist_le_mul x hx y hy]

/-- A Lipschitz cut-off times a function Lipschitz on the support is Lipschitz. -/
private theorem lip_mul {K : Set (E 3)} (hK : IsCompact K) {κ g : E 3 → ℝ} {Cκ Cg : ℝ≥0}
    (hκ : LipschitzWith Cκ κ) (hκK : ∀ x, x ∉ K → κ x = 0) (hg : LipschitzOnWith Cg g K) :
    ∃ C, LipschitzWith C (fun x => κ x * g x) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn hκ.continuous.continuousOn
  have key : ∀ x y : E 3, y ∈ K → |κ x * g x - κ y * g y| ≤
      (max M 0 * Cκ + max M' 0 * Cg) * dist x y := by
    intro x y hy
    have h1 : |κ x - κ y| ≤ Cκ * dist x y := hκ.dist_le_mul x y
    have h2 : ∀ z ∈ K, |g z| ≤ max M 0 := fun z hz => (hM z hz).trans (le_max_left _ _)
    have h3 : 0 ≤ max M 0 := le_max_right _ _
    have h4 : 0 ≤ max M' 0 * Cg * dist x y := by positivity
    by_cases hx : x ∈ K
    · have h5 : |g x - g y| ≤ Cg * dist x y := hg.dist_le_mul x hx y hy
      have h6 : |κ y| ≤ max M' 0 := (hM' y hy).trans (le_max_left _ _)
      have e : κ x * g x - κ y * g y = (κ x - κ y) * g x + κ y * (g x - g y) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h7 := mul_le_mul h1 (h2 x hx) (abs_nonneg _) (by positivity)
      have h8 := mul_le_mul h6 h5 (abs_nonneg _) (le_max_right _ _)
      linarith
    · rw [hκK x hx] at h1 ⊢
      have e : 0 * g x - κ y * g y = (0 - κ y) * g y := by ring
      rw [e, abs_mul]
      have h7 := mul_le_mul h1 (h2 y hy) (abs_nonneg _) (by positivity)
      linarith
  refine ⟨(max M 0 * Cκ + max M' 0 * Cg).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  by_cases hy : y ∈ K
  · exact key x y hy
  by_cases hx : x ∈ K
  · rw [abs_sub_comm, dist_comm]
    exact key y x hx
  · rw [hκK x hx, hκK y hy]
    have : 0 ≤ (max M 0 * Cκ + max M' 0 * Cg) * dist x y := by positivity
    simpa using this

/-- Transformation of the weak Neumann equation by a chart, on the lower half ball. -/
private theorem half {Ω P : Set (E 3)} (hΩ : MeasurableSet Ω)
    {Φ : OpenPartialHomeomorph (E 3) (E 3)}
    (hs : ContDiffOn ℝ ∞ Φ Φ.source) (hi : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hP : MeasurableSet P) (hPs : P ⊆ Φ.source) (hPΩ : MapsTo Φ P Ω) {B : Set (E 3)}
    (hBs : B ⊆ Φ.source) (hBP : ∀ y ∈ B, Φ y ∈ Ω → y ∈ P) {Dv : Fin 3 → E 3 → ℝ} {w : E 3 → ℝ}
    (hDv : ∀ i, MemLp (Dv i) 2 (volume.restrict Ω)) (hw : MemLp w 2 (volume.restrict Ω))
    (heq : ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x in Ω, ∑ i, Dv i x * partialDeriv i ψ x = -∫ x in Ω, w x * ψ x)
    {η : E 3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηB : tsupport η ⊆ B) :
    IntegrableOn (fun y => |(fderiv ℝ Φ y).det| * ∑ k, Dv k (Φ y) *
      fderiv ℝ η y (fderiv ℝ Φ.symm (Φ y) (EuclideanSpace.single k 1))) P ∧
    IntegrableOn (fun y => |(fderiv ℝ Φ y).det| * (w (Φ y) * η y)) P ∧
    ∫ y in P, |(fderiv ℝ Φ y).det| * ∑ k, Dv k (Φ y) *
      fderiv ℝ η y (fderiv ℝ Φ.symm (Φ y) (EuclideanSpace.single k 1)) =
      -∫ y in P, |(fderiv ℝ Φ y).det| * (w (Φ y) * η y) := by
  classical
  let Ψ : E 3 → ℝ := Φ.target.indicator (η ∘ Φ.symm)
  let Z : Set (E 3) := Φ '' tsupport η
  have hZc : IsCompact Z := hηc.isCompact.image_of_continuousOn
    (Φ.continuousOn.mono (hηB.trans hBs))
  have hZ0 : ∀ x, x ∉ Z → Ψ x = 0 := fun x hx => by
    by_cases hxt : x ∈ Φ.target
    · simp only [Ψ, indicator_of_mem hxt, Function.comp_apply]
      refine image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, Φ.right_inv hxt⟩
    · simp only [Ψ, indicator_of_notMem hxt]
  have hloc : ∀ x, x ∉ Z → Ψ =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [hZc.isClosed.isOpen_compl.mem_nhds hx] with z hz using hZ0 z hz
  have hloc' : ∀ x ∈ Φ.target, Ψ =ᶠ[𝓝 x] η ∘ Φ.symm := fun x hx => by
    filter_upwards [Φ.open_target.mem_nhds hx] with z hz using indicator_of_mem hz _
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Φ.target
    · exact ((hη.contDiffAt).comp x (hi.contDiffAt
        (Φ.open_target.mem_nhds hx))).congr_of_eventuallyEq (hloc' x hx)
    · have : x ∉ Z := fun ⟨y, hy, hyx⟩ => hx (hyx ▸ Φ.map_source (hBs (hηB hy)))
      exact contDiffAt_const.congr_of_eventuallyEq (hloc x this)
  have hΨc : HasCompactSupport Ψ := HasCompactSupport.of_support_subset_isCompact hZc fun x hx => by
    by_contra h
    exact hx (hZ0 x h)
  have hd : ∀ y ∈ Φ.source, ∀ k, partialDeriv k Ψ (Φ y) =
      fderiv ℝ η y (fderiv ℝ Φ.symm (Φ y) (EuclideanSpace.single k 1)) := fun y hy k => by
    have ht := Φ.map_source hy
    have h1 : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (Φ y)) (Φ y) :=
      ((hi.contDiffAt (Φ.open_target.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt η (fderiv ℝ η y) (Φ.symm (Φ y)) := by
      rw [Φ.left_inv hy]
      exact (hη.differentiable (by simp) y).hasFDerivAt
    rw [partialDeriv, (hloc' _ ht).fderiv_eq, (h2.comp (Φ y) h1).fderiv]
    rfl
  have hv : ∀ y ∈ Φ.source, Ψ (Φ y) = η y := fun y hy => by
    simp only [Ψ, indicator_of_mem (Φ.map_source hy), Function.comp_apply, Φ.left_inv hy]
  have hder : ∀ y ∈ P, HasFDerivWithinAt Φ (fderiv ℝ Φ y) P y := fun y hy =>
    ((hs.contDiffAt (Φ.open_source.mem_nhds (hPs hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn Φ P := Φ.injOn.mono hPs
  have hsub : Φ '' P ⊆ Ω := hPΩ.image_subset
  have hout : ∀ x ∈ Ω \ Φ '' P, x ∉ Z := fun x hx ⟨y, hy, hyx⟩ =>
    hx.2 ⟨y, hBP y (hηB hy) (hyx ▸ hx.1), hyx⟩
  have hΨ2 : MemLp Ψ 2 (volume.restrict Ω) :=
    (hΨ.continuous.memLp_of_hasCompactSupport hΨc).restrict _
  have hΨD (i : Fin 3) : MemLp (partialDeriv i Ψ) 2 (volume.restrict Ω) :=
    (((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hΨc.fderiv_apply ℝ _)).restrict _
  have i1 : IntegrableOn (fun x => ∑ i, Dv i x * partialDeriv i Ψ x) Ω :=
    integrable_finsetSum _ fun i _ => (hDv i).integrable_mul (hΨD i)
  have i2 : IntegrableOn (fun x => w x * Ψ x) Ω := hw.integrable_mul hΨ2
  have e1 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hsub
    (f := fun x => ∑ i, Dv i x * partialDeriv i Ψ x) (μ := volume) fun x hx => by
      simp [partialDeriv, (hloc x (hout x hx)).fderiv_eq]
  have e2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hsub
    (f := fun x => w x * Ψ x) (μ := volume) fun x hx => by simp [hZ0 x (hout x hx)]
  have c1 : EqOn (fun y => |(fderiv ℝ Φ y).det| • ∑ i, Dv i (Φ y) * partialDeriv i Ψ (Φ y))
      (fun y => |(fderiv ℝ Φ y).det| * ∑ k, Dv k (Φ y) *
      fderiv ℝ η y (fderiv ℝ Φ.symm (Φ y) (EuclideanSpace.single k 1))) P := fun y hy => by
    simp only [smul_eq_mul, hd y (hPs hy)]
  have c2 : EqOn (fun y => |(fderiv ℝ Φ y).det| • (w (Φ y) * Ψ (Φ y)))
      (fun y => |(fderiv ℝ Φ y).det| * (w (Φ y) * η y)) P := fun y hy => by
    simp only [smul_eq_mul, hv y (hPs hy)]
  refine ⟨?_, ?_, ?_⟩
  · exact ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hP hder hinj _).1
      (i1.mono_set hsub)).congr_fun c1 hP
  · exact ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hP hder hinj _).1
      (i2.mono_set hsub)).congr_fun c2 hP
  · have := heq Ψ hΨ hΨc
    rw [e1, e2, integral_image_eq_integral_abs_det_fderiv_smul volume hP hder hinj,
      integral_image_eq_integral_abs_det_fderiv_smul volume hP hder hinj,
      setIntegral_congr_fun hP c1, setIntegral_congr_fun hP c2] at this
    exact this

end Domains.Biology.CancerGenomics.StrongSolution.K2

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (IsH1)
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (smoothDomain_isOpen exists_smooth_approx)

namespace Domains.Biology.CancerGenomics.StrongSolution.K3

/-- Lipschitz images of null sets are null. -/
private theorem image_null {T : E 3 → E 3} {K N : Set (E 3)} {L : ℝ≥0} (h : LipschitzOnWith L T K)
    (hN : volume N = 0) : volume (T '' (N ∩ K)) = 0 := by
  have h1 : (volume : Measure (E 3)) ≪ μH[Module.finrank ℝ (E 3)] :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h2 : (μH[Module.finrank ℝ (E 3)] : Measure (E 3)) ≪ volume :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  refine h1 (le_antisymm ?_ bot_le)
  refine ((h.mono inter_subset_right).hausdorffMeasure_image_le (Nat.cast_nonneg _)).trans ?_
  have : μH[Module.finrank ℝ (E 3)] (N ∩ K) = 0 := h2 (measure_mono_null inter_subset_left hN)
  rw [this, mul_zero]

private theorem ae_transfer {Ω U : Set (E 3)} {x₀ : E 3} {r : ℝ} {T : E 3 → E 3}
    {q : E 3 → E 3 →L[ℝ] E 3} {c L : ℝ≥0} {a : Fin 3 → Fin 3 → E 3 → ℝ} {J : E 3 → ℝ} {A θ : ℝ}
    {s : E 3 → E 3} (h : LChart Ω x₀ r T q c L a J A θ U s) (hΩ : MeasurableSet Ω)
    {v W : E 3 → ℝ}
    (hW : ∀ᵐ y, y ∈ ball (0 : E 3) (r / 2) → v (T y) = W y) :
    ∀ᵐ x ∂volume.restrict Ω, x ∈ U → v x = W (s x) := by
  have h0 := image_null h.fold.lip (N := {y | ¬(y ∈ ball (0 : E 3) (r / 2) → v (T y) = W y)}) hW
  have h1 : ∀ᵐ x : E 3, x ∈ closure Ω ∩ U → v x = W (s x) := by
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hx
    obtain ⟨hx, hne⟩ := hx
    refine ⟨s x, ⟨?_, ball_subset_closedBall (ball_subset_ball (by linarith [h.r_pos])
      (h.s_mem x hx))⟩, h.T_s x hx⟩
    simp only [mem_ofPred_eq, not_forall]
    exact ⟨h.s_mem x hx, by rwa [h.T_s x hx]⟩
  filter_upwards [ae_restrict_of_ae h1, self_mem_ae_restrict hΩ] with x hx hx' hU
  exact hx ⟨subset_closure hx', hU⟩

/-- The real `L²` norm. -/
private noncomputable def N (f : E 3 → ℝ) (μ : Measure (E 3)) : ℝ := (eLpNorm f 2 μ).toReal

private theorem pull_bound {Ω K : Set (E 3)} {T : E 3 → E 3} {q : E 3 → E 3 →L[ℝ] E 3} {c L : ℝ≥0}
    (h : Fold Ω K T q c L) {B : ℝ} (hB : 0 ≤ B) {m : E 3 → ℝ} {mi : Fin 3 → E 3 → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict K)) (hmB : ∀ᵐ y ∂volume.restrict K, |m y| ≤ B)
    (hm0 : ∀ x, x ∉ K → m x = 0) (hi : ∀ i, AEStronglyMeasurable (mi i) (volume.restrict K))
    (hiB : ∀ i, ∀ᵐ y ∂volume.restrict K, |mi i y| ≤ B) (hi0 : ∀ i x, x ∉ K → mi i x = 0)
    {g : E 3 → ℝ} {gi : Fin 3 → E 3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (hgi : ∀ i, MemLp (gi i) 2 (volume.restrict Ω)) :
    MemLp (fun y => m y * g (T y) + ∑ i, mi i y * gi i (T y)) 2 volume ∧
      N (fun y => m y * g (T y) + ∑ i, mi i y * gi i (T y)) volume ≤
        B * (c : ℝ) ^ (1 / 2 : ℝ) *
          (N g (volume.restrict Ω) + ∑ i, N (gi i) (volume.restrict Ω)) := by
  have one {m g : E 3 → ℝ} (hm : AEStronglyMeasurable m (volume.restrict K))
      (hmB : ∀ᵐ y ∂volume.restrict K, |m y| ≤ B) (hm0 : ∀ x, x ∉ K → m x = 0)
      (hg : MemLp g 2 (volume.restrict Ω)) : MemLp (fun y => m y * g (T y)) 2 volume ∧
      N (fun y => m y * g (T y)) volume ≤ B * (c : ℝ) ^ (1 / 2 : ℝ) * N g (volume.restrict Ω) := by
    have h1 := h.memLp_comp hg
    have h2 := memLp_indicator_mul h hm hmB hm0 h1.1
    refine ⟨h2.1, ?_⟩
    have h3 := h2.2.trans (mul_le_mul_right h1.2 (ENNReal.ofReal B))
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by simp) hg.eLpNorm_ne_top)) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
      ← ENNReal.toReal_rpow] at h4
    simpa [N, mul_assoc] using h4
  have h0 := one hm hmB hm0 hg
  have hs := fun i => one (hi i) (hiB i) (hi0 i) (hgi i)
  have hS : MemLp (fun y => ∑ i, mi i y * gi i (T y)) 2 volume :=
    memLp_finsetSum _ fun i _ => (hs i).1
  refine ⟨h0.1.add hS, ?_⟩
  have t1 : N (fun y => m y * g (T y) + ∑ i, mi i y * gi i (T y)) volume ≤
      N (fun y => m y * g (T y)) volume + N (fun y => ∑ i, mi i y * gi i (T y)) volume := by
    unfold N
    rw [← ENNReal.toReal_add h0.1.eLpNorm_ne_top hS.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h0.1.eLpNorm_ne_top, hS.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (by norm_num))
  have t2 : N (fun y => ∑ i, mi i y * gi i (T y)) volume ≤
      ∑ i, N (fun y => mi i y * gi i (T y)) volume := by
    unfold N
    rw [← ENNReal.toReal_sum fun i _ => (hs i).1.eLpNorm_ne_top]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => (hs i).1.eLpNorm_ne_top) ?_
    have : (fun y => ∑ i, mi i y * gi i (T y)) = ∑ i, fun y => mi i y * gi i (T y) := by
      funext y; simp
    rw [this]
    exact eLpNorm_sum_le (by norm_num)
  calc _ ≤ _ := t1
    _ ≤ _ := add_le_add h0.2 (t2.trans (Finset.sum_le_sum fun i _ => (hs i).2))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Energy bound for the gradient. -/
private theorem grad_bound {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) {v w : E 3 → ℝ}
    {Dv : Fin 3 → E 3 → ℝ} (hv : IsH1 Ω v Dv) (hw : MemLp w 2 (volume.restrict Ω))
    (heq : ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x in Ω, ∑ i, Dv i x * partialDeriv i ψ x = -∫ x in Ω, w x * ψ x) (i : Fin 3) :
    N (Dv i) (volume.restrict Ω) ≤ N v (volume.restrict Ω) + N w (volume.restrict Ω) := by
  obtain ⟨φ, hφ, hφv, hφD⟩ := exists_smooth_approx hΩ hv
  have hc (f : E 3 → ℝ) (hf : MemLp f 2 (volume.restrict Ω)) :
      ∫ x in Ω, f x * f x = N f (volume.restrict Ω) ^ 2 := by
    have h1 := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have h2 : 0 ≤ ∫ x in Ω, f x * f x := integral_nonneg fun x => mul_self_nonneg _
    have h3 : (∫ x in Ω, ‖f x‖ ^ (2 : ℝ≥0∞).toReal) = ∫ x in Ω, f x * f x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [← sq]
    rw [N, h1, h3, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
      ← Real.rpow_natCast, ← Real.rpow_mul h2]
    norm_num
  have hφ2 (k : ℕ) : MemLp (φ k) 2 (volume.restrict Ω) :=
    ((hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2).restrict _
  have hφD2 (k : ℕ) (i : Fin 3) : MemLp (partialDeriv i (φ k)) 2 (volume.restrict Ω) :=
    ((((hφ k).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hφ k).2.fderiv_apply ℝ _)).restrict _
  have pair {f : ℕ → E 3 → ℝ} {g ψ : E 3 → ℝ} (hf : ∀ k, MemLp (f k) 2 (volume.restrict Ω))
      (hg : MemLp g 2 (volume.restrict Ω)) (hψ : MemLp ψ 2 (volume.restrict Ω))
      (h : Tendsto (fun k => eLpNorm (f k - g) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun k => ∫ x in Ω, ψ x * f k x) atTop (𝓝 (∫ x in Ω, ψ x * g x)) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg (fi := atTop)).mpr h
    have he {g : E 3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
        inner ℝ (hψ.toLp ψ) (hg.toLp g) = ∫ x in Ω, ψ x * g x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      simp [hx, hy, mul_comm]
    simpa only [he] using (tendsto_const_nhds (x := hψ.toLp ψ)).inner (𝕜 := ℝ) h1
  have hl : Tendsto (fun k => ∑ i, ∫ x in Ω, Dv i x * partialDeriv i (φ k) x) atTop
      (𝓝 (∑ i, ∫ x in Ω, Dv i x * Dv i x)) :=
    tendsto_finsetSum _ fun i _ => pair (fun k => hφD2 k i) (hv.2 i).1 (hv.2 i).1 (hφD i)
  have hr := (pair hφ2 hv.1 hw hφv).neg
  have hk (k : ℕ) : ∑ i, ∫ x in Ω, Dv i x * partialDeriv i (φ k) x = -∫ x in Ω, w x * φ k x := by
    rw [← heq _ (hφ k).1 (hφ k).2]
    exact (integral_finsetSum _ fun i _ => (hv.2 i).1.integrable_mul (hφD2 k i)).symm
  have key := tendsto_nhds_unique hl (hr.congr fun k => (hk k).symm)
  have hcs : -∫ x in Ω, w x * v x ≤ N w (volume.restrict Ω) * N v (volume.restrict Ω) := by
    have h1 := abs_real_inner_le_norm (hw.toLp w) (hv.1.toLp v)
    rw [Lp.norm_toLp, Lp.norm_toLp, L2.inner_def] at h1
    refine le_trans (le_trans (neg_le_abs _) (le_of_eq ?_)) h1
    congr 1
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hv.1.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  have hi : N (Dv i) (volume.restrict Ω) ^ 2 ≤ ∑ i, ∫ x in Ω, Dv i x * Dv i x := by
    rw [← hc _ (hv.2 i).1]
    exact Finset.single_le_sum (f := fun i => ∫ x in Ω, Dv i x * Dv i x)
      (fun j _ => integral_nonneg fun x => mul_self_nonneg _) (Finset.mem_univ i)
  have n1 : 0 ≤ N v (volume.restrict Ω) := ENNReal.toReal_nonneg
  have n2 : 0 ≤ N w (volume.restrict Ω) := ENNReal.toReal_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_nonneg n1 n2]

private theorem integrable_of_zero {K : Set (E 3)} (hK : IsCompact K) {f : E 3 → ℝ}
    (hf : MemLp f 2 volume) (h0 : ∀ x, x ∉ K → f x = 0) : Integrable f volume := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h1 : IntegrableOn f K := (hf.restrict K).integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
    by_contra h; exact hx (h0 x h)).1 h1

/-- Local sup bound and continuity up to the boundary. -/
private theorem local_bound {Ω U : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) {x₀ : E 3} {r : ℝ}
    {T : E 3 → E 3} {q : E 3 → E 3 →L[ℝ] E 3} {c L : ℝ≥0} {a : Fin 3 → Fin 3 → E 3 → ℝ}
    {J : E 3 → ℝ} {A θ : ℝ} {s : E 3 → E 3} (h : LChart Ω x₀ r T q c L a J A θ U s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v w : E 3 → ℝ, IsNeumannLaplacian Ω v w → ∃ v' : E 3 → ℝ,
      ContinuousOn v' (closure Ω ∩ U) ∧ (∀ᵐ x ∂volume.restrict Ω, x ∈ U → v x = v' x) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ x ∈ closure Ω ∩ U, |v' x| ≤ C * (R ^ (3 / 2 : ℝ) *
        (eLpNorm v 2 (volume.restrict Ω)).toReal + R ^ (-(1 / 2) : ℝ) *
        ((eLpNorm v 2 (volume.restrict Ω)).toReal + (eLpNorm w 2 (volume.restrict Ω)).toReal)) := by
  have hr := h.r_pos
  set K : Set (E 3) := closedBall 0 r with hKdef
  have hKc : IsCompact K := h.fold.compact
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (h.a_bdd 0 0 0)
  let κb : ContDiffBump (0 : E 3) := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  let κ : E 3 → ℝ := κb
  have hκs : ContDiff ℝ ∞ κ := κb.contDiff
  have hκc : HasCompactSupport κ := κb.hasCompactSupport
  have hκt : tsupport κ ⊆ ball 0 r := by
    rw [show tsupport κ = closedBall 0 (3 * r / 4) from κb.tsupport_eq]
    exact closedBall_subset_ball (by linarith)
  have hκK : tsupport κ ⊆ K := hκt.trans ball_subset_closedBall
  have hκ1 : ∀ y ∈ ball (0 : E 3) (r / 2), κ y = 1 := fun y hy =>
    κb.one_of_mem_closedBall (ball_subset_closedBall hy)
  obtain ⟨Cκ, hκL⟩ := hκs.lipschitzWith_of_hasCompactSupport hκc (by simp)
  have hκ0 : ∀ x, x ∉ K → κ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hκK h')
  have hdc (i : Fin 3) : Continuous (partialDeriv i κ) :=
    (hκs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds (i : Fin 3) : ContDiff ℝ ∞ (partialDeriv i κ) :=
    (hκs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdt (i : Fin 3) : tsupport (partialDeriv i κ) ⊆ tsupport κ :=
    tsupport_fderiv_apply_subset ℝ _
  have hdcs (i : Fin 3) : HasCompactSupport (partialDeriv i κ) := hκc.fderiv_apply ℝ _
  have hd0 (i : Fin 3) : ∀ x, x ∉ K → partialDeriv i κ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hκK (hdt i h'))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |κ x| ≤ M) ∧ ∀ i x, |partialDeriv i κ x| ≤ M := by
    obtain ⟨M₀, h₀⟩ := hκc.exists_bound_of_continuous hκs.continuous
    choose M₁ h₁ using fun i => (hdcs i).exists_bound_of_continuous (hdc i)
    have hp : 0 ≤ ∑ i, |M₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨|M₀| + ∑ i, |M₁ i|, by positivity, fun x => ?_, fun i x => ?_⟩
    · exact (h₀ x).trans ((le_abs_self _).trans (by linarith))
    · refine (h₁ i x).trans ((le_abs_self _).trans ?_)
      have := Finset.single_le_sum (f := fun i => |M₁ i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      have := abs_nonneg M₀
      linarith
  obtain ⟨hM0, hMκ, hMd⟩ := hM
  have hac (i j : Fin 3) : Continuous (a i j) := by
    refine (LipschitzWith.of_dist_le_mul (K := A.toNNReal) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ hA0, Real.dist_eq, dist_eq_norm]
    exact h.a_lip i j x y
  -- the Lipschitz functions `mᵢ = ∑ⱼ aᵢⱼ ∂ⱼκ`
  let m (i : Fin 3) (y : E 3) : ℝ := ∑ j, a i j y * partialDeriv j κ y
  have hmL : ∃ Cm : ℝ≥0, ∀ i, LipschitzWith Cm (m i) := by
    choose Ld hLd using fun i => (hds i).lipschitzWith_of_hasCompactSupport (hdcs i) (by simp)
    have h1 (i j : Fin 3) : LipschitzWith (A.toNNReal * M.toNNReal + A.toNNReal * ∑ j, Ld j)
        (fun y => a i j y * partialDeriv j κ y) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have e1 : ((A.toNNReal * M.toNNReal + A.toNNReal * ∑ j, Ld j : ℝ≥0) : ℝ) =
          A * M + A * ∑ j, (Ld j : ℝ) := by
        push_cast
        rw [Real.coe_toNNReal _ hA0, Real.coe_toNNReal _ hM0]
      rw [e1, Real.dist_eq]
      have e2 : |partialDeriv j κ x - partialDeriv j κ y| ≤ (∑ j, (Ld j : ℝ)) * dist x y := by
        refine ((hLd j).dist_le_mul x y).trans ?_
        gcongr
        exact Finset.single_le_sum (f := fun j => (Ld j : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
          (Finset.mem_univ j)
      have e3 : a i j x * partialDeriv j κ x - a i j y * partialDeriv j κ y =
          (a i j x - a i j y) * partialDeriv j κ x +
            a i j y * (partialDeriv j κ x - partialDeriv j κ y) := by ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e4 := mul_le_mul (h.a_lip i j x y) (hMd j x) (abs_nonneg _) (by positivity)
      have e5 := mul_le_mul (h.a_bdd i j y) e2 (abs_nonneg _) hA0
      rw [← dist_eq_norm] at e4
      linarith
    refine ⟨∑ _j : Fin 3, (A.toNNReal * M.toNNReal + A.toNNReal * ∑ j, Ld j), fun i => ?_⟩
    have : m i = fun y => ∑ j, a i j y * partialDeriv j κ y := rfl
    rw [this]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_sum_sum_le _ _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa using (h1 i j).dist_le_mul x y
  obtain ⟨Cm, hmL⟩ := hmL
  have hmt (i : Fin 3) : tsupport (m i) ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hKc.isClosed
    by_contra hyK
    exact hy (Finset.sum_eq_zero fun j _ => by rw [hd0 j y hyK, mul_zero])
  have hm0 (i : Fin 3) : ∀ x, x ∉ K → m i x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hmt i h')
  have hmB (i : Fin 3) (y : E 3) : |m i y| ≤ 3 * A * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (Fin 3)), |a i j y * partialDeriv j κ y| ≤ A * M :=
      fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (h.a_bdd i j y) (hMd j y) (abs_nonneg _) hA0
    refine (Finset.sum_le_sum this).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  -- a common bound for all coefficients
  obtain ⟨B, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ : ∃ B : ℝ, 0 ≤ B ∧ (Cκ : ℝ) ≤ B ∧ M * L ≤ B ∧
      (Cm : ℝ) ≤ B ∧ 3 * A * M * L ≤ B ∧ M * A ≤ B ∧ 9 * (A * L * M) ≤ B ∧
      M ≤ B := by
    have p1 : 0 ≤ M * L := by positivity
    have p2 : 0 ≤ 3 * A * M * L := by positivity
    have p3 : 0 ≤ M * A := by positivity
    have p4 : 0 ≤ 9 * (A * L * M) := by positivity
    have p5 := Cκ.2
    have p6 := Cm.2
    refine ⟨Cκ + M * L + Cm + 3 * A * M * L + M * A + 9 * (A * L * M) + M,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [NNReal.val_eq_coe] at p5 p6
    all_goals linarith
  obtain ⟨C₂, hC₂, H2⟩ := h2_of_lipschitz a h.a_lip h.a_bdd h.θ_pos h.ell
  obtain ⟨C₁, hC₁, HS⟩ := sup_bound
  set D := B * (c : ℝ) ^ (1 / 2 : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C₁ * D * 4 + C₁ * 9 * C₂ * (52 * D), by positivity, fun v w hvw => ?_⟩
  obtain ⟨hv, hw, Dv, hDv, heq⟩ := hvw
  have hH1 : IsH1 Ω v Dv := ⟨hv, hDv⟩
  set nv := (eLpNorm v 2 (volume.restrict Ω)).toReal with hnv
  set nw := (eLpNorm w 2 (volume.restrict Ω)).toReal with hnw
  have hnv0 : 0 ≤ nv := ENNReal.toReal_nonneg
  have hnw0 : 0 ≤ nw := ENNReal.toReal_nonneg
  have hgr (i : Fin 3) : N (Dv i) (volume.restrict Ω) ≤ nv + nw := grad_bound hΩ hH1 hw heq i
  have hsum : ∑ i, N (Dv i) (volume.restrict Ω) ≤ 3 * (nv + nw) := by
    rw [Fin.sum_univ_three]
    linarith [hgr 0, hgr 1, hgr 2]
  let e (j : Fin 3) : E 3 := EuclideanSpace.single j 1
  have hκm : AEStronglyMeasurable κ (volume.restrict K) := hκs.continuous.aestronglyMeasurable
  have hqm (j i : Fin 3) := h.fold.q_meas j i
  let W (y : E 3) : ℝ := κ y * v (T y)
  let DW (j : Fin 3) (y : E 3) : ℝ := lineDeriv ℝ κ y (e j) * v (T y) +
    ∑ i, (κ y * q y (e j) i) * Dv i (T y)
  let G (i : Fin 3) (y : E 3) : ℝ := m i y * v (T y)
  let DG (i j : Fin 3) (y : E 3) : ℝ := lineDeriv ℝ (m i) y (e j) * v (T y) +
    ∑ l, (m i y * q y (e j) l) * Dv l (T y)
  let fc (l : Fin 3) (y : E 3) : ℝ := -∑ i, ∑ j, a i j y * q y (e j) l * partialDeriv i κ y
  let F (y : E 3) : ℝ := -(κ y * J y) * w (T y) + ∑ l, fc l y * Dv l (T y)
  have PW (j : Fin 3) := weakDeriv_mul_pull h.fold hΩ hκL hκK hH1 j
  have PG (i j : Fin 3) := weakDeriv_mul_pull h.fold hΩ (hmL i) (hmt i) hH1 j
  have hline {g : E 3 → ℝ} {Cg : ℝ≥0} (hg : LipschitzWith Cg g) (hgt : tsupport g ⊆ K) (j : Fin 3) :
      AEStronglyMeasurable (fun y => lineDeriv ℝ g y (e j)) (volume.restrict K) ∧
      (∀ᵐ y ∂volume.restrict K, |lineDeriv ℝ g y (e j)| ≤ Cg) ∧
      ∀ x, x ∉ K → lineDeriv ℝ g x (e j) = 0 := by
    refine ⟨(measurable_lineDeriv hg.continuous).aestronglyMeasurable, ae_of_all _ fun y => ?_,
      fun x hx => ?_⟩
    · simpa [e] using norm_lineDeriv_le_of_lipschitz ℝ hg (x₀ := y) (v := e j)
    · have hz : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h' => hx (hgt h')
      rw [hz.lineDeriv_eq]
      simp [lineDeriv]
  have BDW (j : Fin 3) : MemLp (DW j) 2 volume ∧ N (DW j) volume ≤
      D * (nv + ∑ i, N (Dv i) (volume.restrict Ω)) := by
    obtain ⟨l1, l2, l3⟩ := hline hκL hκK j
    refine pull_bound h.fold hB0 (mi := fun i y => κ y * q y (e j) i) l1
      (l2.mono fun y hy => hy.trans hB1) l3
      (fun i => hκm.mul (hqm j i)) (fun i => ?_) (fun i x hx => by rw [hκ0 x hx, zero_mul])
      hv fun i => (hDv i).1
    filter_upwards [h.fold.q_bdd] with y hy
    rw [abs_mul]
    exact (mul_le_mul (hMκ y) (hy j i) (abs_nonneg _) hM0).trans hB2
  have BDG (i j : Fin 3) : MemLp (DG i j) 2 volume ∧ N (DG i j) volume ≤
      D * (nv + ∑ i, N (Dv i) (volume.restrict Ω)) := by
    obtain ⟨l1, l2, l3⟩ := hline (hmL i) (hmt i) j
    refine pull_bound h.fold hB0 (mi := fun l y => m i y * q y (e j) l) l1
      (l2.mono fun y hy => hy.trans hB3) l3
      (fun l => (hmL i).continuous.aestronglyMeasurable.mul (hqm j l)) (fun l => ?_)
      (fun l x hx => by rw [hm0 i x hx, zero_mul]) hv fun i => (hDv i).1
    filter_upwards [h.fold.q_bdd] with y hy
    rw [abs_mul]
    exact (mul_le_mul (hmB i y) (hy j l) (abs_nonneg _) (by positivity)).trans hB4
  have BF : MemLp F 2 volume ∧ N F volume ≤
      D * (nw + ∑ i, N (Dv i) (volume.restrict Ω)) := by
    refine pull_bound h.fold hB0 (m := fun y => -(κ y * J y)) (hκm.mul h.J_meas).neg ?_
      (fun x hx => by simp [hκ0 x hx])
      (fun l => ?_) (fun l => ?_) (fun l x hx => ?_) hw fun i => (hDv i).1
    · filter_upwards [h.J_bdd] with y hy
      rw [abs_neg, abs_mul]
      exact (mul_le_mul (hMκ y) hy (abs_nonneg _) hM0).trans hB5
    · refine AEStronglyMeasurable.neg (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_)
      exact ((hac i j).aestronglyMeasurable.mul (hqm j l)).mul (hdc i).aestronglyMeasurable
    · filter_upwards [h.fold.q_bdd] with y hy
      refine le_trans ?_ hB6
      rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          |∑ j, a i j y * q y (e j) l * partialDeriv i κ y| ≤ 3 * (A * L * M) := fun i _ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
            |a i j y * q y (e j) l * partialDeriv i κ y| ≤ A * L * M := fun j _ => by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (h.a_bdd i j y) (hy j l) (abs_nonneg _) hA0) (hMd i y)
            (abs_nonneg _) (by positivity)
        refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
        simp
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · simp [fc, hd0 _ x hx]
  have zero2 : ∀ _ : Fin 3, MemLp (0 : E 3 → ℝ) 2 (volume.restrict Ω) := fun _ => MemLp.zero
  have BW : MemLp W 2 volume ∧ N W volume ≤ D * nv := by
    have := pull_bound h.fold hB0 (m := κ) (mi := fun _ _ => 0) hκm
      (ae_of_all _ fun y => (hMκ y).trans hB7) hκ0 (fun _ => aestronglyMeasurable_const)
      (fun _ => ae_of_all _ fun _ => by simpa using hB0) (fun _ _ _ => rfl) hv zero2
    simpa [N, W, hD, hnv] using this
  have BJ : MemLp (fun y => (κ y * J y) * w (T y)) 2 volume := by
    have := pull_bound h.fold hB0 (m := fun y => κ y * J y) (mi := fun _ _ => 0)
      (hκm.mul h.J_meas) (h.J_bdd.mono fun y hy => by
        rw [abs_mul]
        exact (mul_le_mul (hMκ y) hy (abs_nonneg _) hM0).trans hB5)
      (fun x hx => by simp [hκ0 x hx]) (fun _ => aestronglyMeasurable_const)
      (fun _ => ae_of_all _ fun _ => by simpa using hB0) (fun _ _ _ => rfl) hw zero2
    simpa using this.1
  have hG2 (i : Fin 3) : MemLp (G i) 2 volume := (PG i 0).1
  have hWI := integrable_of_zero hKc BW.1 fun x hx => by simp [W, hκ0 x hx]
  have hDWI (j : Fin 3) := integrable_of_zero hKc (BDW j).1 fun x hx => by
    simp [DW, hκ0 x hx, (hline hκL hκK j).2.2 x hx]
  have hGI (i : Fin 3) := integrable_of_zero hKc (hG2 i) fun x hx => by simp [G, hm0 i x hx]
  have weq : ∀ ψ, IsTestFunctionOn univ ψ →
      ∫ x, ∑ i, ∑ j, a i j x * DW j x * partialDeriv i ψ x =
        ∫ x, (F x * ψ x + ∑ i, G i x * partialDeriv i ψ x) := by
    intro ψ hψ
    let η (y : E 3) : ℝ := κ y * ψ y
    have hηs : ContDiff ℝ ∞ η := hκs.mul hψ.1
    have hηt : tsupport η ⊆ ball 0 r := (tsupport_mul_subset_left).trans hκt
    have key := h.key Dv w (fun i => (hDv i).1) hw heq η hηs hηt
    have hψ2 : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
    have hψc (i : Fin 3) : Continuous (partialDeriv i ψ) :=
      (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψcs (i : Fin 3) : HasCompactSupport (partialDeriv i ψ) := hψ.2.1.fderiv_apply ℝ _
    have hη' (i : Fin 3) (y : E 3) :
        partialDeriv i η y = partialDeriv i κ y * ψ y + κ y * partialDeriv i ψ y := by
      have h1 := (hκs.differentiable (by simp) y).hasFDerivAt.mul
        (hψ.1.differentiable (by simp) y).hasFDerivAt
      have h2 : HasFDerivAt η (κ y • fderiv ℝ ψ y + ψ y • fderiv ℝ κ y) y := h1
      simp only [partialDeriv, h2.fderiv, add_apply,
        smul_apply, smul_eq_mul]
      ring
    have hl (j : Fin 3) (y : E 3) : lineDeriv ℝ κ y (e j) = partialDeriv j κ y :=
      (hκs.differentiable (by simp) y).lineDeriv_eq_fderiv
    let X (y : E 3) : ℝ := ∑ i, ∑ j, a i j y * pullGrad T q Dv j y * partialDeriv i η y
    let Y (y : E 3) : ℝ := J y * w (T y) * η y
    let Lh (y : E 3) : ℝ := ∑ i, ∑ j, a i j y * DW j y * partialDeriv i ψ y
    let Rh (y : E 3) : ℝ := F y * ψ y + ∑ i, G i y * partialDeriv i ψ y
    have e0 (y : E 3) : Lh y = Rh y + (X y + Y y) := by
      simp only [Lh, Rh, X, Y, F, G, DW, m, fc, η, hη', hl, pullGrad, Fin.sum_univ_three, e]
      ring
    have iL : Integrable Lh := integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => by
      have h1 : MemLp (fun y => a i j y * partialDeriv i ψ y) 2 volume :=
        ((hac i j).mul (hψc i)).memLp_of_hasCompactSupport (hψcs i).mul_left
      refine ((BDW j).1.integrable_mul h1).congr (ae_of_all _ fun y => ?_)
      simp only [Pi.mul_apply]
      ring
    have iR : Integrable Rh := (BF.1.integrable_mul hψ2).add
      (integrable_finsetSum _ fun i _ => by
        have h2 : MemLp (partialDeriv i ψ) 2 volume :=
          (hψc i).memLp_of_hasCompactSupport (hψcs i)
        exact (hG2 i).integrable_mul h2)
    have iY : Integrable Y := by
      refine (BJ.integrable_mul hψ2).congr (ae_of_all _ fun y => ?_)
      simp only [Pi.mul_apply, Y, η]
      ring
    have iX : Integrable X := by
      refine ((iL.sub iR).sub iY).congr (ae_of_all _ fun y => ?_)
      simp only [Pi.sub_apply, e0]
      ring
    have hX : ∫ y, X y = -∫ y, Y y := key
    change ∫ y, Lh y = ∫ y, Rh y
    have h1 : ∫ y, (X y + Y y) = 0 := by
      rw [integral_add iX iY, hX]
      ring
    rw [integral_congr_ae (ae_of_all _ e0)]
    refine (integral_add (g := fun y => X y + Y y) iR (iX.add iY)).trans ?_
    rw [h1, add_zero]
  obtain ⟨D2W, hD2⟩ := H2 W DW F G DG BW.1 hWI
    (fun j => ⟨(BDW j).1, hDWI j, (PW j).2.2⟩) BF.1 (fun i => ⟨hG2 i, hGI i⟩)
    (fun i j => ⟨(BDG i j).1, (PG i j).2.2⟩) weq
  obtain ⟨W', hWc, hWW, hWR⟩ := HS W DW D2W BW.1 (fun j => ⟨(BDW j).1, (PW j).2.2⟩)
    fun i j => ⟨(hD2 i j).1, (hD2 i j).2.1⟩
  refine ⟨W' ∘ s, hWc.comp_continuousOn h.s_cont,
    ae_transfer h (smoothDomain_isOpen hΩ).measurableSet ?_, fun R hR x _ => ?_⟩
  · filter_upwards [hWW] with y hy hyb
    rw [← hy]
    simp [W, hκ1 y hyb]
  have hR0 : 0 < R := by linarith
  have p1 : 0 ≤ R ^ (3 / 2 : ℝ) := by positivity
  have p2 : 0 ≤ R ^ (-(1 / 2) : ℝ) := by positivity
  set S := ∑ i, N (Dv i) (volume.restrict Ω) with hS
  have q1 : ∑ i, (eLpNorm (DW i) 2 volume).toReal ≤ 3 * (D * (nv + S)) := by
    rw [Fin.sum_univ_three]
    have h1 := (BDW 0).2
    have h2 := (BDW 1).2
    have h3 := (BDW 2).2
    simp only [N] at h1 h2 h3
    linarith
  have q2 : ∑ i, ∑ j, (eLpNorm (DG i j) 2 volume).toReal ≤ 9 * (D * (nv + S)) := by
    have h1 : ∀ i j, (eLpNorm (DG i j) 2 volume).toReal ≤ D * (nv + S) := fun i j => (BDG i j).2
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have q3 : (eLpNorm F 2 volume).toReal ≤ D * (nw + S) := BF.2
  have q4 : D * S ≤ D * (3 * (nv + nw)) := mul_le_mul_of_nonneg_left hsum hD0
  have q5 : 0 ≤ D * nv := by positivity
  have q6 : 0 ≤ D * nw := by positivity
  have q7 : (eLpNorm F 2 volume).toReal + ∑ i, (eLpNorm (DW i) 2 volume).toReal +
      ∑ i, ∑ j, (eLpNorm (DG i j) 2 volume).toReal ≤ 52 * D * (nv + nw) := by
    nlinarith
  have q8 : ∑ i, ∑ j, (eLpNorm (D2W i j) 2 volume).toReal ≤ 9 * (C₂ * (52 * D * (nv + nw))) := by
    have h1 : ∀ i j, (eLpNorm (D2W i j) 2 volume).toReal ≤ C₂ * (52 * D * (nv + nw)) :=
      fun i j => (hD2 i j).2.2.trans (mul_le_mul_of_nonneg_left q7 hC₂)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have q9 : (eLpNorm W 2 volume).toReal ≤ D * nv := BW.2
  refine (hWR R hR (s x)).trans ?_
  have r1 : R ^ (3 / 2 : ℝ) * (eLpNorm W 2 volume).toReal ≤ R ^ (3 / 2 : ℝ) * (D * nv) :=
    mul_le_mul_of_nonneg_left q9 p1
  have r2 := mul_le_mul_of_nonneg_left q8 p2
  refine (mul_le_mul_of_nonneg_left (add_le_add r1 r2) hC₁).trans ?_
  have s1 : 0 ≤ C₁ * D * (R ^ (3 / 2 : ℝ) * nv) := by positivity
  have s2 : 0 ≤ C₁ * D * (R ^ (-(1 / 2) : ℝ) * (nv + nw)) := by positivity
  have s3 : 0 ≤ C₁ * 9 * C₂ * (52 * D) * (R ^ (3 / 2 : ℝ) * nv) := by positivity
  nlinarith

end Domains.Biology.CancerGenomics.StrongSolution.K3

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

namespace Domains.Biology.CancerGenomics.StrongSolution.K4

/-- The coordinate vector. -/
private noncomputable abbrev ev (i : Fin 3) : E 3 := EuclideanSpace.single i 1

private theorem alg_key (Q q : Fin 3 → Fin 3 → ℝ) (D h : Fin 3 → ℝ) (J : ℝ)
    (hQ : ∀ k l, ∑ j, Q k j * q j l = if k = l then 1 else 0) :
    ∑ i, ∑ j, (J * ∑ k, Q k i * Q k j) * (∑ l, D l * q j l) * h i =
      J * ∑ k, D k * ∑ i, h i * Q k i := by
  have h1 : ∑ i, ∑ j, (J * ∑ k, Q k i * Q k j) * (∑ l, D l * q j l) * h i =
      J * ∑ k, ∑ l, D l * (∑ j, Q k j * q j l) * ∑ i, h i * Q k i := by
    simp only [Fin.sum_univ_three]
    ring
  rw [h1]
  simp [hQ]

private theorem alg_ell (Q q : Fin 3 → Fin 3 → ℝ) {J M m : ℝ} (hJ : m ≤ J) (hm : 0 < m) (hM : 0 < M)
    (hq : ∀ i j, ∑ k, q i k * Q k j = if i = j then 1 else 0) (hqM : ∀ i k, |q i k| ≤ M)
    (ξ : Fin 3 → ℝ) : m / (9 * M ^ 2) * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, (J * ∑ k, Q k i * Q k j) * ξ i * ξ j := by
  let ζ (k : Fin 3) : ℝ := ∑ i, Q k i * ξ i
  have h1 : ∑ i, ∑ j, (J * ∑ k, Q k i * Q k j) * ξ i * ξ j = J * ∑ k, ζ k ^ 2 := by
    simp only [ζ, Fin.sum_univ_three]
    ring
  have h2 (i : Fin 3) : ξ i = ∑ k, q i k * ζ k := by
    have : ∑ k, q i k * ζ k = ∑ j, (∑ k, q i k * Q k j) * ξ j := by
      simp only [ζ, Fin.sum_univ_three]
      ring
    rw [this]
    simp [hq]
  have h0 : 0 ≤ ∑ k, ζ k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 (i : Fin 3) : ξ i ^ 2 ≤ 3 * M ^ 2 * ∑ k, ζ k ^ 2 := by
    rw [h2 i]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ h0)
    have : ∀ k ∈ (Finset.univ : Finset (Fin 3)), q i k ^ 2 ≤ M ^ 2 := fun k _ =>
      sq_le_sq' (by linarith [(abs_le.1 (hqM i k)).1]) (abs_le.1 (hqM i k)).2
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  have h4 : ∑ i, ξ i ^ 2 ≤ 9 * M ^ 2 * ∑ k, ζ k ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc m * ∑ i, ξ i ^ 2 ≤ m * (9 * M ^ 2 * ∑ k, ζ k ^ 2) := by gcongr
    _ ≤ J * (9 * M ^ 2 * ∑ k, ζ k ^ 2) := by gcongr
    _ = _ := by ring

private theorem comp_sum (A : E 3 →L[ℝ] E 3) (w : E 3) (l : Fin 3) : A w l = ∑ j, w j * A
    (ev j) l := by
  have := clm_apply_eq_sum ((EuclideanSpace.proj l : E 3 →L[ℝ] ℝ).comp A) w
  simpa [mul_comm] using this

private theorem det_smooth {A : E 3 → E 3 →L[ℝ] E 3} {B : Set (E 3)} (hA : ContDiffOn ℝ 1 A B) :
    ContDiffOn ℝ 1 (fun y => (A y).det) B := by
  have h1 (i j : Fin 3) : ContDiffOn ℝ 1 (fun y => A y (ev j) i) B :=
    (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have h2 (y : E 3) : (A y).det = Matrix.det (Matrix.of fun i j => A y (ev j) i) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
  simp only [h2, Matrix.det_fin_three, Matrix.of_apply]
  exact ((((((h1 0 0).mul (h1 1 1)).mul (h1 2 2)).sub (((h1 0 0).mul (h1 1 2)).mul (h1 2 1))).sub
    (((h1 0 1).mul (h1 1 0)).mul (h1 2 2))).add (((h1 0 1).mul (h1 1 2)).mul (h1 2 0))).add
    (((h1 0 2).mul (h1 1 0)).mul (h1 2 1)) |>.sub (((h1 0 2).mul (h1 1 1)).mul (h1 2 0))

/-- The coefficient `|det A| ∑ₖ (N eₖ)ᵢ (N eₖ)ⱼ`. -/
private noncomputable def coef (A N : E 3 → E 3 →L[ℝ] E 3) (i j : Fin 3) (y : E 3) : ℝ :=
  |(A y).det| * ∑ k, N y (ev k) i * N y (ev k) j

private theorem coef_smooth {A N : E 3 → E 3 →L[ℝ] E 3} {B : Set (E 3)} (hA : ContDiffOn ℝ 1 A B)
    (hN : ContDiffOn ℝ 1 N B) (h0 : ∀ y ∈ B, (A y).det ≠ 0) (i j : Fin 3) :
    ContDiffOn ℝ 1 (coef A N i j) B := by
  have h1 (i k : Fin 3) : ContDiffOn ℝ 1 (fun y => N y (ev k) i) B :=
    (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hN.clm_apply contDiffOn_const)
  exact ((det_smooth hA).abs h0).mul (ContDiffOn.sum fun k _ => (h1 i k).mul (h1 j k))

/-- Conjugating by the reflection does not change the coefficient on the hyperplane. -/
private theorem coef_agree {S : E 3 ≃ₗᵢ[ℝ] E 3} {ν : E 3}
    (hS : ∀ y, S y = y - (2 * inner ℝ ν y) • ν)
    {A N : E 3 →L[ℝ] E 3} (hAN : ∀ v, A (N v) = v) (hNA : ∀ v, N (A v) = v)
    (horth : ∀ w, inner ℝ ν w = 0 → inner ℝ (A w) (A ν) = 0) (hν : ‖ν‖ = 1) (i j : Fin 3) :
    ∑ k, N (ev k) i * N (ev k) j = ∑ k, S (N (ev k)) i * S (N (ev k)) j := by
  have hiso (p : E 3) : ‖A (S p)‖ = ‖A p‖ := by
    have h1 : inner ℝ (A p) (A ν) = inner ℝ ν p * ‖A ν‖ ^ 2 := by
      have h2 := horth (p - inner ℝ ν p • ν) (by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring)
      rw [map_sub, map_smul, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at h2
      simp only [conj_trivial] at h2
      linarith
    have h3 : ‖A (S p)‖ ^ 2 = ‖A p‖ ^ 2 := by
      rw [hS, map_sub, map_smul, norm_sub_sq_real, inner_smul_right, h1, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  let R : E 3 →ₗᵢ[ℝ] E 3 := ⟨(A.comp ((S : E 3 →L[ℝ] E 3).comp N)).toLinearMap, fun x => by
    change ‖A (S (N x))‖ = ‖x‖
    rw [hiso, hAN]⟩
  let Re : E 3 ≃ₗᵢ[ℝ] E 3 := LinearIsometryEquiv.ofSurjective R
    (LinearMap.injective_iff_surjective.1 R.injective)
  have hR (x : E 3) : N (Re x) = S (N x) := by
    change N (A (S (N x))) = _
    rw [hNA]
  let N' := ContinuousLinearMap.adjoint N
  have hc (x : E 3) (i : Fin 3) : N x i = inner ℝ (N' (ev i)) x := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [ev, EuclideanSpace.inner_single_left]
  have hp (b : OrthonormalBasis (Fin 3) ℝ (E 3)) :
      ∑ k, N (b k) i * N (b k) j = inner ℝ (N' (ev i)) (N' (ev j)) := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc, hc, real_inner_comm (N' (ev j)) (b k)]
  have h1 := hp (EuclideanSpace.basisFun (Fin 3) ℝ)
  have h2 := hp ((EuclideanSpace.basisFun (Fin 3) ℝ).map Re)
  simp only [OrthonormalBasis.map_apply, hR, EuclideanSpace.basisFun_apply] at h1 h2
  exact h1.trans h2.symm

end Domains.Biology.CancerGenomics.StrongSolution.K4

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.StrongSolution.K2
open Domains.Biology.CancerGenomics.StrongSolution.K4
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (smoothDomain_isOpen)

namespace Domains.Biology.CancerGenomics.StrongSolution.K5

/-- Boundary points have a folded local chart. -/
private theorem exists_boundary {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {x₀ : E 3}
    (hx : x₀ ∈ frontier Ω) : ∃ r T q c L a J A θ U s, LChart Ω x₀ r T q c L a J A θ U s := by
  have hΩo : IsOpen Ω := smoothDomain_isOpen h
  obtain ⟨ν, Φ, R, hν, hR, hsrc, hΦ0, hΦs, hΦi, hsign, horth⟩ := exists_boundary_chart h hx
  let S : E 3 ≃ₗᵢ[ℝ] E 3 := (ℝ ∙ ν)ᗮ.reflection
  have hS (y : E 3) : S y = y - (2 * inner ℝ ν y) • ν := by
    change (ℝ ∙ ν)ᗮ.reflection y = _
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hν]
    simp only [RCLike.ofReal_real_eq_id, id, one_pow, div_one]
    module
  have hSS (y : E 3) : S (S y) = y := Submodule.reflection_reflection _ y
  have hSn (y : E 3) : ‖S y‖ = ‖y‖ := S.norm_map y
  have hSν (y : E 3) : inner ℝ ν (S y) = -inner ℝ ν y := by
    rw [hS, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]
    ring
  have hS0 (y : E 3) (hy : inner ℝ ν y = 0) : S y = y := by rw [hS, hy]; simp
  have hSb (y : E 3) (ρ : ℝ) : S y ∈ ball 0 ρ ↔ y ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, hSn]
  have hScb (y : E 3) (ρ : ℝ) : S y ∈ closedBall 0 ρ ↔ y ∈ closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hSn]
  let Sc : E 3 →L[ℝ] E 3 := (S : E 3 →L[ℝ] E 3)
  have hSc (y : E 3) : Sc y = S y := rfl
  set B : Set (E 3) := ball 0 R with hB
  have hBo : IsOpen B := isOpen_ball
  rw [hsrc] at hΦs hsign horth
  let M (y : E 3) : E 3 →L[ℝ] E 3 := fderiv ℝ Φ y
  let Ni (y : E 3) : E 3 →L[ℝ] E 3 := fderiv ℝ Φ.symm (Φ y)
  have hMd : ∀ y ∈ B, HasFDerivAt Φ (M y) y := fun y hy =>
    ((hΦs.contDiffAt (hBo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hNd : ∀ y ∈ B, HasFDerivAt Φ.symm (Ni y) (Φ y) := fun y hy =>
    ((hΦi.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source (hsrc ▸ hy)))).differentiableAt
      (by simp)).hasFDerivAt
  have hNM : ∀ y ∈ B, ∀ v, Ni y (M y v) = v := fun y hy v => by
    have h1 : HasFDerivAt (Φ.symm ∘ Φ) ((Ni y).comp (M y)) y := (hNd y hy).comp y (hMd y hy)
    have h2 : (Φ.symm ∘ Φ) =ᶠ[𝓝 y] id := by
      filter_upwards [hBo.mem_nhds hy] with z hz using Φ.left_inv (hsrc ▸ hz)
    have h3 := h1.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h2)
    exact DFunLike.congr_fun h3 v
  have hMN : ∀ y ∈ B, ∀ v, M y (Ni y v) = v := fun y hy v => by
    have hinj : Function.Injective (M y).toLinearMap := fun a b hab => by
      rw [← hNM y hy a, ← hNM y hy b]
      exact congrArg (Ni y) hab
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj v
    have hw' : M y w = v := hw
    rw [← hw', hNM y hy]
  have hdet : ∀ y ∈ B, (M y).det ≠ 0 := fun y hy h0 => by
    have h1 : ((M y).comp (Ni y)) = ContinuousLinearMap.id ℝ _ := by
      ext1 v; exact hMN y hy v
    have h2 : (M y).det * (Ni y).det = 1 := by
      have := congrArg ContinuousLinearMap.det h1
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at this
      simpa [ContinuousLinearMap.det] using this
    rw [h0, zero_mul] at h2
    exact zero_ne_one h2
  have hMs : ContDiffOn ℝ 1 M B := hΦs.fderiv_of_isOpen hBo (by norm_cast)
  have hNs : ContDiffOn ℝ 1 Ni B :=
    (hΦi.fderiv_of_isOpen (m := 1) Φ.open_target (by norm_cast)).comp (hΦs.of_le (by simp))
      fun y hy => Φ.map_source (hsrc ▸ hy)
  have hScd : ContDiff ℝ 1 S := Sc.contDiff
  have hSB : MapsTo S B B := fun y hy => (hSb y R).2 hy
  have hMs' : ContDiffOn ℝ 1 (fun y => M (S y)) B := hMs.comp hScd.contDiffOn hSB
  have hNs' : ContDiffOn ℝ 1 (fun y => Sc.comp (Ni (S y))) B :=
    contDiffOn_const.clm_comp (hNs.comp hScd.contDiffOn hSB)
  -- the balls
  set K₂ : Set (E 3) := closedBall 0 (R / 2) with hK₂
  have hK₂c : IsCompact K₂ := isCompact_closedBall _ _
  have hK₂x : Convex ℝ K₂ := convex_closedBall _ _
  have hK₂B : K₂ ⊆ B := closedBall_subset_ball (by linarith)
  set K : Set (E 3) := closedBall 0 (R / 4) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKK₂ : K ⊆ K₂ := closedBall_subset_closedBall (by linarith)
  have hKB : K ⊆ B := hKK₂.trans hK₂B
  have hSK₂ : MapsTo S K₂ K₂ := fun y hy => (hScb y _).2 hy
  -- the fold
  let T (y : E 3) : E 3 := if inner ℝ ν y < 0 then Φ y else Φ (S y)
  let q (y : E 3) : E 3 →L[ℝ] E 3 := if inner ℝ ν y < 0 then M y else (M (S y)).comp Sc
  let Q (y : E 3) : E 3 →L[ℝ] E 3 := if inner ℝ ν y < 0 then Ni y else Sc.comp (Ni (S y))
  let J (y : E 3) : ℝ := |(if inner ℝ ν y < 0 then M y else M (S y)).det|
  have hQq : ∀ y ∈ B, ∀ v, Q y (q y v) = v := fun y hy v => by
    by_cases hl : inner ℝ ν y < 0
    · simp only [Q, q, hl, ite_true]; exact hNM y hy v
    · simp only [Q, q, hl, ite_false, ContinuousLinearMap.comp_apply, hSc]
      rw [hNM _ (hSB hy), hSS]
  have hqQ : ∀ y ∈ B, ∀ v, q y (Q y v) = v := fun y hy v => by
    by_cases hl : inner ℝ ν y < 0
    · simp only [Q, q, hl, ite_true]; exact hMN y hy v
    · simp only [Q, q, hl, ite_false, ContinuousLinearMap.comp_apply, hSc]
      rw [hSS, hMN _ (hSB hy)]
  let a₀ (i j : Fin 3) (y : E 3) : ℝ :=
    if inner ℝ ν y < 0 then coef M Ni i j y
    else coef (fun y => M (S y)) (fun y => Sc.comp (Ni (S y))) i j y
  have ha₀ (i j : Fin 3) (y : E 3) : a₀ i j y = J y * ∑ k, Q y (ev k) i * Q y (ev k) j := by
    by_cases hl : inner ℝ ν y < 0
    · simp only [a₀, J, Q, hl, ite_true, coef]
    · simp only [a₀, J, Q, hl, ite_false, coef]
  have ha₀L (i j : Fin 3) : ∃ C, LipschitzOnWith C (a₀ i j) K₂ := by
    obtain ⟨C₁, h₁⟩ := ((coef_smooth hMs hNs hdet i j).mono hK₂B).exists_lipschitzOnWith
      one_ne_zero hK₂x hK₂c
    obtain ⟨C₂, h₂⟩ := ((coef_smooth hMs' hNs' (fun y hy => hdet _ (hSB hy)) i j).mono
      hK₂B).exists_lipschitzOnWith one_ne_zero hK₂x hK₂c
    refine ⟨C₁ + C₂, lip_glue hK₂x h₁ h₂ fun y hy hl => ?_⟩
    simp only [coef, hS0 y hl]
    congr 1
    exact coef_agree hS (hMN y (hK₂B hy)) (hNM y (hK₂B hy)) (horth y (hK₂B hy) hl) hν i j
  obtain ⟨CT, hTL⟩ : ∃ C, LipschitzOnWith C T K₂ := by
    obtain ⟨C₁, h₁⟩ := ((hΦs.of_le (m := 1) (by simp)).mono hK₂B).exists_lipschitzOnWith
      one_ne_zero hK₂x hK₂c
    refine ⟨C₁ + C₁ * 1, lip_glue hK₂x h₁ (h₁.comp S.lipschitzWith.lipschitzOnWith hSK₂)
      fun y _ hl => ?_⟩
    simp [hS0 y hl]
  -- uniform bounds
  obtain ⟨M₀, hM₀, hqM⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ y ∈ K₂, ∀ i j, |q y (ev j) i| ≤ M₀ := by
    obtain ⟨m₁, h₁⟩ := hK₂c.exists_bound_of_continuousOn (hMs.continuousOn.mono hK₂B)
    refine ⟨max m₁ 1, by positivity, fun y hy i j => ?_⟩
    have e1 : ‖ev j‖ = 1 := by simp [ev]
    have e2 : ‖q y (ev j)‖ ≤ m₁ := by
      by_cases hl : inner ℝ ν y < 0
      · simp only [q, hl, ite_true]
        simpa [e1] using (M y).le_of_opNorm_le (h₁ y hy) (ev j)
      · simp only [q, hl, ite_false, ContinuousLinearMap.comp_apply, hSc]
        simpa [e1, hSn] using (M (S y)).le_of_opNorm_le (h₁ _ (hSK₂ hy)) (S (ev j))
    exact ((PiLp.norm_apply_le (q y (ev j)) i).trans e2).trans (le_max_left _ _)
  have hdc : ContinuousOn (fun y => |(M y).det|) K₂ :=
    ((det_smooth hMs).continuousOn.mono hK₂B).abs
  obtain ⟨m, hm, hmJ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ K₂, m ≤ |(M y).det| := by
    obtain ⟨z, hz, hmin⟩ := hK₂c.exists_isMinOn ⟨0, mem_closedBall_self (by linarith)⟩ hdc
    exact ⟨_, abs_pos.2 (hdet z (hK₂B hz)), fun y hy => hmin hy⟩
  obtain ⟨MJ, hMJ⟩ := hK₂c.exists_bound_of_continuousOn hdc
  have hJm : ∀ y ∈ K₂, m ≤ J y := fun y hy => by
    by_cases hl : inner ℝ ν y < 0
    · simp only [J, hl, ite_true]; exact hmJ y hy
    · simp only [J, hl, ite_false]; exact hmJ _ (hSK₂ hy)
  have hJM : ∀ y ∈ K₂, |J y| ≤ MJ := fun y hy => by
    by_cases hl : inner ℝ ν y < 0
    · simp only [J, hl, ite_true]; exact hMJ y hy
    · simp only [J, hl, ite_false]; exact hMJ _ (hSK₂ hy)
  -- cut off the coefficients
  let χ : ContDiffBump (0 : E 3) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hχ1 : ∀ y ∈ K, χ y = 1 := fun y hy => χ.one_of_mem_closedBall hy
  have hχ0 : ∀ y, y ∉ K₂ → χ y = 0 := fun y hy => by
    refine χ.zero_of_le_dist ?_
    rw [hK₂, mem_closedBall, not_le] at hy
    exact hy.le
  obtain ⟨Cχ, hχL⟩ := (χ.contDiff (n := ⊤)).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (by simp)
  let δ (i j : Fin 3) : ℝ := if i = j then 1 else 0
  let a (i j : Fin 3) (y : E 3) : ℝ := χ y * (a₀ i j y - δ i j) + δ i j
  have haL (i j : Fin 3) : ∃ C, LipschitzWith C fun y => χ y * (a₀ i j y - δ i j) := by
    obtain ⟨C, hC⟩ := ha₀L i j
    refine lip_mul hK₂c hχL hχ0 (Cg := C) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [dist_sub_right]
    exact hC.dist_le_mul x hx y hy
  choose Ca hCa using haL
  have hab (i j : Fin 3) : ∃ C, ∀ y, |a i j y| ≤ C := by
    have h1 : HasCompactSupport fun y => χ y * (a₀ i j y - δ i j) := χ.hasCompactSupport.mul_right
    obtain ⟨C, hC⟩ := h1.exists_bound_of_continuous (hCa i j).continuous
    exact ⟨C + |δ i j|, fun y => (abs_add_le _ _).trans (by gcongr; exact hC y)⟩
  choose Cb hCb using hab
  let A : ℝ := |MJ| + ∑ i, ∑ j, ((Ca i j : ℝ) + |Cb i j|)
  have hAt (i j : Fin 3) : (Ca i j : ℝ) + |Cb i j| ≤ A := by
    have h1 : (Ca i j : ℝ) + |Cb i j| ≤ ∑ j, ((Ca i j : ℝ) + |Cb i j|) :=
      Finset.single_le_sum (f := fun j => (Ca i j : ℝ) + |Cb i j|)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    have h2 : ∑ j, ((Ca i j : ℝ) + |Cb i j|) ≤ ∑ i, ∑ j, ((Ca i j : ℝ) + |Cb i j|) :=
      Finset.single_le_sum (f := fun i => ∑ j, ((Ca i j : ℝ) + |Cb i j|))
        (fun _ _ => by positivity) (Finset.mem_univ i)
    have := abs_nonneg MJ
    simp only [A]
    linarith
  have hAJ : |MJ| ≤ A := by
    have : 0 ≤ ∑ i, ∑ j, ((Ca i j : ℝ) + |Cb i j|) := by positivity
    simp only [A]
    linarith
  -- half spaces
  have hℓ : Continuous fun y : E 3 => inner ℝ ν y := continuous_const.inner continuous_id
  have hHm : MeasurableSet {y : E 3 | inner ℝ ν y < 0} :=
    (isOpen_lt hℓ continuous_const).measurableSet
  have hH0 : volume {y : E 3 | inner ℝ ν y = 0} = 0 := by
    have h1 : {y : E 3 | inner ℝ ν y = 0} = ((ℝ ∙ ν)ᗮ : Submodule ℝ (E 3)) := by
      ext y
      simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [h1]
    refine Measure.addHaar_submodule _ _ fun h2 => ?_
    have h3 : ν ∈ (ℝ ∙ ν)ᗮ := h2 ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq, hν] at h3
    norm_num at h3
  set P : Set (E 3) := K ∩ {y | inner ℝ ν y < 0} with hP
  have hPm : MeasurableSet P := hKc.measurableSet.inter hHm
  have hPB : P ⊆ B := inter_subset_left.trans hKB
  have hPΩ : MapsTo Φ P Ω := fun y hy => (hsign y (hPB hy)).2 hy.2
  have hSmp : MeasurePreserving S volume volume := S.measurePreserving
  have hKH : K \ {y | inner ℝ ν y < 0} = S ⁻¹' (K ∩ {y | inner ℝ ν y ≤ 0}) := by
    ext y
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt, mem_preimage, mem_inter_iff, hSν, hK, hScb]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hPae : (K ∩ {y | inner ℝ ν y ≤ 0} : Set (E 3)) =ᵐ[volume] P := by
    have h1 : ∀ᵐ y : E 3, inner ℝ ν y ≠ 0 := measure_eq_zero_iff_ae_notMem.1 hH0
    filter_upwards [h1] with y hy
    exact ⟨fun h2 => ⟨h2.1, lt_of_le_of_ne h2.2 hy⟩,
      fun h2 => ⟨h2.1, (show inner ℝ ν y < 0 from h2.2).le⟩⟩
  have fold_int (G gP gS : E 3 → ℝ) (h1 : ∀ y ∈ P, G y = gP y)
      (h2 : ∀ y ∈ K \ {y | inner ℝ ν y < 0}, G y = gS (S y)) (i1 : IntegrableOn gP P)
      (i2 : IntegrableOn gS P) : ∫ y in K, G y = (∫ y in P, gP y) + ∫ y in P, gS y := by
    have hDm : MeasurableSet (K \ {y : E 3 | inner ℝ ν y < 0}) := hKc.measurableSet.diff hHm
    have j1 : IntegrableOn G P := i1.congr_fun (fun y hy => (h1 y hy).symm) hPm
    have j2 : IntegrableOn (gS ∘ S) (S ⁻¹' (K ∩ {y | inner ℝ ν y ≤ 0})) :=
      (hSmp.integrableOn_comp_preimage S.toHomeomorph.measurableEmbedding).2
        (i2.congr_set_ae hPae)
    have j3 : IntegrableOn G (K \ {y : E 3 | inner ℝ ν y < 0}) :=
      (hKH ▸ j2).congr_fun (fun y hy => (h2 y hy).symm) hDm
    have j4 : IntegrableOn G K := by
      have := j1.union j3
      rwa [hP, inter_union_sdiff] at this
    rw [← integral_inter_add_sdiff hHm j4, setIntegral_congr_fun hDm h2, hKH,
      hSmp.setIntegral_preimage_emb S.toHomeomorph.measurableEmbedding gS,
      setIntegral_congr_set hPae]
    congr 1
    exact setIntegral_congr_fun hPm h1
  have hKmeas := hKc.measurableSet
  have hTK : LipschitzOnWith (max CT M₀.toNNReal) T K :=
    (hTL.mono hKK₂).weaken (le_max_left _ _)
  have hTlt : ∀ y, inner ℝ ν y < 0 → T y = Φ y := fun y hy => by simp only [T, hy, ite_true]
  have hTge : ∀ y, ¬ inner ℝ ν y < 0 → T y = Φ (S y) := fun y hy => by
    simp only [T, hy, ite_false]
  have hentry {f₁ f₂ : E 3 → ℝ} (h₁ : ContinuousOn f₁ K) (h₂ : ContinuousOn f₂ K) :
      AEStronglyMeasurable (fun y => if inner ℝ ν y < 0 then f₁ y else f₂ y)
        (volume.restrict K) := by
    have h3 := ((h₁.aestronglyMeasurable hKmeas).indicator hHm (μ := volume.restrict K)).add
      ((h₂.aestronglyMeasurable hKmeas).indicator hHm.compl (μ := volume.restrict K))
    refine h3.congr (ae_of_all _ fun y => ?_)
    by_cases hl : inner ℝ ν y < 0 <;> simp [hl]
  have hSK : MapsTo S K K := fun y hy => (hScb y _).2 hy
  have hMe (v : E 3) (i : Fin 3) : ContinuousOn (fun y => M y v i) K :=
    ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp_continuousOn
      (hMs.continuousOn.clm_apply continuousOn_const)).mono hKB
  let U : Set (E 3) := Φ.target ∩ Φ.symm ⁻¹' ball 0 (R / 4 / 2)
  have hUB : ∀ x ∈ U, Φ.symm x ∈ B := fun x hx => ball_subset_ball (by linarith) hx.2
  refine ⟨R / 4, T, q, 2 * (m.toNNReal)⁻¹, max CT M₀.toNNReal, a, J, A, min (m / (9 * M₀ ^ 2)) 1,
    U, Φ.symm, ⟨by positivity, ⟨hKc, hTK, ?_, ?_, ?_, ?_⟩, ?_, ?_, by positivity, ?_, ?_, ?_, ?_,
      Φ.isOpen_inter_preimage_symm isOpen_ball, ?_, ?_, ?_, ?_⟩⟩
  · -- image measure
    refine Measure.le_iff.2 fun A' hA' => ?_
    rw [Measure.map_apply_of_aemeasurable (hTK.continuousOn.aemeasurable hKmeas) hA',
      Measure.restrict_apply' hKmeas]
    set W : Set (E 3) := P ∩ Φ ⁻¹' A' with hW
    have hWm : MeasurableSet W := by
      classical
      have h1 : Measurable (P.piecewise Φ fun _ => 0) :=
        ContinuousOn.measurable_piecewise (Φ.continuousOn.mono (hsrc ▸ hPB)) continuousOn_const hPm
      have h2 : W = P ∩ (P.piecewise Φ fun _ => 0) ⁻¹' A' := by
        ext y
        simp only [hW, mem_inter_iff, mem_preimage]
        refine and_congr_right fun hy => ?_
        rw [Set.piecewise_eq_of_mem _ _ _ hy]
      rw [h2]
      exact hPm.inter (h1 hA')
    have hWP : W ⊆ P := inter_subset_left
    have h1 : ENNReal.ofReal m * volume W ≤ volume (A' ∩ Ω) := by
      calc ENNReal.ofReal m * volume W = ∫⁻ _ in W, ENNReal.ofReal m := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in W, ENNReal.ofReal |(M y).det| :=
            setLIntegral_mono' hWm fun y hy =>
              ENNReal.ofReal_le_ofReal (hmJ y (hKK₂ (hWP hy).1))
        _ = volume (Φ '' W) := lintegral_abs_det_fderiv_eq_addHaar_image volume hWm
            (fun y hy => (hMd y (hPB (hWP hy))).hasFDerivWithinAt)
            (Φ.injOn.mono (hWP.trans (hsrc ▸ hPB)))
        _ ≤ volume (A' ∩ Ω) := measure_mono (by
            rintro _ ⟨y, hy, rfl⟩
            exact ⟨hy.2, hPΩ (hWP hy)⟩)
    have hm0 : ENNReal.ofReal m ≠ 0 := by simpa using hm
    have h2 : volume W ≤ (ENNReal.ofReal m)⁻¹ * volume (A' ∩ Ω) := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.ofReal_ne_top)).2
        (by rwa [mul_comm])
    have h3 : T ⁻¹' A' ∩ K ⊆ (W ∪ S ⁻¹' W) ∪ {y | inner ℝ ν y = 0} := fun y hy => by
      by_cases hl : inner ℝ ν y < 0
      · refine Or.inl (Or.inl ⟨⟨hy.2, hl⟩, ?_⟩)
        have := hy.1
        rwa [mem_preimage, hTlt y hl] at this
      · by_cases hl0 : inner ℝ ν y = 0
        · exact Or.inr hl0
        · refine Or.inl (Or.inr ⟨⟨hSK hy.2, ?_⟩, ?_⟩)
          · change inner ℝ ν (S y) < 0
            rw [hSν]
            have := lt_of_le_of_ne (not_lt.1 hl) (Ne.symm hl0)
            linarith
          · have := hy.1
            rwa [mem_preimage, hTge y hl] at this
    have h4 : volume (T ⁻¹' A' ∩ K) ≤ 2 * volume W := by
      refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
      rw [hH0, add_zero]
      refine (measure_union_le _ _).trans ?_
      rw [hSmp.measure_preimage hWm.nullMeasurableSet, two_mul]
    rw [smul_apply, Measure.restrict_apply hA', smul_eq_mul]
    refine h4.trans ((mul_le_mul_right h2 2).trans (le_of_eq ?_))
    rw [← mul_assoc, ENNReal.coe_mul, ENNReal.coe_inv (by simpa using hm)]
    rfl
  · -- derivative
    have h1 : ∀ᵐ y : E 3, inner ℝ ν y ≠ 0 := measure_eq_zero_iff_ae_notMem.1 hH0
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hKmeas] with y hy0 hyK
    by_cases hl : inner ℝ ν y < 0
    · have h2 : T =ᶠ[𝓝 y] Φ := by
        filter_upwards [(isOpen_lt hℓ continuous_const).mem_nhds hl] with z hz using hTlt z hz
      simp only [q, hl, ite_true]
      exact (hMd y (hKB hyK)).congr_of_eventuallyEq h2
    · have hl' : 0 < inner ℝ ν y := lt_of_le_of_ne (not_lt.1 hl) (Ne.symm hy0)
      have h2 : T =ᶠ[𝓝 y] Φ ∘ S := by
        filter_upwards [(isOpen_lt continuous_const hℓ).mem_nhds hl'] with z hz
        exact hTge z (not_lt.2 (le_of_lt hz))
      simp only [q, hl, ite_false]
      exact ((hMd _ (hSB (hKB hyK))).comp y Sc.hasFDerivAt).congr_of_eventuallyEq h2
  · intro j i
    refine (hentry (hMe (ev j) i) ((hMe (S (ev j)) i).comp S.continuous.continuousOn hSK)).congr
      (ae_of_all _ fun y => ?_)
    by_cases hl : inner ℝ ν y < 0
    · simp only [q, hl, ite_true]
    · simp only [q, hl, ite_false]; rfl
  · filter_upwards [ae_restrict_mem hKmeas] with y hy j i
    refine (hqM y (hKK₂ hy) i j).trans ?_
    rw [NNReal.coe_max]
    exact (Real.le_coe_toNNReal M₀).trans (le_max_right _ _)
  · intro i j x y
    have h1 := (hCa i j).dist_le_mul x y
    have e : a i j x - a i j y = χ x * (a₀ i j x - δ i j) - χ y * (a₀ i j y - δ i j) := by
      simp only [a]; ring
    rw [e, ← Real.dist_eq]
    refine h1.trans ?_
    rw [dist_eq_norm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [hAt i j, abs_nonneg (Cb i j)]
  · intro i j x
    linarith [hAt i j, hCb i j x, le_abs_self (Cb i j), NNReal.coe_nonneg (Ca i j)]
  · -- ellipticity
    intro y ξ
    have hξ : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e1 : ∑ i, ∑ j, a i j y * ξ i * ξ j =
        χ y * (∑ i, ∑ j, a₀ i j y * ξ i * ξ j) + (1 - χ y) * ∑ i, ξ i ^ 2 := by
      simp only [a, δ, Fin.sum_univ_three]
      simp
      ring
    rw [e1]
    have c1 : 0 ≤ χ y := χ.nonneg
    have c2 : χ y ≤ 1 := χ.le_one
    by_cases hy : y ∈ K₂
    · have hyB := hK₂B hy
      have h2 := alg_ell (fun k i => Q y (ev k) i) (fun i k => q y (ev i) k) (hJm y hy) hm hM₀
        (fun i j => by
          have h3 := comp_sum (Q y) (q y (ev i)) j
          rw [hQq y hyB] at h3
          rw [← h3]
          simp [ev, eq_comm]) (fun i k => hqM y hy k i) ξ
      simp only [ha₀]
      have h4 : min (m / (9 * M₀ ^ 2)) 1 * ∑ i, ξ i ^ 2 ≤
          ∑ i, ∑ j, (J y * ∑ k, Q y (ev k) i * Q y (ev k) j) * ξ i * ξ j :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hξ).trans h2
      have h5 : min (m / (9 * M₀ ^ 2)) 1 * ∑ i, ξ i ^ 2 ≤ 1 * ∑ i, ξ i ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hξ
      have h6 := mul_le_mul_of_nonneg_left h4 c1
      have h7 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 c2)
      linarith
    · rw [hχ0 y hy]
      have h5 : min (m / (9 * M₀ ^ 2)) 1 * ∑ i, ξ i ^ 2 ≤ 1 * ∑ i, ξ i ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hξ
      linarith
  · have h1 : ContinuousOn (fun y => |(M y).det|) K := hdc.mono hKK₂
    refine (hentry h1 (h1.comp S.continuous.continuousOn hSK)).congr (ae_of_all _ fun y => ?_)
    by_cases hl : inner ℝ ν y < 0
    · simp only [J, hl, ite_true]
    · simp only [J, hl, ite_false]; rfl
  · filter_upwards [ae_restrict_mem hKmeas] with y hy
    exact (hJM y (hKK₂ hy)).trans ((le_abs_self _).trans hAJ)
  · -- the transformed weak equation
    intro Dv w hDv hw heq η hη hηt
    have hηK : tsupport η ⊆ K := hηt.trans ball_subset_closedBall
    have hηc : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact hKc ((subset_tsupport _).trans hηK)
    let g₁ (η : E 3 → ℝ) (y : E 3) : ℝ := |(M y).det| * ∑ k, Dv k (Φ y) *
      fderiv ℝ η y (Ni y (ev k))
    let g₂ (η : E 3 → ℝ) (y : E 3) : ℝ := |(M y).det| * (w (Φ y) * η y)
    have hhalf (η : E 3 → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
        (hηK : tsupport η ⊆ K) : IntegrableOn (g₁ η) P ∧ IntegrableOn (g₂ η) P ∧
        ∫ y in P, g₁ η y = -∫ y in P, g₂ η y :=
      half hΩo.measurableSet (hsrc.symm ▸ hΦs) hΦi hPm (hsrc.symm ▸ hPB) hPΩ
        (hsrc.symm ▸ hKB) (fun y hy h1 => ⟨hy, (hsign y (hKB hy)).1 h1⟩) hDv hw heq hη hηc hηK
    let η' : E 3 → ℝ := η ∘ S
    have hη' : ContDiff ℝ ∞ η' := hη.comp S.contDiff
    have hη't : tsupport η' ⊆ K := by
      refine closure_minimal (fun y hy => ?_) hKc.isClosed
      exact (hScb y _).1 (hηK (subset_tsupport _ hy))
    have hη'c : HasCompactSupport η' :=
      HasCompactSupport.of_support_subset_isCompact hKc ((subset_tsupport _).trans hη't)
    have hdη (y v : E 3) : fderiv ℝ η' (S y) v = fderiv ℝ η y (S v) := by
      have h1 : HasFDerivAt η (fderiv ℝ η y) (S (S y)) := by
        rw [hSS]
        exact (hη.differentiable (by simp) y).hasFDerivAt
      have h2 : HasFDerivAt η' ((fderiv ℝ η y).comp Sc) (S y) := h1.comp (S y) Sc.hasFDerivAt
      rw [h2.fderiv]
      rfl
    obtain ⟨a1, a2, a3⟩ := hhalf η hη hηc hηK
    obtain ⟨b1, b2, b3⟩ := hhalf η' hη' hη'c hη't
    let G₁ (y : E 3) : ℝ := J y * ∑ k, Dv k (T y) * fderiv ℝ η y (Q y (ev k))
    let G₂ (y : E 3) : ℝ := J y * w (T y) * η y
    have f1 := fold_int G₁ (g₁ η) (g₁ η') (fun y hy => by
      have hl : inner ℝ ν y < 0 := hy.2
      simp only [G₁, g₁, J, Q, hTlt y hl, hl, ite_true]) (fun y hy => by
      have hl : ¬ inner ℝ ν y < 0 := hy.2
      simp only [G₁, g₁, J, Q, hTge y hl, hl, ite_false, hdη, ContinuousLinearMap.comp_apply,
        hSc]) a1 b1
    have f2 := fold_int G₂ (g₂ η) (g₂ η') (fun y hy => by
      have hl : inner ℝ ν y < 0 := hy.2
      simp only [G₂, g₂, J, hTlt y hl, hl, ite_true, mul_assoc]) (fun y hy => by
      have hl : ¬ inner ℝ ν y < 0 := hy.2
      simp only [G₂, g₂, J, η', hTge y hl, hl, ite_false, mul_assoc, Function.comp_apply, hSS])
      a2 b2
    have hz : ∀ y, y ∉ K → η y = 0 ∧ ∀ i, partialDeriv i η y = 0 := fun y hy => by
      have h1 : y ∉ tsupport η := fun h2 => hy (hηK h2)
      refine ⟨image_eq_zero_of_notMem_tsupport h1, fun i => ?_⟩
      have h3 : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp h1
      simp [partialDeriv, h3.fderiv_eq]
    have l1 : ∫ y, ∑ i, ∑ j, a i j y * pullGrad T q Dv j y * partialDeriv i η y =
        ∫ y in K, G₁ y := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y hy => by
        simp [(hz y hy).2]]
      refine setIntegral_congr_fun hKmeas fun y hy => ?_
      have hyB := hKB hy
      have h1 := alg_key (fun k i => Q y (ev k) i) (fun j l => q y (ev j) l)
        (fun l => Dv l (T y)) (fun i => partialDeriv i η y) (J y) (fun k l => by
          have h3 := comp_sum (q y) (Q y (ev k)) l
          rw [hqQ y hyB] at h3
          rw [← h3]
          simp [ev, eq_comm])
      have h2 (i j : Fin 3) : a i j y = J y * ∑ k, Q y (ev k) i * Q y (ev k) j := by
        simp only [a, hχ1 y hy, ha₀]
        ring
      have h3 (k : Fin 3) : fderiv ℝ η y (Q y (ev k)) =
          ∑ i, partialDeriv i η y * Q y (ev k) i := clm_apply_eq_sum _ _
      simp only [h2, pullGrad, G₁, h3]
      exact h1
    have l2 : ∫ y, J y * w (T y) * η y = ∫ y in K, G₂ y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [(hz y hy).1]).symm
    rw [l1, l2, f1, f2, a3, b3]
    ring
  · refine ⟨hΦ0 ▸ Φ.map_source (hsrc ▸ mem_ball_self hR), ?_⟩
    rw [mem_preimage, ← hΦ0, Φ.left_inv (hsrc ▸ mem_ball_self hR)]
    exact mem_ball_self (by positivity)
  · exact Φ.continuousOn_symm.mono fun x hx => hx.2.1
  · exact fun x hx => hx.2.2
  · intro x hx
    have hr : Φ (Φ.symm x) = x := Φ.right_inv hx.2.1
    have hle : inner ℝ ν (Φ.symm x) ≤ 0 := by
      by_contra hc
      have hop : IsOpen (Φ.target ∩ Φ.symm ⁻¹' (B ∩ {y | 0 < inner ℝ ν y})) :=
        Φ.isOpen_inter_preimage_symm (hBo.inter (isOpen_lt continuous_const hℓ))
      obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff.1 hx.1 _ hop ⟨hx.2.1, hUB x hx.2, not_le.1 hc⟩
      have h1 := (hsign _ hz.2.1).1 (by rwa [Φ.right_inv hz.1])
      exact absurd h1 (not_lt.2 (le_of_lt hz.2.2))
    by_cases hl : inner ℝ ν (Φ.symm x) < 0
    · rw [hTlt _ hl, hr]
    · rw [hTge _ hl, hS0 _ (le_antisymm hle (not_lt.1 hl)), hr]

end Domains.Biology.CancerGenomics.StrongSolution.K5

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (smoothDomain_isOpen)

namespace Domains.Biology.CancerGenomics.StrongSolution

/-- Functions with an `L²` Neumann Laplacian are continuous up to the boundary. -/
private theorem neumann_continuous {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v w : E 3 → ℝ, IsNeumannLaplacian Ω v w → ∃ v' : E 3 → ℝ,
      ContinuousOn v' (closure Ω) ∧ v =ᵐ[volume.restrict Ω] v' ∧ ∀ R : ℝ, 1 ≤ R →
        ∀ x ∈ closure Ω, |v' x| ≤ C * (R ^ (3 / 2 : ℝ) *
          (eLpNorm v 2 (volume.restrict Ω)).toReal + R ^ (-(1 / 2) : ℝ) *
          ((eLpNorm v 2 (volume.restrict Ω)).toReal +
            (eLpNorm w 2 (volume.restrict Ω)).toReal)) := by
  classical
  have ho : IsOpen Ω := smoothDomain_isOpen h
  have hc : IsCompact (closure Ω) := h.isBounded.isCompact_closure
  have loc : ∀ x₀ ∈ closure Ω, ∃ U : Set (E 3), IsOpen U ∧ x₀ ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ v w : E 3 → ℝ, IsNeumannLaplacian Ω v w → ∃ v' : E 3 → ℝ,
      ContinuousOn v' (closure Ω ∩ U) ∧ (∀ᵐ x ∂volume.restrict Ω, x ∈ U → v x = v' x) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ x ∈ closure Ω ∩ U, |v' x| ≤ C * (R ^ (3 / 2 : ℝ) *
        (eLpNorm v 2 (volume.restrict Ω)).toReal + R ^ (-(1 / 2) : ℝ) *
        ((eLpNorm v 2 (volume.restrict Ω)).toReal +
          (eLpNorm w 2 (volume.restrict Ω)).toReal)) := by
    intro x₀ hx₀
    have : ∃ r T q c L a J A θ U s, LChart Ω x₀ r T q c L a J A θ U s := by
      by_cases hx : x₀ ∈ Ω
      · exact K1.exists_interior ho hx
      · exact K5.exists_boundary h ⟨hx₀, by rwa [ho.interior_eq]⟩
    obtain ⟨r, T, q, c, L, a, J, A, θ, U, s, hL⟩ := this
    exact ⟨U, hL.U_open, hL.mem_U, K3.local_bound h hL⟩
  choose! U hUo hxU C hC0 hC using loc
  obtain ⟨t, htc, hcov⟩ := hc.elim_nhds_subcover U fun x hx => (hUo x hx).mem_nhds (hxU x hx)
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x hx => hC0 x (htc x hx), fun v w hvw => ?_⟩
  choose! V hVc hVae hVb using fun x (hx : x ∈ closure Ω) => hC x hx v w hvw
  -- the local representatives agree on overlaps
  have hag : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ z ∈ closure Ω, z ∈ U x → z ∈ U y →
      V x z = V y z := by
    intro x hx y hy z hz hzx hzy
    by_contra hne
    let O : Set (E 3) := U x ∩ U y
    have hO : IsOpen O := (hUo x hx).inter (hUo y hy)
    have s1 : closure Ω ∩ O ⊆ closure Ω ∩ U x := fun z hz => ⟨hz.1, hz.2.1⟩
    have s2 : closure Ω ∩ O ⊆ closure Ω ∩ U y := fun z hz => ⟨hz.1, hz.2.2⟩
    have hd : ContinuousOn (fun z => V x z - V y z) (closure Ω ∩ O) :=
      ((hVc x hx).mono s1).sub ((hVc y hy).mono s2)
    have h1 : ∀ᶠ p in 𝓝[closure Ω ∩ O] z, V x p - V y p ≠ 0 :=
      (hd z ⟨hz, hzx, hzy⟩).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨W, hWo, hzW, hW⟩ := mem_nhdsWithin.1 h1
    obtain ⟨p, ⟨hpW, hpO⟩, hpΩ⟩ := mem_closure_iff.1 hz (W ∩ O) (hWo.inter hO) ⟨hzW, hzx, hzy⟩
    have hop : IsOpen (W ∩ O ∩ Ω) := (hWo.inter hO).inter ho
    have hpos : 0 < volume (W ∩ O ∩ Ω) := hop.measure_pos _ ⟨p, ⟨hpW, hpO⟩, hpΩ⟩
    have h2 : ∀ᵐ p : E 3, p ∉ W ∩ O ∩ Ω := by
      have h3 := (ae_restrict_iff' ho.measurableSet).1 ((hVae x hx).and (hVae y hy))
      filter_upwards [h3] with p hp hmem
      have h4 := hp hmem.2
      exact hW ⟨hmem.1.1, subset_closure hmem.2, hmem.1.2⟩
        (sub_eq_zero.2 ((h4.1 hmem.1.2.1).symm.trans (h4.2 hmem.1.2.2)))
    exact hpos.ne' (measure_eq_zero_iff_ae_notMem.2 h2)
  have hsel : ∀ z ∈ closure Ω, ∃ x ∈ t, z ∈ U x := fun z hz => by simpa using hcov hz
  choose! i hit hiU using hsel
  have hv' : ∀ x ∈ t, ∀ z ∈ closure Ω, z ∈ U x → V (i z) z = V x z := fun x hx z hz hzx =>
    hag _ (htc _ (hit z hz)) x (htc x hx) z hz (hiU z hz) hzx
  refine ⟨fun z => V (i z) z, fun z hz => ?_, ?_, fun R hR z hz => ?_⟩
  · have hx := hit z hz
    have hxc := htc _ hx
    have h1 : ContinuousWithinAt (V (i z)) (closure Ω ∩ U (i z)) z := hVc _ hxc z ⟨hz, hiU z hz⟩
    have h2 : ContinuousWithinAt (V (i z)) (closure Ω) z :=
      h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((hUo _ hxc).mem_nhds (hiU z hz))))
    refine h2.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hUo _ hxc).mem_nhds (hiU z hz))] with p hp hpU
    exact hv' _ hx p hp hpU
  · have h1 : ∀ᵐ z ∂volume.restrict Ω, ∀ x ∈ t, z ∈ U x → v z = V x z :=
      (Finset.eventually_all t).2 fun x hx => hVae x (htc x hx)
    filter_upwards [h1, self_mem_ae_restrict ho.measurableSet] with z hz hzΩ
    have hzc := subset_closure hzΩ
    exact hz _ (hit z hzc) (hiU z hzc)
  · have hx := hit z hz
    refine (hVb _ (htc _ hx) R hR z ⟨hz, hiU z hz⟩).trans ?_
    refine mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C)
      (fun x hx => hC0 x (htc x hx)) hx) ?_
    have hR0 : 0 < R := by linarith
    positivity

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH1On)

namespace Domains.Biology.CancerGenomics.StrongSolution

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- `w` is the Laplacian of `v` in the eigenbasis `e` with eigenvalues `-lam k`. -/
private def IsLap (e : HilbertBasis ι ℝ H) (lam : ι → ℝ) (v w : H) : Prop :=
  ∀ k, inner ℝ (e k) w = -lam k * inner ℝ (e k) v

/-- Finite energy. -/
private def FinEn (e : HilbertBasis ι ℝ H) (lam : ι → ℝ) (v : H) : Prop :=
  Summable fun k => lam k * inner ℝ (e k) v ^ 2

/-- The Dirichlet energy in the eigenbasis. -/
private noncomputable def energy (e : HilbertBasis ι ℝ H) (lam : ι → ℝ) (v : H) : ℝ :=
  ∑' k, lam k * inner ℝ (e k) v ^ 2

/-- Abstract trajectory with time derivative `yt` and Laplacian `ly`. -/
private structure Traj (e : HilbertBasis ι ℝ H) (lam : ι → ℝ) (T : ℝ) (y yt ly : ℝ → H) : Prop where
  yt_memLp : MemLp yt 2 (volume.restrict (Ioo 0 T))
  ly_memLp : MemLp ly 2 (volume.restrict (Ioo 0 T))
  eq_add : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, yt s
  lap : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsLap e lam (y t) (ly t)
  finEn : FinEn e lam (y 0)
end Abstract

/-- `L²(Ω)`. -/
private noncomputable abbrev L2 (Ω : Set (E 3)) := Lp ℝ 2 (volume.restrict Ω)

/-- Everything needed about the Neumann Laplacian on `Ω`. -/
private structure NSpec {ι : Type*} (Ω : Set (E 3)) (e : HilbertBasis ι ℝ (L2 Ω)) (lam : ι → ℝ)
    : Prop where
  lam_nonneg : ∀ k, 0 ≤ lam k
  lap_iff : ∀ v w : L2 Ω, IsNeumannLaplacian Ω v w ↔ IsLap e lam v w
  grad : ∃ D : Fin 3 → L2 Ω → L2 Ω, ∀ v, FinEn e lam v →
    (∀ i, IsWeakPartialDerivOn Ω i v (D i v)) ∧ ∑ i, ‖D i v‖ ^ 2 = energy e lam v ∧
      ∀ w, FinEn e lam w → ∀ i, ∀ c : ℝ, D i (v + c • w) = D i v + c • D i w
  finEn_of_h1 : ∀ v : L2 Ω, MemH1On Ω v → FinEn e lam v
  mono : ∀ g : ℝ → ℝ, Monotone g → (∃ L, LipschitzWith L g) → ∀ v w : L2 Ω, IsLap e lam v w →
    ∫ x in Ω, g (v x) * w x ≤ 0
  sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ v w : L2 Ω, IsLap e lam v w → ∃ v' : E 3 → ℝ,
    ContinuousOn v' (closure Ω) ∧ v =ᵐ[volume.restrict Ω] v' ∧ ∀ R : ℝ, 1 ≤ R → ∀ x ∈ closure Ω,
      |v' x| ≤ C * (R ^ (3 / 2 : ℝ) * ‖v‖ + R ^ (-(1 / 2) : ℝ) * (‖v‖ + ‖w‖))

/-- Clamp to `[-a, a]`. -/
private noncomputable def cl (a r : ℝ) : ℝ := max (-a) (min a r)
/-- Truncated `F₁'`. -/
private noncomputable def bF (S : SystemData) (ε r : ℝ) : ℝ := deriv S.F₁ (cl (1 - ε) r)
/-- Truncated `F₂'`. -/
private noncomputable def cF (S : SystemData) (r : ℝ) : ℝ := deriv S.F₂ (cl 1 r)
/-- Truncated proliferation term. -/
private noncomputable def prol (S : SystemData) (K r m s : ℝ) : ℝ :=
  S.P r * (cl K s + S.χ * (1 - cl 1 r) - cl K m)

/-- Solution of the truncated system, as `L²(Ω)`-valued trajectories. -/
private structure TruncSol {ι : Type*} (S : SystemData) (u : Control)
    (e : HilbertBasis ι ℝ (L2 S.Ω))
    (lam : ι → ℝ) (ε K : ℝ) (μ μt lμ φ φt lφ σ σt lσ : ℝ → L2 S.Ω) : Prop where
  trμ : Traj e lam S.T μ μt lμ
  trφ : Traj e lam S.T φ φt lφ
  trσ : Traj e lam S.T σ σt lσ
  iμ : μ 0 =ᵐ[volume.restrict S.Ω] S.μ₀
  iφ : φ 0 =ᵐ[volume.restrict S.Ω] S.φ₀
  iσ : σ 0 =ᵐ[volume.restrict S.Ω] S.σ₀
  eqμ : ∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), ∀ᵐ x ∂(volume.restrict S.Ω),
    S.α * μt t x + φt t x - lμ t x = prol S K (φ t x) (μ t x) (σ t x) - S.h t x * u 0 t x
  eqφ : ∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), ∀ᵐ x ∂(volume.restrict S.Ω),
    S.β * φt t x - lφ t x + bF S ε (φ t x) + cF S (φ t x) = μ t x + S.χ * σ t x
  eqσ : ∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), ∀ᵐ x ∂(volume.restrict S.Ω),
    σt t x - lσ t x = -S.χ * lφ t x - prol S K (φ t x) (μ t x) (σ t x) + u 1 t x
end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {y yt ly z zt lz : ℝ → H}

namespace LinAux

private theorem intInt {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : IntegrableOn f (Ioo 0 T)) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable f volume a b := by
  have h0 : (0 : ℝ) ≤ T := ha.1.trans ha.2
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le h0).2 hf
  exact h.mono_set (by
    rw [uIcc_of_le h0]
    exact uIcc_subset_Icc ha hb)

private theorem memLp_intOn {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) : IntegrableOn f (Ioo 0 T) :=
  hf.integrable (by norm_num)

/-- a.e. on the full interval from a.e. on the open one -/
private theorem ae_uIoc {p : ℝ → Prop} (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), p s) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) : ∀ᵐ s, s ∈ uIoc a b → p s := by
  have hne : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, hne] with s h1 h2 hs
  rw [uIoc_of_le hab] at hs
  exact h1 ⟨ha.1.trans_lt hs.1, (lt_of_le_of_ne hs.2 h2).trans_le hb.2⟩

private theorem hasFDerivAt_of_quad {Φ : H → ℝ} {g : H → H} {L : ℝ}
    (hΦ : ∀ v w, |Φ w - Φ v - inner ℝ (g v) (w - v)| ≤ L * ‖w - v‖ ^ 2) (v : H) :
    HasFDerivAt Φ (innerSL ℝ (g v)) v := by
  rw [hasFDerivAt_iff_isLittleO]
  have h1 : (fun w => Φ w - Φ v - (innerSL ℝ (g v)) (w - v)) =O[𝓝 v] fun w => ‖w - v‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound L (Eventually.of_forall fun w => ?_)
    simpa using hΦ v w
  refine h1.trans_isLittleO ?_
  have h2 : Tendsto (fun w => w - v) (𝓝 v) (𝓝 0) := by
    have h3 : Continuous fun w : H => w - v := by fun_prop
    simpa using h3.tendsto v
  exact (Asymptotics.isLittleO_norm_pow_id (E' := H) (one_lt_two)).comp_tendsto h2

/-- Vector-valued primitives are absolutely continuous. -/
private theorem ac_primitive {t : ℝ} (hI : IntervalIntegrable yt volume 0 t) :
    AbsolutelyContinuousOnInterval (fun s => ∫ r in (0 : ℝ)..s, yt r) 0 t := by
  have h1 := hI.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at h1 ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h1 ε hε
  refine ⟨δ, hδ, fun E hE hd => lt_of_le_of_lt ?_ (h E hE hd)⟩
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := hE.1 i hi
  have h2 {a : ℝ} (ha : a ∈ uIcc 0 t) : IntervalIntegrable yt volume 0 a :=
    hI.mono_set (uIcc_subset_uIcc_left ha)
  rw [dist_eq_norm, dist_eq_norm,
    intervalIntegral.integral_interval_sub_left (h2 hi'.1) (h2 hi'.2),
    intervalIntegral.integral_interval_sub_left (h2 hi'.1).norm (h2 hi'.2).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- Chain rule for a primitive and a `C^{1,1}` functional. -/
private theorem chain_aux [CompleteSpace H] {t : ℝ} (ht : 0 ≤ t)
    (hI : IntervalIntegrable yt volume 0 t)
    (hy : ∀ s ∈ Icc 0 t, y s = y 0 + ∫ r in (0 : ℝ)..s, yt r) {Φ : H → ℝ} {g : H → H} {L : ℝ}
    (hg : ∃ L', LipschitzWith L' g)
    (hΦ : ∀ v w, |Φ w - Φ v - inner ℝ (g v) (w - v)| ≤ L * ‖w - v‖ ^ 2) :
    Φ (y t) - Φ (y 0) = ∫ s in (0 : ℝ)..t, inner ℝ (g (y s)) (yt s) := by
  obtain ⟨L', hL'⟩ := hg
  let Y (s : ℝ) : H := y 0 + ∫ r in (0 : ℝ)..s, yt r
  have hYac : AbsolutelyContinuousOnInterval Y 0 t := by
    have h1 := ac_primitive hI
    have h2 : LipschitzWith 1 fun v : H => y 0 + v :=
      LipschitzWith.of_dist_le_mul fun a b => by simp
    exact h2.comp_absolutelyContinuousOnInterval h1
  have hYb : ∃ R, ∀ s ∈ uIcc 0 t, ‖Y s‖ ≤ R := by
    exact isCompact_uIcc.exists_bound_of_continuousOn hYac.continuousOn
  obtain ⟨R, hR⟩ := hYb
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 left_mem_uIcc)
  have hLip : LipschitzOnWith (‖g 0‖ + L' * R + |L| * (2 * R)).toNNReal Φ
      (Metric.closedBall 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw v hv => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    have hw' : ‖w‖ ≤ R := by simpa using hw
    have hv' : ‖v‖ ≤ R := by simpa using hv
    have h1 : ‖g v‖ ≤ ‖g 0‖ + L' * R := by
      have h2 := hL'.norm_sub_le v 0
      have h3 : ‖g v‖ ≤ ‖g 0‖ + ‖g v - g 0‖ := by
        simpa using norm_add_le (g 0) (g v - g 0)
      have h4 : (L' : ℝ) * ‖v - 0‖ ≤ L' * R := by
        rw [sub_zero]; gcongr
      linarith
    have h5 : ‖w - v‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    have h6 : |inner ℝ (g v) (w - v)| ≤ ‖g v‖ * ‖w - v‖ := abs_real_inner_le_norm _ _
    have h7 : L * ‖w - v‖ ^ 2 ≤ |L| * (2 * R) * ‖w - v‖ := by
      calc L * ‖w - v‖ ^ 2 ≤ |L| * ‖w - v‖ ^ 2 := by gcongr; exact le_abs_self L
        _ = |L| * ‖w - v‖ * ‖w - v‖ := by ring
        _ ≤ |L| * (2 * R) * ‖w - v‖ := by gcongr
    have h8 : ‖g v‖ * ‖w - v‖ ≤ (‖g 0‖ + L' * R) * ‖w - v‖ := by gcongr
    have h9 := (abs_sub_abs_le_abs_sub (Φ w - Φ v) (inner ℝ (g v) (w - v))).trans (hΦ v w)
    linarith
  have hac : AbsolutelyContinuousOnInterval (Φ ∘ Y) 0 t :=
    hLip.comp_absolutelyContinuousOnInterval (fun s hs => by simpa using hR s hs) hYac
  have hder : ∀ᵐ s, s ∈ uIcc 0 t → HasDerivAt (Φ ∘ Y) (inner ℝ (g (Y s)) (yt s)) s := by
    filter_upwards [hI.ae_hasDerivAt_integral] with s hs hmem
    have h1 : HasDerivAt Y (yt s) s := (hs hmem 0 left_mem_uIcc).const_add _
    exact (hasFDerivAt_of_quad hΦ (Y s)).comp_hasDerivAt s h1
  have hft := hac.integral_deriv_eq_sub
  have hYt : ∀ s ∈ Icc 0 t, Y s = y s := fun s hs => (hy s hs).symm
  simp only [Function.comp_apply] at hft
  rw [hYt t ⟨ht, le_rfl⟩, hYt 0 ⟨le_rfl, ht⟩] at hft
  rw [← hft]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hder] with s hs hmem
  have hm : s ∈ uIcc 0 t := uIoc_subset_uIcc hmem
  rw [← hYt s (uIcc_of_le ht ▸ hm)]
  exact (hs hm).deriv

end LinAux

open LinAux

private theorem Traj.continuousOn (h : Traj e lam T y yt ly) : ContinuousOn y (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty hT.not_ge]
  have hI := intInt (memLp_intOn h.yt_memLp) (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  have h1 := (ac_primitive hI).continuousOn
  rw [uIcc_of_le hT] at h1
  exact (continuousOn_const.add h1).congr fun t ht => h.eq_add t ht

private theorem LinAux.finEn_add_smul (hl : ∀ k, 0 ≤ lam k) {v w : H} (hv : FinEn e lam v)
    (hw : FinEn e lam w) (c : ℝ) : FinEn e lam (v + c • w) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hl k) (sq_nonneg _)) (fun k => ?_)
    ((hv.mul_left 2).add (hw.mul_left (2 * c ^ 2)))
  rw [inner_add_right, inner_smul_right]
  have h1 := hl k
  have h2 : (inner ℝ (e k) v + c * inner ℝ (e k) w) ^ 2 ≤
      2 * inner ℝ (e k) v ^ 2 + 2 * c ^ 2 * inner ℝ (e k) w ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ (e k) v - c * inner ℝ (e k) w)]
  have := mul_le_mul_of_nonneg_left h2 h1
  linarith

private theorem Traj.add_smul (h : Traj e lam T y yt ly) (h' : Traj e lam T z zt lz)
    (hl : ∀ k, 0 ≤ lam k) (c : ℝ) : Traj e lam T (fun t => y t + c • z t)
      (fun t => yt t + c • zt t) (fun t => ly t + c • lz t) where
  yt_memLp := h.yt_memLp.add (h'.yt_memLp.const_smul c)
  ly_memLp := h.ly_memLp.add (h'.ly_memLp.const_smul c)
  eq_add t ht := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have h1 : ∫ s in (0 : ℝ)..t, (yt s + c • zt s) =
        (∫ s in (0 : ℝ)..t, yt s) + ∫ s in (0 : ℝ)..t, c • zt s :=
      intervalIntegral.integral_add (intInt (memLp_intOn h.yt_memLp) h0 ht)
        ((intInt (memLp_intOn h'.yt_memLp) h0 ht).smul c)
    rw [h1, intervalIntegral.integral_smul, h.eq_add t ht, h'.eq_add t ht, smul_add]
    abel
  lap := by
    filter_upwards [h.lap, h'.lap] with t h1 h2 k
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, h1 k, h2 k]
    ring
  finEn := finEn_add_smul hl h.finEn h'.finEn c

private theorem Traj.restrict (h : Traj e lam T y yt ly) {T' : ℝ} (hT : T' ≤ T) :
    Traj e lam T' y yt ly where
  yt_memLp := h.yt_memLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl)
  ly_memLp := h.ly_memLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl)
  eq_add t ht := h.eq_add t ⟨ht.1, ht.2.trans hT⟩
  lap := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl) h.lap
  finEn := h.finEn

private theorem Traj.chain [CompleteSpace H] (h : Traj e lam T y yt ly) {Φ : H → ℝ}
    {g : H → H} {L : ℝ}
    (hg : ∃ L', LipschitzWith L' g)
    (hΦ : ∀ v w, |Φ w - Φ v - inner ℝ (g v) (w - v)| ≤ L * ‖w - v‖ ^ 2) :
    ∀ t ∈ Icc 0 T, Φ (y t) - Φ (y 0) = ∫ s in (0 : ℝ)..t, inner ℝ (g (y s)) (yt s) :=
  fun _ ht => chain_aux ht.1
    (intInt (memLp_intOn h.yt_memLp) ⟨le_rfl, ht.1.trans ht.2⟩ ht)
    (fun s hs => h.eq_add s ⟨hs.1, hs.2.trans ht.2⟩) hg hΦ

private theorem Traj.norm_sq_eq [CompleteSpace H] (h : Traj e lam T y yt ly) : ∀ t ∈ Icc 0 T,
    ‖y t‖ ^ 2 - ‖y 0‖ ^ 2 = 2 * ∫ s in (0 : ℝ)..t, inner ℝ (y s) (yt s) := by
  intro t ht
  have h1 := h.chain (Φ := fun v => ‖v‖ ^ 2) (g := fun v => (2 : ℝ) • v) (L := 1)
    ⟨_, (lipschitzWith_smul (2 : ℝ))⟩ (fun v w => ?_) t ht
  · rw [h1, ← intervalIntegral.integral_const_mul]
    simp only [inner_smul_left, RCLike.conj_to_real]
  · have h2 : ‖w‖ ^ 2 - ‖v‖ ^ 2 - inner ℝ ((2 : ℝ) • v) (w - v) = ‖w - v‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm w v]
      simp only [RCLike.conj_to_real]
      ring
    rw [h2, abs_of_nonneg (sq_nonneg _), one_mul]

private theorem IsLap.finEn {v w : H} (h : IsLap e lam v w) (_hl : ∀ k, 0 ≤ lam k) :
    FinEn e lam v := by
  refine (e.summable_inner_mul_inner w v).neg.congr fun k => ?_
  rw [real_inner_comm, h k]
  ring

private theorem IsLap.inner_eq {v w : H} (h : IsLap e lam v w) (_hl : ∀ k, 0 ≤ lam k) :
    inner ℝ w v = -energy e lam v := by
  rw [← e.tsum_inner_mul_inner w v, energy, ← tsum_neg]
  refine tsum_congr fun k => ?_
  rw [real_inner_comm, h k]
  ring

private theorem energy_nonneg (hl : ∀ k, 0 ≤ lam k) (v : H) : 0 ≤ energy e lam v :=
  tsum_nonneg fun k => mul_nonneg (hl k) (sq_nonneg _)

private theorem IsLap.abs_inner_le {v w x : H} (h : IsLap e lam v w) (hl : ∀ k, 0 ≤ lam k)
    (hx : FinEn e lam x) : |inner ℝ w x| ≤ √(energy e lam v) * √(energy e lam x) := by
  have hv := h.finEn hl
  rw [← Real.sqrt_mul (energy_nonneg hl v)]
  refine Real.abs_le_sqrt ?_
  have h1 := (e.hasSum_inner_mul_inner w x)
  have h2 : Tendsto (fun F : Finset ι => (∑ k ∈ F, inner ℝ w (e k) * inner ℝ (e k) x) ^ 2) atTop
      (𝓝 (inner ℝ w x ^ 2)) := Tendsto.pow h1 2
  refine le_of_tendsto h2 (Eventually.of_forall fun F => ?_)
  have h3 : ∑ k ∈ F, inner ℝ w (e k) * inner ℝ (e k) x =
      ∑ k ∈ F, (-(√(lam k) * inner ℝ (e k) v)) * (√(lam k) * inner ℝ (e k) x) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm, h k]
    have := Real.mul_self_sqrt (hl k)
    linear_combination (inner ℝ (e k) v * inner ℝ (e k) x) * this
  rw [h3]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h4 (u : H) : ∑ k ∈ F, (√(lam k) * inner ℝ (e k) u) ^ 2 =
      ∑ k ∈ F, lam k * inner ℝ (e k) u ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hl k)]
  simp only [neg_sq]
  rw [h4, h4]
  exact mul_le_mul (hv.sum_le_tsum F fun k _ => mul_nonneg (hl k) (sq_nonneg _))
    (hx.sum_le_tsum F fun k _ => mul_nonneg (hl k) (sq_nonneg _))
    (Finset.sum_nonneg fun k _ => mul_nonneg (hl k) (sq_nonneg _)) (energy_nonneg hl v)

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {y yt ly z zt lz : ℝ → H}

namespace LinAux

/-- Partial energy. -/
private noncomputable def pE (e : HilbertBasis ι ℝ H) (lam : ι → ℝ) (F : Finset ι) (v : H) : ℝ :=
  ∑ k ∈ F, lam k * inner ℝ (e k) v ^ 2

/-- Partial inner product. -/
private noncomputable def pI (e : HilbertBasis ι ℝ H) (F : Finset ι) (u v : H) : ℝ :=
  ∑ k ∈ F, inner ℝ (e k) u * inner ℝ (e k) v

/-- Gradient of the partial energy. -/
private noncomputable def pG (e : HilbertBasis ι ℝ H) (lam : ι → ℝ) (F : Finset ι) : H →L[ℝ] H :=
  ∑ k ∈ F, (2 * lam k) • (innerSL ℝ (e k)).smulRight (e k)

private theorem pG_inner (F : Finset ι) (v u : H) :
    inner ℝ (pG e lam F v) u = ∑ k ∈ F, 2 * lam k * inner ℝ (e k) v * inner ℝ (e k) u := by
  simp only [pG, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem sq_inner_le (k : ι) (u : H) : inner ℝ (e k) u ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := abs_real_inner_le_norm (e k) u
  rw [e.orthonormal.1 k, one_mul] at h
  exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

private theorem pE_quad (hl : ∀ k, 0 ≤ lam k) (F : Finset ι) (v w : H) :
    |pE e lam F w - pE e lam F v - inner ℝ (pG e lam F v) (w - v)| ≤
      (∑ k ∈ F, lam k) * ‖w - v‖ ^ 2 := by
  have h1 : pE e lam F w - pE e lam F v - inner ℝ (pG e lam F v) (w - v) =
      ∑ k ∈ F, lam k * inner ℝ (e k) (w - v) ^ 2 := by
    rw [pG_inner, pE, pE, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sub_right]
    ring
  rw [h1, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hl k) (sq_nonneg _)),
    Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sq_inner_le k _) (hl k)

private theorem abs_pI_le (F : Finset ι) (u v : H) : |pI e F u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_pow]
  have h (x : H) : ∑ k ∈ F, inner ℝ (e k) x ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa using e.orthonormal.sum_inner_products_le x (s := F)
  exact mul_le_mul (h u) (h v) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem tendsto_pI (u v : H) : Tendsto (fun F => pI e F u v) atTop (𝓝 (inner ℝ u v)) := by
  have h := e.hasSum_inner_mul_inner u v
  refine Tendsto.congr (fun F => ?_) h
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]

private theorem intOn_mul_norm (h : Traj e lam T y yt ly) :
    IntegrableOn (fun s => ‖ly s‖ * ‖yt s‖) (Ioo 0 T) :=
  h.ly_memLp.norm.integrable_mul h.yt_memLp.norm

private theorem pI_meas (h : Traj e lam T y yt ly) (F : Finset ι) :
    AEStronglyMeasurable (fun s => pI e F (ly s) (yt s)) (volume.restrict (Ioo 0 T)) := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  exact (aestronglyMeasurable_const.inner h.ly_memLp.aestronglyMeasurable).mul
    (aestronglyMeasurable_const.inner h.yt_memLp.aestronglyMeasurable)

private theorem pE_eq [CompleteSpace H] (h : Traj e lam T y yt ly) (hl : ∀ k, 0 ≤ lam k)
    (F : Finset ι) :
    ∀ t ∈ Icc 0 T, pE e lam F (y t) - pE e lam F (y 0) =
      -2 * ∫ s in (0 : ℝ)..t, pI e F (ly s) (yt s) := by
  intro t ht
  rw [h.chain ⟨_, (pG e lam F).lipschitzWith⟩ (pE_quad hl F) t ht,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc h.lap ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1] with s hs hm
  rw [pG_inner, pI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs hm k]
  ring

private theorem finEn_and_energy_eq [CompleteSpace H] [Countable ι] (h : Traj e lam T y yt ly)
    (hl : ∀ k, 0 ≤ lam k) {t : ℝ} (ht : t ∈ Icc 0 T) : FinEn e lam (y t) ∧
      energy e lam (y t) - energy e lam (y 0) =
        -2 * ∫ s in (0 : ℝ)..t, inner ℝ (ly s) (yt s) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hB := intInt (intOn_mul_norm h) h0 ht
  have hm (F : Finset ι) : AEStronglyMeasurable (fun s => pI e F (ly s) (yt s))
      (volume.restrict (uIoc 0 t)) := by
    have h1 : IntegrableOn (fun s => pI e F (ly s) (yt s)) (Ioo 0 T) :=
      (intOn_mul_norm h).mono' (pI_meas h F) (ae_of_all _ fun s => abs_pI_le F _ _)
    exact (intervalIntegrable_iff.1 (intInt h1 h0 ht)).aestronglyMeasurable
  have hfin : FinEn e lam (y t) := by
    refine summable_of_sum_le (c := energy e lam (y 0) + 2 * ∫ s in (0 : ℝ)..t, ‖ly s‖ * ‖yt s‖)
      (fun k => mul_nonneg (hl k) (sq_nonneg _)) fun F => ?_
    have h1 := pE_eq h hl F t ht
    have h2 : |∫ s in (0 : ℝ)..t, pI e F (ly s) (yt s)| ≤ ∫ s in (0 : ℝ)..t, ‖ly s‖ * ‖yt s‖ :=
      intervalIntegral.norm_integral_le_of_norm_le (f := fun s => pI e F (ly s) (yt s)) ht.1
        (ae_of_all _ fun s _ => abs_pI_le F _ _) hB
    have h3 : pE e lam F (y 0) ≤ energy e lam (y 0) :=
      h.finEn.sum_le_tsum F fun k _ => mul_nonneg (hl k) (sq_nonneg _)
    have h4 := (abs_le.1 h2).1
    change pE e lam F (y t) ≤ _
    linarith
  refine ⟨hfin, ?_⟩
  have hL : Tendsto (fun F => pE e lam F (y t) - pE e lam F (y 0)) atTop
      (𝓝 (energy e lam (y t) - energy e lam (y 0))) := by
    have h1 : Tendsto (fun F => pE e lam F (y t)) atTop (𝓝 (energy e lam (y t))) :=
      Summable.hasSum hfin
    have h2 : Tendsto (fun F => pE e lam F (y 0)) atTop (𝓝 (energy e lam (y 0))) :=
      Summable.hasSum h.finEn
    exact h1.sub h2
  have hR : Tendsto (fun F : Finset ι => -2 * ∫ s in (0 : ℝ)..t, pI e F (ly s) (yt s)) atTop
      (𝓝 (-2 * ∫ s in (0 : ℝ)..t, inner ℝ (ly s) (yt s))) := by
    refine Tendsto.const_mul _ ?_
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖ly s‖ * ‖yt s‖) (Eventually.of_forall hm)
      (Eventually.of_forall fun F => ae_of_all _ fun s _ => abs_pI_le F _ _) hB
      (ae_of_all _ fun s _ => tendsto_pI _ _)
  exact tendsto_nhds_unique hL (hR.congr fun F => (pE_eq h hl F t ht).symm)

private theorem energy_parallelogram {a b : H} (hl : ∀ k, 0 ≤ lam k) (ha : FinEn e lam a)
    (hb : FinEn e lam b) : energy e lam (a - b) + energy e lam (a + b) =
      2 * energy e lam a + 2 * energy e lam b := by
  have h1 : FinEn e lam (a - b) := by
    simpa [sub_eq_add_neg] using finEn_add_smul hl ha hb (-1)
  have h2 : FinEn e lam (a + b) := by simpa using finEn_add_smul hl ha hb 1
  rw [energy, energy, energy, energy, ← Summable.tsum_add h1 h2, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (ha.mul_left 2) (hb.mul_left 2)]
  refine tsum_congr fun k => ?_
  rw [inner_sub_right, inner_add_right]
  ring

private theorem pE_continuous (F : Finset ι) : Continuous (pE e lam F) := by
  unfold pE
  fun_prop

end LinAux

open LinAux

private theorem Traj.finEn_all [CompleteSpace H] (h : Traj e lam T y yt ly)
    (hl : ∀ k, 0 ≤ lam k) [Countable ι] : ∀ t ∈ Icc 0 T, FinEn e lam (y t) :=
  fun _ ht => (finEn_and_energy_eq h hl ht).1

private theorem Traj.energy_eq [CompleteSpace H] (h : Traj e lam T y yt ly)
    (hl : ∀ k, 0 ≤ lam k) [Countable ι] :
    ∀ t ∈ Icc 0 T, energy e lam (y t) - energy e lam (y 0) =
      -2 * ∫ s in (0 : ℝ)..t, inner ℝ (ly s) (yt s) :=
  fun _ ht => (finEn_and_energy_eq h hl ht).2

private theorem Traj.energy_tendsto [CompleteSpace H] (h : Traj e lam T y yt ly)
    (hl : ∀ k, 0 ≤ lam k) [Countable ι] : ∀ t₀ ∈ Icc 0 T,
    Tendsto (fun t => energy e lam (y t - y t₀)) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hint : IntegrableOn (fun s => inner ℝ (ly s) (yt s)) (Ioo 0 T) :=
    (intOn_mul_norm h).mono' (h.ly_memLp.aestronglyMeasurable.inner
      h.yt_memLp.aestronglyMeasurable) (ae_of_all _ fun s => abs_real_inner_le_norm _ _)
  have hc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, inner ℝ (ly s) (yt s)) (Icc 0 T) := by
    have h1 := ((intInt hint (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
      ).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc).continuousOn
    rwa [uIcc_of_le hT] at h1
  have hE : Tendsto (fun t => energy e lam (y t)) (𝓝[Icc 0 T] t₀) (𝓝 (energy e lam (y t₀))) := by
    have h1 : ContinuousOn (fun t => energy e lam (y 0) +
        -2 * ∫ s in (0 : ℝ)..t, inner ℝ (ly s) (yt s)) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_const.mul hc)
    refine (h1.congr fun t ht => ?_) t₀ ht₀
    linarith [h.energy_eq hl t ht]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
    ha.trans_le (energy_nonneg hl _), fun ε hε => ?_⟩
  have hF : ∃ F : Finset ι, energy e lam (y t₀) - ε / 8 < pE e lam F (y t₀) := by
    have h1 : Tendsto (fun F => pE e lam F (y t₀)) atTop (𝓝 (energy e lam (y t₀))) :=
      Summable.hasSum (h.finEn_all hl t₀ ht₀)
    exact ((tendsto_order.1 h1).1 _ (by linarith)).exists
  obtain ⟨F, hF⟩ := hF
  have hy : Tendsto y (𝓝[Icc 0 T] t₀) (𝓝 (y t₀)) := h.continuousOn t₀ ht₀
  have hP : Tendsto (fun t => pE e lam F (y t + y t₀)) (𝓝[Icc 0 T] t₀)
      (𝓝 (pE e lam F (y t₀ + y t₀))) :=
    ((pE_continuous F).tendsto _).comp (hy.add tendsto_const_nhds)
  have hU := ((hE.const_mul 2).add_const (2 * energy e lam (y t₀))).sub hP
  have h4 : pE e lam F (y t₀ + y t₀) = 4 * pE e lam F (y t₀) := by
    rw [pE, pE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_add_right]
    ring
  have hlt : 2 * energy e lam (y t₀) + 2 * energy e lam (y t₀) -
      pE e lam F (y t₀ + y t₀) < ε := by
    rw [h4]
    linarith
  filter_upwards [(tendsto_order.1 hU).2 ε hlt, self_mem_nhdsWithin] with t h5 ht
  have h6 := energy_parallelogram hl (h.finEn_all hl t ht) (h.finEn_all hl t₀ ht₀)
  have h7 : pE e lam F (y t + y t₀) ≤ energy e lam (y t + y t₀) := by
    have h8 : FinEn e lam (y t + y t₀) := by
      simpa using finEn_add_smul hl (h.finEn_all hl t ht) (h.finEn_all hl t₀ ht₀) 1
    exact h8.sum_le_tsum F fun k _ => mul_nonneg (hl k) (sq_nonneg _)
  linarith

/-- time shift -/
private theorem Traj.shift [CompleteSpace H] (h : Traj e lam T y yt ly) (hl : ∀ k, 0 ≤ lam k)
    [Countable ι] {s : ℝ} (hs : s ∈ Ico 0 T) : Traj e lam (T - s) (fun t => y (t + s))
      (fun t => yt (t + s)) (fun t => ly (t + s)) := by
  have hpre : (fun t : ℝ => t + s) ⁻¹' Ioo s T = Ioo 0 (T - s) := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun t : ℝ => t + s) (volume.restrict (Ioo 0 (T - s)))
      (volume.restrict (Ioo s T)) := by
    rw [← hpre]
    exact (measurePreserving_add_right volume s).restrict_preimage measurableSet_Ioo
  have hle : volume.restrict (Ioo s T) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left hs.1) le_rfl
  have hsI : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2.le⟩
  refine ⟨(h.yt_memLp.mono_measure hle).comp_measurePreserving hmp,
    (h.ly_memLp.mono_measure hle).comp_measurePreserving hmp, fun t ht => ?_,
    hmp.quasiMeasurePreserving.ae (ae_mono hle h.lap), ?_⟩
  · have ht' : t + s ∈ Icc 0 T := ⟨add_nonneg ht.1 hs.1, by linarith [ht.2]⟩
    have hY := memLp_intOn h.yt_memLp
    rw [intervalIntegral.integral_comp_add_right (fun r => yt r), h.eq_add _ ht', zero_add,
      h.eq_add s hsI, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (intInt hY h0 hsI) (intInt hY hsI ht')]
  · simpa using h.finEn_all hl s hsI

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ}

namespace LinAux

/-- Solution of the scalar equation `u' = -c u + g`, `u(0) = q`. -/
private noncomputable def ode (c q : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-c * t) * (q + ∫ s in (0 : ℝ)..t, Real.exp (c * s) * g s)

private theorem ode_zero (c q : ℝ) (g : ℝ → ℝ) : ode c q g 0 = q := by simp [ode]

private theorem ode_spec {c q : ℝ} {g : ℝ → ℝ} {t : ℝ} (hg : IntervalIntegrable g volume 0 t) :
    ContinuousOn (ode c q g) (uIcc 0 t) ∧
      ode c q g t = q + ∫ s in (0 : ℝ)..t, (-c * ode c q g s + g s) := by
  have hexp (d : ℝ) : Continuous fun s : ℝ => Real.exp (d * s) := by fun_prop
  have hI : IntervalIntegrable (fun s => Real.exp (c * s) * g s) volume 0 t :=
    hg.continuousOn_mul (hexp c).continuousOn
  have h1 : AbsolutelyContinuousOnInterval (fun s => Real.exp (-c * s)) 0 t := by
    have h2 : ContDiff ℝ 1 fun s : ℝ => Real.exp (-c * s) := by fun_prop
    obtain ⟨K, hK⟩ := h2.contDiffOn.exists_lipschitzOnWith (s := uIcc 0 t) one_ne_zero
      (convex_uIcc 0 t) isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  have h3 : AbsolutelyContinuousOnInterval
      (fun s => q + ∫ r in (0 : ℝ)..s, Real.exp (c * r) * g r) 0 t := by
    have h4 := hI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h5 : LipschitzWith 1 fun v : ℝ => q + v := LipschitzWith.of_dist_le_mul fun a b => by simp
    exact h5.comp_absolutelyContinuousOnInterval h4
  have hac : AbsolutelyContinuousOnInterval (ode c q g) 0 t := h1.fun_mul h3
  refine ⟨hac.continuousOn, ?_⟩
  have hft := hac.integral_deriv_eq_sub
  rw [ode_zero] at hft
  have hder : ∀ᵐ s, s ∈ uIoc 0 t → deriv (ode c q g) s = -c * ode c q g s + g s := by
    filter_upwards [hI.ae_hasDerivAt_integral] with s hs hm
    have h4 := (hs (uIoc_subset_uIcc hm) 0 left_mem_uIcc).const_add q
    have h5 : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (Real.exp (-c * s) * -c) s := by
      simpa using ((hasDerivAt_id s).const_mul (-c)).exp
    have h6 : HasDerivAt (ode c q g) _ s := h5.mul h4
    rw [h6.deriv, ode]
    have h7 : Real.exp (-c * s) * Real.exp (c * s) = 1 := by
      rw [← Real.exp_add]
      simp
    linear_combination g s * h7
  rw [intervalIntegral.integral_congr_ae hder] at hft
  linarith

/-- Scalar energy estimate. -/
private theorem ode_energy {a l q : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hT : 0 < T) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    a * ∫ s in Ioo 0 T, (-l * ode (a * l) q g s) ^ 2 ≤
      l * q ^ 2 + 1 / a * ∫ s in Ioo 0 T, g s ^ 2 := by
  let u := ode (a * l) q g
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hgI := memLp_intOn hg
  have hsp {t : ℝ} (ht : t ∈ Icc 0 T) := ode_spec (c := a * l) (q := q) (intInt hgI h0 ht)
  have huc : ContinuousOn u (Icc 0 T) := by simpa [uIcc_of_le hT.le] using (hsp h1).1
  have hu2 : MemLp u 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
    exact MemLp.of_bound ((huc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) B
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => hB s (Ioo_subset_Icc_self hs))
  let ut (s : ℝ) := -(a * l) * u s + g s
  have hut : MemLp ut 2 (volume.restrict (Ioo 0 T)) := (hu2.const_mul _).add hg
  have hch := chain_aux (H := ℝ) (y := u) (yt := ut) (Φ := fun v => l * v ^ 2)
    (g := fun v => (2 * l) • v) (L := l) hT.le (intInt (memLp_intOn hut) h0 h1)
    (fun s hs => by rw [show u 0 = q from ode_zero _ _ _]; exact (hsp hs).2)
    ⟨_, lipschitzWith_smul (2 * l)⟩ (fun v w => by
      have h2 : l * w ^ 2 - l * v ^ 2 - inner ℝ ((2 * l) • v) (w - v) = l * ‖w - v‖ ^ 2 := by
        simp only [RCLike.inner_apply, smul_eq_mul, RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
        ring
      rw [h2, abs_of_nonneg (by positivity)])
  have h3 : ∀ s, inner ℝ ((2 * l) • u s) (ut s) ≤
      1 / a * g s ^ 2 - a * (-l * u s) ^ 2 := by
    intro s
    simp only [RCLike.inner_apply, smul_eq_mul, RCLike.conj_to_real, ut]
    have h4 : 0 ≤ (1 / a) * (g s - a * l * u s) ^ 2 := by positivity
    have h5 : (1 / a) * (g s - a * l * u s) ^ 2 =
        1 / a * g s ^ 2 - 2 * l * u s * g s + a * (l * u s) ^ 2 := by
      field_simp
      ring
    nlinarith
  have hi1 : IntegrableOn (fun s => g s ^ 2) (Ioo 0 T) := hg.integrable_sq
  have hi2 : IntegrableOn (fun s => (-l * u s) ^ 2) (Ioo 0 T) := (hu2.const_mul (-l)).integrable_sq
  have hi3 : IntegrableOn (fun s => inner ℝ ((2 * l) • u s) (ut s)) (Ioo 0 T) := by
    have := (hu2.const_mul (2 * l)).integrable_mul hut
    refine this.congr (ae_of_all _ fun s => ?_)
    simp only [RCLike.inner_apply, smul_eq_mul, RCLike.conj_to_real, Pi.mul_apply]
    ring
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hch
  have h6 := setIntegral_mono hi3 ((hi1.const_mul (1 / a)).sub (hi2.const_mul a)) h3
  have h7 : ∫ s in Ioo 0 T, (1 / a * g s ^ 2 - a * (-l * u s) ^ 2) =
      1 / a * (∫ s in Ioo 0 T, g s ^ 2) - a * ∫ s in Ioo 0 T, (-l * u s) ^ 2 := by
    rw [integral_sub (hi1.const_mul (1 / a)) (hi2.const_mul a), integral_const_mul,
      integral_const_mul]
  have h8 : u 0 = q := ode_zero _ _ _
  rw [h8] at hch
  have h9 : 0 ≤ l * u T ^ 2 := by positivity
  have h10 := h6.trans_eq h7
  change a * ∫ s in Ioo 0 T, (-l * u s) ^ 2 ≤ _
  linarith

end LinAux

open LinAux

private theorem exists_linear [CompleteSpace H] (hl : ∀ k, 0 ≤ lam k) [Countable ι] {a : ℝ}
    (ha : 0 < a) (hT : 0 < T) {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {y₀ : H}
    (h₀ : FinEn e lam y₀) : ∃ y yt ly, Traj e lam T y yt ly ∧ y 0 = y₀ ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), yt t = a • ly t + f t := by
  classical
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  let fk (k : ι) (s : ℝ) : ℝ := inner ℝ (e k) (f s)
  have hfk (k : ι) : MemLp (fk k) 2 (volume.restrict (Ioo 0 T)) := hf.const_inner (e k)
  let u (k : ι) := ode (a * lam k) (inner ℝ (e k) y₀) (fk k)
  let L (k : ι) (t : ℝ) : ℝ := -lam k * u k t
  have hsp (k : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :=
    ode_spec (c := a * lam k) (q := inner ℝ (e k) y₀) (intInt (memLp_intOn (hfk k)) h0 ht)
  have huc (k : ι) : ContinuousOn (u k) (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using (hsp k h1).1
  have hLm (k : ι) : AEStronglyMeasurable (L k) (volume.restrict (Ioo 0 T)) :=
    ((continuousOn_const.mul (huc k)).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo
  have hL2 (k : ι) : MemLp (L k) 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.mul (huc k) : ContinuousOn (L k) (Icc 0 T))
    exact MemLp.of_bound (hLm k) B
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => hB s (Ioo_subset_Icc_self hs))
  -- the coordinate energies are summable
  have hsum : Summable fun k => ∫ s in Ioo 0 T, L k s ^ 2 := by
    have hs1 : Summable fun k => ∫ s in Ioo 0 T, fk k s ^ 2 := by
      refine summable_of_sum_le (c := ∫ s in Ioo 0 T, ‖f s‖ ^ 2)
        (fun k => integral_nonneg fun s => sq_nonneg _) fun F => ?_
      rw [← integral_finsetSum _ fun k _ => (hfk k).integrable_sq]
      refine integral_mono (integrable_finsetSum _ fun k _ => (hfk k).integrable_sq)
        ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf) fun s => ?_
      simpa using e.orthonormal.sum_inner_products_le (f s) (s := F)
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun s => sq_nonneg _) (fun k => ?_)
      ((h₀.add (hs1.mul_left (1 / a))).mul_left a⁻¹)
    have h2 := ode_energy (q := inner ℝ (e k) y₀) ha (hl k) hT (hfk k)
    rw [← div_eq_inv_mul, le_div_iff₀ ha, mul_comm]
    exact h2
  have hlin : ∫⁻ s in Ioo 0 T, ∑' k, ENNReal.ofReal (L k s ^ 2) < ∞ := by
    rw [lintegral_tsum fun k => ((hLm k).aemeasurable.pow_const 2).ennreal_ofReal]
    have h2 (k : ι) : ∫⁻ s in Ioo 0 T, ENNReal.ofReal (L k s ^ 2) =
        ENNReal.ofReal (∫ s in Ioo 0 T, L k s ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hL2 k).integrable_sq
        (ae_of_all _ fun s => sq_nonneg _)).symm
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun s => sq_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), Summable fun k => L k s ^ 2 := by
    have hm : AEMeasurable (fun s => ∑' k, ENNReal.ofReal (L k s ^ 2))
        (volume.restrict (Ioo 0 T)) :=
      AEMeasurable.tsum fun k => ((hLm k).aemeasurable.pow_const 2).ennreal_ofReal
    filter_upwards [ae_lt_top' hm hlin.ne] with s hs
    have h2 := ENNReal.summable_toReal hs.ne
    refine h2.congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  have hmem {s : ℝ} (hs : Summable fun k => L k s ^ 2) : Memℓp (fun k => L k s) 2 := by
    refine memℓp_gen ?_
    simpa using hs
  let ly (s : ℝ) : H :=
    if hs : Memℓp (fun k => L k s) 2 then e.repr.symm ⟨fun k => L k s, hs⟩ else 0
  have hco : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ k, inner ℝ (e k) (ly s) = L k s := by
    filter_upwards [hae] with s hs k
    rw [← e.repr_apply_apply]
    simp [ly, hmem hs]
  have hlym : AEStronglyMeasurable ly (volume.restrict (Ioo 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun F s => ∑ k ∈ F, L k s • e k) (fun F => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hLm k).smul_const _
    · filter_upwards [hco] with s hs
      have h2 := e.hasSum_repr (ly s)
      refine Tendsto.congr (fun F => ?_) h2
      refine Finset.sum_congr rfl fun k _ => ?_
      change e.repr (ly s) k • e k = _
      rw [e.repr_apply_apply, hs k]
  have hly2 : MemLp ly 2 (volume.restrict (Ioo 0 T)) := by
    rw [memLp_two_iff_integrable_sq_norm hlym]
    refine ⟨hlym.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => sq_nonneg _)]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hlin
    filter_upwards [hco, hae] with s hs hs2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hs2,
      ← real_inner_self_eq_norm_sq, ← e.tsum_inner_mul_inner]
    congr 1
    refine tsum_congr fun k => ?_
    rw [real_inner_comm, hs k, sq]
  let yt (s : ℝ) : H := a • ly s + f s
  have hyt : MemLp yt 2 (volume.restrict (Ioo 0 T)) := (hly2.const_smul a).add hf
  refine ⟨fun t => y₀ + ∫ s in (0 : ℝ)..t, yt s, yt, ly, ⟨hyt, hly2, fun t _ => by simp, ?_,
    by simpa using h₀⟩, by simp, ae_of_all _ fun t => rfl⟩
  filter_upwards [hco, ae_restrict_mem measurableSet_Ioo] with t ht htm k
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self htm
  have hI := intInt (memLp_intOn hyt) h0 htI
  have h2 : inner ℝ (e k) (∫ s in (0 : ℝ)..t, yt s) = ∫ s in (0 : ℝ)..t, inner ℝ (e k) (yt s) :=
    ((innerSL ℝ (e k)).intervalIntegral_comp_comm hI).symm
  have h3 : ∫ s in (0 : ℝ)..t, inner ℝ (e k) (yt s) =
      ∫ s in (0 : ℝ)..t, (-(a * lam k) * u k s + fk k s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc hco h0 htI htI.1] with s hs hm
    rw [inner_add_right, inner_smul_right, hs hm k]
    simp only [L, fk]
    ring
  rw [ht k, inner_add_right, h2, h3]
  have h4 : u k t = _ := (hsp k htI).2
  simp only [L]
  rw [h4]

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.StrongSolution

private theorem abs_cl_le {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : |cl a r| ≤ a := by
  unfold cl
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem cl_eq {a r : ℝ} (h : |r| ≤ a) : cl a r = r := by
  unfold cl
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem abs_cl_sub_le (a r s : ℝ) : |cl a r - cl a s| ≤ |r - s| := by
  unfold cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

private theorem lipschitzWith_cl (a : ℝ) : LipschitzWith 1 (cl a) :=
  LipschitzWith.of_dist_le_mul fun r s => by
    simpa [Real.dist_eq] using abs_cl_sub_le a r s

private theorem monotone_cl (a : ℝ) : Monotone (cl a) := fun r s h => by
  unfold cl
  gcongr

private theorem cl_mem_Ioo {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (r : ℝ) :
    cl (1 - ε) r ∈ Ioo (-1 : ℝ) 1 := by
  have h := abs_le.1 (abs_cl_le (a := 1 - ε) (by linarith) r)
  constructor <;> linarith [h.1, h.2]

private theorem lipschitz_bF {S : SystemData} (hS : S.Assumptions) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) : ∃ L, LipschitzWith L (bF S ε) := by
  have h1 : ContDiffOn ℝ 1 (deriv S.F₁) (Ioo (-1) 1) :=
    hS.F₁_singular.contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hsub : Icc (-(1 - ε)) (1 - ε) ⊆ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨L, hL⟩ := (h1.mono hsub).exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  refine ⟨L * 1, LipschitzWith.of_dist_le_mul fun r s => ?_⟩
  have hm (r : ℝ) : cl (1 - ε) r ∈ Icc (-(1 - ε)) (1 - ε) :=
    abs_le.1 (abs_cl_le (by linarith) r)
  refine (hL.dist_le_mul _ (hm r) _ (hm s)).trans ?_
  rw [mul_one]
  gcongr
  simpa using (lipschitzWith_cl (1 - ε)).dist_le_mul r s

private theorem monotone_bF {S : SystemData} (hS : S.Assumptions) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) : Monotone (bF S ε) := by
  have hd : DifferentiableOn ℝ S.F₁ (Ioo (-1) 1) :=
    hS.F₁_singular.contDiffOn.differentiableOn (by norm_num)
  have hm : MonotoneOn (deriv S.F₁) (Ioo (-1) 1) :=
    hS.F₁_singular.convexOn.monotoneOn_deriv fun x hx =>
      hd.differentiableAt (isOpen_Ioo.mem_nhds hx)
  exact fun r s h => hm (cl_mem_Ioo hε hε1 r) (cl_mem_Ioo hε hε1 s) (monotone_cl _ h)

private theorem bF_zero {S : SystemData} (hS : S.Assumptions) {ε : ℝ} (hε1 : ε < 1) :
    bF S ε 0 = 0 := by
  have h0 : cl (1 - ε) 0 = 0 := cl_eq (by simpa using hε1.le)
  rw [bF, h0]
  refine IsLocalMin.deriv_eq_zero ?_
  filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by simp)] with r hr
  rw [hS.F₁_singular.map_zero]
  exact hS.F₁_singular.nonneg r hr

private theorem lipschitz_cF {S : SystemData} (hS : S.Assumptions) :
    ∃ L, LipschitzWith L (cF S) := by
  obtain ⟨L, hL⟩ := hS.F₂_lipschitz
  exact ⟨L * 1, hL.comp (lipschitzWith_cl 1)⟩

private theorem bounded_cF {S : SystemData} (hS : S.Assumptions) :
    ∃ C, 0 ≤ C ∧ ∀ r, |cF S r| ≤ C := by
  obtain ⟨L, hL⟩ := hS.F₂_lipschitz
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hL.continuous.continuousOn
  have h : ∀ r, |cF S r| ≤ C := fun r => hC _ (abs_le.1 (abs_cl_le zero_le_one r))
  exact ⟨C, (abs_nonneg _).trans (h 0), h⟩

private theorem bounded_P {S : SystemData} (hS : S.Assumptions) :
    ∃ C, 0 ≤ C ∧ ∀ r, |S.P r| ≤ C := by
  obtain ⟨C, hC⟩ := hS.P_bounded 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hC
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

private theorem lipschitz_P {S : SystemData} (hS : S.Assumptions) :
    ∃ C, 0 ≤ C ∧ ∀ r s, |S.P r - S.P s| ≤ C * |r - s| := by
  obtain ⟨C, hC⟩ := hS.P_bounded 1 (by norm_num)
  simp only [iteratedDeriv_one] at hC
  refine ⟨C, (abs_nonneg _).trans (hC 0), fun r s => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := S.P)
    (fun x _ => (hS.P_contDiff.differentiable (by norm_num)) x) (fun x _ => hC x)
    convex_univ (mem_univ _) (mem_univ _)

private theorem lipschitz_prol {S : SystemData} (hS : S.Assumptions) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ r m s r' m' s', |prol S K r m s - prol S K r' m' s'| ≤
      C * (|r - r'| + |m - m'| + |s - s'|) := by
  obtain ⟨C, hC0, hC⟩ := bounded_P hS
  obtain ⟨C', hC0', hC'⟩ := lipschitz_P hS
  have hχ := hS.χ_pos
  refine ⟨C' * (2 * K + 2 * S.χ) + C * (1 + S.χ), by positivity, fun r m s r' m' s' => ?_⟩
  set A := cl K s + S.χ * (1 - cl 1 r) - cl K m with hA
  set A' := cl K s' + S.χ * (1 - cl 1 r') - cl K m' with hA'
  have h1 : |A| ≤ 2 * K + 2 * S.χ := by
    have h1 := abs_le.1 (abs_cl_le hK s)
    have h2 := abs_le.1 (abs_cl_le hK m)
    have h3 := abs_le.1 (abs_cl_le zero_le_one r)
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : |A - A'| ≤ |s - s'| + S.χ * |r - r'| + |m - m'| := by
    have e : A - A' = (cl K s - cl K s') - S.χ * (cl 1 r - cl 1 r') - (cl K m - cl K m') := by
      rw [hA, hA']; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact abs_cl_sub_le _ _ _
    · rw [abs_mul, abs_of_pos hχ]
      exact mul_le_mul_of_nonneg_left (abs_cl_sub_le _ _ _) hχ.le
    · exact abs_cl_sub_le _ _ _
  have h3 : prol S K r m s - prol S K r' m' s' = (S.P r - S.P r') * A + S.P r' * (A - A') := by
    rw [prol, prol, ← hA, ← hA']; ring
  rw [h3]
  calc |(S.P r - S.P r') * A + S.P r' * (A - A')|
      ≤ |S.P r - S.P r'| * |A| + |S.P r'| * |A - A'| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ (C' * |r - r'|) * (2 * K + 2 * S.χ) + C * (|s - s'| + S.χ * |r - r'| + |m - m'|) := by
        gcongr
        · exact hC' r r'
        · exact hC r'
    _ ≤ _ := by
        have a1 := abs_nonneg (r - r')
        have a2 := abs_nonneg (m - m')
        have a3 := abs_nonneg (s - s')
        have b1 : 0 ≤ C' * (2 * K + 2 * S.χ) * |m - m'| := by positivity
        have b2 : 0 ≤ C' * (2 * K + 2 * S.χ) * |s - s'| := by positivity
        have b3 : 0 ≤ C * |r - r'| := by positivity
        have b4 : 0 ≤ C * S.χ * |m - m'| := by positivity
        have b5 : 0 ≤ C * S.χ * |s - s'| := by positivity
        nlinarith

/-! ### Nemytskii operators -/

namespace TruncAux
variable {Ω : Set (E 3)}

/-- The bound defining a Lipschitz function of three real variables. -/
private def Lip3 (g : ℝ → ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ r m s r' m' s', |g r m s - g r' m' s'| ≤ C * (|r - r'| + |m - m'| + |s - s'|)

private theorem Lip3.continuous {g : ℝ → ℝ → ℝ → ℝ} {C : ℝ} (hg : Lip3 g C) :
    Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun q : ℝ × ℝ × ℝ => C * (|q.1 - p.1| + |q.2.1 - p.2.1| + |q.2.2 - p.2.2|))
      (𝓝 p) (𝓝 0) := by
    have : Continuous fun q : ℝ × ℝ × ℝ =>
        C * (|q.1 - p.1| + |q.2.1 - p.2.1| + |q.2.2 - p.2.2|) := by fun_prop
    simpa using this.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => hg.2 _ _ _ _ _ _) h

private theorem Lip3.memLp [IsFiniteMeasure (volume.restrict Ω)] {g : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hg : Lip3 g C) (φ μ σ : L2 Ω) :
    MemLp (fun x => g (φ x) (μ x) (σ x)) 2 (volume.restrict Ω) := by
  have hm : AEStronglyMeasurable (fun x => g (φ x) (μ x) (σ x)) (volume.restrict Ω) :=
    hg.continuous.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable φ).prodMk
      ((Lp.aestronglyMeasurable μ).prodMk (Lp.aestronglyMeasurable σ)))
  have hb : MemLp (fun x => |g 0 0 0| + C * (|φ x| + |μ x| + |σ x|)) 2 (volume.restrict Ω) :=
    (memLp_const _).add ((((Lp.memLp φ).abs.add (Lp.memLp μ).abs).add (Lp.memLp σ).abs).const_mul C)
  refine hb.mono hm (ae_of_all _ fun x => ?_)
  have h1 := hg.2 (φ x) (μ x) (σ x) 0 0 0
  simp only [sub_zero] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have h2 := abs_sub_abs_le_abs_sub (g (φ x) (μ x) (σ x)) (g 0 0 0)
  linarith

/-- The Nemytskii operator of `g` on `L²(Ω)³`. -/
private noncomputable def nem [IsFiniteMeasure (volume.restrict Ω)] {g : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hg : Lip3 g C) (p : L2 Ω × L2 Ω × L2 Ω) : L2 Ω :=
  (hg.memLp p.1 p.2.1 p.2.2).toLp _

private theorem coeFn_nem [IsFiniteMeasure (volume.restrict Ω)] {g : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hg : Lip3 g C) (p : L2 Ω × L2 Ω × L2 Ω) :
    nem hg p =ᵐ[volume.restrict Ω] fun x => g (p.1 x) (p.2.1 x) (p.2.2 x) :=
  (hg.memLp p.1 p.2.1 p.2.2).coeFn_toLp

private theorem norm_nem_sub_le [IsFiniteMeasure (volume.restrict Ω)] {g : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hg : Lip3 g C) (p q : L2 Ω × L2 Ω × L2 Ω) : ‖nem hg p - nem hg q‖ ≤ 3 * C * ‖p - q‖ := by
  have h1 : ‖nem hg p - nem hg q‖ ≤
      C * ‖|p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (nem hg p) (nem hg q), coeFn_nem hg p, coeFn_nem hg q,
      Lp.coeFn_add (|p.1 - q.1| + |p.2.1 - q.2.1|) |p.2.2 - q.2.2|,
      Lp.coeFn_add |p.1 - q.1| |p.2.1 - q.2.1|, Lp.coeFn_abs (p.1 - q.1),
      Lp.coeFn_abs (p.2.1 - q.2.1), Lp.coeFn_abs (p.2.2 - q.2.2), Lp.coeFn_sub p.1 q.1,
      Lp.coeFn_sub p.2.1 q.2.1, Lp.coeFn_sub p.2.2 q.2.2] with x a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3
    rw [a1, a4]
    simp only [Pi.sub_apply, Pi.add_apply, a2, a3, a5, a6, a7, a8, b1, b2, b3]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := _ + _ + _) (by positivity)]
    exact hg.2 _ _ _ _ _ _
  refine h1.trans ?_
  have n1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have n2 : ‖p.2.1 - q.2.1‖ ≤ ‖p - q‖ := (norm_fst_le (p - q).2).trans (norm_snd_le (p - q))
  have n3 : ‖p.2.2 - q.2.2‖ ≤ ‖p - q‖ := (norm_snd_le (p - q).2).trans (norm_snd_le (p - q))
  have n4 : ‖|p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|‖ ≤ 3 * ‖p - q‖ := by
    refine (norm_add₃_le).trans ?_
    rw [norm_abs_eq_norm, norm_abs_eq_norm, norm_abs_eq_norm]
    linarith
  have := mul_le_mul_of_nonneg_left n4 hg.1
  linarith

private theorem lipschitz_nem [IsFiniteMeasure (volume.restrict Ω)] {g : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hg : Lip3 g C) : ∃ L, LipschitzWith L (nem (Ω := Ω) hg) :=
  ⟨(3 * C).toNNReal, LipschitzWith.of_dist_le_mul fun p q => by
    rw [Real.coe_toNNReal _ (by linarith [hg.1]), dist_eq_norm, dist_eq_norm]
    exact norm_nem_sub_le hg p q⟩

/-! ### Sources as `L²(Ω)`-valued functions of time -/

/-- An `L²` function on the cylinder is an `L²(Ω)`-valued `L²` function of time. -/
private theorem exists_section {T : ℝ} [IsFiniteMeasure (volume.restrict Ω)] {ι : Type*}
    [Countable ι] (e : HilbertBasis ι ℝ (L2 Ω)) {w : ℝ → E 3 → ℝ}
    (hw : MemLp (Function.uncurry w) 2 (spaceTimeMeasure Ω T)) :
    ∃ W : ℝ → L2 Ω, MemLp W 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), W t =ᵐ[volume.restrict Ω] w t := by
  classical
  unfold spaceTimeMeasure at hw
  have hsq : Integrable (fun z : ℝ × E 3 => w z.1 z.2 ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := hw.integrable_sq
  have hm := hw.aestronglyMeasurable
  have hsl : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (w t) 2 (volume.restrict Ω) := by
    filter_upwards [hsq.prod_right_ae, hm.prodMk_left] with t h1 h2
    exact (memLp_two_iff_integrable_sq h2).2 h1
  let W : ℝ → L2 Ω := fun t =>
    if h : MemLp (w t) 2 (volume.restrict Ω) then h.toLp _ else 0
  have hW : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), W t =ᵐ[volume.restrict Ω] w t := by
    filter_upwards [hsl] with t ht
    simp only [W, dite_eq_left ht]
    exact ht.coeFn_toLp
  have hco (k : ι) : AEStronglyMeasurable (fun t => inner ℝ (e k) (W t))
      (volume.restrict (Ioo 0 T)) := by
    have h1 : AEStronglyMeasurable (fun z : ℝ × E 3 => e k z.2 * w z.1 z.2)
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) :=
      (Lp.aestronglyMeasurable (e k)).comp_snd.mul hm
    refine h1.integral_prod_right'.congr ?_
    filter_upwards [hW] with t ht
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp [hx, mul_comm]
  have hWm : AEStronglyMeasurable W (volume.restrict (Ioo 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun s t => ∑ k ∈ s, inner ℝ (e k) (W t) • e k)
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun k _ => (hco k).smul_const _)
      (ae_of_all _ fun t => ?_)
    have := e.hasSum_repr (W t)
    simp only [HilbertBasis.repr_apply_apply] at this
    simpa only [HasSum, SummationFilter.unconditional_filter] using this
  refine ⟨W, ?_, hW⟩
  refine (memLp_two_iff_integrable_sq_norm hWm).2 (hsq.integral_prod_left.congr ?_)
  filter_upwards [hW] with t ht
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  simp [hx, sq]

end TruncAux
end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution.TruncAux
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {y yt ly : ℝ → H}

private theorem restrict_mono {t : ℝ} (ht : t ∈ Icc 0 T) :
    volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
  Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl

private theorem interval_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ}
    (ht : 0 ≤ t)
    (f : ℝ → F) : ∫ s in (0 : ℝ)..t, f s = ∫ s in Ioo 0 t, f s := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

omit [CompleteSpace H] in
private theorem integrable_inner' {μ : Measure ℝ} {f g : ℝ → H} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    Integrable (fun s => inner ℝ (f s) (g s)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with s h1 h2
  rw [h1, h2]

omit [CompleteSpace H] in
private theorem sq_norm_integral_le {t : ℝ} (ht : 0 ≤ t) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 t))) :
    ‖∫ s in Ioo 0 t, f s‖ ^ 2 ≤ t * ∫ s in Ioo 0 t, ‖f s‖ ^ 2 := by
  have h2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h1 : Integrable (fun s => ‖f s‖) (volume.restrict (Ioo 0 t)) :=
    (hf.integrable (by norm_num)).norm
  have hle : ‖∫ s in Ioo 0 t, f s‖ ≤ ∫ s in Ioo 0 t, ‖f s‖ := norm_integral_le_integral_norm _
  have hsq : ‖∫ s in Ioo 0 t, f s‖ ^ 2 ≤ (∫ s in Ioo 0 t, ‖f s‖) ^ 2 := by gcongr
  refine hsq.trans ?_
  set A := ∫ s in Ioo 0 t, ‖f s‖
  set B := ∫ s in Ioo 0 t, ‖f s‖ ^ 2
  rcases ht.eq_or_lt with rfl | hpos
  · simp [A]
  have h3 : 0 ≤ ∫ s in Ioo 0 t, (t * ‖f s‖ - A) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 : ∫ s in Ioo 0 t, (t * ‖f s‖ - A) ^ 2 = t ^ 2 * B - 2 * t * A * A + t * A ^ 2 := by
    have : (fun s => (t * ‖f s‖ - A) ^ 2) =
        fun s => (t ^ 2 * ‖f s‖ ^ 2 - 2 * t * A * ‖f s‖) + A ^ 2 := by funext s; ring
    have e1 := integral_sub (h2.const_mul (t ^ 2)) (h1.const_mul (2 * t * A))
    have e2 := integral_add ((h2.const_mul (t ^ 2)).sub (h1.const_mul (2 * t * A)))
      (integrable_const (A ^ 2))
    simp only [Pi.sub_apply] at e2
    rw [this, e2, e1, integral_const_mul, integral_const_mul]
    have e3 : ∫ _ in Ioo 0 t, A ^ 2 = t * A ^ 2 := by simp [Measure.real, ht]
    rw [e3]
  rw [h4] at h3
  have h5 : 0 ≤ t * (t * B - A ^ 2) := by linarith [h3]
  have := nonneg_of_mul_nonneg_right h5 hpos
  linarith

/-- Maximal regularity estimate for zero initial data. -/
private theorem est (h : Traj e lam T y yt ly) (hl : ∀ k, 0 ≤ lam k) [Countable ι] {a : ℝ}
    (ha : 0 < a)
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (h0 : y 0 = 0)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), yt t = a • ly t + f t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioo 0 t, ‖yt s‖ ^ 2) ≤ ∫ s in Ioo 0 t, ‖f s‖ ^ 2 ∧
    ‖y t‖ ^ 2 ≤ T * ∫ s in Ioo 0 t, ‖f s‖ ^ 2 ∧
    (∫ s in Ioo 0 t, ‖ly s‖ ^ 2) ≤ 4 / a ^ 2 * ∫ s in Ioo 0 t, ‖f s‖ ^ 2 := by
  have hm := restrict_mono ht
  have hyt := h.yt_memLp.mono_measure hm
  have hly := h.ly_memLp.mono_measure hm
  have hf' := hf.mono_measure hm
  have iy := (memLp_two_iff_integrable_sq_norm hyt.aestronglyMeasurable).1 hyt
  have il := (memLp_two_iff_integrable_sq_norm hly.aestronglyMeasurable).1 hly
  have jf := (memLp_two_iff_integrable_sq_norm hf'.aestronglyMeasurable).1 hf'
  have heq' := ae_mono hm heq
  have hen := h.energy_eq hl t ht
  have h00 : energy e lam (y 0) = 0 := by simp [energy, h0]
  have hE := energy_nonneg (e := e) hl (y t)
  rw [interval_eq ht.1, h00] at hen
  have ii : Integrable (fun s => inner ℝ (ly s) (yt s)) (volume.restrict (Ioo 0 t)) :=
    integrable_inner' hly hyt
  have h1 : a * ∫ s in Ioo 0 t, inner ℝ (ly s) (yt s) ≤ 0 := by nlinarith
  have h2 : (∫ s in Ioo 0 t, ‖yt s‖ ^ 2) - (∫ s in Ioo 0 t, ‖f s‖ ^ 2) ≤
      2 * (a * ∫ s in Ioo 0 t, inner ℝ (ly s) (yt s)) := by
    rw [← integral_sub iy jf, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae (iy.sub jf) ((ii.const_mul a).const_mul 2) ?_
    filter_upwards [heq'] with s hs
    have e1 : a * inner ℝ (ly s) (yt s) = ‖yt s‖ ^ 2 - inner ℝ (f s) (yt s) := by
      have : a • ly s = yt s - f s := by rw [hs]; abel
      rw [← real_inner_smul_left, this, inner_sub_left, real_inner_self_eq_norm_sq]
    have e2 : inner ℝ (f s) (yt s) ≤ ‖f s‖ * ‖yt s‖ := real_inner_le_norm _ _
    simp only [e1]
    nlinarith [sq_nonneg (‖f s‖ - ‖yt s‖)]
  have h3 : (∫ s in Ioo 0 t, ‖yt s‖ ^ 2) ≤ ∫ s in Ioo 0 t, ‖f s‖ ^ 2 := by linarith
  have hF : 0 ≤ ∫ s in Ioo 0 t, ‖f s‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨h3, ?_, ?_⟩
  · rw [h.eq_add t ht, h0, zero_add, interval_eq ht.1]
    refine (sq_norm_integral_le ht.1 hyt).trans ?_
    calc _ ≤ t * ∫ s in Ioo 0 t, ‖f s‖ ^ 2 := mul_le_mul_of_nonneg_left h3 ht.1
      _ ≤ _ := mul_le_mul_of_nonneg_right ht.2 hF
  · have h4 : (∫ s in Ioo 0 t, ‖ly s‖ ^ 2) ≤
        ∫ s in Ioo 0 t, 2 / a ^ 2 * (‖yt s‖ ^ 2 + ‖f s‖ ^ 2) := by
      refine integral_mono_ae il ((iy.add jf).const_mul _) ?_
      filter_upwards [heq'] with s hs
      have e1 : a • ly s = yt s - f s := by rw [hs]; abel
      have e2 : a * ‖ly s‖ = ‖yt s - f s‖ := by
        rw [← e1, norm_smul, Real.norm_of_nonneg ha.le]
      have e3 : ‖yt s - f s‖ ≤ ‖yt s‖ + ‖f s‖ := norm_sub_le _ _
      have e4 : (a * ‖ly s‖) ^ 2 ≤ 2 * (‖yt s‖ ^ 2 + ‖f s‖ ^ 2) := by
        rw [e2]
        have : ‖yt s - f s‖ ^ 2 ≤ (‖yt s‖ + ‖f s‖) ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖yt s‖ - ‖f s‖)]
      change ‖ly s‖ ^ 2 ≤ 2 / a ^ 2 * (‖yt s‖ ^ 2 + ‖f s‖ ^ 2)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    refine h4.trans ?_
    rw [integral_const_mul, integral_add iy jf]
    have : 0 ≤ 2 / a ^ 2 := by positivity
    calc _ ≤ 2 / a ^ 2 * ((∫ s in Ioo 0 t, ‖f s‖ ^ 2) + ∫ s in Ioo 0 t, ‖f s‖ ^ 2) := by gcongr
      _ = _ := by ring

/-- A map on `C([0,T]; F)` with a Volterra estimate has a fixed point. -/
private theorem exists_fixed {F : Type*} [NormedAddCommGroup F] [CompleteSpace F] (hT : 0 < T)
    (Ψ : C(Icc (0 : ℝ) T, F) → C(Icc (0 : ℝ) T, F)) {C : ℝ} (hC : 0 ≤ C)
    (hΨ : ∀ U V (t : Icc (0 : ℝ) T), ‖Ψ U t - Ψ V t‖ ^ 2 ≤
      C * ∫ s in Ioo 0 (t : ℝ), ‖U (projIcc 0 T hT.le s) - V (projIcc 0 T hT.le s)‖ ^ 2) :
    ∃ U, Ψ U = U := by
  have hit (U V : C(Icc (0 : ℝ) T, F)) (m : ℕ) : ∀ t : Icc (0 : ℝ) T,
      ‖Ψ^[m] U t - Ψ^[m] V t‖ ^ 2 ≤ (C * t) ^ m / m.factorial * ‖U - V‖ ^ 2 := by
    induction m with
    | zero =>
      intro t
      have : ‖U t - V t‖ ≤ ‖U - V‖ := (U - V).norm_coe_le_norm t
      simpa using pow_le_pow_left₀ (norm_nonneg _) this 2
    | succ m ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine (hΨ _ _ t).trans ?_
      have hc : Continuous fun s : ℝ => ‖Ψ^[m] U (projIcc 0 T hT.le s) -
          Ψ^[m] V (projIcc 0 T hT.le s)‖ ^ 2 := by fun_prop
      have hc2 : Continuous fun s : ℝ => (C * s) ^ m / m.factorial * ‖U - V‖ ^ 2 := by fun_prop
      have hint {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g (Ioo 0 (t : ℝ)) :=
        (hg.integrableOn_Icc (a := 0) (b := (t : ℝ))).mono_set Ioo_subset_Icc_self
      have h1 : (∫ s in Ioo 0 (t : ℝ), ‖Ψ^[m] U (projIcc 0 T hT.le s) -
          Ψ^[m] V (projIcc 0 T hT.le s)‖ ^ 2) ≤
          ∫ s in Ioo 0 (t : ℝ), (C * s) ^ m / m.factorial * ‖U - V‖ ^ 2 := by
        refine setIntegral_mono_on (hint hc) (hint hc2) measurableSet_Ioo fun s hs => ?_
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
        have := ih ⟨s, hs'⟩
        rwa [projIcc_of_mem hT.le hs']
      refine (mul_le_mul_of_nonneg_left h1 hC).trans (le_of_eq ?_)
      rw [← interval_eq t.2.1, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_div]
      simp only [mul_pow]
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (C * T) ^ m / m.factorial < 1 / 4 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (C * T)).eventually_lt_const
      (by norm_num)).exists
  have hcon : ContractingWith (1 / 2) Ψ^[m] := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun U V => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro t
    have h1 := hit U V m t
    have h2 : (C * t) ^ m / m.factorial ≤ 1 / 4 := by
      refine le_trans ?_ hm.le
      have := t.2.1
      have := t.2.2
      gcongr
    have h3 : ‖Ψ^[m] U t - Ψ^[m] V t‖ ^ 2 ≤ (1 / 2 * ‖U - V‖) ^ 2 := by
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (le_of_eq ?_))
      ring
    have := abs_le_of_sq_le_sq h3 (by positivity)
    simpa using this
  have : Nonempty C(Icc (0 : ℝ) T, F) := ⟨0⟩
  exact ⟨_, hcon.isFixedPt_fixedPoint_iterate⟩

end Domains.Biology.CancerGenomics.StrongSolution.TruncAux

end

section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution.TruncAux
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ}

private theorem memLp_of_continuousOn {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : ContinuousOn g (Icc 0 T)) : MemLp g 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact MemLp.of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => hC s (Ioo_subset_Icc_self hs))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem integral_sq_add_le {t : ℝ} {f g : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 t)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 t))) : (∫ s in Ioo 0 t, ‖f s + g s‖ ^ 2) ≤
      2 * (∫ s in Ioo 0 t, ‖f s‖ ^ 2) + 2 * ∫ s in Ioo 0 t, ‖g s‖ ^ 2 := by
  have i1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have i2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have i3 := (memLp_two_iff_integrable_sq_norm (hf.add hg).aestronglyMeasurable).1 (hf.add hg)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun s => ?_
  have h1 : ‖f s + g s‖ ^ 2 ≤ (‖f s‖ + ‖g s‖) ^ 2 := by gcongr; exact norm_add_le _ _
  change ‖f s + g s‖ ^ 2 ≤ 2 * ‖f s‖ ^ 2 + 2 * ‖g s‖ ^ 2
  nlinarith [sq_nonneg (‖f s‖ - ‖g s‖)]

omit [CompleteSpace H] in
private theorem integral_sq_smul {t c : ℝ} {f : ℝ → H} : (∫ s in Ioo 0 t, ‖c • f s‖ ^ 2) =
    c ^ 2 * ∫ s in Ioo 0 t, ‖f s‖ ^ 2 := by
  rw [← integral_const_mul]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Difference of two solutions of the linear problem with the same initial value. -/
private theorem est_sub {y yt ly z zt lz : ℝ → H} (h : Traj e lam T y yt ly)
    (h' : Traj e lam T z zt lz)
    (hl : ∀ k, 0 ≤ lam k) [Countable ι] {a : ℝ} (ha : 0 < a) {f g : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (h0 : y 0 = z 0) (heq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), yt t = a • ly t + f t)
    (heq' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), zt t = a • lz t + g t) {t : ℝ} (ht : t ∈ Icc 0 T)
    {B : ℝ} (hB : ∫ s in Ioo 0 t, ‖f s - g s‖ ^ 2 ≤ B) :
    (∫ s in Ioo 0 t, ‖yt s - zt s‖ ^ 2) ≤ B ∧ ‖y t - z t‖ ^ 2 ≤ T * B ∧
      (∫ s in Ioo 0 t, ‖ly s - lz s‖ ^ 2) ≤ 4 / a ^ 2 * B := by
  have h1 := h.add_smul h' hl (-1)
  have h2 := est h1 hl ha (f := fun t => f t - g t) (hf.sub hg) (by simp [h0]) (by
    filter_upwards [heq, heq'] with s h1 h2
    rw [h1, h2]
    module) ht
  simp only [neg_one_smul, ← sub_eq_add_neg] at h2
  have hT : 0 ≤ T := ht.1.trans ht.2
  exact ⟨h2.1.trans hB, h2.2.1.trans (by gcongr), h2.2.2.trans (by gcongr)⟩

private theorem exists_system (hl : ∀ k, 0 ≤ lam k) [Countable ι] (hT : 0 < T) {α β χ : ℝ}
    (hα : 0 < α)
    (hβ : 0 < β) {G₁ G₂ G₃ : H × H × H → H} {ℓ : ℝ≥0} (h₁ : LipschitzWith ℓ G₁)
    (h₂ : LipschitzWith ℓ G₂) (h₃ : LipschitzWith ℓ G₃) {s₁ s₂ s₃ : ℝ → H}
    (hs₁ : MemLp s₁ 2 (volume.restrict (Ioo 0 T))) (hs₂ : MemLp s₂ 2 (volume.restrict (Ioo 0 T)))
    (hs₃ : MemLp s₃ 2 (volume.restrict (Ioo 0 T))) {φ₀ μ₀ σ₀ : H} (hφ : FinEn e lam φ₀)
    (hμ : FinEn e lam μ₀) (hσ : FinEn e lam σ₀) :
    ∃ φ φt lφ μ μt lμ σ σt lσ : ℝ → H, Traj e lam T φ φt lφ ∧ Traj e lam T μ μt lμ ∧
      Traj e lam T σ σt lσ ∧ φ 0 = φ₀ ∧ μ 0 = μ₀ ∧ σ 0 = σ₀ ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        β • φt t = lφ t + (G₁ (φ t, μ t, σ t) + s₁ t) ∧
        α • μt t + φt t = lμ t + (G₂ (φ t, μ t, σ t) + s₂ t) ∧
        σt t = lσ t - χ • lφ t + (G₃ (φ t, μ t, σ t) + s₃ t) := by
  let X (U : C(Icc (0 : ℝ) T, H × H × H)) (s : ℝ) : H × H × H := U (projIcc 0 T hT.le s)
  have hX (U) : Continuous (X U) := by fun_prop
  have hGm {G : H × H × H → H} (hG : LipschitzWith ℓ G) (U) {s : ℝ → H}
      (hs : MemLp s 2 (volume.restrict (Ioo 0 T))) :
      MemLp (fun t => G (X U t) + s t) 2 (volume.restrict (Ioo 0 T)) :=
    (memLp_of_continuousOn (hG.continuous.comp (hX U)).continuousOn).add hs
  have key (U : C(Icc (0 : ℝ) T, H × H × H)) : ∃ φ φt lφ μ μt lμ σ σt lσ : ℝ → H,
      Traj e lam T φ φt lφ ∧ Traj e lam T μ μt lμ ∧ Traj e lam T σ σt lσ ∧ φ 0 = φ₀ ∧ μ 0 = μ₀ ∧
      σ 0 = σ₀ ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), φt t = β⁻¹ • lφ t + β⁻¹ • (G₁ (X U t) + s₁ t)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        μt t = α⁻¹ • lμ t + α⁻¹ • ((G₂ (X U t) + s₂ t) + (-1 : ℝ) • φt t)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        σt t = (1 : ℝ) • lσ t + ((G₃ (X U t) + s₃ t) + (-χ) • lφ t) := by
    obtain ⟨φ, φt, lφ, a1, a2, a3⟩ := exists_linear hl (inv_pos.2 hβ) hT
      ((hGm h₁ U hs₁).const_smul β⁻¹) hφ
    obtain ⟨μ, μt, lμ, b1, b2, b3⟩ := exists_linear hl (inv_pos.2 hα) hT
      (((hGm h₂ U hs₂).add (a1.yt_memLp.const_smul (-1 : ℝ))).const_smul α⁻¹) hμ
    obtain ⟨σ, σt, lσ, c1, c2, c3⟩ := exists_linear hl one_pos hT
      ((hGm h₃ U hs₃).add (a1.ly_memLp.const_smul (-χ))) hσ
    exact ⟨φ, φt, lφ, μ, μt, lμ, σ, σt, lσ, a1, b1, c1, a2, b2, c2, a3, b3, c3⟩
  choose φ φt lφ μ μt lμ σ σt lσ tφ tμ tσ iφ iμ iσ eφ eμ eσ using key
  let Ψ (U : C(Icc (0 : ℝ) T, H × H × H)) : C(Icc (0 : ℝ) T, H × H × H) :=
    ⟨fun t => (φ U t, μ U t, σ U t),
      (continuousOn_iff_continuous_domRestrict.1 (tφ U).continuousOn).prodMk
        ((continuousOn_iff_continuous_domRestrict.1 (tμ U).continuousOn).prodMk
          (continuousOn_iff_continuous_domRestrict.1 (tσ U).continuousOn))⟩
  let c₁ : ℝ := β⁻¹ ^ 2 * (ℓ : ℝ) ^ 2
  let c₂ : ℝ := α⁻¹ ^ 2 * (2 * (ℓ : ℝ) ^ 2 + 2 * c₁)
  let c₃ : ℝ := 2 * (ℓ : ℝ) ^ 2 + 2 * (χ ^ 2 * (4 / β⁻¹ ^ 2 * c₁))
  have hΨ (U V) (t : Icc (0 : ℝ) T) : ‖Ψ U t - Ψ V t‖ ^ 2 ≤ T * (c₁ + c₂ + c₃) *
      ∫ s in Ioo 0 (t : ℝ), ‖U (projIcc 0 T hT.le s) - V (projIcc 0 T hT.le s)‖ ^ 2 := by
    change _ ≤ T * (c₁ + c₂ + c₃) * ∫ s in Ioo 0 (t : ℝ), ‖X U s - X V s‖ ^ 2
    set D := ∫ s in Ioo 0 (t : ℝ), ‖X U s - X V s‖ ^ 2 with hD
    have hD0 : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
    have hm := restrict_mono t.2
    have hdG {G : H × H × H → H} (hG : LipschitzWith ℓ G) :
        MemLp (fun s => G (X U s) - G (X V s)) 2 (volume.restrict (Ioo 0 (t : ℝ))) :=
      (memLp_of_continuousOn ((hG.continuous.comp (hX U)).sub
        (hG.continuous.comp (hX V))).continuousOn)
    have hdGi {G : H × H × H → H} (hG : LipschitzWith ℓ G) :
        (∫ s in Ioo 0 (t : ℝ), ‖G (X U s) - G (X V s)‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 * D := by
      have hd : MemLp (fun s => X U s - X V s) 2 (volume.restrict (Ioo 0 (t : ℝ))) :=
        memLp_of_continuousOn ((hX U).sub (hX V)).continuousOn
      rw [hD, ← integral_const_mul]
      refine integral_mono
        ((memLp_two_iff_integrable_sq_norm (hdG hG).aestronglyMeasurable).1 (hdG hG))
        (((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd).const_mul _)
        fun s => ?_
      change ‖G (X U s) - G (X V s)‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 * ‖X U s - X V s‖ ^ 2
      rw [← mul_pow]
      gcongr
      exact hG.norm_sub_le _ _
    have dφ := est_sub (tφ U) (tφ V) hl (inv_pos.2 hβ) ((hGm h₁ U hs₁).const_smul β⁻¹)
      ((hGm h₁ V hs₁).const_smul β⁻¹) ((iφ U).trans (iφ V).symm) (eφ U) (eφ V) t.2
      (B := c₁ * D) (by
        have e1 : ∀ s, β⁻¹ • (G₁ (X U s) + s₁ s) - β⁻¹ • (G₁ (X V s) + s₁ s) =
          β⁻¹ • (G₁ (X U s) - G₁ (X V s)) := fun s => by module
        simp only [Pi.smul_apply, e1]
        rw [integral_sq_smul]
        have := hdGi h₁
        calc _ ≤ β⁻¹ ^ 2 * ((ℓ : ℝ) ^ 2 * D) := by gcongr
          _ = c₁ * D := by simp only [c₁]; ring)
    have mφt := ((tφ U).yt_memLp.sub (tφ V).yt_memLp).mono_measure hm
    have mlφ := ((tφ U).ly_memLp.sub (tφ V).ly_memLp).mono_measure hm
    have dμ := est_sub (tμ U) (tμ V) hl (inv_pos.2 hα)
      (((hGm h₂ U hs₂).add ((tφ U).yt_memLp.const_smul (-1 : ℝ))).const_smul α⁻¹)
      (((hGm h₂ V hs₂).add ((tφ V).yt_memLp.const_smul (-1 : ℝ))).const_smul α⁻¹)
      ((iμ U).trans (iμ V).symm) (eμ U) (eμ V) t.2 (B := c₂ * D) (by
        have e1 : ∀ s, α⁻¹ • ((G₂ (X U s) + s₂ s) + (-1 : ℝ) • φt U s) -
          α⁻¹ • ((G₂ (X V s) + s₂ s) + (-1 : ℝ) • φt V s) =
          α⁻¹ • ((G₂ (X U s) - G₂ (X V s)) + (-1 : ℝ) • (φt U s - φt V s)) := fun s => by module
        simp only [Pi.smul_apply, Pi.add_apply, e1]
        rw [integral_sq_smul]
        have h4 := integral_sq_add_le (hdG h₂) (mφt.const_smul (-1 : ℝ))
        simp only [Pi.smul_apply, Pi.sub_apply] at h4
        rw [integral_sq_smul] at h4
        have h5 := hdGi h₂
        have h6 := dφ.1
        calc _ ≤ α⁻¹ ^ 2 * (2 * ((ℓ : ℝ) ^ 2 * D) + 2 * (c₁ * D)) := by
              refine mul_le_mul_of_nonneg_left (h4.trans ?_) (sq_nonneg _)
              linarith
          _ = c₂ * D := by simp only [c₂]; ring)
    have dσ := est_sub (tσ U) (tσ V) hl one_pos
      ((hGm h₃ U hs₃).add ((tφ U).ly_memLp.const_smul (-χ)))
      ((hGm h₃ V hs₃).add ((tφ V).ly_memLp.const_smul (-χ)))
      ((iσ U).trans (iσ V).symm) (eσ U) (eσ V) t.2 (B := c₃ * D) (by
        have e1 : ∀ s, ((G₃ (X U s) + s₃ s) + (-χ) • lφ U s) -
          ((G₃ (X V s) + s₃ s) + (-χ) • lφ V s) =
          (G₃ (X U s) - G₃ (X V s)) + (-χ) • (lφ U s - lφ V s) := fun s => by module
        simp only [Pi.smul_apply, Pi.add_apply, e1]
        have h4 := integral_sq_add_le (hdG h₃) (mlφ.const_smul (-χ))
        simp only [Pi.smul_apply, Pi.sub_apply] at h4
        rw [integral_sq_smul] at h4
        have h5 := hdGi h₃
        have h6 := mul_le_mul_of_nonneg_left dφ.2.2 (sq_nonneg χ)
        calc _ ≤ 2 * ((ℓ : ℝ) ^ 2 * D) + 2 * (χ ^ 2 * (4 / β⁻¹ ^ 2 * (c₁ * D))) := by
              refine h4.trans ?_
              rw [neg_sq]
              linarith
          _ = c₃ * D := by simp only [c₃]; ring)
    have hn : ‖Ψ U t - Ψ V t‖ ^ 2 ≤
        ‖φ U t - φ V t‖ ^ 2 + ‖μ U t - μ V t‖ ^ 2 + ‖σ U t - σ V t‖ ^ 2 := by
      have e1 : Ψ U t - Ψ V t = (φ U t - φ V t, μ U t - μ V t, σ U t - σ V t) := rfl
      rw [e1, Prod.norm_mk, Prod.norm_mk]
      have p1 := sq_nonneg ‖φ U t - φ V t‖
      have p2 := sq_nonneg ‖μ U t - μ V t‖
      have p3 := sq_nonneg ‖σ U t - σ V t‖
      rcases max_choice ‖φ U t - φ V t‖ (max ‖μ U t - μ V t‖ ‖σ U t - σ V t‖) with h | h
      · rw [h]; linarith
      · rw [h]
        rcases max_choice ‖μ U t - μ V t‖ ‖σ U t - σ V t‖ with h | h
        · rw [h]; linarith
        · rw [h]; linarith
    refine hn.trans ?_
    have := dφ.2.1
    have := dμ.2.1
    have := dσ.2.1
    linarith
  have hc : 0 ≤ T * (c₁ + c₂ + c₃) := by positivity
  obtain ⟨U, hU⟩ := exists_fixed hT Ψ hc hΨ
  refine ⟨φ U, φt U, lφ U, μ U, μt U, lμ U, σ U, σt U, lσ U, tφ U, tμ U, tσ U, iφ U, iμ U, iσ U, ?_⟩
  filter_upwards [eφ U, eμ U, eσ U, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 ht
  have hXU : X U t = (φ U t, μ U t, σ U t) := by
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have : Ψ U ⟨t, ht'⟩ = U ⟨t, ht'⟩ := by rw [hU]
    simp only [X, projIcc_of_mem hT.le ht']
    exact this.symm
  rw [hXU] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, smul_add, smul_inv_smul₀ hβ.ne', smul_inv_smul₀ hβ.ne']
  · rw [h2, smul_add, smul_inv_smul₀ hα.ne', smul_inv_smul₀ hα.ne']
    module
  · rw [h3]
    module

end Domains.Biology.CancerGenomics.StrongSolution.TruncAux

end

section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH1On)
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (isFiniteMeasure_domain)

namespace Domains.Biology.CancerGenomics.StrongSolution
namespace TruncAux

private theorem isFiniteMeasure_spaceTime {Ω : Set (E 3)} [IsFiniteMeasure (volume.restrict Ω)]
    (T : ℝ) :
    IsFiniteMeasure (spaceTimeMeasure Ω T) := by
  unfold spaceTimeMeasure
  infer_instance

private theorem memH1On_toLp {Ω : Set (E 3)} {v : E 3 → ℝ} (hv : MemH1On Ω v) :
    MemH1On Ω (hv.1.toLp v : L2 Ω) := by
  refine ⟨Lp.memLp _, fun i => ?_⟩
  obtain ⟨g, hg, hw⟩ := hv.2 i
  refine ⟨g, hg, fun φ hφ => ?_⟩
  rw [← hw φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hv.1.coeFn_toLp] with x hx
  rw [hx]

private theorem lip3_first {S : SystemData} (hS : S.Assumptions) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    :
    ∃ C, Lip3 (fun r m s => m + S.χ * s - bF S ε r - cF S r) C := by
  obtain ⟨L, hL⟩ := lipschitz_bF hS hε hε1
  obtain ⟨L', hL'⟩ := lipschitz_cF hS
  have hχ := hS.χ_pos
  refine ⟨1 + S.χ + L + L', by positivity, fun r m s r' m' s' => ?_⟩
  have h1 : |bF S ε r - bF S ε r'| ≤ L * |r - r'| := hL.dist_le_mul r r'
  have h2 : |cF S r - cF S r'| ≤ L' * |r - r'| := hL'.dist_le_mul r r'
  have e : m + S.χ * s - bF S ε r - cF S r - (m' + S.χ * s' - bF S ε r' - cF S r') =
      (m - m') + S.χ * (s - s') - (bF S ε r - bF S ε r') - (cF S r - cF S r') := by ring
  rw [e]
  have h3 : |(m - m') + S.χ * (s - s') - (bF S ε r - bF S ε r') - (cF S r - cF S r')| ≤
      |m - m'| + S.χ * |s - s'| + L * |r - r'| + L' * |r - r'| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) h1)) h2)
    rw [abs_mul, abs_of_pos hχ]
  refine h3.trans ?_
  have a1 := abs_nonneg (r - r')
  have a2 := abs_nonneg (m - m')
  have a3 := abs_nonneg (s - s')
  have b1 : 0 ≤ (1 + S.χ) * |r - r'| := by positivity
  have b2 : 0 ≤ (S.χ + L + L') * |m - m'| := by positivity
  have b3 : 0 ≤ (1 + L + L') * |s - s'| := by positivity
  linarith

end TruncAux

open TruncAux

/-- Existence for the truncated system. -/
private theorem exists_truncSol {S : SystemData} (hS : S.Assumptions) {u : Control}
    (hu : ∀ i, MemLp (Function.uncurry (u i)) ⊤ (spaceTimeMeasure S.Ω S.T)) {ι : Type*}
    [Countable ι] {e : HilbertBasis ι ℝ (L2 S.Ω)} {lam : ι → ℝ} (hN : NSpec S.Ω e lam) {ε K : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hK : 0 < K) : ∃ μ μt lμ φ φt lφ σ σt lσ,
      TruncSol S u e lam ε K μ μt lμ φ φt lφ σ σt lσ := by
  have := isFiniteMeasure_domain hS.domain
  have := isFiniteMeasure_spaceTime (Ω := S.Ω) S.T
  obtain ⟨C₁, g₁⟩ := lip3_first hS hε hε1
  obtain ⟨C₂, g₂'⟩ := lipschitz_prol hS hK.le
  have g₂ : Lip3 (prol S K) C₂ := g₂'
  have g₃ : Lip3 (fun r m s => -prol S K r m s) C₂ := ⟨g₂'.1, fun r m s r' m' s' => by
    have h := g₂'.2 r m s r' m' s'
    rwa [neg_sub_neg, abs_sub_comm]⟩
  obtain ⟨L₁, l₁⟩ := lipschitz_nem (Ω := S.Ω) g₁
  obtain ⟨L₂, l₂⟩ := lipschitz_nem (Ω := S.Ω) g₂
  obtain ⟨L₃, l₃⟩ := lipschitz_nem (Ω := S.Ω) g₃
  have hsrc : MemLp (Function.uncurry fun t x => -(S.h t x * u 0 t x)) 2
      (spaceTimeMeasure S.Ω S.T) := by
    have h1 : MemLp (Function.uncurry S.h * Function.uncurry (u 0)) ⊤
        (spaceTimeMeasure S.Ω S.T) := hS.h_memLp.mul (hu 0)
    exact (h1.neg).mono_exponent le_top
  obtain ⟨W₂, hW₂, hW₂'⟩ := exists_section e hsrc
  obtain ⟨W₃, hW₃, hW₃'⟩ := exists_section e (w := u 1) ((hu 1).mono_exponent le_top)
  have hφ1 : MemH1On S.Ω S.φ₀ := by
    obtain ⟨h1, D, _, h2, -⟩ := hS.φ₀_neumann
    exact ⟨h1, fun i => ⟨D i, h2 i⟩⟩
  obtain ⟨φ, φt, lφ, μ, μt, lμ, σ, σt, lσ, tφ, tμ, tσ, iφ, iμ, iσ, heq⟩ :=
    exists_system hN.lam_nonneg hS.T_pos (χ := S.χ) hS.α_pos hS.β_pos
      (l₁.weaken (le_max_left L₁ (max L₂ L₃)))
      (l₂.weaken ((le_max_left L₂ L₃).trans (le_max_right L₁ _)))
      (l₃.weaken ((le_max_right L₂ L₃).trans (le_max_right L₁ _)))
      (s₁ := fun _ => 0) MemLp.zero' hW₂ hW₃
      (hN.finEn_of_h1 _ (memH1On_toLp hφ1)) (hN.finEn_of_h1 _ (memH1On_toLp hS.μ₀_mem.1))
      (hN.finEn_of_h1 _ (memH1On_toLp hS.σ₀_mem.1))
  refine ⟨μ, μt, lμ, φ, φt, lφ, σ, σt, lσ, tμ, tφ, tσ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iμ]; exact MemLp.coeFn_toLp _
  · rw [iφ]; exact MemLp.coeFn_toLp _
  · rw [iσ]; exact MemLp.coeFn_toLp _
  · filter_upwards [heq, hW₂'] with t ht hw
    have h2 := ht.2.1
    have e1 : (S.α • μt t + φt t : L2 S.Ω) =ᵐ[volume.restrict S.Ω]
        fun x => S.α * μt t x + φt t x := by
      filter_upwards [Lp.coeFn_add (S.α • μt t) (φt t), Lp.coeFn_smul S.α (μt t)] with x a b
      rw [a, Pi.add_apply, b, Pi.smul_apply, smul_eq_mul]
    rw [h2] at e1
    filter_upwards [e1, Lp.coeFn_add (lμ t) (nem g₂ (φ t, μ t, σ t) + W₂ t),
      Lp.coeFn_add (nem g₂ (φ t, μ t, σ t)) (W₂ t), coeFn_nem g₂ (φ t, μ t, σ t), hw]
      with x a b c d f
    rw [← a, b, Pi.add_apply, c, Pi.add_apply, d, f]
    ring
  · filter_upwards [heq] with t ht
    have h2 := ht.1
    have e1 : (S.β • φt t : L2 S.Ω) =ᵐ[volume.restrict S.Ω] fun x => S.β * φt t x := by
      filter_upwards [Lp.coeFn_smul S.β (φt t)] with x b
      rw [b, Pi.smul_apply, smul_eq_mul]
    rw [h2, add_zero] at e1
    filter_upwards [e1, Lp.coeFn_add (lφ t) (nem g₁ (φ t, μ t, σ t)),
      coeFn_nem g₁ (φ t, μ t, σ t)] with x a b c
    rw [← a, b, Pi.add_apply, c]
    ring
  · filter_upwards [heq, hW₃'] with t ht hw
    have h2 := ht.2.2
    filter_upwards [Lp.coeFn_add (lσ t - S.χ • lφ t) (nem g₃ (φ t, μ t, σ t) + W₃ t),
      Lp.coeFn_sub (lσ t) (S.χ • lφ t), Lp.coeFn_smul S.χ (lφ t),
      Lp.coeFn_add (nem g₃ (φ t, μ t, σ t)) (W₃ t), coeFn_nem g₃ (φ t, μ t, σ t), hw]
      with x a b c d f g
    rw [h2, a, Pi.add_apply, b, Pi.sub_apply, c, Pi.smul_apply, d, Pi.add_apply, f, g, smul_eq_mul]
    ring

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

namespace Domains.Biology.CancerGenomics.StrongSolution
namespace BridgeAux

variable {Ω : Set (E 3)} {T : ℝ}

private theorem exists_measurable_version {f : ℝ → L2 Ω} (hf : StronglyMeasurable f) :
    ∃ g : ℝ × E 3 → ℝ, Measurable g ∧ ∀ t, (fun x => g (t, x)) =ᵐ[volume.restrict Ω] f t := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let d := TopologicalSpace.denseSeq (L2 Ω)
  have hex (n : ℕ) (t : ℝ) : ∃ k, dist (f t) (d k) < (1 / 2 : ℝ) ^ n :=
    (TopologicalSpace.denseRange_denseSeq (L2 Ω)).exists_dist_lt (f t) (by positivity)
  let N (n : ℕ) (t : ℝ) : ℕ := Nat.find (hex n t)
  have hN (n : ℕ) : Measurable (N n) := measurable_find _ fun k =>
    measurableSet_lt (hf.dist stronglyMeasurable_const).measurable measurable_const
  have hdN (n : ℕ) (t : ℝ) : dist (f t) (d (N n t)) < (1 / 2 : ℝ) ^ n := Nat.find_spec (hex n t)
  let g (n : ℕ) (p : ℝ × E 3) : ℝ := d (N n p.1) p.2
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × E 3 => d p.1 p.2) fun k =>
      (Lp.stronglyMeasurable (d k)).measurable).comp
      (((hN n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p => limsup (fun n => g n p) atTop, .limsup hg, fun t => ?_⟩
  have hsum : ∑' i : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ i) ≠ ∞ :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2).tsum_ofReal_ne_top
  have h1 := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := volume.restrict Ω) (p := 2)
    (f := fun n => ⇑(d (N n t))) (fun n => Lp.aestronglyMeasurable _) (by norm_num) hsum
    fun K n m hn hm => by
      have he : eLpNorm (⇑(d (N n t)) - ⇑(d (N m t))) 2 (volume.restrict Ω) =
          ENNReal.ofReal (dist (d (N n t)) (d (N m t))) := by
        rw [dist_eq_norm, ofReal_norm, Lp.eNorm_def]
        exact (eLpNorm_congr_ae (Lp.coeFn_sub _ _)).symm
      rw [he]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have h2 := dist_triangle_left (d (N n t)) (d (N m t)) (f t)
      have h3 := hdN n t
      have h4 := hdN m t
      have h5 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have h6 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      linarith
  have h2 : Tendsto (fun n => d (N n t)) atTop (𝓝 (f t)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_comm]; exact (hdN n t).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  filter_upwards [h1, h3] with x ⟨l, hl⟩ hx
  have : l = f t x := tendsto_nhds_unique (hl.comp hns.tendsto_atTop) hx
  rw [← this]
  exact hl.limsup_eq

private theorem norm_sq_eq_integral (v : L2 Ω) : ‖v‖ ^ 2 = ∫ x in Ω, v x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [sq])

private theorem memLp_uncurry {g : ℝ × E 3 → ℝ} (hg : AEStronglyMeasurable g (spaceTimeMeasure Ω T))
    {f : ℝ → L2 Ω} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (fun x => g (t, x)) =ᵐ[volume.restrict Ω] f t) :
    MemLp g 2 (spaceTimeMeasure Ω T) := by
  refine (memLp_two_iff_integrable_sq hg).2 ((integrable_prod_iff (hg.pow 2)).2 ⟨?_, ?_⟩)
  · filter_upwards [h] with t ht
    refine ((Lp.memLp (f t)).integrable_sq).congr ?_
    filter_upwards [ht] with x hx
    change _ = g (t, x) ^ 2
    rw [hx]
  · refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).congr ?_
    filter_upwards [h] with t ht
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp [hx]

private theorem memLp_slice {f : ℝ × E 3 → ℝ} (hf : MemLp f 2 (spaceTimeMeasure Ω T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => f (t, x)) 2 (volume.restrict Ω) := by
  filter_upwards [((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).prod_right_ae,
    hf.aestronglyMeasurable.prodMk_left] with t ht ht'
  exact (memLp_two_iff_integrable_sq ht').2 ht

private theorem inner_eq_integral (v w : L2 Ω) : inner ℝ v w = ∫ x in Ω, v x * w x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])

/-- The space-time pairing of two functions given by `L²(Ω)`-valued slices. -/
private theorem integral_pair {F G : ℝ → E 3 → ℝ} {f g : ℝ → L2 Ω}
    (hF : MemLp (uncurry F) 2 (spaceTimeMeasure Ω T))
    (hG : MemLp (uncurry G) 2 (spaceTimeMeasure Ω T))
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume.restrict Ω] f t)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), G t =ᵐ[volume.restrict Ω] g t) :
    ∫ z, F z.1 z.2 * G z.1 z.2 ∂(spaceTimeMeasure Ω T) =
      ∫ t in Ioo 0 T, inner ℝ (f t) (g t) := by
  have hi : Integrable (fun z : ℝ × E 3 => F z.1 z.2 * G z.1 z.2) (spaceTimeMeasure Ω T) :=
    hF.integrable_mul hG
  rw [spaceTimeMeasure, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with t h1 h2
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x h3 h4
  simp [h3, h4]

private theorem aestronglyMeasurable_of_coord {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (L2 Ω))
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → L2 Ω}
    (h : ∀ k, AEStronglyMeasurable (fun t => inner ℝ (e k) (f t)) ν) :
    AEStronglyMeasurable f ν := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (f := fun F t => ∑ k ∈ F, (inner ℝ (e k) (f t) : ℝ) • e k)
    (fun F => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (h k).smul_const _)
    (ae_of_all _ fun t => ?_)
  have := e.hasSum_repr (f t)
  simpa only [HasSum, HilbertBasis.repr_apply_apply, SummationFilter.unconditional_filter]
    using this

/-- From curried functions in `L²(Q)` to `L²(Ω)`-valued functions of time. -/
private theorem exists_lpValued [IsFiniteMeasure (volume.restrict Ω)] {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (L2 Ω)) {F : ℝ → E 3 → ℝ}
    (hF : MemLp (uncurry F) 2 (spaceTimeMeasure Ω T)) :
    ∃ f : ℝ → L2 Ω, MemLp f 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume.restrict Ω] f t) ∧
      ∀ t, MemLp (F t) 2 (volume.restrict Ω) → F t =ᵐ[volume.restrict Ω] f t := by
  classical
  let f (t : ℝ) : L2 Ω := if h : MemLp (F t) 2 (volume.restrict Ω) then h.toLp else 0
  have hf (t : ℝ) (h : MemLp (F t) 2 (volume.restrict Ω)) : F t =ᵐ[volume.restrict Ω] f t := by
    simp only [f, h, dite_true]
    exact h.coeFn_toLp.symm
  have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume.restrict Ω] f t :=
    (memLp_slice hF).mono fun t ht => hf t ht
  refine ⟨f, ?_, hae, hf⟩
  have hm : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) := by
    refine aestronglyMeasurable_of_coord e fun k => ?_
    have h1 : Integrable (fun z : ℝ × E 3 => e k z.2 * uncurry F z) (spaceTimeMeasure Ω T) :=
      ((Lp.memLp (e k)).comp_snd (volume.restrict (Ioo 0 T))).integrable_mul hF
    refine h1.integral_prod_left.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with t ht
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp [hx]
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF).integral_prod_left.congr ?_
  filter_upwards [hae] with t ht
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  simp [hx]

end BridgeAux

open BridgeAux

variable {Ω : Set (E 3)} {T : ℝ}

/-- A jointly measurable version of an `L²(0, T; L²(Ω))` function. -/
private theorem exists_uncurry (_hΩ : IsSmoothBoundedDomain Ω) (_hT : 0 < T) {f : ℝ → L2 Ω}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃ f' : ℝ → E 3 → ℝ, MemLp (uncurry f') 2 (spaceTimeMeasure Ω T) ∧
      ∀ t, f' t =ᵐ[volume.restrict Ω] f t := by
  classical
  obtain ⟨g, hg, hgf⟩ :=
    exists_measurable_version hf.aestronglyMeasurable.stronglyMeasurable_mk
  let m := hf.aestronglyMeasurable.mk f
  have hm : ∀ᵐ t ∂volume.restrict (Ioo 0 T), m t = f t := hf.aestronglyMeasurable.ae_eq_mk.symm
  let f' (t : ℝ) (x : E 3) : ℝ := if m t = f t then g (t, x) else f t x
  have hf' (t : ℝ) : f' t =ᵐ[volume.restrict Ω] f t := by
    by_cases h : m t = f t
    · filter_upwards [hgf t] with x hx
      simp only [f', h, ite_true]
      rw [hx]
      exact congrArg (fun v : L2 Ω => v x) h
    · simp [f', h]
  have hae : uncurry f' =ᵐ[spaceTimeMeasure Ω T] g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with z hz
    simp [uncurry, f', hz]
  exact ⟨f', memLp_uncurry (hg.aestronglyMeasurable.congr hae.symm) hf (ae_of_all _ hf'), hf'⟩

/-- Almost everywhere equality on the cylinder, slice by slice. -/
private theorem ae_iff_slices {f g : ℝ × E 3 → ℝ}
    (hf : AEStronglyMeasurable f (spaceTimeMeasure Ω T))
    (hg : AEStronglyMeasurable g (spaceTimeMeasure Ω T)) :
    f =ᵐ[spaceTimeMeasure Ω T] g ↔ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict Ω, f (t, x) = g (t, x) := by
  refine ⟨fun h => Measure.ae_ae_of_ae_prod h, fun h => ?_⟩
  have h1 := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have h2 := Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have h3 : ∀ᵐ z ∂spaceTimeMeasure Ω T, z ∈ {z | hf.mk f z = hg.mk g z} := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_eq_fun
      hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable)).2 ?_
    filter_upwards [h, h1, h2] with t a b c
    filter_upwards [a, b, c] with x a b c
    exact b.symm.trans (a.trans c)
  filter_upwards [h3, hf.ae_eq_mk, hg.ae_eq_mk] with z a b c
  exact b.trans (Eq.trans a c.symm)

/-- An almost everywhere bound on the cylinder, slice by slice. -/
private theorem ae_bound_iff_slices {f : ℝ × E 3 → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f (spaceTimeMeasure Ω T)) :
    (∀ᵐ z ∂spaceTimeMeasure Ω T, |f z| ≤ M) ↔ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict Ω, |f (t, x)| ≤ M := by
  refine ⟨fun h => Measure.ae_ae_of_ae_prod h, fun h => ?_⟩
  have h1 := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have h3 : ∀ᵐ z ∂spaceTimeMeasure Ω T, z ∈ {z | |hf.mk f z| ≤ M} := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_le
      hf.stronglyMeasurable_mk.norm.measurable measurable_const)).2 ?_
    filter_upwards [h, h1] with t a b
    filter_upwards [a, b] with x a b
    change |hf.mk f (t, x)| ≤ M
    rwa [← b]
  filter_upwards [h3, hf.ae_eq_mk] with z a b
  rw [b]
  exact a

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn
  MemH1On)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (IsTimeTest)
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (smoothDomain_isOpen isFiniteMeasure_domain)

namespace Domains.Biology.CancerGenomics.StrongSolution
namespace BridgeAux

variable {Ω : Set (E 3)} {T : ℝ} {ι : Type*} {e : HilbertBasis ι ℝ (L2 Ω)} {lam : ι → ℝ}

private theorem finite_spaceTime (h : IsSmoothBoundedDomain Ω) (T : ℝ) :
    IsFiniteMeasure (spaceTimeMeasure Ω T) := by
  have := isFiniteMeasure_domain h
  unfold spaceTimeMeasure
  infer_instance

private theorem weakPartial_congr {i : Fin 3} {u u' g g' : E 3 → ℝ}
    (h : IsWeakPartialDerivOn Ω i u g) (hu : u =ᵐ[volume.restrict Ω] u')
    (hg : g =ᵐ[volume.restrict Ω] g') : IsWeakPartialDerivOn Ω i u' g' := by
  intro φ hφ
  have h1 : (∫ x in Ω, u' x * partialDeriv i φ x) = ∫ x in Ω, u x * partialDeriv i φ x :=
    integral_congr_ae (hu.mono fun x hx => by simp [hx])
  have h2 : (∫ x in Ω, g' x * φ x) = ∫ x in Ω, g x * φ x :=
    integral_congr_ae (hg.mono fun x hx => by simp [hx])
  rw [h1, h2]
  exact h φ hφ

private theorem neumann_congr {v v' w w' : E 3 → ℝ} (h : IsNeumannLaplacian Ω v w)
    (hv : v =ᵐ[volume.restrict Ω] v') (hw : w =ᵐ[volume.restrict Ω] w') :
    IsNeumannLaplacian Ω v' w' := by
  obtain ⟨h1, h2, Dv, h3, h4⟩ := h
  refine ⟨h1.ae_eq hv, h2.ae_eq hw, Dv, fun i => ⟨(h3 i).1,
    weakPartial_congr (h3 i).2 hv (ae_eq_refl _)⟩, fun ψ hψ hc => ?_⟩
  rw [h4 ψ hψ hc]
  congr 1
  exact integral_congr_ae (hw.mono fun x hx => by simp [hx])

section TestFunctions

variable {ψ : ℝ × E 3 → ℝ}

private theorem continuous_timeDeriv (hψ : ContDiff ℝ ∞ ψ) : Continuous (timeDeriv ψ) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem compact_timeDeriv (hψ : HasCompactSupport ψ) : HasCompactSupport (timeDeriv ψ) :=
  hψ.fderiv_apply ℝ _

private theorem hasDerivAt_test (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) (x : E 3) :
    HasDerivAt (fun t => ψ (t, x)) (timeDeriv ψ (t, x)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : E 3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hψ.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t h1

private theorem scalar_ftc [IsFiniteMeasure (volume.restrict Ω)]
    (hψ : IsSpaceTimeTestFunction Ω T ψ)
    (w : L2 Ω) (s : ℝ) :
    ∫ t in s..T, (∫ x in Ω, w x * timeDeriv ψ (t, x)) = -∫ x in Ω, w x * ψ (s, x) := by
  obtain ⟨C, hC⟩ :=
    (continuous_timeDeriv hψ.1).bounded_above_of_compact_support (compact_timeDeriv hψ.2.1)
  obtain ⟨C', hC'⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
  have hw : Integrable w (volume.restrict Ω) := (Lp.memLp w).integrable (by norm_num)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w x * timeDeriv ψ (t, x))
      (volume.restrict Ω) := hw.aestronglyMeasurable.mul
    ((continuous_timeDeriv hψ.1).comp (Continuous.prodMk_right t)).aestronglyMeasurable
  have hm' (t : ℝ) : AEStronglyMeasurable (fun x => w x * ψ (t, x)) (volume.restrict Ω) :=
    hw.aestronglyMeasurable.mul
      (hψ.1.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  have hb (t : ℝ) (x : E 3) : ‖w x * timeDeriv ψ (t, x)‖ ≤ ‖w x‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hd (t : ℝ) : HasDerivAt (fun t => ∫ x in Ω, w x * ψ (t, x))
      (∫ x in Ω, w x * timeDeriv ψ (t, x)) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (F := fun t x => w x * ψ (t, x)) (F' := fun t x => w x * timeDeriv ψ (t, x))
      (bound := fun x => ‖w x‖ * C) univ_mem (Eventually.of_forall hm') ?_ (hm t)
      (ae_of_all _ fun x t _ => hb t x) (hw.norm.mul_const C)
      (ae_of_all _ fun x t _ => (hasDerivAt_test hψ.1 t x).const_mul (w x))).2
    refine (hw.norm.mul_const C').mono' (hm' t) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC' _) (norm_nonneg _)
  have hcont : Continuous fun t => ∫ x in Ω, w x * timeDeriv ψ (t, x) :=
    continuous_of_dominated hm (fun t => ae_of_all _ (hb t)) (hw.norm.mul_const C)
      (ae_of_all _ fun x => continuous_const.mul
        ((continuous_timeDeriv hψ.1).comp (Continuous.prodMk_left x)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _)]
  have h0 : ∀ x, ψ (T, x) = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport fun h => by simpa using (hψ.2.2 h).1
  simp [h0]

end TestFunctions

private theorem memLp_test (h : IsSmoothBoundedDomain Ω) {ψ : ℝ × E 3 → ℝ} (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) : MemLp ψ 2 (spaceTimeMeasure Ω T) :=
  have := finite_spaceTime h T
  hc.memLp_of_hasCompactSupport hs

private theorem memLp_test_slice (h : IsSmoothBoundedDomain Ω) {ψ : ℝ × E 3 → ℝ} (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) (t : ℝ) : MemLp (fun x => ψ (t, x)) 2 (volume.restrict Ω) := by
  have := isFiniteMeasure_domain h
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact MemLp.of_bound (hc.comp (Continuous.prodMk_right t)).aestronglyMeasurable C
    (ae_of_all _ fun x => hC _)

/-- Weak time derivative of a primitive, paired with slices of a test function. -/
private theorem primitive_pair (h : IsSmoothBoundedDomain Ω) {ψ : ℝ × E 3 → ℝ}
    (hψ : IsSpaceTimeTestFunction Ω T ψ) {y yt p q : ℝ → L2 Ω}
    (hyt : MemLp yt 2 (volume.restrict (Ioo 0 T)))
    (hy : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, yt s)
    (hp : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hpψ : ∀ t, (fun x => timeDeriv ψ (t, x)) =ᵐ[volume.restrict Ω] p t)
    (hqψ : ∀ t, (fun x => ψ (t, x)) =ᵐ[volume.restrict Ω] q t) :
    ∫ t in Ioo 0 T, inner ℝ (y t) (p t) = -∫ t in Ioo 0 T, inner ℝ (yt t) (q t) := by
  have := isFiniteMeasure_domain h
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty (not_lt.2 hT)]
  have hp1 : Integrable p (volume.restrict (Ioo 0 T)) := hp.integrable (by norm_num)
  have hy1 : Integrable yt (volume.restrict (Ioo 0 T)) := hyt.integrable (by norm_num)
  have hpw (w : L2 Ω) {s : ℝ} (hs : s < T) :
      ∫ t in Ioo s T, inner ℝ (p t) w = -inner ℝ (q s) w := by
    rw [real_inner_comm, inner_eq_integral, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.le]
    have h1 : ∀ t, inner ℝ (p t) w = ∫ x in Ω, w x * timeDeriv ψ (t, x) := fun t => by
      rw [real_inner_comm, inner_eq_integral]
      exact integral_congr_ae ((hpψ t).mono fun x hx => by simp [← hx])
    simp only [h1]
    rw [scalar_ftc hψ w s]
    congr 1
    exact integral_congr_ae ((hqψ s).mono fun x hx => by simp [← hx])
  let K : ℝ × ℝ → ℝ := {z | z.2 < z.1}.indicator fun z => inner ℝ (p z.1) (yt z.2)
  have hS : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have hK : Integrable K ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    refine Integrable.indicator ?_ hS
    refine (hp1.norm.mul_prod hy1.norm).mono'
      (hp1.aestronglyMeasurable.comp_fst.inner hy1.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun z => ?_)
    exact norm_inner_le_norm _ _
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), inner ℝ (y t) (p t) =
      inner ℝ (p t) (y 0) + ∫ s in Ioo 0 T, K (t, s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h2 : ∫ s in Ioo 0 T, K (t, s) = ∫ s in Ioo 0 t, inner ℝ (p t) (yt s) := by
      have : (fun s => K (t, s)) = (Iio t).indicator fun s => inner ℝ (p t) (yt s) := by
        funext s
        simp [K, indicator]
      rw [this, setIntegral_indicator measurableSet_Iio]
      congr 2
      ext s
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [h2, integral_inner (hy1.mono_measure (Measure.restrict_mono
      (Ioo_subset_Ioo_right ht.2.le) le_rfl)), hy t ⟨ht.1.le, ht.2.le⟩, inner_add_left,
      real_inner_comm, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      real_inner_comm (p t)]
  rw [integral_congr_ae h1, integral_add (hp1.inner_const _) hK.integral_prod_left,
    integral_integral_swap (f := fun t s => K (t, s)) hK, hpw _ hT]
  have hq0 : q 0 = 0 := by
    refine Lp.ext (((hqψ 0).symm.trans ?_).trans (Lp.coeFn_zero _ _ _).symm)
    refine ae_of_all _ fun x => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => by simpa using (hψ.2.2 h).1
  rw [hq0, inner_zero_left, neg_zero, zero_add, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have : (fun t => K (t, s)) = (Ioi s).indicator fun t => inner ℝ (p t) (yt s) := by
    funext t
    simp [K, indicator]
  rw [this, setIntegral_indicator measurableSet_Ioi]
  have hset : Ioo 0 T ∩ Ioi s = Ioo s T := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
  rw [hset, hpw _ hs.2, real_inner_comm]

/-- The slices of a continuous compactly supported function as an `L²(0, T; L²(Ω))` function. -/
private theorem exists_test_lp [Countable ι] (e : HilbertBasis ι ℝ (L2 Ω))
    (h : IsSmoothBoundedDomain Ω)
    {ψ : ℝ × E 3 → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) (T : ℝ) :
    ∃ p : ℝ → L2 Ω, MemLp p 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ t, (fun x => ψ (t, x)) =ᵐ[volume.restrict Ω] p t := by
  have := isFiniteMeasure_domain h
  obtain ⟨p, h1, -, h3⟩ := exists_lpValued (T := T) e (F := fun t x => ψ (t, x))
    (memLp_test h hc hs)
  exact ⟨p, h1, fun t => h3 t (memLp_test_slice h hc hs t)⟩

private theorem eLpNorm_sub_eq {f g : E 3 → ℝ} {v w : L2 Ω} (hf : f =ᵐ[volume.restrict Ω] v)
    (hg : g =ᵐ[volume.restrict Ω] w) : eLpNorm (f - g) 2 (volume.restrict Ω) = ‖v - w‖ₑ := by
  rw [Lp.eNorm_def]
  exact eLpNorm_congr_ae ((hf.sub hg).trans (Lp.coeFn_sub _ _).symm)

private theorem isL2ContinuousOn_of {y' : ℝ → E 3 → ℝ} {y : ℝ → L2 Ω}
    (h : ∀ t ∈ Icc 0 T, y' t =ᵐ[volume.restrict Ω] y t) (hy : ContinuousOn y (Icc 0 T)) :
    IsL2ContinuousOn Ω T y' := by
  refine ⟨fun t ht => (Lp.memLp (y t)).ae_eq (h t ht).symm, fun t₀ h₀ => ?_⟩
  have h1 := tendsto_iff_edist_tendsto_0.1 (hy t₀ h₀)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [eLpNorm_sub_eq (h t ht) (h t₀ h₀), eDist_eq_eNorm_sub]

private theorem continuousOn_of_isL2ContinuousOn {y' : ℝ → E 3 → ℝ} {y : ℝ → L2 Ω}
    (h : ∀ t ∈ Icc 0 T, y' t =ᵐ[volume.restrict Ω] y t) (hy : IsL2ContinuousOn Ω T y') :
    ContinuousOn y (Icc 0 T) := by
  intro t₀ h₀
  refine tendsto_iff_edist_tendsto_0.2 ((hy.2 t₀ h₀).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [eLpNorm_sub_eq (h t ht) (h t₀ h₀), eDist_eq_eNorm_sub]

/-- The gradient operator of `NSpec`. -/
private def IsGrad (e : HilbertBasis ι ℝ (L2 Ω)) (lam : ι → ℝ) (D : Fin 3 → L2 Ω → L2 Ω) : Prop :=
  ∀ v, FinEn e lam v →
    (∀ i, IsWeakPartialDerivOn Ω i v (D i v)) ∧ ∑ i, ‖D i v‖ ^ 2 = energy e lam v ∧
      ∀ w, FinEn e lam w → ∀ i, ∀ c : ℝ, D i (v + c • w) = D i v + c • D i w

private theorem norm_grad_sq_le {D : Fin 3 → L2 Ω → L2 Ω} (hD : IsGrad e lam D) {v : L2 Ω}
    (hv : FinEn e lam v) (i : Fin 3) : ‖D i v‖ ^ 2 ≤ ∑' k, lam k * inner ℝ (e k) v ^ 2 :=
  (Finset.single_le_sum (f := fun i => ‖D i v‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans_eq (hD v hv).2.1

private theorem finEn_add_smul (hl : ∀ k, 0 ≤ lam k) {v w : L2 Ω} (hv : FinEn e lam v)
    (hw : FinEn e lam w) (c : ℝ) : FinEn e lam (v + c • w) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hl k) (sq_nonneg _)) (fun k => ?_)
    ((hv.mul_left 2).add (hw.mul_left (2 * c ^ 2)))
  rw [inner_add_right, inner_smul_right]
  nlinarith [mul_nonneg (hl k) (sq_nonneg (inner ℝ (e k) v - c * inner ℝ (e k) w))]

private theorem norm_grad_sub_le (hl : ∀ k, 0 ≤ lam k) {D : Fin 3 → L2 Ω → L2 Ω}
    (hD : IsGrad e lam D)
    {v w : L2 Ω} (hv : FinEn e lam v) (hw : FinEn e lam w) (i : Fin 3) :
    ‖D i v - D i w‖ ≤ √(energy e lam (v - w)) := by
  have h1 := (hD v hv).2.2 w hw i (-1)
  have h2 := finEn_add_smul hl hv hw (-1)
  have h3 : v + (-1 : ℝ) • w = v - w := by simp [sub_eq_add_neg]
  have h4 : D i v + (-1 : ℝ) • D i w = D i v - D i w := by simp [sub_eq_add_neg]
  rw [h3, h4] at h1
  rw [h3] at h2
  rw [← h1]
  exact Real.le_sqrt_of_sq_le (norm_grad_sq_le hD h2 i)

private theorem inner_basis (k j : ι) [DecidableEq ι] :
    inner ℝ (e k) (e j) = if k = j then (1 : ℝ) else 0 :=
  orthonormal_iff_ite.1 e.orthonormal k j

private theorem finEn_basis (k : ι) : FinEn e lam (e k) := by
  classical
  refine summable_of_ne_finset_zero (s := {k}) fun j hj => ?_
  rw [inner_basis, ite_eq_right (by simpa using hj)]
  simp

private theorem grad_sum (hl : ∀ k, 0 ≤ lam k) {D : Fin 3 → L2 Ω → L2 Ω} (hD : IsGrad e lam D)
    (c : ι → ℝ) (i : Fin 3) (F : Finset ι) : FinEn e lam (∑ k ∈ F, c k • e k) ∧
      D i (∑ k ∈ F, c k • e k) = ∑ k ∈ F, c k • D i (e k) := by
  classical
  have h0 : FinEn e lam (0 : L2 Ω) := by simp [FinEn, summable_zero]
  induction F using Finset.induction_on with
  | empty =>
    have h1 := (hD 0 h0).2.2 0 h0 i 1
    simp only [smul_zero, add_zero, one_smul, left_eq_add] at h1
    simpa [h1] using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm, add_comm (c a • D i (e a)), ← ih.2]
    exact ⟨finEn_add_smul hl ih.1 (finEn_basis a) _, (hD _ ih.1).2.2 _ (finEn_basis a) i _⟩

private theorem grad_tendsto (hl : ∀ k, 0 ≤ lam k) {D : Fin 3 → L2 Ω → L2 Ω} (hD : IsGrad e lam D)
    {v : L2 Ω} (hv : FinEn e lam v) (i : Fin 3) :
    Tendsto (fun F : Finset ι => ∑ k ∈ F, (inner ℝ (e k) v : ℝ) • D i (e k)) atTop
      (𝓝 (D i v)) := by
  classical
  have h1 (F : Finset ι) : energy e lam (∑ k ∈ F, (inner ℝ (e k) v : ℝ) • e k - v) =
      energy e lam v - ∑ k ∈ F, lam k * inner ℝ (e k) v ^ 2 := by
    have h2 (j : ι) : inner ℝ (e j) (∑ k ∈ F, (inner ℝ (e k) v : ℝ) • e k - v) =
        if j ∈ F then 0 else -inner ℝ (e j) v := by
      rw [inner_sub_right, inner_sum]
      simp only [inner_smul_right, inner_basis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs <;> simp
    have h3 : (fun j => lam j * inner ℝ (e j) (∑ k ∈ F, (inner ℝ (e k) v : ℝ) • e k - v) ^ 2) =
        fun j => lam j * inner ℝ (e j) v ^ 2 -
          if j ∈ F then lam j * inner ℝ (e j) v ^ 2 else 0 := by
      funext j
      rw [h2]
      split_ifs <;> simp
    have h4 : Summable fun j => if j ∈ F then lam j * inner ℝ (e j) v ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := F) fun j hj => by simp [hj]
    have h8 : ∑' j, (if j ∈ F then lam j * inner ℝ (e j) v ^ 2 else 0) =
        ∑ j ∈ F, lam j * inner ℝ (e j) v ^ 2 := by
      rw [tsum_eq_sum (s := F) fun j hj => by simp [hj]]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    unfold energy
    rw [h3, hv.tsum_sub h4, h8]
  have h5 : Tendsto (fun F : Finset ι => √(energy e lam v -
      ∑ k ∈ F, lam k * inner ℝ (e k) v ^ 2)) atTop (𝓝 0) := by
    have h6 : Tendsto (fun F : Finset ι => ∑ k ∈ F, lam k * inner ℝ (e k) v ^ 2) atTop
        (𝓝 (energy e lam v)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter, energy] using hv.hasSum
    simpa using (h6.const_sub (energy e lam v)).sqrt
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_)
    h5)
  have h7 := grad_sum hl hD (fun k => inner ℝ (e k) v) i F
  rw [← h7.2, ← h1]
  exact norm_grad_sub_le hl hD h7.1 hv i

private theorem const_of_weak {c : ℝ → ℝ} (hT : 0 < T) (hc : ContinuousOn c (Icc 0 T))
    (h : ∀ θ, IsTimeTest T θ → ∫ t in Ioo 0 T, deriv θ t * c t = 0) :
    ∀ t ∈ Icc 0 T, c t = c 0 := by
  have hle (s : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) : s * c b ≤ s * c a := by
    have := WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.weakAntitone
      (m := fun t => s * c t) (k := 0) (q := 0) ha hab hb
      (hc.const_mul s) fun θ hθ _ _ => by
        have h0 := h θ hθ
        simp only [zero_mul, zero_sub]
        have : (fun t => -deriv θ t * (s * c t)) = fun t => -s * (deriv θ t * c t) := by
          funext t
          ring
        rw [this, integral_const_mul, h0, mul_zero]
    simpa using this
  have hlt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) : c b = c a := by
    have h1 := hle 1 ha hab hb
    have h2 := hle (-1) ha hab hb
    linarith
  have hm : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have h1 : EqOn c (fun _ => c (T / 2)) (Ioo 0 T) := fun t ht => by
    rcases lt_trichotomy t (T / 2) with h | h | h
    · exact (hlt ht.1 h hm.2).symm
    · simp [h]
    · exact hlt hm.1 h ht.2
  have h2 : EqOn c (fun _ => c (T / 2)) (Icc 0 T) :=
    h1.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
  intro t ht
  exact (h2 ht).trans (h2 ⟨le_rfl, hT.le⟩).symm

private theorem isSpaceTimeTest_mul {θ : ℝ → ℝ} (hθ : IsTimeTest T θ) {φ : E 3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    IsSpaceTimeTestFunction Ω T (fun z => θ z.1 * φ z.2) ∧
      ∀ t x, timeDeriv (fun z => θ z.1 * φ z.2) (t, x) = deriv θ t * φ x := by
  have hcd : ContDiff ℝ ∞ (fun z : ℝ × E 3 => θ z.1 * φ z.2) :=
    (hθ.1.comp contDiff_fst).mul (hφ.comp contDiff_snd)
  have hsub : support (fun z : ℝ × E 3 => θ z.1 * φ z.2) ⊆ tsupport θ ×ˢ tsupport φ := by
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hcl : tsupport (fun z : ℝ × E 3 => θ z.1 * φ z.2) ⊆ tsupport θ ×ˢ tsupport φ :=
    closure_minimal hsub ((isClosed_tsupport _).prod (isClosed_tsupport _))
  refine ⟨⟨hcd, HasCompactSupport.of_support_subset_isCompact (hθ.2.1.isCompact.prod
    hc.isCompact) hsub, hcl.trans (prod_mono hθ.2.2 hs)⟩, fun t x => ?_⟩
  exact (hasDerivAt_test hcd t x).unique
    (((hθ.1.differentiable (by simp)) t).hasDerivAt.mul_const (φ x))

private theorem eq_primitive [Countable ι] (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (e : HilbertBasis ι ℝ (L2 Ω)) {Y Yt : ℝ → L2 Ω} (hYc : ContinuousOn Y (Icc 0 T))
    (hYt : MemLp Yt 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ ψ, IsSpaceTimeTestFunction Ω T ψ → ∀ p q : ℝ → L2 Ω,
      MemLp p 2 (volume.restrict (Ioo 0 T)) →
      (∀ t, (fun x => timeDeriv ψ (t, x)) =ᵐ[volume.restrict Ω] p t) →
      (∀ t, (fun x => ψ (t, x)) =ᵐ[volume.restrict Ω] q t) →
      ∫ t in Ioo 0 T, inner ℝ (Y t) (p t) = -∫ t in Ioo 0 T, inner ℝ (Yt t) (q t)) :
    ∀ t ∈ Icc 0 T, Y t = Y 0 + ∫ s in (0 : ℝ)..t, Yt s := by
  have := isFiniteMeasure_domain hΩ
  have hi : IntervalIntegrable Yt volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hYt.integrable (by norm_num))
  let V (t : ℝ) : L2 Ω := Y 0 + ∫ s in (0 : ℝ)..t, Yt s
  have hVc : ContinuousOn V (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT.le] at this
    exact continuousOn_const.add this
  have hV0 : V 0 = Y 0 := by simp [V]
  intro t ht
  rw [← sub_eq_zero]
  change Y t - V t = 0
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  have hint : IntegrableOn (Y t - V t : L2 Ω) Ω := (Lp.memLp _).integrable (by norm_num)
  have hz := (smoothDomain_isOpen hΩ).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := (Y t - V t : L2 Ω)) hint.locallyIntegrableOn fun g hg hgc hgs => by
      have hg2 : MemLp g 2 (volume.restrict Ω) := hg.continuous.memLp_of_hasCompactSupport hgc
      let w : L2 Ω := hg2.toLp
      have hw : w =ᵐ[volume.restrict Ω] g := hg2.coeFn_toLp
      have h1 : ∫ x, g x • (Y t - V t : L2 Ω) x = inner ℝ (Y t - V t) w := by
        rw [inner_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
        · refine integral_congr_ae (hw.mono fun x hx => ?_)
          simp [hx, mul_comm]
        · intro x hx
          rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hgs h'), zero_smul]
      rw [h1]
      have h2 := const_of_weak hT (c := fun t => inner ℝ (Y t - V t) w)
        ((hYc.sub hVc).inner continuousOn_const) (fun θ hθ => ?_) t ht
      · rw [h2, hV0, sub_self, inner_zero_left]
      obtain ⟨hψ, hψd⟩ := isSpaceTimeTest_mul hθ hg hgc hgs
      have hθc : Continuous (deriv θ) := hθ.1.continuous_deriv (by simp)
      obtain ⟨p, hp, hpψ⟩ := exists_test_lp e hΩ (continuous_timeDeriv hψ.1)
        (compact_timeDeriv hψ.2.1) T
      obtain ⟨q, hq, hqψ⟩ := exists_test_lp e hΩ hψ.1.continuous hψ.2.1 T
      have hpw (t : ℝ) : p t = deriv θ t • w := by
        refine Lp.ext ((hpψ t).symm.trans ?_)
        filter_upwards [Lp.coeFn_smul (deriv θ t) w, hw] with x a b
        rw [a, hψd, Pi.smul_apply, b, smul_eq_mul]
      have a1 := h _ hψ p q hp hpψ hqψ
      have a2 := primitive_pair hΩ hψ hYt (y := V) (fun t _ => by simp [V]) hp hpψ hqψ
      have hii {Z : ℝ → L2 Ω} (hZ : ContinuousOn Z (Icc 0 T)) :
          IntegrableOn (fun t => inner ℝ (Z t) (p t)) (Ioo 0 T) := by
        simp only [hpw]
        exact ((hZ.inner (hθc.continuousOn.smul continuousOn_const)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have a3 := integral_sub (hii hYc) (hii hVc)
      rw [a1, a2, sub_self] at a3
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun s => ?_)) a3
      simp only [hpw, inner_sub_left, inner_smul_right]
      ring
  rw [Filter.EventuallyEq, ae_restrict_iff' (smoothDomain_isOpen hΩ).measurableSet]
  exact hz

end BridgeAux

open BridgeAux

variable {Ω : Set (E 3)} {T : ℝ} {ι : Type*} {e : HilbertBasis ι ℝ (L2 Ω)} {lam : ι → ℝ}

/-- `L²(Ω)`-valued trajectories give curried parabolic trajectories. -/
private theorem exists_isParabolicTrajectory (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    [Countable ι]
    (hN : NSpec Ω e lam) {y yt ly : ℝ → L2 Ω} (h : Traj e lam T y yt ly) :
    ∃ y' yt' ly' : ℝ → E 3 → ℝ, IsParabolicTrajectory Ω T y' yt' ly' ∧
      (∀ t, y' t =ᵐ[volume.restrict Ω] y t) ∧ (∀ t, yt' t =ᵐ[volume.restrict Ω] yt t) ∧
      ∀ t, ly' t =ᵐ[volume.restrict Ω] ly t := by
  have := isFiniteMeasure_domain hΩ
  have hyc := h.continuousOn
  have hy2 : MemLp y 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
    refine MemLp.of_bound ((hyc.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) C ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hC t (Ioo_subset_Icc_self ht)
  obtain ⟨y', hy', hy'e⟩ := exists_uncurry hΩ hT hy2
  obtain ⟨yt', hyt', hyt'e⟩ := exists_uncurry hΩ hT h.yt_memLp
  obtain ⟨ly', hly', hly'e⟩ := exists_uncurry hΩ hT h.ly_memLp
  refine ⟨y', yt', ly', ⟨⟨hy', hyt', fun ψ hψ => ?_⟩, hly', ?_, ?_, ?_⟩, hy'e, hyt'e, hly'e⟩
  · obtain ⟨p, hp, hpψ⟩ := exists_test_lp e hΩ (continuous_timeDeriv hψ.1)
      (compact_timeDeriv hψ.2.1) T
    obtain ⟨q, hq, hqψ⟩ := exists_test_lp e hΩ hψ.1.continuous hψ.2.1 T
    have h1 := integral_pair (F := y') (G := fun t x => timeDeriv ψ (t, x)) (f := y) (g := p)
      hy' (memLp_test hΩ (continuous_timeDeriv hψ.1) (compact_timeDeriv hψ.2.1))
      (ae_of_all _ hy'e) (ae_of_all _ hpψ)
    have h2 := integral_pair (F := yt') (G := fun t x => ψ (t, x)) (f := yt) (g := q)
      hyt' (memLp_test hΩ hψ.1.continuous hψ.2.1) (ae_of_all _ hyt'e) (ae_of_all _ hqψ)
    exact h1.trans ((primitive_pair hΩ hψ h.yt_memLp h.eq_add hp hpψ hqψ).trans
      (congrArg Neg.neg h2.symm))
  · filter_upwards [h.lap] with t ht
    exact neumann_congr ((hN.lap_iff _ _).2 ht) (hy'e t).symm (hly'e t).symm
  · exact isL2ContinuousOn_of (fun t _ => hy'e t) hyc
  · obtain ⟨D, hD⟩ := hN.grad
    have hfin := h.finEn_all hN.lam_nonneg
    refine ⟨fun i t => D i (y t), fun i => ⟨fun t ht => weakPartial_congr
      ((hD _ (hfin t ht)).1 i) (hy'e t).symm (ae_eq_refl _), isL2ContinuousOn_of
      (y := fun t => D i (y t)) (fun t _ => ae_eq_refl _) fun t₀ h₀ => ?_⟩⟩
    have h1 := h.energy_tendsto hN.lam_nonneg t₀ h₀
    have h2 : Tendsto (fun t => √(energy e lam (y t - y t₀))) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa using h1.sqrt
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ h2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_grad_sub_le hN.lam_nonneg hD (hfin t ht) (hfin t₀ h₀) i

/-- A parabolic trajectory only depends on the slices of its first component. -/
private theorem isParabolicTrajectory_congr {y y' yt ly : ℝ → E 3 → ℝ}
    (h : IsParabolicTrajectory Ω T y yt ly)
    (hm : AEStronglyMeasurable (uncurry y') (spaceTimeMeasure Ω T))
    (hy : ∀ t ∈ Icc 0 T, y' t =ᵐ[volume.restrict Ω] y t) :
    IsParabolicTrajectory Ω T y' yt ly := by
  have hae : uncurry y =ᵐ[spaceTimeMeasure Ω T] uncurry y' := by
    refine (ae_iff_slices h.weakTimeDeriv.1.aestronglyMeasurable hm).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hy t (Ioo_subset_Icc_self ht)).symm
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, ⟨h6, h7⟩, Dy, h8⟩ := h
  refine ⟨⟨h1.ae_eq hae, h2, fun ψ hψ => ?_⟩, h4, ?_, ⟨fun t ht => (h6 t ht).ae_eq (hy t ht).symm,
    fun t₀ h₀ => (h7 t₀ h₀).congr' ?_⟩, Dy, fun i => ⟨fun t ht => weakPartial_congr
      ((h8 i).1 t ht) (hy t ht).symm (ae_eq_refl _), (h8 i).2⟩⟩
  · rw [← h3 ψ hψ]
    refine integral_congr_ae (hae.mono fun z hz => ?_)
    have hz' : y z.1 z.2 = y' z.1 z.2 := hz
    simp only [hz']
  · filter_upwards [h5, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact neumann_congr ht (hy t (Ioo_subset_Icc_self ht')).symm (ae_eq_refl _)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact eLpNorm_congr_ae ((hy t ht).symm.sub (hy t₀ h₀).symm)

/-- Curried parabolic trajectories give `L²(Ω)`-valued trajectories. -/
private theorem exists_traj (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) [Countable ι]
    (hN : NSpec Ω e lam) {y yt ly : ℝ → E 3 → ℝ} (h : IsParabolicTrajectory Ω T y yt ly) :
    ∃ Y Yt Ly : ℝ → L2 Ω, Traj e lam T Y Yt Ly ∧
      (∀ t ∈ Icc 0 T, Y t =ᵐ[volume.restrict Ω] y t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Yt t =ᵐ[volume.restrict Ω] yt t) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Ly t =ᵐ[volume.restrict Ω] ly t := by
  have := isFiniteMeasure_domain hΩ
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, Dy, h8⟩ := h
  obtain ⟨Y, hY, -, hYe⟩ := exists_lpValued e h1
  obtain ⟨Yt, hYt, hYte, -⟩ := exists_lpValued e h2
  obtain ⟨Ly, hLy, hLye, -⟩ := exists_lpValued e h4
  have hYe' : ∀ t ∈ Icc 0 T, y t =ᵐ[volume.restrict Ω] Y t := fun t ht => hYe t (h6.1 t ht)
  have hYc : ContinuousOn Y (Icc 0 T) := continuousOn_of_isL2ContinuousOn hYe' h6
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨Y, Yt, Ly, ⟨hYt, hLy, ?_, ?_, ?_⟩, fun t ht => (hYe' t ht).symm,
    hYte.mono fun t ht => ht.symm, hLye.mono fun t ht => ht.symm⟩
  · refine eq_primitive hΩ hT e hYc hYt fun ψ hψ p q hp hpψ hqψ => ?_
    have a1 := integral_pair (F := y) (G := fun t x => timeDeriv ψ (t, x)) (f := Y) (g := p)
      h1 (memLp_test hΩ (continuous_timeDeriv hψ.1) (compact_timeDeriv hψ.2.1))
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hYe' t (Ioo_subset_Icc_self ht))
      (ae_of_all _ hpψ)
    have a2 := integral_pair (F := yt) (G := fun t x => ψ (t, x)) (f := Yt) (g := q)
      h2 (memLp_test hΩ hψ.1.continuous hψ.2.1) hYte (ae_of_all _ hqψ)
    exact a1.symm.trans ((h3 ψ hψ).trans (congrArg Neg.neg a2))
  · filter_upwards [h5, hLye, ae_restrict_mem measurableSet_Ioo] with t ht hl ht'
    exact (hN.lap_iff _ _).1 (neumann_congr ht (hYe' t (Ioo_subset_Icc_self ht')) hl)
  · refine hN.finEn_of_h1 _ ⟨Lp.memLp _, fun i => ⟨Dy i 0, (h8 i).2.1 0 h0, ?_⟩⟩
    exact weakPartial_congr ((h8 i).1 0 h0) (hYe' 0 h0) (ae_eq_refl _)

/-- The gradient of an `L²(0, T; H¹(Ω))` function, jointly measurable. -/
private theorem exists_timeDeriv_gradient (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T) [Countable ι]
    (hN : NSpec Ω e lam) {z : ℝ → L2 Ω} (hz : MemLp z 2 (volume.restrict (Ioo 0 T)))
    (hen : ∫⁻ t in Ioo 0 T, ∑' k, ENNReal.ofReal (lam k * inner ℝ (e k) (z t) ^ 2) < ⊤)
    {z' : ℝ → E 3 → ℝ}
    (hz' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), z' t =ᵐ[volume.restrict Ω] z t) :
    ∃ Dz : Fin 3 → ℝ → E 3 → ℝ, ∀ i, MemLp (uncurry (Dz i)) 2 (spaceTimeMeasure Ω T) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsWeakPartialDerivOn Ω i (z' t) (Dz i t) := by
  classical
  have hl := hN.lam_nonneg
  obtain ⟨D, hD⟩ := hN.grad
  have hc (k : ι) : AEStronglyMeasurable (fun t => inner ℝ (e k) (z t))
      (volume.restrict (Ioo 0 T)) := aestronglyMeasurable_const.inner hz.aestronglyMeasurable
  have hnn (k : ι) (t : ℝ) : 0 ≤ lam k * inner ℝ (e k) (z t) ^ 2 :=
    mul_nonneg (hl k) (sq_nonneg _)
  have hmt : AEMeasurable (fun t => ∑' k, ENNReal.ofReal (lam k * inner ℝ (e k) (z t) ^ 2))
      (volume.restrict (Ioo 0 T)) := AEMeasurable.tsum fun k =>
    (((hc k).aemeasurable.pow_const 2).const_mul (lam k)).ennreal_ofReal
  have hfin : ∀ᵐ t ∂volume.restrict (Ioo 0 T), FinEn e lam (z t) := by
    filter_upwards [ae_lt_top' hmt hen.ne] with t ht
    exact (ENNReal.summable_toReal ht.ne).congr fun k => ENNReal.toReal_ofReal (hnn k t)
  have key (i : Fin 3) : ∃ G : ℝ → L2 Ω, MemLp G 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), G t = D i (z t) := by
    let G (t : ℝ) : L2 Ω := if FinEn e lam (z t) then D i (z t) else 0
    have hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), G t = D i (z t) := by
      filter_upwards [hfin] with t ht
      simp [G, ht]
    refine ⟨G, ?_, hG⟩
    have hGm : AEStronglyMeasurable G (volume.restrict (Ioo 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
        (f := fun F t => ∑ k ∈ F, (inner ℝ (e k) (z t) : ℝ) • D i (e k))
        (fun F => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hc k).smul_const _) ?_
      filter_upwards [hfin, hG] with t ht hGt
      rw [hGt]
      exact grad_tendsto hl hD ht i
    refine lt_of_le_of_lt ?_ (ENNReal.rpow_lt_top_of_nonneg (y := 1 / 2) (by norm_num) hen.ne)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hGm]
    simp only [ENNReal.toReal_ofNat]
    gcongr ?_ ^ _
    refine lintegral_mono_ae ?_
    filter_upwards [hfin, hG] with t ht hGt
    rw [hGt, ← ENNReal.ofReal_tsum_of_nonneg (fun k => hnn k t) ht, ENNReal.rpow_ofNat,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_grad_sq_le hD ht i)
  choose G hG hGe using key
  choose Dz h1 h2 using fun i => exists_uncurry hΩ hT (hG i)
  refine ⟨Dz, fun i => ⟨h1 i, ?_⟩⟩
  filter_upwards [hz', hfin, hGe i] with t a b c
  exact weakPartial_congr ((hD _ b).1 i) a.symm (by rw [← c]; exact (h2 i t).symm)

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open Set Filter Topology

namespace Domains.Biology.CancerGenomics.StrongSolution.SpecAux

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem compact_of_weak (B : H →L[ℝ] H)
    (hB : ∀ (f : ℕ → H) (z : H), (∀ n, ‖f n‖ ≤ 1) → ‖z‖ ≤ 1 →
      (∀ y, Tendsto (fun j => inner ℝ (f j) y) atTop (𝓝 (inner ℝ z y))) →
        Tendsto (fun j => B (f j)) atTop (𝓝 (B z))) : IsCompactOperator B := by
  have h1 : IsCompact (B '' Metric.closedBall 0 1) := by
    refine IsSeqCompact.isCompact fun y hy => ?_
    choose f hf hfy using hy
    obtain ⟨φ, hφ, z, hz, hw⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ) f
      fun n => by simpa using hf n
    refine ⟨B z, ⟨z, by simpa using hz, rfl⟩, φ, hφ, ?_⟩
    have := hB (f ∘ φ) z (fun n => by simpa using hf (φ n)) hz hw
    refine this.congr fun n => ?_
    simp [hfy]
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall B.toLinearMap one_pos).2 ?_
  exact h1.closure

private theorem exists_eigenbasis (B : H →L[ℝ] H) (hc : IsCompactOperator B)
    (hs : (B : H →ₗ[ℝ] H).IsSymmetric) :
    ∃ (w : Set H) (e : HilbertBasis w ℝ H) (b : w → ℝ), ∀ k, B (e k) = b k • e k := by
  obtain ⟨w, hw⟩ := zorn_subset {s : Set H | Orthonormal ℝ (Subtype.val : s → H) ∧
      ∀ x ∈ s, ∃ c : ℝ, B x = c • x} (fun c hc1 hc2 => by
    refine ⟨⋃₀ c, ⟨orthonormal_sUnion_of_directed hc2.directedOn fun s hs => (hc1 hs).1, ?_⟩,
      fun s hs => subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, hx⟩
    exact (hc1 hs).2 x hx)
  have hwo := hw.prop.1
  have hbot : (Submodule.span ℝ (range (Subtype.val : w → H)))ᗮ = ⊥ := by
    rw [Subtype.range_coe]
    set U := (Submodule.span ℝ w)ᗮ with hU
    by_contra hne
    have hinv : ∀ x ∈ U, B x ∈ U := by
      intro x hx
      rw [hU, Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      have hBu : B u ∈ Submodule.span ℝ w := by
        induction hu using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨c, hc⟩ := hw.prop.2 y hy
          rw [hc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
        | zero => simp
        | add y z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
        | smul a y _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
      have := hs u x
      exact this.symm.trans (hx _ hBu)
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hne
    have hinv' : ∀ x ∈ U, (B : H →ₗ[ℝ] H) x ∈ U := hinv
    have hc' : IsCompactOperator ((B : H →ₗ[ℝ] H).restrict hinv') :=
      hc.restrict' hinv'
    have hs' : ((B : H →ₗ[ℝ] H).restrict hinv').IsSymmetric := hs.restrict_invariant hinv'
    let BU : U →L[ℝ] U := (B.comp U.subtypeL).codRestrict U fun x => hinv x x.2
    have hev : ∃ c : ℝ, Module.End.HasEigenvalue ((B : H →ₗ[ℝ] H).restrict hinv') c := by
      by_contra hno
      push Not at hno
      have h0 := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (T := BU) hc' hs'
      change (⨆ c : ℝ, Module.End.eigenspace ((B : H →ₗ[ℝ] H).restrict hinv') c)ᗮ = ⊥ at h0
      have h1 : (⨆ c : ℝ, Module.End.eigenspace ((B : H →ₗ[ℝ] H).restrict hinv') c) = ⊥ := by
        refine iSup_eq_bot.2 fun c => ?_
        by_contra h2
        exact hno c h2
      rw [h1, Submodule.bot_orthogonal_eq_top] at h0
      exact top_ne_bot h0
    obtain ⟨c, hcv⟩ := hev
    obtain ⟨x, hx⟩ := hcv.exists_hasEigenvector
    have hx0 : (x : H) ≠ 0 := by simpa using hx.2
    have hxe : B x = c • (x : H) := by
      have := congrArg Subtype.val hx.apply_eq_smul
      simpa using this
    set y : H := (‖(x : H)‖⁻¹ : ℝ) • (x : H)
    have hy1 : ‖y‖ = 1 := by simp [y, norm_smul, hx0]
    have hyU : y ∈ U := U.smul_mem _ x.2
    have hyw : y ∉ w := by
      intro hyw
      have := (Submodule.mem_orthogonal _ _).1 hyU y (Submodule.subset_span hyw)
      rw [real_inner_self_eq_norm_sq, hy1] at this
      norm_num at this
    have hins : insert y w ∈ {s : Set H | Orthonormal ℝ (Subtype.val : s → H) ∧
        ∀ x ∈ s, ∃ c : ℝ, B x = c • x} := by
      refine ⟨?_, ?_⟩
      · have hyo : ∀ z ∈ w, inner ℝ z y = 0 := fun z hz =>
          (Submodule.mem_orthogonal _ _).1 hyU z (Submodule.subset_span hz)
        refine ⟨?_, ?_⟩
        · rintro ⟨z, rfl | hz⟩
          · exact hy1
          · exact hwo.1 ⟨z, hz⟩
        · rintro ⟨z, rfl | hz⟩ ⟨z', rfl | hz'⟩ hzz
          · exact absurd rfl hzz
          · rw [real_inner_comm]
            exact hyo z' hz'
          · exact hyo z hz
          · exact hwo.2 (i := ⟨z, hz⟩) (j := ⟨z', hz'⟩) fun h => hzz (by
              have := congrArg Subtype.val h
              simp only at this
              subst this
              rfl)
      · rintro z (rfl | hz)
        · exact ⟨c, by simp only [y, map_smul, hxe, smul_comm c]⟩
        · exact hw.prop.2 z hz
    exact hyw (hw.le_of_ge hins (subset_insert _ _) (mem_insert _ _))
  refine ⟨w, HilbertBasis.mkOfOrthogonalEqBot hwo hbot, fun k => (hw.prop.2 k k.2).choose, ?_⟩
  intro k
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (hw.prop.2 k k.2).choose_spec

/-- Spectral decomposition of a dense compact inclusion `J : V → H`. -/
private theorem spectral (J : V →L[ℝ] H) (hinj : Function.Injective J) (hJ : ∀ p, ‖J p‖ ≤ ‖p‖)
    (hd : ∀ f, (∀ p, inner ℝ f (J p) = 0) → f = 0)
    (hc : IsCompactOperator (J ∘L ContinuousLinearMap.adjoint J)) :
    ∃ (w : Set H) (e : HilbertBasis w ℝ H) (lam : w → ℝ), (∀ k, 0 ≤ lam k) ∧
      (∀ v z, (∀ k, inner ℝ (e k) z = -lam k * inner ℝ (e k) v) ↔
        v = J (ContinuousLinearMap.adjoint J (v - z))) ∧
      (∀ p, HasSum (fun k => lam k * inner ℝ (e k) (J p) ^ 2) (‖p‖ ^ 2 - ‖J p‖ ^ 2)) ∧
      ∀ v, Summable (fun k => lam k * inner ℝ (e k) v ^ 2) → ∃ p, J p = v := by
  classical
  set A := ContinuousLinearMap.adjoint J with hA
  have hadj (f : H) (p : V) : inner ℝ (A f) p = inner ℝ f (J p) :=
    ContinuousLinearMap.adjoint_inner_left J p f
  have hsym (f g : H) : inner ℝ (J (A f)) g = inner ℝ (A f) (A g) := by
    rw [real_inner_comm, ← hadj, real_inner_comm]
  have hs : ((J ∘L A : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := fun f g => by
    change inner ℝ (J (A f)) g = inner ℝ f (J (A g))
    rw [hsym, ← hadj]
  obtain ⟨w, e, b, hb⟩ := exists_eigenbasis (J ∘L A) hc hs
  have hb (k : w) : J (A (e k)) = b k • e k := hb k
  have hee (j k : w) : inner ℝ (e j) (e k) = if j = k then (1 : ℝ) else 0 := by
    exact (orthonormal_iff_ite.1 e.orthonormal) j k
  have hen (k : w) : ‖e k‖ = 1 := e.orthonormal.1 k
  have hAA (j k : w) : inner ℝ (A (e j)) (A (e k)) = if j = k then b k else 0 := by
    rw [← hsym, hb, inner_smul_left, hee]
    by_cases h : j = k
    · simp [h]
    · simp [h]
  have hbn (k : w) : b k = ‖A (e k)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hAA]; simp
  have hb0 (k : w) : 0 < b k := by
    rw [hbn]
    refine pow_pos (norm_pos_iff.2 fun h0 => ?_) 2
    have := hd (e k) fun p => by rw [← hadj, h0, inner_zero_left]
    have h1 := hen k
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  have hb1 (k : w) : b k ≤ 1 := by
    have h1 : ‖A (e k)‖ ^ 2 ≤ ‖A (e k)‖ := by
      rw [← hbn]
      have h2 : b k = ‖J (A (e k))‖ := by
        rw [hb, norm_smul, hen, mul_one, Real.norm_of_nonneg (hb0 k).le]
      rw [h2]
      exact hJ _
    have h3 : 0 ≤ ‖A (e k)‖ := norm_nonneg _
    rw [hbn]
    nlinarith
  have hsq (k : w) : √(b k) ≠ 0 := (Real.sqrt_pos.2 (hb0 k)).ne'
  have hssq (k : w) : √(b k) * √(b k) = b k := Real.mul_self_sqrt (hb0 k).le
  have hoE : Orthonormal ℝ (fun k : w => (√(b k))⁻¹ • A (e k)) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [inner_smul_left, inner_smul_right, hAA]
    by_cases h : j = k
    · subst h
      simp only [ite_true, RCLike.conj_to_real]
      rw [← mul_assoc, ← mul_inv, hssq, inv_mul_cancel₀ (hb0 j).ne']
    · simp [h]
  have hbotE : (Submodule.span ℝ (range fun k : w => (√(b k))⁻¹ • A (e k)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    rw [Submodule.mem_orthogonal] at hp
    refine hinj ?_
    rw [map_zero]
    refine (e.repr.injective ?_)
    ext k
    rw [e.repr_apply_apply, map_zero]
    have := hp _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_smul_left, hadj] at this
    simpa [hsq k] using this
  let EV := HilbertBasis.mkOfOrthogonalEqBot hoE hbotE
  have hEV (k : w) : EV k = (√(b k))⁻¹ • A (e k) := by
    simp only [EV, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hEVp (k : w) (p : V) : inner ℝ (EV k) p = (√(b k))⁻¹ * inner ℝ (e k) (J p) := by
    rw [hEV, inner_smul_left, hadj]; simp
  have hi (k : w) : (b k)⁻¹ = (√(b k))⁻¹ * (√(b k))⁻¹ := by rw [← mul_inv, hssq]
  have hsumV (p : V) : HasSum (fun k => (b k)⁻¹ * inner ℝ (e k) (J p) ^ 2) (‖p‖ ^ 2) := by
    have := EV.hasSum_inner_mul_inner p p
    rw [real_inner_self_eq_norm_sq] at this
    refine this.congr_fun fun k => ?_
    rw [real_inner_comm (EV k) p, hEVp, hi]
    ring
  have hsumH (v : H) : HasSum (fun k => inner ℝ (e k) v ^ 2) (‖v‖ ^ 2) := by
    have := e.hasSum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at this
    refine this.congr_fun fun k => ?_
    rw [real_inner_comm (e k) v]
    ring
  refine ⟨w, e, fun k => (b k)⁻¹ - 1, fun k => ?_, fun v z => ?_, fun p => ?_, fun v hv => ?_⟩
  · have := (one_le_inv₀ (hb0 k)).2 (hb1 k)
    linarith
  · have hk (k : w) : inner ℝ (e k) (J (A (v - z))) =
        b k * (inner ℝ (e k) v - inner ℝ (e k) z) := by
      rw [← hadj, real_inner_comm, hadj, hb, inner_smul_right, real_inner_comm, inner_sub_right]
    constructor
    · intro h
      refine e.repr.injective ?_
      ext k
      rw [e.repr_apply_apply, e.repr_apply_apply, hk, h k]
      have := (hb0 k).ne'
      field_simp
      ring
    · intro h k
      have h1 := hk k
      rw [← h] at h1
      have := (hb0 k).ne'
      field_simp
      linarith
  · refine ((hsumV p).sub (hsumH (J p))).congr_fun fun k => ?_
    ring
  · have hv2 : Summable fun k => (b k)⁻¹ * inner ℝ (e k) v ^ 2 := by
      refine (hv.add (hsumH v).summable).congr fun k => ?_
      ring
    have hm : Memℓp (fun k : w => (√(b k))⁻¹ * inner ℝ (e k) v) 2 := by
      refine memℓp_gen ?_
      refine hv2.congr fun k => ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hi]
      ring
    refine ⟨EV.repr.symm ⟨_, hm⟩, ?_⟩
    refine e.repr.injective ?_
    ext k
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have h1 := EV.repr_apply_apply (EV.repr.symm ⟨_, hm⟩) k
    rw [LinearIsometryEquiv.apply_symm_apply, hEVp] at h1
    exact (mul_left_cancel₀ (inv_ne_zero (hsq k)) h1).symm

end Domains.Biology.CancerGenomics.StrongSolution.SpecAux

end

section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal ContDiff Convolution
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (IsH1)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (integral_mul_tendsto_L2)
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (smoothDomain_isOpen exists_smooth_comp partialDeriv_continuous)

namespace Domains.Biology.CancerGenomics.StrongSolution.SpecAux

variable {n : ℕ} {Ω : Set (E n)}

private theorem exists_smooth_mono {g : ℝ → ℝ} (hg : Monotone g) {L : ℝ≥0} (hL : LipschitzWith L g)
    {δ : ℝ}
    (hδ : 0 < δ) : ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G 0 = 0 ∧ (∀ s, ‖deriv G s‖₊ ≤ L) ∧
      (∀ s, 0 ≤ deriv G s) ∧ ∀ s, |G s - (g s - g 0)| ≤ 2 * L * δ := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let κ := ρ.normed volume
  let G₀ : ℝ → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hκc : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ : ContDiff ℝ ∞ κ := ρ.contDiff_normed
  have hG : ContDiff ℝ ∞ G₀ :=
    hκc.contDiff_convolution_left _ hκ hL.continuous.locallyIntegrable
  have hG₀ (s : ℝ) : G₀ s = ∫ t, κ t * g (s - t) := rfl
  have hi (s : ℝ) : Integrable fun t => κ t * g (s - t) :=
    (hκ.continuous.mul (hL.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      hκc.mul_right
  have hκi : Integrable κ := hκ.continuous.integrable_of_hasCompactSupport hκc
  have hκ1 : ∫ t, κ t = 1 := ρ.integral_normed
  have hκ0 (t : ℝ) : 0 ≤ κ t := ρ.nonneg_normed t
  have hmono : Monotone G₀ := fun s s' hs => by
    rw [hG₀, hG₀]
    exact integral_mono (hi s) (hi s') fun t =>
      mul_le_mul_of_nonneg_left (hg (by linarith)) (hκ0 t)
  have hlip : LipschitzWith L G₀ := by
    refine LipschitzWith.of_dist_le_mul fun s s' => ?_
    rw [Real.dist_eq, hG₀, hG₀, ← integral_sub (hi s) (hi s')]
    have hb (t : ℝ) : ‖κ t * g (s - t) - κ t * g (s' - t)‖ ≤ κ t * (L * dist s s') := by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hκ0 t)]
      refine mul_le_mul_of_nonneg_left ?_ (hκ0 t)
      have := hL.dist_le_mul (s - t) (s' - t)
      rwa [dist_sub_right, dist_eq_norm] at this
    refine (norm_integral_le_of_norm_le (hκi.mul_const _) (ae_of_all _ hb)).trans ?_
    rw [integral_mul_const, hκ1, one_mul]
  have hclose (s : ℝ) : |G₀ s - g s| ≤ L * δ := by
    have := ρ.dist_normed_convolution_le (μ := volume) (g := g) (x₀ := s) (ε := L * δ)
      hL.continuous.aestronglyMeasurable fun x hx => (hL.dist_le_mul x s).trans
        (mul_le_mul_of_nonneg_left (le_of_lt hx) L.2)
    rwa [Real.dist_eq] at this
  have hd (s : ℝ) : deriv (fun s => G₀ s - G₀ 0) s = deriv G₀ s := by simp
  refine ⟨fun s => G₀ s - G₀ 0, hG.sub contDiff_const, sub_self _, fun s => ?_, fun s => ?_,
    fun s => ?_⟩
  · rw [hd]
    exact norm_deriv_le_of_lipschitz hlip
  · rw [hd]
    exact hmono.deriv_nonneg
  · have h1 := abs_le.1 (hclose s)
    have h2 := abs_le.1 (hclose 0)
    exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem integral_neumann_zero {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {v w : E 3 → ℝ}
    (hv : IsNeumannLaplacian Ω v w) : ∫ x in Ω, w x = 0 := by
  obtain ⟨-, -, Dv, -, hψ⟩ := hv
  obtain ⟨R, hR0, hR⟩ := h.isBounded.subset_ball_lt 0 0
  have hU : IsOpen Ω := smoothDomain_isOpen h
  let ρ : ContDiffBump (0 : E 3) := ⟨R, R + 1, hR0, by linarith⟩
  have h1 : ∀ x ∈ Ω, ρ x = 1 := fun x hx =>
    ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hR hx))
  have h2 : ∀ i, ∀ x ∈ Ω, partialDeriv i ρ x = 0 := fun i x hx => by
    have : (ρ : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hU.mem_nhds hx] with y hy using h1 y hy
    unfold partialDeriv
    rw [this.fderiv_eq]
    simp
  have h3 := hψ ρ ρ.contDiff ρ.hasCompactSupport
  have h4 : ∫ x in Ω, ∑ i, Dv i x * partialDeriv i ρ x = 0 := by
    rw [setIntegral_congr_fun hU.measurableSet (g := fun _ => (0 : ℝ)) fun x hx => by
      simp [h2 _ x hx]]
    simp
  have h5 : ∫ x in Ω, w x * ρ x = ∫ x in Ω, w x :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by simp [h1 x hx]
  linarith

private theorem smooth_mono {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {v w : E 3 → ℝ}
    (hv : IsNeumannLaplacian Ω v w) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (h0 : G 0 = 0) {L : ℝ≥0}
    (hL : ∀ s, ‖deriv G s‖₊ ≤ L) (hd : ∀ s, 0 ≤ deriv G s) : ∫ x in Ω, w x * G (v x) ≤ 0 := by
  obtain ⟨hv2, hw2, Dv, hDv, hψ⟩ := hv
  obtain ⟨ψ, hs, h1, h2⟩ := exists_smooth_comp h (⟨hv2, hDv⟩ : IsH1 Ω v Dv) hG h0 hL
  have hlip : LipschitzWith L G := lipschitzWith_of_nnNorm_deriv_le (hG.differentiable (by simp)) hL
  have hGv : MemLp (fun x => G (v x)) 2 (volume.restrict Ω) := hlip.comp_memLp h0 hv2
  have hGD (i : Fin 3) : MemLp (fun x => deriv G (v x) * Dv i x) 2 (volume.restrict Ω) := by
    refine MemLp.of_le_mul (c := (L : ℝ)) (hDv i).1
      (((hG.continuous_deriv (by simp)).comp_aestronglyMeasurable hv2.aestronglyMeasurable).mul
        (hDv i).1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
  have hs2 (k : ℕ) : MemLp (ψ k) 2 (volume.restrict Ω) :=
    (hs k).1.continuous.memLp_of_hasCompactSupport (hs k).2
  have hsD (k : ℕ) (i : Fin 3) : MemLp (partialDeriv i (ψ k)) 2 (volume.restrict Ω) :=
    (partialDeriv_continuous (hs k).1 i).memLp_of_hasCompactSupport ((hs k).2.fderiv_apply ℝ _)
  have t1 := integral_mul_tendsto_L2 hw2 hGv hs2 h1
  have t2 := tendsto_finsetSum Finset.univ fun i _ =>
    integral_mul_tendsto_L2 (hDv i).1 (hGD i) (fun k => hsD k i) (h2 i)
  have heq (k : ℕ) : ∑ i, ∫ x in Ω, Dv i x * partialDeriv i (ψ k) x =
      -∫ x in Ω, w x * ψ k x := by
    rw [← hψ (ψ k) (hs k).1 (hs k).2]
    exact (integral_finsetSum _ fun i _ => (hDv i).1.integrable_mul (hsD k i)).symm
  have h3 := tendsto_nhds_unique (t2.congr heq) t1.neg
  have h4 : 0 ≤ ∑ i, ∫ x in Ω, Dv i x * (deriv G (v x) * Dv i x) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => by
      have := mul_nonneg (hd (v x)) (mul_self_nonneg (Dv i x))
      change 0 ≤ Dv i x * (deriv G (v x) * Dv i x)
      linarith
  linarith

private theorem neumann_mono {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) {g : ℝ → ℝ}
    (hg : Monotone g) (hL : ∃ L, LipschitzWith L g) {v w : E 3 → ℝ}
    (hv : IsNeumannLaplacian Ω v w) : ∫ x in Ω, g (v x) * w x ≤ 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.isBounded.measure_lt_top⟩
  obtain ⟨L, hL⟩ := hL
  have hw1 : Integrable w (volume.restrict Ω) := hv.2.1.integrable (by norm_num)
  have hw0 := integral_neumann_zero h hv
  have hgv : MemLp (fun x => g (v x) - g 0) 2 (volume.restrict Ω) :=
    (hL.sub (LipschitzWith.const (g 0))).comp_memLp (sub_self _) hv.1
  have hgw : Integrable (fun x => (g (v x) - g 0) * w x) (volume.restrict Ω) :=
    hgv.integrable_mul hv.2.1
  have h1 : ∫ x in Ω, g (v x) * w x = ∫ x in Ω, (g (v x) - g 0) * w x := by
    have h2 : ∀ x, g (v x) * w x = (g (v x) - g 0) * w x + g 0 * w x := fun x => by ring
    simp only [h2]
    rw [integral_add hgw (hw1.const_mul _), integral_const_mul, hw0]
    ring
  rw [h1]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set I := ∫ x in Ω, ‖w x‖
  have hI : 0 ≤ I := integral_nonneg fun x => norm_nonneg _
  have hD : 0 < 2 * (L : ℝ) * I + 1 := by positivity
  obtain ⟨G, hG, hG0, hGL, hGd, hGc⟩ := exists_smooth_mono hg hL (div_pos hε hD)
  have h3 := smooth_mono h hv hG hG0 hGL hGd
  have hlip : LipschitzWith L G :=
    lipschitzWith_of_nnNorm_deriv_le (hG.differentiable (by simp)) hGL
  have hGw : Integrable (fun x => w x * G (v x)) (volume.restrict Ω) :=
    hv.2.1.integrable_mul (hlip.comp_memLp hG0 hv.1)
  have h4 : (∫ x in Ω, (g (v x) - g 0) * w x) - ∫ x in Ω, w x * G (v x) ≤
      2 * L * (ε / (2 * L * I + 1)) * I := by
    rw [← integral_sub hgw hGw, ← integral_const_mul]
    refine integral_mono (hgw.sub hGw) (hw1.norm.const_mul _) fun x => ?_
    have h5 := hGc (v x)
    calc (g (v x) - g 0) * w x - w x * G (v x) = -(G (v x) - (g (v x) - g 0)) * w x := by ring
      _ ≤ |-(G (v x) - (g (v x) - g 0)) * w x| := le_abs_self _
      _ = |G (v x) - (g (v x) - g 0)| * ‖w x‖ := by rw [abs_mul, abs_neg]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  have h6 : 2 * (L : ℝ) * (ε / (2 * L * I + 1)) * I ≤ ε := by
    rw [show 2 * (L : ℝ) * (ε / (2 * L * I + 1)) * I = ε * (2 * L * I / (2 * L * I + 1)) by ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one hD).2 (by linarith))
  linarith

end Domains.Biology.CancerGenomics.StrongSolution.SpecAux

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (IsH1)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (integral_partialDeriv_eq_zero)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (weakPartial_ae_eq)
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (smoothDomain_isOpen exists_smooth_approx tendsto_eLpNorm_dominated)

namespace Domains.Biology.CancerGenomics.StrongSolution.SpecAux

variable {Ω : Set (E 3)}

private theorem inner_toLp (f : L2 Ω) {ψ : E 3 → ℝ} (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    inner ℝ f (hψ.toLp ψ) = ∫ x in Ω, f x * ψ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp] with x hx
  simp [hx, mul_comm]

private theorem memLp_smooth {φ : E 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc

private theorem memLp_partial {φ : E 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin 3) :
    MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
  ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ _)

private theorem weakPartial_congr {i : Fin 3} {u u' g g' : E 3 → ℝ}
    (h : IsWeakPartialDerivOn Ω i u g)
    (hu : u =ᵐ[volume.restrict Ω] u') (hg : g =ᵐ[volume.restrict Ω] g') :
    IsWeakPartialDerivOn Ω i u' g' := by
  intro φ hφ
  have h1 : ∫ x in Ω, u' x * partialDeriv i φ x = ∫ x in Ω, u x * partialDeriv i φ x :=
    integral_congr_ae (by filter_upwards [hu] with x hx; rw [hx])
  have h2 : ∫ x in Ω, g' x * φ x = ∫ x in Ω, g x * φ x :=
    integral_congr_ae (by filter_upwards [hg] with x hx; rw [hx])
  rw [h1, h2]
  exact h φ hφ

private theorem smooth_weakPartial {φ : E 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin 3) : IsWeakPartialDerivOn Ω i φ (partialDeriv i φ) := by
  intro ψ hψ
  have ht : IsTestFunctionOn Ω (fun x => φ x * ψ x) :=
    ⟨hφ.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_right).trans hψ.2.2⟩
  have h0 := integral_partialDeriv_eq_zero ht i
  have hd (x : E 3) : partialDeriv i (fun x => φ x * ψ x) x =
      φ x * partialDeriv i ψ x + partialDeriv i φ x * ψ x := by
    have := ((hφ.differentiable (by simp) x).hasFDerivAt.mul
      (hψ.1.differentiable (by simp) x).hasFDerivAt).fderiv
    unfold partialDeriv
    change fderiv ℝ (φ * ψ) x _ = _
    rw [this]
    simp [mul_comm]
  simp only [hd] at h0
  have h1 : Integrable (fun x => φ x * partialDeriv i ψ x) (volume.restrict Ω) :=
    (memLp_smooth hφ hc).integrable_mul (memLp_partial hψ.1 hψ.2.1 i)
  have h2 : Integrable (fun x => partialDeriv i φ x * ψ x) (volume.restrict Ω) :=
    (memLp_partial hφ hc i).integrable_mul (memLp_smooth hψ.1 hψ.2.1)
  rw [integral_add h1 h2] at h0
  linarith

/-- The ambient Hilbert space of a function and its gradient. -/
private noncomputable abbrev X (Ω : Set (E 3)) := PiLp 2 (fun _ : Option (Fin 3) => L2 Ω)

/-- The functional whose vanishing expresses the weak derivative tested with `φ`. -/
private noncomputable def testFun (i : Fin 3) (φ : {φ : E 3 → ℝ // IsTestFunctionOn Ω φ})
    : X Ω →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_partial (Ω := Ω) φ.2.1 φ.2.2.1 i).toLp _)).comp
      (PiLp.proj 2 (fun _ : Option (Fin 3) => L2 Ω) none) +
    (innerSL ℝ ((memLp_smooth (Ω := Ω) φ.2.1 φ.2.2.1).toLp _)).comp
      (PiLp.proj 2 (fun _ : Option (Fin 3) => L2 Ω) (some i))

/-- `H¹(Ω)` as a subspace of `X Ω`. -/
private noncomputable def V (Ω : Set (E 3)) : Submodule ℝ (X Ω) :=
  ⨅ i : Fin 3, ⨅ φ : {φ : E 3 → ℝ // IsTestFunctionOn Ω φ}, (testFun i φ).ker

private theorem testFun_apply (i : Fin 3) (φ : {φ : E 3 → ℝ // IsTestFunctionOn Ω φ}) (p : X Ω) :
    testFun i φ p = (∫ x in Ω, p none x * partialDeriv i φ.1 x) +
      ∫ x in Ω, p (some i) x * φ.1 x := by
  have h : testFun i φ p =
      inner ℝ ((memLp_partial (Ω := Ω) φ.2.1 φ.2.2.1 i).toLp _) (p none) +
        inner ℝ ((memLp_smooth (Ω := Ω) φ.2.1 φ.2.2.1).toLp _) (p (some i)) := rfl
  rw [h, real_inner_comm, inner_toLp, real_inner_comm, inner_toLp]

private theorem mem_V {p : X Ω} : p ∈ V Ω ↔ ∀ i, IsWeakPartialDerivOn Ω i (p none)
    (p (some i)) := by
  simp only [V, Submodule.mem_iInf]
  refine forall_congr' fun i => ⟨fun h φ hφ => ?_, fun h φ => ?_⟩
  · have h1 : testFun i ⟨φ, hφ⟩ p = 0 := h ⟨φ, hφ⟩
    rw [testFun_apply] at h1
    linarith
  · change testFun i φ p = 0
    have := h φ.1 φ.2
    rw [testFun_apply]
    linarith

private instance : CompleteSpace (V Ω) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  have : (V Ω : Set (X Ω)) = ⋂ i : Fin 3, ⋂ φ : {φ : E 3 → ℝ // IsTestFunctionOn Ω φ},
      ((testFun i φ).ker : Set (X Ω)) := by
    simp [V]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => (testFun i φ).isClosed_ker

/-- The inclusion `H¹(Ω) → L²(Ω)`. -/
private noncomputable def J (Ω : Set (E 3)) : V Ω →L[ℝ] L2 Ω :=
  (PiLp.proj 2 (fun _ : Option (Fin 3) => L2 Ω) none).comp (V Ω).subtypeL

private theorem J_apply (p : V Ω) : J Ω p = (p : X Ω) none := rfl

private theorem inner_V (p q : V Ω) : inner ℝ p q = inner ℝ ((p : X Ω) none) ((q : X Ω) none) +
    ∑ i, inner ℝ ((p : X Ω) (some i)) ((q : X Ω) (some i)) := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Fintype.sum_option]

private theorem norm_sq_V (p : V Ω) : ‖p‖ ^ 2 = ‖J Ω p‖ ^ 2 + ∑ i, ‖(p : X Ω) (some i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_V]
  simp [J_apply]

/-- Pack a function with weak gradient. -/
private noncomputable def pack (v : L2 Ω) (g : Fin 3 → L2 Ω) : X Ω :=
  WithLp.toLp 2 fun o : Option (Fin 3) => o.casesOn v g

private theorem pack_none (v : L2 Ω) (g : Fin 3 → L2 Ω) : pack v g none = v := rfl
private theorem pack_some (v : L2 Ω) (g : Fin 3 → L2 Ω) (i : Fin 3) : pack v g (some i) = g i := rfl

/-- A smooth compactly supported function as an element of `V Ω`. -/
private noncomputable def sm {φ : E 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : V Ω :=
  ⟨pack ((memLp_smooth hφ hc).toLp _) fun i => (memLp_partial hφ hc i).toLp _,
    mem_V.2 fun i => weakPartial_congr (smooth_weakPartial hφ hc i)
      (memLp_smooth hφ hc).coeFn_toLp.symm (memLp_partial hφ hc i).coeFn_toLp.symm⟩

private theorem inner_sm (p : V Ω) {φ : E 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    inner ℝ p (sm hφ hc) = (∫ x in Ω, J Ω p x * φ x) +
      ∫ x in Ω, ∑ i, (p : X Ω) (some i) x * partialDeriv i φ x := by
  have hs : ∫ x in Ω, ∑ i, (p : X Ω) (some i) x * partialDeriv i φ x =
      ∑ i, ∫ x in Ω, (p : X Ω) (some i) x * partialDeriv i φ x :=
    integral_finsetSum _ fun i _ =>
      (Lp.memLp ((p : X Ω) (some i))).integrable_mul (memLp_partial hφ hc i)
  rw [inner_V, hs]
  congr 1
  · exact inner_toLp _ (memLp_smooth hφ hc)
  · exact Finset.sum_congr rfl fun i _ => inner_toLp _ (memLp_partial hφ hc i)

private theorem ext_smooth (h : IsSmoothBoundedDomain Ω) (F : V Ω →L[ℝ] ℝ)
    (hF : ∀ (φ : E 3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), F (sm hφ hc) = 0) :
    F = 0 := by
  ext p
  have hp : IsH1 Ω ((p : X Ω) none) fun i => (p : X Ω) (some i) :=
    ⟨Lp.memLp _, fun i => ⟨Lp.memLp _, mem_V.1 p.2 i⟩⟩
  obtain ⟨φ, hφ, h1, h2⟩ := exists_smooth_approx h hp
  have ht : Tendsto (fun k => (sm (Ω := Ω) (hφ k).1 (hφ k).2)) atTop (𝓝 p) := by
    rw [tendsto_subtype_rng]
    have hpi : Tendsto (fun k => WithLp.ofLp ((sm (Ω := Ω) (hφ k).1 (hφ k).2 : V Ω) : X Ω)) atTop
        (𝓝 (WithLp.ofLp (p : X Ω))) := by
      refine tendsto_pi_nhds.2 fun o => ?_
      cases o with
      | none =>
        have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) (μ := volume.restrict Ω)
          (fun k => φ k) (fun k => memLp_smooth (hφ k).1 (hφ k).2) _
            (Lp.memLp ((p : X Ω) none))).2 h1
        rwa [Lp.toLp_coeFn] at this
      | some i =>
        have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) (μ := volume.restrict Ω)
          (fun k => partialDeriv i (φ k)) (fun k => memLp_partial (hφ k).1 (hφ k).2 i) _
            (Lp.memLp ((p : X Ω) (some i)))).2 (h2 i)
        rwa [Lp.toLp_coeFn] at this
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hpi
  have h3 := (F.continuous.tendsto p).comp ht
  have h4 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (F p)) :=
    h3.congr fun k => hF _ (hφ k).1 (hφ k).2
  simpa using (tendsto_nhds_unique h4 tendsto_const_nhds)

private theorem neumann_iff (h : IsSmoothBoundedDomain Ω) (v w : L2 Ω) : IsNeumannLaplacian Ω v w ↔
    v = J Ω (ContinuousLinearMap.adjoint (J Ω) (v - w)) := by
  have hsub {φ : E 3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      inner ℝ (v - w) (J Ω (sm hφ hc)) = (∫ x in Ω, v x * φ x) - ∫ x in Ω, w x * φ x := by
    rw [inner_sub_left]
    congr 1
    · exact inner_toLp v (memLp_smooth hφ hc)
    · exact inner_toLp w (memLp_smooth hφ hc)
  constructor
  · rintro ⟨-, -, Dv, hD, hψ⟩
    let p : V Ω := ⟨pack v fun i => (hD i).1.toLp _, mem_V.2 fun i =>
      weakPartial_congr (hD i).2 (ae_eq_refl _) (hD i).1.coeFn_toLp.symm⟩
    have hJ : J Ω p = v := rfl
    have hF := ext_smooth h (innerSL ℝ p - (innerSL ℝ (v - w)).comp (J Ω)) fun φ hφ hc => by
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply]
      rw [hsub, inner_sm, hJ]
      have h1 : ∫ x in Ω, ∑ i, (p : X Ω) (some i) x * partialDeriv i φ x =
          ∫ x in Ω, ∑ i, Dv i x * partialDeriv i φ x := by
        refine integral_congr_ae ?_
        have : ∀ᵐ x ∂volume.restrict Ω, ∀ i, (hD i).1.toLp _ x = Dv i x :=
          ae_all_iff.2 fun i => (hD i).1.coeFn_toLp
        filter_upwards [this] with x hx
        exact Finset.sum_congr rfl fun i _ => by rw [← hx i]; rfl
      rw [h1, hψ φ hφ hc]
      ring
    have hp : p = ContinuousLinearMap.adjoint (J Ω) (v - w) := by
      refine ext_inner_right ℝ fun r => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have := DFunLike.congr_fun hF r
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, zero_apply] at this
      linarith
    rw [← hp, hJ]
  · intro hv
    set p := ContinuousLinearMap.adjoint (J Ω) (v - w) with hp
    refine ⟨Lp.memLp _, Lp.memLp _, fun i => (p : X Ω) (some i), fun i => ⟨Lp.memLp _, ?_⟩,
      fun ψ hψ hc => ?_⟩
    · have := mem_V.1 p.2 i
      rw [← J_apply, ← hv] at this
      exact this
    · have h1 := inner_sm p hψ hc
      rw [← hv] at h1
      have h2 : inner ℝ p (sm hψ hc) = inner ℝ (v - w) (J Ω (sm hψ hc)) := by
        rw [hp, ContinuousLinearMap.adjoint_inner_left]
      rw [h2, hsub] at h1
      linarith

private theorem J_injective (h : IsSmoothBoundedDomain Ω) : Function.Injective (J Ω) := by
  have hU : IsOpen Ω := smoothDomain_isOpen h
  intro p q hpq
  apply Subtype.ext
  have hd (i : Fin 3) : (p : X Ω) (some i) = (q : X Ω) (some i) := by
    refine Lp.ext (weakPartial_ae_eq hU (Lp.memLp _) (Lp.memLp _) (mem_V.1 p.2 i) ?_)
    have := mem_V.1 q.2 i
    rwa [← J_apply q, ← hpq, J_apply] at this
  refine PiLp.ext fun o => ?_
  cases o with
  | none => exact hpq
  | some i => exact hd i

private theorem J_dense (h : IsSmoothBoundedDomain Ω) (f : L2 Ω)
    (hf : ∀ p, inner ℝ f (J Ω p) = 0) : f = 0 := by
  have hU : IsOpen Ω := smoothDomain_isOpen h
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := f)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp f).locallyIntegrable (by norm_num))) fun φ hφ hc hs => by
    have h2 := hf (sm hφ hc)
    have h3 : inner ℝ f (J Ω (sm hφ hc)) = ∫ x in Ω, f x * φ x :=
      inner_toLp f (memLp_smooth hφ hc)
    rw [h3, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx'), mul_zero]] at h2
    simpa [mul_comm] using h2
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  exact (ae_restrict_iff' hU.measurableSet).2 h1

private theorem J_le (p : V Ω) : ‖J Ω p‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_V]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The resolvent. -/
private noncomputable def Bop (Ω : Set (E 3)) : L2 Ω →L[ℝ] L2 Ω :=
  J Ω ∘L ContinuousLinearMap.adjoint (J Ω)

private theorem Bop_le (f : L2 Ω) : ‖Bop Ω f‖ ≤ ‖f‖ := by
  have h1 : ‖J Ω‖ ≤ 1 := (J Ω).opNorm_le_bound zero_le_one fun p => by simpa using J_le p
  have h2 : ‖ContinuousLinearMap.adjoint (J Ω) f‖ ≤ ‖f‖ := by
    refine (ContinuousLinearMap.le_opNorm _ f).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  exact (J_le _).trans h2

private theorem Bop_neumann (h : IsSmoothBoundedDomain Ω) (f : L2 Ω) :
    IsNeumannLaplacian Ω (Bop Ω f) (Bop Ω f - f : L2 Ω) := by
  rw [neumann_iff h]
  simp [Bop]

private theorem Bop_compact (h : IsSmoothBoundedDomain Ω) : IsCompactOperator (Bop Ω) := by
  have hU : IsOpen Ω := smoothDomain_isOpen h
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.isBounded.measure_lt_top⟩
  obtain ⟨C, hC, hrep⟩ := StrongSolution.neumann_continuous h
  choose r hr using fun f : L2 Ω => hrep _ _ (Bop_neumann h f)
  have hcont (f : L2 Ω) : ContinuousOn (r f) Ω := (hr f).1.mono subset_closure
  have hae (f : L2 Ω) : Bop Ω f =ᵐ[volume.restrict Ω] r f := (hr f).2.1
  have hbd (f : L2 Ω) : ∀ x ∈ Ω, |r f x| ≤ C * 4 * ‖f‖ := by
    intro x hx
    have h1 := (hr f).2.2 1 le_rfl x (subset_closure hx)
    rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, ← Lp.norm_def, ← Lp.norm_def] at h1
    have h2 := Bop_le f
    have h3 : ‖Bop Ω f - f‖ ≤ 2 * ‖f‖ := (norm_sub_le _ _).trans (by linarith)
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have hlin (f g : L2 Ω) (c : ℝ) : ∀ x ∈ Ω, r (f + c • g) x = r f x + c * r g x := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU (hcont _)
      ((hcont f).add ((hcont g).const_smul c))
    have h1 : Bop Ω (f + c • g) = Bop Ω f + c • Bop Ω g := by simp
    filter_upwards [hae f, hae g, hae (f + c • g), Lp.coeFn_add (Bop Ω f) (c • Bop Ω g),
      Lp.coeFn_smul c (Bop Ω g)] with x h2 h3 h4 h5 h6
    rw [← h4, h1, h5, Pi.add_apply, h6, Pi.smul_apply, h2, h3]
    rfl
  have hzero : ∀ x ∈ Ω, r 0 x = 0 := fun x hx => by
    have := hbd 0 x hx
    simpa using this
  have hF (x : E 3) (hx : x ∈ Ω) : ∃ F : L2 Ω →L[ℝ] ℝ, ∀ f, F f = r f x :=
    ⟨LinearMap.mkContinuous
      { toFun := fun f => r f x
        map_add' := fun f g => by simpa using hlin f g 1 x hx
        map_smul' := fun c g => by simpa [hzero x hx] using hlin 0 g c x hx } (C * 4)
      fun f => hbd f x hx, fun f => rfl⟩
  refine compact_of_weak _ fun f z hf hz hw => ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have he (j : ℕ) : eLpNorm (⇑(Bop Ω (f j)) - ⇑(Bop Ω z)) 2 (volume.restrict Ω) =
      eLpNorm (fun x => r (f j) x - r z x) 2 (volume.restrict Ω) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae (f j), hae z] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  simp only [he]
  have hm (g : L2 Ω) : AEStronglyMeasurable (r g) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable _).congr (hae g)
  refine tendsto_eLpNorm_dominated (b := fun _ => C * 8) (fun j => (hm _).sub (hm _))
    (memLp_const _) (fun j => ?_) ?_
  · refine ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_
    have h1 := hbd (f j) x hx
    have h2 := hbd z x hx
    have h3 : C * 4 * ‖f j‖ ≤ C * 4 := mul_le_of_le_one_right (by positivity) (hf j)
    have h4 : C * 4 * ‖z‖ ≤ C * 4 := mul_le_of_le_one_right (by positivity) hz
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ C * 8), Real.norm_eq_abs]
    have := abs_sub (r (f j) x) (r z x)
    linarith
  · refine ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_
    obtain ⟨F, hF⟩ := hF x hx
    have h1 := hw ((InnerProductSpace.toDual ℝ (L2 Ω)).symm F)
    have h2 (g : L2 Ω) : inner ℝ g ((InnerProductSpace.toDual ℝ (L2 Ω)).symm F) = r g x := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, hF]
    simp only [h2] at h1
    simpa using h1.sub_const (r z x)

open scoped Classical in
/-- The gradient of a function in the range of `J`. -/
private noncomputable def Dmap (Ω : Set (E 3)) (i : Fin 3) (v : L2 Ω) : L2 Ω :=
  if hv : ∃ p, J Ω p = v then (hv.choose : X Ω) (some i) else 0

private theorem Dmap_J (h : IsSmoothBoundedDomain Ω) (i : Fin 3) (p : V Ω) :
    Dmap Ω i (J Ω p) = (p : X Ω) (some i) := by
  have h1 : ∃ q, J Ω q = J Ω p := ⟨p, rfl⟩
  have h2 : h1.choose = p := J_injective h h1.choose_spec
  unfold Dmap
  rw [dite_eq_left h1, h2]

private theorem countable_orthonormal {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] {e : ι → H} (he : Orthonormal ℝ e) : Countable ι := by
  have hd : Pairwise (Function.onFun Disjoint fun i => Metric.ball (e i) (1 / 2)) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have h1 : ‖e i - e j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, he.1 i, he.1 j, he.2 hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (e i - e j)]
  exact hd.countable_of_isOpen_disjoint (fun i => Metric.isOpen_ball)
    fun i => Metric.nonempty_ball.2 (by norm_num)

end Domains.Biology.CancerGenomics.StrongSolution.SpecAux

namespace Domains.Biology.CancerGenomics.StrongSolution

open Domains.Biology.CancerGenomics.StrongSolution.SpecAux in
/-- The Neumann Laplacian on a smooth bounded domain is diagonal in a countable Hilbert basis. -/
private theorem exists_nspec {Ω : Set (E 3)} (h : IsSmoothBoundedDomain Ω) :
    ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 Ω)) (lam : ι → ℝ),
      NSpec Ω e lam := by
  obtain ⟨w, e, lam, hlam, hlap, hen, hex⟩ :=
    spectral (J Ω) (J_injective h) J_le (J_dense h) (Bop_compact h)
  have hcount : Countable w := by
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    have : TopologicalSpace.SeparableSpace (L2 Ω) := inferInstance
    exact countable_orthonormal e.orthonormal
  have hiff (v z : L2 Ω) : IsNeumannLaplacian Ω v z ↔ IsLap e lam v z :=
    (neumann_iff h v z).trans (hlap v z).symm
  refine ⟨w, hcount, e, lam, hlam, hiff, ?_, ?_, ?_, ?_⟩
  · refine ⟨Dmap Ω, fun v hv => ?_⟩
    obtain ⟨p, rfl⟩ := hex v hv
    refine ⟨fun i => ?_, ?_, fun z hz i c => ?_⟩
    · rw [Dmap_J h]
      exact mem_V.1 p.2 i
    · have := (hen p).tsum_eq
      rw [norm_sq_V] at this
      simp only [Dmap_J h]
      unfold energy
      linarith
    · obtain ⟨q, rfl⟩ := hex z hz
      have h2 : J Ω p + c • J Ω q = J Ω (p + c • q) := by simp
      rw [h2, Dmap_J h, Dmap_J h, Dmap_J h]
      rfl
  · intro v hv
    choose Dv hD using hv.2
    let p : V Ω := ⟨pack v fun i => (hD i).1.toLp _, mem_V.2 fun i =>
      weakPartial_congr (hD i).2 (ae_eq_refl _) (hD i).1.coeFn_toLp.symm⟩
    exact (hen p).summable
  · intro g hg hL v z hz
    exact neumann_mono h hg hL ((hiff v z).2 hz)
  · obtain ⟨C, hC, hrep⟩ := StrongSolution.neumann_continuous h
    refine ⟨C, hC, fun v z hz => ?_⟩
    obtain ⟨v', h1, h2, h3⟩ := hrep v z ((hiff v z).2 hz)
    refine ⟨v', h1, h2, fun R hR x hx => ?_⟩
    simpa only [Lp.norm_def] using h3 R hR x hx

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

variable {Ω : Set (E 3)}

private theorem inner_eq_integral (v w : L2 Ω) : inner ℝ v w = ∫ x in Ω, v x * w x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

private theorem integrable_mul (v w : L2 Ω) : Integrable (fun x => v x * w x) (volume.restrict Ω) :=
  (Lp.memLp v).integrable_mul (Lp.memLp w)

/-- The Nemytskii operator of a bounded Lipschitz function on `L²(Ω)`. -/
private theorem exists_nem [IsFiniteMeasure (volume.restrict Ω)] {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {C : ℝ} (hC : ∀ r, |g r| ≤ C) :
    ∃ N : L2 Ω → L2 Ω, (∀ v, ∀ᵐ x ∂(volume.restrict Ω), N v x = g (v x)) ∧ LipschitzWith L N := by
  have hm : ∀ v : L2 Ω, MemLp (fun x => g (v x)) 2 (volume.restrict Ω) := fun v =>
    MemLp.of_bound (hg.continuous.comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable) C
      (ae_of_all _ fun x => hC _)
  refine ⟨fun v => (hm v).toLp _, fun v => (hm v).coeFn_toLp, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hm v).coeFn_toLp, (hm w).coeFn_toLp, Lp.coeFn_sub ((hm v).toLp _)
    ((hm w).toLp _), Lp.coeFn_sub v w] with x h1 h2 h3 h4
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2]
  exact hg.dist_le_mul _ _

/-- The constant function one. -/
private theorem exists_one [IsFiniteMeasure (volume.restrict Ω)] :
    ∃ o : L2 Ω, ∀ᵐ x ∂(volume.restrict Ω), o x = 1 :=
  ⟨(memLp_const (1 : ℝ)).toLp _, (memLp_const (1 : ℝ)).coeFn_toLp⟩

private theorem norm_le_of_one {o v : L2 Ω} (ho : ∀ᵐ x ∂(volume.restrict Ω), o x = 1) {C : ℝ}
    (h : ∀ᵐ x ∂(volume.restrict Ω), |v x| ≤ C) : ‖v‖ ≤ C * ‖o‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ho, h] with x h1 h2
  rw [h1]
  simpa using h2

/-- A primitive of a monotone bounded Lipschitz function vanishing at zero. -/
private theorem prim_facts {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (hm : Monotone g)
    (h0 : g 0 = 0) : (∀ r, 0 ≤ ∫ s in (0 : ℝ)..r, g s) ∧
      (∀ v w, |(∫ s in (0 : ℝ)..w, g s) - (∫ s in (0 : ℝ)..v, g s) - g v * (w - v)| ≤
        L * (w - v) ^ 2) ∧
      ∀ r m ρ, |r| ≤ ρ → ρ ≤ 1 → (∀ s, |s| ≤ ρ → |g s| ≤ m) → ∫ s in (0 : ℝ)..r, g s ≤ m := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b =>
    hg.continuous.intervalIntegrable a b
  refine ⟨fun r => ?_, fun v w => ?_, fun r m ρ hr hρ h => ?_⟩
  · rcases le_total 0 r with hr | hr
    · exact intervalIntegral.integral_nonneg hr fun s hs => h0 ▸ hm hs.1
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hr fun s hs => ?_
      have : g s ≤ g 0 := hm hs.2
      linarith
  · have h1 : (∫ s in (0 : ℝ)..w, g s) - (∫ s in (0 : ℝ)..v, g s) - g v * (w - v) =
        ∫ s in v..w, (g s - g v) := by
      rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
        intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (w - v)]
    rw [h1]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := w)
      (f := fun s => g s - g v) (C := L * |w - v|) (fun s hs => by
        refine (hg.dist_le_mul s v).trans ?_
        gcongr
        rw [Real.dist_eq]
        rw [uIoc, mem_Ioc] at hs
        rcases le_total v w with hvw | hvw
        · rw [min_eq_left hvw, max_eq_right hvw] at hs
          rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
          linarith [hs.2]
        · rw [min_eq_right hvw, max_eq_left hvw] at hs
          rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
          linarith [hs.1])
    refine h2.trans (le_of_eq ?_)
    rw [mul_assoc, abs_mul_abs_self]
    ring
  · have hρ0 : 0 ≤ ρ := (abs_nonneg r).trans hr
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (h 0 (by simpa using hρ0))
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (f := g)
      (C := m) (fun s hs => h s (by
        rw [uIoc, mem_Ioc] at hs
        have hr' := abs_le.1 hr
        have h3 : min 0 r ≥ -ρ := le_min (by linarith) hr'.1
        have h4 : max 0 r ≤ ρ := max_le hρ0 hr'.2
        exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    rw [sub_zero] at h2
    refine (le_abs_self _).trans (h2.trans ?_)
    have : m * |r| ≤ m * 1 := mul_le_mul_of_nonneg_left (hr.trans hρ) hm0
    linarith

private theorem cl_mem {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : cl a r ∈ Icc (-a) a :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem cl_eq {a r : ℝ} (h : |r| ≤ a) : cl a r = r := by
  have := abs_le.1 h
  rw [cl, min_eq_right this.2, max_eq_right this.1]

private theorem cl_mono (a : ℝ) : Monotone (cl a) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

private theorem cl_lip (a : ℝ) : LipschitzWith 1 (cl a) :=
  (LipschitzWith.id.const_min a).const_max (-a)

private theorem abs_cl_le {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : |cl a r| ≤ |r| := by
  rw [cl]
  rcases le_total a r with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg ha]
    exact h.trans (le_abs_self r)
  · rw [min_eq_right h]
    rcases le_total (-a) r with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_neg, abs_of_nonneg ha]
      have := neg_abs_le r
      have := neg_le_abs r
      linarith

/-- A function that is `C¹` near `[-a, a]`, composed with the clamp, is Lipschitz and bounded. -/
private theorem clamp_lip {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf : ContDiffOn ℝ 1 f (Icc (-a) a)) :
    (∃ L, LipschitzWith L fun r => f (cl a r)) ∧ ∃ C, 0 ≤ C ∧ ∀ r, |f (cl a r)| ≤ C := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨⟨L * 1, ?_⟩, C, (norm_nonneg _).trans (hC 0 ⟨by linarith, ha⟩),
    fun r => hC _ (cl_mem ha r)⟩
  rw [← lipschitzOnWith_univ]
  exact hL.comp ((cl_lip a).lipschitzOnWith (s := univ)) fun r _ => cl_mem ha r

private theorem F₁_facts {F₁ : ℝ → ℝ} (h : IsSingularPotential F₁) :
    ContDiffOn ℝ 1 (deriv F₁) (Ioo (-1) 1) ∧ MonotoneOn (deriv F₁) (Ioo (-1) 1) ∧
      deriv F₁ 0 = 0 := by
  have hd : DifferentiableOn ℝ F₁ (Ioo (-1) 1) := h.contDiffOn.differentiableOn (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ (1 + 1) F₁ (Ioo (-1) 1) := h.contDiffOn.of_le (by
      rw [one_add_one_eq_two]; norm_cast)
    exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 h1).2.2
  · exact h.convexOn.monotoneOn_deriv fun x hx => (hd x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  · refine IsLocalMin.deriv_eq_zero ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)] with x hx
    rw [h.map_zero]
    exact h.nonneg x hx

private theorem ae_abs_le_of_memLp_top {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → ℝ}
    (hf : MemLp f ⊤ m) : ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂m, |f x| ≤ C := by
  refine ⟨(eLpNorm f ⊤ m).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := m)] with x hx
  have h1 : ‖f x‖ₑ ≤ eLpNorm f ⊤ m := by
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable]
  have := ENNReal.toReal_mono hf.eLpNorm_ne_top h1
  simpa using this

end Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {y yt ly : ℝ → H}

private theorem ii_of_int {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : Integrable f (volume.restrict (Ioo 0 T))) {a b : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) : IntervalIntegrable f volume a b := by
  have h : IntegrableOn f (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).2 hf
  exact (h.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem ii_mono {f g : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hg : Integrable g (volume.restrict (Ioo 0 T)))
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), f s ≤ g s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : ∫ s in a..b, f s ≤ ∫ s in a..b, g s := by
  have ha' : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc 0 T := ⟨ha.trans hab, hb⟩
  refine intervalIntegral.integral_mono_ae_restrict hab (ii_of_int hf ha' hb')
    (ii_of_int hg ha' hb') ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) h

private theorem memLp_of_cont {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : ContinuousOn f (Icc 0 T)) : MemLp f 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => hC x (Ioo_subset_Icc_self hx)

private theorem int_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Integrable f (volume.restrict (Ioo 0 T)) :=
  (memLp_of_cont hf).integrable (by norm_num)

omit [CompleteSpace H] in
private theorem int_inner {f g : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    Integrable (fun s => inner ℝ (f s) (g s)) (volume.restrict (Ioo 0 T)) :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem int_sq {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    Integrable (fun s => ‖f s‖ ^ 2) (volume.restrict (Ioo 0 T)) := hf.norm.integrable_sq

private theorem cont_prim {f : ℝ → ℝ} (hT : 0 ≤ T) (hf : Integrable f (volume.restrict (Ioo 0 T))) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
  have h : IntegrableOn f (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).2 hf
  have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (f := f)
    (μ := volume) (by rwa [uIcc_of_le hT])
  rwa [uIcc_of_le hT] at this

/-- Energy estimate for `a yt = ly + r`. -/
private theorem stepC [Countable ι] (h : Traj e lam T y yt ly) (hl : ∀ k, 0 ≤ lam k) (hT : 0 ≤ T)
    {a : ℝ}
    (ha : 0 < a) {P Q : ℝ} {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hr : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖a • yt t - ly t‖ ^ 2 ≤ P + Q * ‖g t‖ ^ 2) :
    a ^ 2 * ∫ t in (0 : ℝ)..T, ‖yt t‖ ^ 2 ≤
      a * energy e lam (y 0) + (P * T + Q * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) := by
  have h1 := h.energy_eq hl T ⟨hT, le_rfl⟩
  have h2 := energy_nonneg (e := e) hl (y T)
  have hc : Integrable (fun _ : ℝ => P) (volume.restrict (Ioo 0 T)) := integrable_const _
  have h3 : ∫ s in (0 : ℝ)..T, (-2) * (a * inner ℝ (ly s) (yt s)) ≤
      ∫ s in (0 : ℝ)..T, ((P + Q * ‖g s‖ ^ 2) - a ^ 2 * ‖yt s‖ ^ 2) := by
    refine ii_mono (((int_inner h.ly_memLp h.yt_memLp).const_mul a).const_mul (-2))
      ((hc.add ((int_sq hg).const_mul Q)).sub ((int_sq h.yt_memLp).const_mul _)) ?_ le_rfl hT le_rfl
    filter_upwards [hr] with s hs
    have e1 : ‖a • yt s - ly s‖ ^ 2 =
        a ^ 2 * ‖yt s‖ ^ 2 - 2 * (a * inner ℝ (ly s) (yt s)) + ‖ly s‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, mul_pow,
        Real.norm_eq_abs, sq_abs]
    simp only [Pi.add_apply, Pi.sub_apply]
    have := sq_nonneg ‖ly s‖
    linarith
  have i1 := ii_of_int hc ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  have i2 := ii_of_int ((int_sq hg).const_mul Q) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  have i3 := ii_of_int ((int_sq h.yt_memLp).const_mul (a ^ 2)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero] at h3
  nlinarith

private theorem incr (h : Traj e lam T y yt ly) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hts : t + s ≤ T) :
    ‖y (t + s) - y t‖ ^ 2 ≤ s * ((∫ r in (0 : ℝ)..(t + s), ‖yt r‖ ^ 2) -
      ∫ r in (0 : ℝ)..t, ‖yt r‖ ^ 2) := by
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith⟩
  have m1 : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have m2 : t + s ∈ Icc 0 T := ⟨by linarith, hts⟩
  have hi := h.yt_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hz : y (t + s) - y t = ∫ r in t..(t + s), yt r := by
    rw [h.eq_add _ m2, h.eq_add _ m1, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (ii_of_int hi m0 m2) (ii_of_int hi m0 m1)]
  rw [intervalIntegral.integral_interval_sub_left (ii_of_int (int_sq h.yt_memLp) m0 m2)
    (ii_of_int (int_sq h.yt_memLp) m0 m1)]
  set z := y (t + s) - y t with hzdef
  have h1 : ‖z‖ ^ 2 = ∫ r in t..(t + s), inner ℝ z (yt r) := by
    have h5 := (innerSL ℝ z).intervalIntegral_comp_comm (ii_of_int hi m1 m2)
    simp only [innerSL_apply_apply] at h5
    rw [h5, ← hz, real_inner_self_eq_norm_sq]
  have hzc : MemLp (fun _ : ℝ => z) 2 (volume.restrict (Ioo 0 T)) := memLp_const _
  have hc : Integrable (fun _ : ℝ => ‖z‖ ^ 2) (volume.restrict (Ioo 0 T)) := integrable_const _
  have h2 : ∫ r in t..(t + s), (2 * s) * inner ℝ z (yt r) ≤
      ∫ r in t..(t + s), (‖z‖ ^ 2 + s ^ 2 * ‖yt r‖ ^ 2) := by
    refine ii_mono ((int_inner hzc h.yt_memLp).const_mul _)
      (hc.add ((int_sq h.yt_memLp).const_mul _)) (ae_of_all _ fun r => ?_) ht (by linarith) hts
    have := norm_sub_sq_real z (s • yt r)
    rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
    simp only [Pi.add_apply]
    have := sq_nonneg ‖z - s • yt r‖
    linarith
  rw [intervalIntegral.integral_const_mul, ← h1, intervalIntegral.integral_add
    (ii_of_int hc m1 m2) (ii_of_int ((int_sq h.yt_memLp).const_mul _) m1 m2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h2
  have h3 : s * ‖z‖ ^ 2 ≤ s * (s * ∫ r in t..(t + s), ‖yt r‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h3 hs

/-- `∫ (F(t+s) - F(t)) ≤ s F(T)` for a nonnegative density. -/
private theorem int_incr {f : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hf0 : ∀ r, 0 ≤ f r)
    {s : ℝ} (hs : 0 < s) (hsT : s < T) :
    ∫ t in (0 : ℝ)..(T - s), ((∫ r in (0 : ℝ)..(t + s), f r) - ∫ r in (0 : ℝ)..t, f r) ≤
      s * ∫ r in (0 : ℝ)..T, f r := by
  have hT : 0 < T := hs.trans hsT
  set F : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, f r with hF
  have hFc : ContinuousOn F (Icc 0 T) := cont_prim hT.le hf
  have hFi : Integrable F (volume.restrict (Ioo 0 T)) := int_of_cont hFc
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have m1 : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have m2 : s ∈ Icc 0 T := ⟨hs.le, hsT.le⟩
  have m3 : T - s ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hsh : IntervalIntegrable (fun t => F (t + s)) volume 0 (T - s) := by
    have := (ii_of_int hFi m2 m1).comp_add_right s
    simpa using this
  have hmono : ∀ t ∈ Icc 0 T, 0 ≤ F t ∧ F t ≤ F T := fun t ht => by
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun r _ => hf0 r, ?_⟩
    have : F T - F t = ∫ r in t..T, f r :=
      intervalIntegral.integral_interval_sub_left (ii_of_int hf m0 m1) (ii_of_int hf m0 ht)
    have h2 : 0 ≤ ∫ r in t..T, f r := intervalIntegral.integral_nonneg ht.2 fun r _ => hf0 r
    linarith
  change ∫ t in (0 : ℝ)..(T - s), (F (t + s) - F t) ≤ s * F T
  rw [intervalIntegral.integral_sub hsh (ii_of_int hFi m0 m3),
    intervalIntegral.integral_comp_add_right F s, zero_add, sub_add_cancel]
  have a1 := intervalIntegral.integral_add_adjacent_intervals (ii_of_int hFi m0 m2)
    (ii_of_int hFi m2 m1)
  have a2 := intervalIntegral.integral_add_adjacent_intervals (ii_of_int hFi m0 m3)
    (ii_of_int hFi m3 m1)
  have a3 : 0 ≤ ∫ t in (0 : ℝ)..s, F t :=
    intervalIntegral.integral_nonneg hs.le fun t ht => (hmono t ⟨ht.1, ht.2.trans hsT.le⟩).1
  have a4 : ∫ t in (T - s)..T, F t ≤ ∫ _ in (T - s)..T, F T :=
    intervalIntegral.integral_mono_on (by linarith) (ii_of_int hFi m3 m1)
      intervalIntegrable_const fun t ht => (hmono t ⟨m3.1.trans ht.1, ht.2⟩).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at a4
  linarith

private theorem ae_shift {p : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), p t) {s : ℝ}
    (hs : 0 ≤ s) : ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - s))), p (t + s) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h ⊢
  filter_upwards [(measurePreserving_add_right volume s).quasiMeasurePreserving.ae h] with t ht hm
  exact ht ⟨by linarith [hm.1], by linarith [hm.2]⟩

end Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}

/-- Abstract form of the truncated system, with all structural constants collected in `A` and all
bounds on the initial data collected in `I`. -/
private structure Sys (e : HilbertBasis ι ℝ H) (lam : ι → ℝ) (T α β χ A I : ℝ) (b c : H → H)
    (Φ : H → ℝ)
    (l₀ : H) (μ μt lμ φ φt lφ σ σt lσ : ℝ → H) : Prop where
  trμ : Traj e lam T μ μt lμ
  trφ : Traj e lam T φ φt lφ
  trσ : Traj e lam T σ σt lσ
  b_lip : ∃ L, LipschitzWith L b
  b_mono : ∀ v w, 0 ≤ inner ℝ (b v - b w) (v - w)
  b_lap : ∀ v w, IsLap e lam v w → inner ℝ (b v) w ≤ 0
  c_lip : ∀ v w, ‖c v - c w‖ ≤ A * ‖v - w‖
  c_bdd : ∀ v, ‖c v‖ ≤ A
  Φ_nonneg : ∀ v, 0 ≤ Φ v
  Φ_chain : ∃ L, ∀ v w, |Φ w - Φ v - inner ℝ (b v) (w - v)| ≤ L * ‖w - v‖ ^ 2
  eqφ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    β • φt t + b (φ t) + c (φ t) = lφ t + μ t + χ • σ t
  eqμ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    ‖α • μt t + φt t - lμ t‖ ≤ A * (1 + ‖μ t‖ + ‖σ t‖)
  eqσ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    ‖σt t - lσ t + χ • lφ t‖ ≤ A * (1 + ‖μ t‖ + ‖σ t‖)
  iμ : ‖μ 0‖ ≤ I
  iφ : ‖φ 0‖ ≤ I
  iσ : ‖σ 0‖ ≤ I
  eμ : energy e lam (μ 0) ≤ I
  eφ : energy e lam (φ 0) ≤ I
  eσ : energy e lam (σ 0) ≤ I
  iΦ : Φ (φ 0) ≤ I
  ib : ‖b (φ 0)‖ ≤ I
  il : IsLap e lam (φ 0) l₀
  il₀ : ‖l₀‖ ≤ I

omit [CompleteSpace H] in
/-- Pointwise bound behind the basic energy estimate. -/
private theorem pointwise_A {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (hl : ∀ k, 0 ≤ lam k)
    {α β χ A : ℝ} (hβ : 0 < β) (hχ : 0 < χ) (hA : 0 ≤ A) {m mt lm p pt lp q qt lq bp cp : H}
    (hlm : IsLap e lam m lm) (hlp : IsLap e lam p lp) (hlq : IsLap e lam q lq)
    (h1 : β • pt + bp + cp = lp + m + χ • q) (h2 : ‖α • mt + pt - lm‖ ≤ A * (1 + ‖m‖ + ‖q‖))
    (h3 : ‖qt - lq + χ • lp‖ ≤ A * (1 + ‖m‖ + ‖q‖)) (hc : ‖cp‖ ≤ A) :
    α * inner ℝ m mt + inner ℝ q qt - inner ℝ lp pt + inner ℝ bp pt ≤
      -(β / 2) * ‖pt‖ ^ 2 + (A + A ^ 2 / β + 4 * A * ‖m‖ ^ 2 + (4 * A + χ ^ 2 / β) * ‖q‖ ^ 2 +
        χ ^ 2 / 4 * energy e lam p) := by
  have hEm := energy_nonneg (e := e) hl m
  have hEp := energy_nonneg (e := e) hl p
  have hEq := energy_nonneg (e := e) hl q
  have a1 : α * inner ℝ m mt = inner ℝ m (α • mt + pt - lm) - inner ℝ m pt -
      energy e lam m := by
    have := hlm.inner_eq hl
    rw [real_inner_comm] at this
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, this]
    ring
  have a2 : inner ℝ q qt = inner ℝ q (qt - lq + χ • lp) - energy e lam q - χ * inner ℝ lp q := by
    have := hlq.inner_eq hl
    rw [real_inner_comm] at this
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, this, real_inner_comm q lp]
    ring
  have a3 : -inner ℝ lp pt + inner ℝ bp pt = inner ℝ m pt + χ * inner ℝ q pt - inner ℝ cp pt -
      β * ‖pt‖ ^ 2 := by
    have h4 : bp - lp = m + χ • q - cp - β • pt := by
      rw [sub_eq_iff_eq_add]
      have : bp = lp + m + χ • q - cp - β • pt := by rw [← h1]; abel
      rw [this]; abel
    have h5 : inner ℝ (bp - lp) pt = inner ℝ (m + χ • q - cp - β • pt) pt := by rw [h4]
    rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at h5
    linarith
  have b1 : inner ℝ m (α • mt + pt - lm) ≤ ‖m‖ * (A * (1 + ‖m‖ + ‖q‖)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have b2 : inner ℝ q (qt - lq + χ • lp) ≤ ‖q‖ * (A * (1 + ‖m‖ + ‖q‖)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have b3 : inner ℝ q pt ≤ ‖q‖ * ‖pt‖ := real_inner_le_norm _ _
  have b4 : -inner ℝ cp pt ≤ A * ‖pt‖ := by
    have := (abs_real_inner_le_norm cp pt).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg pt))
    exact (neg_le_abs _).trans this
  have b5 : -(χ * inner ℝ lp q) ≤ energy e lam q + χ ^ 2 / 4 * energy e lam p := by
    have h6 := hlp.abs_inner_le hl (hlq.finEn hl)
    have h7 : -inner ℝ lp q ≤ √(energy e lam p) * √(energy e lam q) := (neg_le_abs _).trans h6
    have h8 := Real.sq_sqrt hEp
    have h9 := Real.sq_sqrt hEq
    have h10 := mul_le_mul_of_nonneg_left h7 hχ.le
    nlinarith [sq_nonneg (√(energy e lam q) - χ / 2 * √(energy e lam p))]
  have b6 : χ * (‖q‖ * ‖pt‖) ≤ β / 4 * ‖pt‖ ^ 2 + χ ^ 2 / β * ‖q‖ ^ 2 := by
    have : 0 ≤ β / 4 * (‖pt‖ - 2 * χ / β * ‖q‖) ^ 2 := by positivity
    have h11 : β / 4 * (‖pt‖ - 2 * χ / β * ‖q‖) ^ 2 =
        β / 4 * ‖pt‖ ^ 2 - χ * (‖q‖ * ‖pt‖) + χ ^ 2 / β * ‖q‖ ^ 2 := by field_simp; ring
    linarith
  have b7 : A * ‖pt‖ ≤ β / 4 * ‖pt‖ ^ 2 + A ^ 2 / β := by
    have : 0 ≤ β / 4 * (‖pt‖ - 2 * A / β) ^ 2 := by positivity
    have h11 : β / 4 * (‖pt‖ - 2 * A / β) ^ 2 =
        β / 4 * ‖pt‖ ^ 2 - A * ‖pt‖ + A ^ 2 / β := by field_simp; ring
    linarith
  have b8 : ‖m‖ * (A * (1 + ‖m‖ + ‖q‖)) + ‖q‖ * (A * (1 + ‖m‖ + ‖q‖)) ≤
      A + 4 * A * ‖m‖ ^ 2 + 4 * A * ‖q‖ ^ 2 := by
    have : (‖m‖ + ‖q‖) * (1 + ‖m‖ + ‖q‖) ≤ 1 + 4 * ‖m‖ ^ 2 + 4 * ‖q‖ ^ 2 := by
      nlinarith [sq_nonneg (‖m‖ - ‖q‖), sq_nonneg (‖m‖ + ‖q‖ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left this hA]
  have b3' := mul_le_mul_of_nonneg_left b3 hχ.le
  linarith

omit [CompleteSpace H] in
private theorem norm_traj_le {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {φ φt lφ : ℝ → H}
    (h : Traj e lam T φ φt lφ) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ ‖φ 0‖ + T + ∫ s in (0 : ℝ)..T, ‖φt s‖ ^ 2 := by
  intro t ht
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have mT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have h1i : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo 0 T)) := integrable_const _
  have hpsq := int_sq h.yt_memLp
  have h1 : ‖φ t‖ ≤ ‖φ 0‖ + ∫ s in (0 : ℝ)..t, ‖φt s‖ := by
    rw [h.eq_add t ht]
    exact (norm_add_le _ _).trans
      (by gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.1)
  have h2 : ∫ s in (0 : ℝ)..t, ‖φt s‖ ≤ ∫ s in (0 : ℝ)..T, (1 + ‖φt s‖ ^ 2) := by
    have hn := (h.yt_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
    have hs : Integrable (fun s => 1 + ‖φt s‖ ^ 2) (volume.restrict (Ioo 0 T)) := h1i.add hpsq
    refine (ii_mono hn hs (ae_of_all _ fun s => ?_) le_rfl ht.1 ht.2).trans ?_
    · nlinarith [sq_nonneg (‖φt s‖ - 1)]
    · refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun s => ?_) (ii_of_int hs m0 mT)
      simp only [Pi.zero_apply]
      positivity
  rw [intervalIntegral.integral_add (ii_of_int h1i m0 mT) (ii_of_int hpsq m0 mT),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h2
  linarith

variable [Countable ι]

set_option maxHeartbeats 1000000 in
-- one long energy computation with many integrability side goals
private theorem stepA {T α β χ A I : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) (hχ : 0 < χ)
    (hA : 0 ≤ A)
    (hI : 0 ≤ I) : ∃ C, 0 ≤ C ∧ ∀ {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (_ : ∀ k, 0 ≤ lam k)
    {b c : H → H} {Φ : H → ℝ} {l₀ : H} {μ μt lμ φ φt lφ σ σt lσ : ℝ → H},
    Sys e lam T α β χ A I b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ →
      (∀ t ∈ Icc 0 T, ‖μ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖σ t‖ ≤ C) ∧
        ∫ t in (0 : ℝ)..T, ‖φt t‖ ^ 2 ≤ C := by
  set B : ℝ := (A + A ^ 2 / β) + 8 * A / α + 2 * (4 * A + χ ^ 2 / β) + χ ^ 2 / 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set X₀ : ℝ := α / 2 * I ^ 2 + 1 / 2 * I ^ 2 + 1 / 2 * I + I with hX₀
  have hX₀0 : 0 ≤ X₀ := by positivity
  set M : ℝ := (1 + X₀) * Real.exp (B * T) with hM
  have hM0 : 0 ≤ M := by positivity
  set D : ℝ := 2 / β * (X₀ + B * (T * M)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + 2 / α * M + 2 * M + I + T + D, by positivity, ?_⟩
  intro e lam hl b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ h
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hμ2 := memLp_of_cont h.trμ.continuousOn
  have hφ2 := memLp_of_cont h.trφ.continuousOn
  have hσ2 := memLp_of_cont h.trσ.continuousOn
  obtain ⟨Lb, hLb⟩ := h.b_lip
  have hb2 : MemLp (fun s => b (φ s)) 2 (volume.restrict (Ioo 0 T)) :=
    memLp_of_cont (hLb.continuous.comp_continuousOn h.trφ.continuousOn)
  have j1 := int_inner hμ2 h.trμ.yt_memLp
  have j2 := int_inner hσ2 h.trσ.yt_memLp
  have j3 := int_inner h.trφ.ly_memLp h.trφ.yt_memLp
  have j4 := int_inner hb2 h.trφ.yt_memLp
  set J : ℝ → ℝ := fun s => α * inner ℝ (μ s) (μt s) + inner ℝ (σ s) (σt s) -
    inner ℝ (lφ s) (φt s) + inner ℝ (b (φ s)) (φt s) with hJ
  have hJi : Integrable J (volume.restrict (Ioo 0 T)) :=
    (((j1.const_mul α).add j2).sub j3).add j4
  set X : ℝ → ℝ := fun t => α / 2 * ‖μ t‖ ^ 2 + 1 / 2 * ‖σ t‖ ^ 2 + 1 / 2 * energy e lam (φ t) +
    Φ (φ t) with hX
  have hXJ : ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, J s := by
    intro t ht
    have k1 := h.trμ.norm_sq_eq t ht
    have k2 := h.trσ.norm_sq_eq t ht
    have k3 := h.trφ.energy_eq hl t ht
    obtain ⟨L, hL⟩ := h.Φ_chain
    have k4 := h.trφ.chain h.b_lip hL t ht
    have i1 := ii_of_int (j1.const_mul α) m0 ht
    have i2 := ii_of_int j2 m0 ht
    have i3 := ii_of_int j3 m0 ht
    have i4 := ii_of_int j4 m0 ht
    simp only [hJ, hX]
    rw [intervalIntegral.integral_add ((i1.add i2).sub i3) i4,
      intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul]
    linear_combination α / 2 * k1 + 1 / 2 * k2 + 1 / 2 * k3 + k4
  have hX0 : X 0 ≤ X₀ := by
    have q1 : ‖μ 0‖ ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.iμ 2
    have q2 : ‖σ 0‖ ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.iσ 2
    have q3 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ α / 2)
    have q4 := h.eφ
    have q5 := h.iΦ
    simp only [hX, hX₀]
    linarith
  have hXp : ∀ t, 0 ≤ X t ∧ α / 2 * ‖μ t‖ ^ 2 ≤ X t ∧ 1 / 2 * ‖σ t‖ ^ 2 ≤ X t ∧
      1 / 2 * energy e lam (φ t) ≤ X t := by
    intro t
    have q1 := energy_nonneg (e := e) hl (φ t)
    have q2 := h.Φ_nonneg (φ t)
    have q3 : 0 ≤ α / 2 * ‖μ t‖ ^ 2 := by positivity
    have q4 : 0 ≤ 1 / 2 * ‖σ t‖ ^ 2 := by positivity
    simp only [hX]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hXc : ContinuousOn X (Icc 0 T) :=
    (continuousOn_const.add (cont_prim hT.le hJi)).congr fun t ht => hXJ t ht
  have hXi := int_of_cont hXc
  have h1i : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo 0 T)) := integrable_const _
  have h1X : Integrable (fun s => 1 + X s) (volume.restrict (Ioo 0 T)) := h1i.add hXi
  have hpt : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      J s ≤ -(β / 2) * ‖φt s‖ ^ 2 + B * (1 + X s) := by
    filter_upwards [h.eqφ, h.eqμ, h.eqσ, h.trμ.lap, h.trφ.lap, h.trσ.lap]
      with s e1 e2 e3 l1 l2 l3
    have key := pointwise_A hl hβ hχ hA l1 l2 l3 e1 e2 e3 (h.c_bdd _)
    obtain ⟨p0, p1, p2, p3⟩ := hXp s
    have r1 : 4 * A * ‖μ s‖ ^ 2 ≤ 8 * A / α * X s := by
      have := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 8 * A / α)
      have h12 : 8 * A / α * (α / 2 * ‖μ s‖ ^ 2) = 4 * A * ‖μ s‖ ^ 2 := by field_simp; ring
      linarith
    have r2 : (4 * A + χ ^ 2 / β) * ‖σ s‖ ^ 2 ≤ 2 * (4 * A + χ ^ 2 / β) * X s := by
      have := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 2 * (4 * A + χ ^ 2 / β))
      linarith
    have r3 : χ ^ 2 / 4 * energy e lam (φ s) ≤ χ ^ 2 / 2 * X s := by
      have := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ χ ^ 2 / 2)
      linarith
    have r4 : 0 ≤ (A + A ^ 2 / β) * X s := by positivity
    have r5 : 0 ≤ 8 * A / α + 2 * (4 * A + χ ^ 2 / β) + χ ^ 2 / 2 := by positivity
    simp only [hJ, hB]
    linarith
  have hpsq := int_sq h.trφ.yt_memLp
  have hmain : ∀ t ∈ Icc 0 T, X t + β / 2 * ∫ s in (0 : ℝ)..t, ‖φt s‖ ^ 2 ≤
      X₀ + B * ∫ s in (0 : ℝ)..t, (1 + X s) := by
    intro t ht
    have := ii_mono hJi ((hpsq.const_mul (-(β / 2))).add (h1X.const_mul B)) hpt le_rfl ht.1 ht.2
    simp only [Pi.add_apply] at this
    rw [intervalIntegral.integral_add (ii_of_int (hpsq.const_mul _) m0 ht)
      (ii_of_int (h1X.const_mul B) m0 ht), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at this
    rw [hXJ t ht]
    linarith
  have hsq0 : ∀ t ∈ Icc 0 T, 0 ≤ ∫ s in (0 : ℝ)..t, ‖φt s‖ ^ 2 := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s _ => by positivity
  have hG := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := fun t => 1 + X t)
    (a := 1 + X₀) (K := B) (T := T) hB0 (continuousOn_const.add hXc).integrableOn_Icc
    (fun t _ => by linarith [(hXp t).1]) (fun t ht => by
      have h5 := mul_nonneg (by positivity : 0 ≤ β / 2) (hsq0 t ht)
      linarith [hmain t ht])
  have hXM : ∀ t ∈ Icc 0 T, 1 + X t ≤ M := fun t ht => (hG t ht).trans (by
    rw [hM]
    gcongr
    exact ht.2)
  have mT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hφt : ∫ s in (0 : ℝ)..T, ‖φt s‖ ^ 2 ≤ D := by
    have h6 := hmain T mT
    have h7 : ∫ s in (0 : ℝ)..T, (1 + X s) ≤ ∫ _ in (0 : ℝ)..T, M :=
      intervalIntegral.integral_mono_on hT.le (ii_of_int h1X m0 mT) intervalIntegrable_const
        fun t ht => hXM t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 hB0
    have h9 := (hXp T).1
    have h10 : β / 2 * ∫ s in (0 : ℝ)..T, ‖φt s‖ ^ 2 ≤ X₀ + B * (T * M) := by linarith
    have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 2 / β)
    have h12 : 2 / β * (β / 2 * ∫ s in (0 : ℝ)..T, ‖φt s‖ ^ 2) = ∫ s in (0 : ℝ)..T, ‖φt s‖ ^ 2 := by
      field_simp
    rw [h12] at h11
    exact h11
  have hα0 : 0 ≤ 2 / α * M := by positivity
  refine ⟨fun t ht => ⟨?_, ?_, ?_⟩, by linarith⟩
  · have h1 := (hXp t).2.1
    have h2 := hXM t ht
    have h3 : ‖μ t‖ ^ 2 ≤ 2 / α * M := by
      have h4 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : X t ≤ M))
        (by positivity : 0 ≤ 2 / α)
      have h5 : 2 / α * (α / 2 * ‖μ t‖ ^ 2) = ‖μ t‖ ^ 2 := by field_simp
      rwa [h5] at h4
    nlinarith [sq_nonneg (‖μ t‖ - 1)]
  · have h1 := norm_traj_le h.trφ hT.le t ht
    linarith [h.iφ]
  · have h1 := (hXp t).2.2.1
    have h2 := hXM t ht
    have hI' := (hXp t).1
    nlinarith [sq_nonneg (‖σ t‖ - 1)]

end Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Countable ι]

omit [CompleteSpace H] [Countable ι] in
private theorem Sys.lφ_le {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T α β χ A I C : ℝ} {b c : H → H}
    {Φ : H → ℝ} {l₀ : H} {μ μt lμ φ φt lφ σ σt lσ : ℝ → H} (hβ : 0 < β) (hχ : 0 < χ)
    (h : Sys e lam T α β χ A I b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ)
    (hC : ∀ t ∈ Icc 0 T, ‖μ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖σ t‖ ≤ C) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖lφ t‖ ≤ β * ‖φt t‖ + (A + C + χ * C) := by
  filter_upwards [h.eqφ, h.trφ.lap, ae_restrict_mem measurableSet_Ioo] with t e1 l1 ht
  obtain ⟨c1, -, c3⟩ := hC t (Ioo_subset_Icc_self ht)
  have h1 := h.b_lap _ _ l1
  have h2 : lφ t = β • φt t + b (φ t) + (c (φ t) - μ t - χ • σ t) := by
    rw [show β • φt t + b (φ t) + (c (φ t) - μ t - χ • σ t) =
      (β • φt t + b (φ t) + c (φ t)) - μ t - χ • σ t by abel, e1]
    abel
  have h3 : ‖lφ t‖ ^ 2 ≤ ‖lφ t‖ * (β * ‖φt t‖ + (A + C + χ * C)) := by
    have h4 : ‖lφ t‖ ^ 2 = inner ℝ (β • φt t + (c (φ t) - μ t - χ • σ t)) (lφ t) +
        inner ℝ (b (φ t)) (lφ t) := by
      rw [← inner_add_left, ← real_inner_self_eq_norm_sq]
      congr 1
      conv_lhs => rw [h2]
      abel
    have h5 : ‖β • φt t + (c (φ t) - μ t - χ • σ t)‖ ≤ β * ‖φt t‖ + (A + C + χ * C) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hβ.le]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hχ.le]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (h.c_bdd _) c1)
    have h6 := (real_inner_le_norm (β • φt t + (c (φ t) - μ t - χ • σ t)) (lφ t)).trans
      (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
    linarith
  by_cases h0 : ‖lφ t‖ = 0
  · have := norm_nonneg (φt t)
    have h7 := (norm_nonneg _).trans (h.c_bdd (φ t))
    have h8 := (norm_nonneg _).trans c1
    rw [h0]
    positivity
  · have h9 : 0 < ‖lφ t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [sq] at h3
    exact le_of_mul_le_mul_left h3 h9

private theorem stepBC {T α β χ A I C : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) (hχ : 0 < χ)
    (hA : 0 ≤ A) (hI : 0 ≤ I) (hC0 : 0 ≤ C) : ∃ C', 0 ≤ C' ∧
    ∀ {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (_ : ∀ k, 0 ≤ lam k)
    {b c : H → H} {Φ : H → ℝ} {l₀ : H} {μ μt lμ φ φt lφ σ σt lσ : ℝ → H},
    Sys e lam T α β χ A I b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ →
      (∀ t ∈ Icc 0 T, ‖μ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖σ t‖ ≤ C) →
      ∫ t in (0 : ℝ)..T, ‖φt t‖ ^ 2 ≤ C →
        ∫ t in (0 : ℝ)..T, ‖μt t‖ ^ 2 ≤ C' ∧ ∫ t in (0 : ℝ)..T, ‖σt t‖ ^ 2 ≤ C' := by
  set G : ℝ := A * (1 + C + C) with hG
  have hG0 : 0 ≤ G := by positivity
  set G₂ : ℝ := G + χ * (A + C + χ * C) with hG₂
  have hG₂0 : 0 ≤ G₂ := by positivity
  set K₁ : ℝ := (α * I + (2 * G ^ 2 * T + 2 * C)) / α ^ 2 with hK₁
  set K₂ : ℝ := I + (2 * G₂ ^ 2 * T + 2 * (χ * β) ^ 2 * C) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, by positivity, ?_⟩
  intro e lam hl b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ h hC hφt
  have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
    nlinarith [sq_nonneg (x - y)]
  have r1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖α • μt t - lμ t‖ ^ 2 ≤ 2 * G ^ 2 + 2 * ‖φt t‖ ^ 2 := by
    filter_upwards [h.eqμ, ae_restrict_mem measurableSet_Ioo] with t e1 ht
    obtain ⟨c1, -, c3⟩ := hC t (Ioo_subset_Icc_self ht)
    have h1 : ‖α • μt t - lμ t‖ ≤ G + ‖φt t‖ := by
      have h2 : α • μt t - lμ t = (α • μt t + φt t - lμ t) - φt t := by abel
      rw [h2]
      refine (norm_sub_le _ _).trans (add_le_add (e1.trans ?_) le_rfl)
      rw [hG]
      gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hsq _ _)
  have r2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖(1 : ℝ) • σt t - lσ t‖ ^ 2 ≤ 2 * G₂ ^ 2 + 2 * (χ * β) ^ 2 * ‖φt t‖ ^ 2 := by
    filter_upwards [h.eqσ, h.lφ_le hβ hχ hC, ae_restrict_mem measurableSet_Ioo] with t e1 e2 ht
    obtain ⟨c1, -, c3⟩ := hC t (Ioo_subset_Icc_self ht)
    have h1 : ‖(1 : ℝ) • σt t - lσ t‖ ≤ G₂ + χ * β * ‖φt t‖ := by
      have h2 : (1 : ℝ) • σt t - lσ t = (σt t - lσ t + χ • lφ t) - χ • lφ t := by
        rw [one_smul]; abel
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hχ.le]
      have h3 := mul_le_mul_of_nonneg_left e2 hχ.le
      have h4 : A * (1 + ‖μ t‖ + ‖σ t‖) ≤ G := by rw [hG]; gcongr
      rw [hG₂]
      linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((hsq _ _).trans (le_of_eq ?_))
    ring
  have k1 := stepC h.trμ hl hT.le hα h.trφ.yt_memLp r1
  have k2 := stepC h.trσ hl hT.le one_pos h.trφ.yt_memLp r2
  have k3 := mul_le_mul_of_nonneg_left h.eμ hα.le
  have k4 : ∫ t in (0 : ℝ)..T, ‖μt t‖ ^ 2 ≤ K₁ := by
    rw [hK₁, le_div_iff₀ (by positivity)]
    linarith
  have k5 : ∫ t in (0 : ℝ)..T, ‖σt t‖ ^ 2 ≤ K₂ := by
    have := mul_le_mul_of_nonneg_left hφt (by positivity : 0 ≤ 2 * (χ * β) ^ 2)
    have := h.eσ
    rw [hK₂]
    linarith
  exact ⟨by linarith, by linarith⟩

omit [Countable ι] in
omit [CompleteSpace H] in
private theorem traj_const {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (hl : ∀ k, 0 ≤ lam k) (T : ℝ)
    {v w : H}
    (h : IsLap e lam v w) : Traj e lam T (fun _ => v) (fun _ => 0) (fun _ => w) where
  yt_memLp := MemLp.zero
  ly_memLp := memLp_const _
  eq_add t _ := by simp
  lap := ae_of_all _ fun _ => h
  finEn := h.finEn hl

omit [Countable ι] in
/-- The first increment is of order `s`. -/
private theorem stepD1 {T α β χ A I C : ℝ} (hβ : 0 < β) (hχ : 0 < χ)
    (hA : 0 ≤ A) (hI : 0 ≤ I) (hC0 : 0 ≤ C) : ∃ C', 0 ≤ C' ∧
    ∀ {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (_ : ∀ k, 0 ≤ lam k)
    {b c : H → H} {Φ : H → ℝ} {l₀ : H} {μ μt lμ φ φt lφ σ σt lσ : ℝ → H},
    Sys e lam T α β χ A I b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ →
      (∀ t ∈ Icc 0 T, ‖μ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖σ t‖ ≤ C) →
      ∀ s ∈ Icc 0 T, ‖φ s - φ 0‖ ≤ C' * s := by
  set G : ℝ := I + I + C + χ * C + A with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨2 * G / β, by positivity, ?_⟩
  intro e lam hl b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ h hC s hs
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hw := h.trφ.add_smul (traj_const hl T h.il) hl (-1)
  set w : ℝ → H := fun t => φ t + (-1 : ℝ) • φ 0 with hwdef
  have hw2 := memLp_of_cont hw.continuousOn
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      inner ℝ (w t) (φt t + (-1 : ℝ) • (0 : H)) ≤ G / β * ‖w t‖ := by
    filter_upwards [h.eqφ, hw.lap, ae_restrict_mem measurableSet_Ioo] with t e1 l1 ht
    obtain ⟨c1, -, c3⟩ := hC t (Ioo_subset_Icc_self ht)
    have h1 : β • φt t = (lφ t + (-1 : ℝ) • l₀) + l₀ + (μ t + χ • σ t) -
        (b (φ t) - b (φ 0)) - b (φ 0) - c (φ t) := by
      have : β • φt t = lφ t + μ t + χ • σ t - b (φ t) - c (φ t) := by rw [← e1]; abel
      rw [this, neg_one_smul]; abel
    have h2 := l1.inner_eq hl
    have h3 := energy_nonneg (e := e) hl (w t)
    have h4 := h.b_mono (φ t) (φ 0)
    have h5 : φ t - φ 0 = w t := by rw [hwdef]; simp [sub_eq_add_neg]
    rw [h5] at h4
    have h6 : β * inner ℝ (w t) (φt t) ≤ G * ‖w t‖ := by
      have q0 : β * inner ℝ (w t) (φt t) = inner ℝ (w t) (lφ t + (-1 : ℝ) • l₀) +
          inner ℝ (w t) l₀ + inner ℝ (w t) (μ t + χ • σ t) - inner ℝ (w t) (b (φ t) - b (φ 0)) -
          inner ℝ (w t) (b (φ 0)) - inner ℝ (w t) (c (φ t)) := by
        rw [← real_inner_smul_right, h1]
        simp only [inner_sub_right, inner_add_right]
      rw [real_inner_comm] at h2
      have q1 := real_inner_le_norm (w t) l₀
      have q2 := real_inner_le_norm (w t) (μ t + χ • σ t)
      have q3 := (neg_le_abs _).trans (abs_real_inner_le_norm (w t) (b (φ 0)))
      have q4 := (neg_le_abs _).trans (abs_real_inner_le_norm (w t) (c (φ t)))
      have q5 : ‖μ t + χ • σ t‖ ≤ C + χ * C := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hχ.le]
        gcongr
      have n0 := norm_nonneg (w t)
      have q6 := mul_le_mul_of_nonneg_left h.il₀ n0
      have q7 := mul_le_mul_of_nonneg_left q5 n0
      have q8 := mul_le_mul_of_nonneg_left h.ib n0
      have q9 := mul_le_mul_of_nonneg_left (h.c_bdd (φ t)) n0
      rw [real_inner_comm] at h4
      rw [hG]
      linarith
    rw [smul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith
  have hwc : ContinuousOn (fun t => ‖w t‖) (Icc 0 T) := hw.continuousOn.norm
  have hsT : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs.1⟩ (hwc.mono hsT)
  have hr' := hsT hr
  have k1 := hw.norm_sq_eq r hr'
  have hw0 : w 0 = 0 := by rw [hwdef]; simp
  rw [hw0, norm_zero] at k1
  have k2 := ii_mono (int_inner hw2 hw.yt_memLp) ((int_of_cont hwc).const_mul (G / β)) hpt le_rfl
    hr'.1 hr'.2
  have k3 : ∫ t in (0 : ℝ)..r, G / β * ‖w t‖ ≤ ∫ _ in (0 : ℝ)..r, G / β * ‖w r‖ :=
    intervalIntegral.integral_mono_on hr.1
      (ii_of_int ((int_of_cont hwc).const_mul (G / β)) ⟨le_rfl, hT⟩ hr') intervalIntegrable_const
      fun t ht => mul_le_mul_of_nonneg_left (hmax ⟨ht.1, ht.2.trans hr.2⟩) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at k3
  have k4 : ‖w r‖ ^ 2 ≤ 2 * (s * (G / β * ‖w r‖)) := by
    have : r * (G / β * ‖w r‖) ≤ s * (G / β * ‖w r‖) :=
      mul_le_mul_of_nonneg_right hr.2 (by positivity)
    simp only [hwdef] at k1 k2 k3 this ⊢
    linarith
  have k5 : ‖w r‖ ≤ 2 * G / β * s := by
    by_cases h0 : ‖w r‖ = 0
    · rw [h0]
      have := hs.1
      positivity
    · have h9 : 0 < ‖w r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      refine le_of_mul_le_mul_left ?_ h9
      rw [sq] at k4
      refine k4.trans (le_of_eq ?_)
      ring
  have h5 : φ s - φ 0 = w s := by rw [hwdef]; simp [sub_eq_add_neg]
  rw [h5]
  exact (hmax ⟨hs.1, le_rfl⟩ : ‖w s‖ ≤ ‖w r‖).trans k5

end Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}

omit [CompleteSpace H] in
private theorem pointwise_D {β χ A : ℝ} (hχ : 0 < χ) {b c : H → H}
    (hb : ∀ v w, 0 ≤ inner ℝ (b v - b w) (v - w)) (hc : ∀ v w, ‖c v - c w‖ ≤ A * ‖v - w‖)
    {p pt lp m q p' pt' lp' m' q' : H} (h1 : β • pt + b p + c p = lp + m + χ • q)
    (h2 : β • pt' + b p' + c p' = lp' + m' + χ • q') :
    β * inner ℝ (p' + (-1 : ℝ) • p) (pt' + (-1 : ℝ) • pt) ≤
      inner ℝ (lp' + (-1 : ℝ) • lp) (p' + (-1 : ℝ) • p) + (A + 1) * ‖p' + (-1 : ℝ) • p‖ ^ 2 +
        (‖m' - m‖ ^ 2 + χ ^ 2 * ‖q' - q‖ ^ 2) := by
  have hd : p' + (-1 : ℝ) • p = p' - p := by rw [neg_one_smul, sub_eq_add_neg]
  have hdt : β • (pt' + (-1 : ℝ) • pt) = (lp' + (-1 : ℝ) • lp) + (m' - m) + χ • (q' - q) -
      (b p' - b p) - (c p' - c p) := by
    have e1 : β • pt = lp + m + χ • q - b p - c p := by rw [← h1]; abel
    have e2 : β • pt' = lp' + m' + χ • q' - b p' - c p' := by rw [← h2]; abel
    rw [neg_one_smul, neg_one_smul, smul_add, smul_neg, e1, e2, smul_sub]
    abel
  have h3 : β * inner ℝ (p' + (-1 : ℝ) • p) (pt' + (-1 : ℝ) • pt) =
      inner ℝ (lp' + (-1 : ℝ) • lp) (p' + (-1 : ℝ) • p) + inner ℝ (p' - p) (m' - m) +
        χ * inner ℝ (p' - p) (q' - q) - inner ℝ (b p' - b p) (p' - p) -
        inner ℝ (p' - p) (c p' - c p) := by
    rw [← real_inner_smul_right, hdt, inner_sub_right, inner_sub_right, inner_add_right,
      inner_add_right, real_inner_smul_right, hd, real_inner_comm (p' - p) (b p' - b p),
      real_inner_comm (p' - p) (lp' + (-1 : ℝ) • lp)]
  rw [h3, hd]
  have a1 := real_inner_le_norm (p' - p) (m' - m)
  have a2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (p' - p) (q' - q)) hχ.le
  have a3 := hb p' p
  have a4 : -inner ℝ (p' - p) (c p' - c p) ≤ A * ‖p' - p‖ ^ 2 := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left (hc p' p) (norm_nonneg (p' - p))
    linarith
  nlinarith [sq_nonneg (‖p' - p‖ - ‖m' - m‖), sq_nonneg (‖p' - p‖ - χ * ‖q' - q‖),
    sq_nonneg (‖m' - m‖), sq_nonneg (χ * ‖q' - q‖)]

variable [Countable ι]

set_option maxHeartbeats 1000000 in
-- one long energy computation with many integrability side goals
private theorem stepD2 {T α β χ A I C' Cw : ℝ} (hT : 0 < T) (hβ : 0 < β) (hχ : 0 < χ) (hA : 0 ≤ A)
    (hC' : 0 ≤ C') : ∃ K, 0 ≤ K ∧
    ∀ {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (_ : ∀ k, 0 ≤ lam k)
    {b c : H → H} {Φ : H → ℝ} {l₀ : H} {μ μt lμ φ φt lφ σ σt lσ : ℝ → H},
    Sys e lam T α β χ A I b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ →
      ∫ t in (0 : ℝ)..T, ‖μt t‖ ^ 2 ≤ C' → ∫ t in (0 : ℝ)..T, ‖σt t‖ ^ 2 ≤ C' →
      (∀ s ∈ Icc 0 T, ‖φ s - φ 0‖ ≤ Cw * s) → ∀ s ∈ Ioo 0 T,
        (∀ t ∈ Icc 0 (T - s), ‖φ (t + s) + (-1 : ℝ) • φ t‖ ≤ K * s) ∧
        ∫ t in (0 : ℝ)..(T - s), -inner ℝ (lφ (t + s) + (-1 : ℝ) • lφ t)
          (φ (t + s) + (-1 : ℝ) • φ t) ≤ K * s ^ 2 := by
  set a₀ : ℝ := Cw ^ 2 + 2 / β * (C' + χ ^ 2 * C') with ha₀
  have ha₀0 : 0 ≤ a₀ := by positivity
  set k : ℝ := 2 / β * (A + 1) with hk
  have hk0 : 0 ≤ k := by positivity
  set M : ℝ := a₀ * Real.exp (k * T) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨1 + M + β / 2 * (a₀ + k * (T * M)), by positivity, ?_⟩
  intro e lam hl b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ h hμt hσt hw s hs
  have hT' : 0 ≤ T - s := by linarith [hs.2]
  have hD := (h.trφ.shift hl ⟨hs.1.le, hs.2⟩).add_smul
    (h.trφ.restrict (by linarith [hs.1] : T - s ≤ T)) hl (-1)
  set D : ℝ → H := fun t => φ (t + s) + (-1 : ℝ) • φ t with hDdef
  set Fμ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, ‖μt r‖ ^ 2 with hFμ
  set Fσ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, ‖σt r‖ ^ 2 with hFσ
  have hFμc : ContinuousOn Fμ (Icc 0 T) := cont_prim hT.le (int_sq h.trμ.yt_memLp)
  have hFσc : ContinuousOn Fσ (Icc 0 T) := cont_prim hT.le (int_sq h.trσ.yt_memLp)
  have hinc : ∀ F : ℝ → ℝ, ContinuousOn F (Icc 0 T) →
      ContinuousOn (fun t => F (t + s) - F t) (Icc 0 (T - s)) := fun F hF =>
    (hF.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩).sub
      (hF.mono (Icc_subset_Icc le_rfl (by linarith [hs.1])))
  set ρ : ℝ → ℝ := fun t => s * (Fμ (t + s) - Fμ t) + χ ^ 2 * (s * (Fσ (t + s) - Fσ t)) with hρ
  have hρ1 := int_of_cont (hinc _ hFμc)
  have hρ2 := int_of_cont (hinc _ hFσc)
  have hρi : Integrable ρ (volume.restrict (Ioo 0 (T - s))) :=
    (hρ1.const_mul s).add ((hρ2.const_mul s).const_mul (χ ^ 2))
  have hμinc : ∀ t ∈ Icc 0 (T - s), ‖μ (t + s) - μ t‖ ^ 2 ≤ s * (Fμ (t + s) - Fμ t) :=
    fun t ht => incr h.trμ ht.1 hs.1 (by linarith [ht.2])
  have hσinc : ∀ t ∈ Icc 0 (T - s), ‖σ (t + s) - σ t‖ ^ 2 ≤ s * (Fσ (t + s) - Fσ t) :=
    fun t ht => incr h.trσ ht.1 hs.1 (by linarith [ht.2])
  have hρ0 : ∀ t ∈ Icc 0 (T - s), 0 ≤ ρ t := fun t ht => by
    have a1 := (sq_nonneg _).trans (hμinc t ht)
    have a2 := (sq_nonneg _).trans (hσinc t ht)
    simp only [hρ]
    positivity
  have m0 : (0 : ℝ) ∈ Icc 0 (T - s) := ⟨le_rfl, hT'⟩
  have mT : T - s ∈ Icc 0 (T - s) := ⟨hT', le_rfl⟩
  have hρint : ∀ t ∈ Icc 0 (T - s), ∫ r in (0 : ℝ)..t, ρ r ≤ s ^ 2 * (C' + χ ^ 2 * C') := by
    intro t ht
    have a1 : ∫ r in (0 : ℝ)..t, ρ r ≤ ∫ r in (0 : ℝ)..(T - s), ρ r := by
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ (ii_of_int hρi m0 mT)
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hρ0 r ⟨hr.1.le, hr.2⟩
    have a2 := int_incr (int_sq h.trμ.yt_memLp) (fun r => sq_nonneg ‖μt r‖) hs.1 hs.2
    have a3 := int_incr (int_sq h.trσ.yt_memLp) (fun r => sq_nonneg ‖σt r‖) hs.1 hs.2
    have a4 : ∫ r in (0 : ℝ)..(T - s), ρ r = s * (∫ r in (0 : ℝ)..(T - s), (Fμ (r + s) - Fμ r)) +
        χ ^ 2 * (s * ∫ r in (0 : ℝ)..(T - s), (Fσ (r + s) - Fσ r)) := by
      simp only [hρ]
      rw [intervalIntegral.integral_add (ii_of_int (hρ1.const_mul s) m0 mT)
        (ii_of_int ((hρ2.const_mul s).const_mul (χ ^ 2)) m0 mT),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have a5 := mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left hμt hs.1.le)) hs.1.le
    have a6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (a3.trans (mul_le_mul_of_nonneg_left hσt hs.1.le)) hs.1.le) (sq_nonneg χ)
    rw [a4] at a1
    simp only [hFμ, hFσ] at a1
    linarith
  have hDc := hD.continuousOn
  have hD2 := memLp_of_cont hDc
  have hEc : ContinuousOn (fun t => ‖D t‖ ^ 2) (Icc 0 (T - s)) := hDc.norm.pow 2
  have hEi := int_of_cont hEc
  have hlD := int_inner hD.ly_memLp hD2
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - s))),
      2 * inner ℝ (D t) (φt (t + s) + (-1 : ℝ) • φt t) ≤
        2 / β * inner ℝ (lφ (t + s) + (-1 : ℝ) • lφ t) (D t) + k * ‖D t‖ ^ 2 + 2 / β * ρ t := by
    have hsub : Ioo 0 (T - s) ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl (by linarith [hs.1])
    filter_upwards [ae_shift h.eqφ hs.1.le, ae_restrict_of_ae_restrict_of_subset hsub h.eqφ,
      ae_restrict_mem measurableSet_Ioo] with t e2 e1 ht
    have ht' := Ioo_subset_Icc_self ht
    have key := pointwise_D hχ h.b_mono h.c_lip e1 e2
    have a1 := hμinc t ht'
    have a2 := mul_le_mul_of_nonneg_left (hσinc t ht') (sq_nonneg χ)
    have a3 : β * inner ℝ (D t) (φt (t + s) + (-1 : ℝ) • φt t) ≤
        inner ℝ (lφ (t + s) + (-1 : ℝ) • lφ t) (D t) + (A + 1) * ‖D t‖ ^ 2 + ρ t := by
      simp only [hρ]
      linarith
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 2 / β)
    have a5 : 2 / β * (β * inner ℝ (D t) (φt (t + s) + (-1 : ℝ) • φt t)) =
        2 * inner ℝ (D t) (φt (t + s) + (-1 : ℝ) • φt t) := by field_simp
    rw [a5] at a4
    rw [hk]
    linarith
  have hE0 : ‖D 0‖ ^ 2 ≤ Cw ^ 2 * s ^ 2 := by
    have := hw s ⟨hs.1.le, hs.2.le⟩
    have h2 : D 0 = φ s - φ 0 := by simp [hDdef, sub_eq_add_neg]
    rw [h2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hmain : ∀ t ∈ Icc 0 (T - s), ‖D t‖ ^ 2 + 2 / β * (∫ r in (0 : ℝ)..t,
      -inner ℝ (lφ (r + s) + (-1 : ℝ) • lφ r) (D r)) ≤
        a₀ * s ^ 2 + k * ∫ r in (0 : ℝ)..t, ‖D r‖ ^ 2 := by
    intro t ht
    have a1 := hD.norm_sq_eq t ht
    have i1 := hlD.const_mul (2 / β)
    have i2 := hEi.const_mul k
    have i3 := hρi.const_mul (2 / β)
    have a2 := ii_mono ((int_inner hD2 hD.yt_memLp).const_mul 2) ((i1.add i2).add i3) hpt le_rfl
      ht.1 ht.2
    simp only [Pi.add_apply] at a2
    rw [intervalIntegral.integral_add ((ii_of_int i1 m0 ht).add (ii_of_int i2 m0 ht))
      (ii_of_int i3 m0 ht), intervalIntegral.integral_add (ii_of_int i1 m0 ht)
      (ii_of_int i2 m0 ht), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at a2
    have a3 := mul_le_mul_of_nonneg_left (hρint t ht) (by positivity : 0 ≤ 2 / β)
    rw [intervalIntegral.integral_neg, ha₀]
    linarith
  have hneg : ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - s))),
      0 ≤ -inner ℝ (lφ (t + s) + (-1 : ℝ) • lφ t) (D t) := by
    filter_upwards [hD.lap] with t l1
    rw [l1.inner_eq hl, neg_neg]
    exact energy_nonneg hl _
  have hG := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := fun t => ‖D t‖ ^ 2)
    (a := a₀ * s ^ 2) (K := k) (T := T - s) hk0 hEc.integrableOn_Icc
    (fun t _ => sq_nonneg _) (fun t ht => by
      have h5 : 0 ≤ ∫ r in (0 : ℝ)..t, -inner ℝ (lφ (r + s) + (-1 : ℝ) • lφ r) (D r) := by
        have := ii_mono (integrable_const (0 : ℝ)) hlD.neg hneg le_rfl ht.1 ht.2
        simpa using this
      have h6 := mul_nonneg (by positivity : 0 ≤ 2 / β) h5
      linarith [hmain t ht])
  have hEM : ∀ t ∈ Icc 0 (T - s), ‖D t‖ ^ 2 ≤ M * s ^ 2 := fun t ht => (hG t ht).trans (by
    have : Real.exp (k * t) ≤ Real.exp (k * T) := by
      gcongr
      linarith [ht.2, hs.1]
    have h7 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a₀ * s ^ 2)
    rw [hM]
    linarith)
  have hs0 := hs.1
  have hpos : 0 ≤ β / 2 * (a₀ + k * (T * M)) := by positivity
  constructor
  · intro t ht
    have h1 := hEM t ht
    have h2 : ‖D t‖ ^ 2 ≤ ((1 + M) * s) ^ 2 := by
      rw [mul_pow]
      exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg s))
    have h3 : ‖D t‖ ≤ (1 + M) * s :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hs0.le)
  · have h1 := hmain _ mT
    have h2 : ∫ r in (0 : ℝ)..(T - s), ‖D r‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..(T - s), M * s ^ 2 :=
      intervalIntegral.integral_mono_on hT' (ii_of_int hEi m0 mT) intervalIntegrable_const
        fun t ht => hEM t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have h3 : (T - s) * (M * s ^ 2) ≤ T * (M * s ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hk0
    have h5 := sq_nonneg ‖D (T - s)‖
    have h6 : 2 / β * (∫ r in (0 : ℝ)..(T - s),
        -inner ℝ (lφ (r + s) + (-1 : ℝ) • lφ r) (D r)) ≤ (a₀ + k * (T * M)) * s ^ 2 := by
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ β / 2)
    have h8 : β / 2 * (2 / β * (∫ r in (0 : ℝ)..(T - s),
        -inner ℝ (lφ (r + s) + (-1 : ℝ) • lφ r) (D r))) =
        ∫ r in (0 : ℝ)..(T - s), -inner ℝ (lφ (r + s) + (-1 : ℝ) • lφ r) (D r) := by
      field_simp
    rw [h8] at h7
    refine h7.trans ?_
    have h9 : 0 ≤ (1 + M) * s ^ 2 := by positivity
    linarith

end Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}

private theorem ae_deriv {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {φ φt lφ : ℝ → H}
    (h : Traj e lam T φ φt lφ) (hT : 0 < T) : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, φt r) (φt t) t := by
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have mT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hi := h.yt_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h1 := (ii_of_int hi m0 mT).ae_hasDerivAt_integral
  rw [uIcc_of_le hT.le] at h1
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (h1.mono fun t ht hm => ht (Ioo_subset_Icc_self hm) 0 m0)

private theorem ae_norm_yt_le {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {φ φt lφ : ℝ → H}
    (h : Traj e lam T φ φt lφ) (hT : 0 < T) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ s ∈ Ioo 0 T, ∀ t ∈ Icc 0 (T - s), ‖φ (t + s) + (-1 : ℝ) • φ t‖ ≤ K * s) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖φt t‖ ≤ K := by
  have hlip : LipschitzOnWith K.toNNReal (fun x => ∫ r in (0 : ℝ)..x, φt r) (Ioo 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hK]
    have key : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, x < y →
        dist (∫ r in (0 : ℝ)..x, φt r) (∫ r in (0 : ℝ)..y, φt r) ≤ K * dist x y := by
      intro x hx y hy hxy
      have h1 := hL (y - x) ⟨by linarith, by linarith [hy.2, hx.1]⟩ x ⟨hx.1.le, by linarith [hy.2]⟩
      have h2 := h.eq_add x (Ioo_subset_Icc_self hx)
      have h3 := h.eq_add y (Ioo_subset_Icc_self hy)
      rw [add_sub_cancel, neg_one_smul, ← sub_eq_add_neg, h2, h3, add_sub_add_left_eq_sub] at h1
      rw [dist_comm, dist_eq_norm, dist_comm x y, Real.dist_eq, abs_of_pos (by linarith)]
      exact h1
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact key x hx y hy hxy
    · simp [hxy]
    · rw [dist_comm, dist_comm x y]
      exact key y hy x hx hxy
  filter_upwards [ae_deriv h hT, ae_restrict_mem measurableSet_Ioo] with t ht hm
  have := ht.le_of_lipschitzOn (isOpen_Ioo.mem_nhds hm) hlip
  rwa [Real.coe_toNNReal _ hK] at this

variable [Countable ι]

private theorem lint_grad_fin {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (hl : ∀ k, 0 ≤ lam k) {T : ℝ}
    {φ φt lφ : ℝ → H} (h : Traj e lam T φ φt lφ) (hT : 0 < T) {K : ℝ}
    (hL : ∀ s ∈ Ioo 0 T, ∫ t in (0 : ℝ)..(T - s), -inner ℝ (lφ (t + s) + (-1 : ℝ) • lφ t)
      (φ (t + s) + (-1 : ℝ) • φ t) ≤ K * s ^ 2) (F : Finset ι) :
    ∫⁻ t in Ioo 0 T, ∑ k ∈ F, ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2) ≤
      ENNReal.ofReal K := by
  set f : ℝ → H := fun x => ∫ r in (0 : ℝ)..x, φt r with hf
  have hfφ : ∀ t ∈ Icc 0 T, f t = φ t - φ 0 := fun t ht => by rw [h.eq_add t ht]; abel
  have hfc : ContinuousOn f (Icc 0 T) :=
    (h.continuousOn.sub continuousOn_const).congr fun t ht => hfφ t ht
  set s : ℕ → ℝ := fun n => T / ((n : ℝ) + 2) with hs
  have hs1 : ∀ n, s n ∈ Ioo 0 T := fun n => by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [hs, div_lt_iff₀ (by positivity)]
    nlinarith
  have hs0 : Tendsto s atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hs0' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall fun n => (hs1 n).1.ne'⟩
  set G : ℕ → ℝ → ℝ≥0∞ := fun n t =>
    ∑ k ∈ F, ENNReal.ofReal (lam k * inner ℝ (e k) ((s n)⁻¹ • (f (t + s n) - f t)) ^ 2) with hG
  set g : ℕ → ℝ → ℝ≥0∞ := fun n => (Ioo 0 (T - s n)).indicator (G n) with hg
  have hmeas : ∀ n, AEMeasurable (g n) (volume.restrict (Ioo 0 T)) := by
    intro n
    refine ((aemeasurable_indicator_iff measurableSet_Ioo).2
      (ContinuousOn.aemeasurable ?_ measurableSet_Ioo)).restrict
    have c1 : ContinuousOn (fun t => f (t + s n)) (Ioo 0 (T - s n)) :=
      hfc.comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.1, (hs1 n).1], by linarith [ht.2]⟩
    have c2 : ContinuousOn f (Ioo 0 (T - s n)) :=
      hfc.mono fun t ht => ⟨ht.1.le, by linarith [ht.2, (hs1 n).1]⟩
    refine continuousOn_finsetSum _ fun k _ => ENNReal.continuous_ofReal.comp_continuousOn ?_
    exact continuousOn_const.mul
      ((continuousOn_const.inner (continuousOn_const.smul (c1.sub c2))).pow 2)
  have hbd : ∀ n, ∫⁻ t in Ioo 0 T, g n t ≤ ENNReal.ofReal K := by
    intro n
    have hn := hs1 n
    have hT' : 0 ≤ T - s n := by linarith [hn.2]
    have hD := (h.shift hl ⟨hn.1.le, hn.2⟩).add_smul
      (h.restrict (by linarith [hn.1] : T - s n ≤ T)) hl (-1)
    have hi := (int_inner hD.ly_memLp (memLp_of_cont hD.continuousOn)).neg.const_mul
      ((s n)⁻¹ ^ 2)
    have hen : ∀ᵐ t ∂(volume.restrict (Ioo 0 (T - s n))),
        -inner ℝ (lφ (t + s n) + (-1 : ℝ) • lφ t) (φ (t + s n) + (-1 : ℝ) • φ t) =
          energy e lam (φ (t + s n) + (-1 : ℝ) • φ t) := by
      filter_upwards [hD.lap] with t l1
      rw [l1.inner_eq hl, neg_neg]
    calc ∫⁻ t in Ioo 0 T, g n t ≤ ∫⁻ t, g n t := setLIntegral_le_lintegral _ _
      _ = ∫⁻ t in Ioo 0 (T - s n), G n t := lintegral_indicator measurableSet_Ioo _
      _ ≤ ∫⁻ t in Ioo 0 (T - s n), ENNReal.ofReal ((s n)⁻¹ ^ 2 *
          -inner ℝ (lφ (t + s n) + (-1 : ℝ) • lφ t) (φ (t + s n) + (-1 : ℝ) • φ t)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hen, hD.lap, ae_restrict_mem measurableSet_Ioo] with t e1 l1 ht
        rw [e1]
        simp only [hG]
        have h1 : f (t + s n) - f t = φ (t + s n) + (-1 : ℝ) • φ t := by
          rw [hfφ _ ⟨by linarith [ht.1, hn.1], by linarith [ht.2]⟩,
            hfφ _ ⟨ht.1.le, by linarith [ht.2, hn.1]⟩, neg_one_smul]
          abel
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hl k) (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h1]
        have h2 : ∀ k, lam k * inner ℝ (e k) ((s n)⁻¹ • (φ (t + s n) + (-1 : ℝ) • φ t)) ^ 2 =
            (s n)⁻¹ ^ 2 * (lam k * inner ℝ (e k) (φ (t + s n) + (-1 : ℝ) • φ t) ^ 2) := fun k => by
          rw [real_inner_smul_right]; ring
        simp only [h2]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (l1.finEn hl).sum_le_tsum F fun k _ => mul_nonneg (hl k) (sq_nonneg _)
      _ = ENNReal.ofReal (∫ t in Ioo 0 (T - s n), (s n)⁻¹ ^ 2 *
          -inner ℝ (lφ (t + s n) + (-1 : ℝ) • lφ t) (φ (t + s n) + (-1 : ℝ) • φ t)) := by
        refine (ofReal_integral_eq_lintegral_ofReal hi ?_).symm
        filter_upwards [hen] with t e1
        simp only [Pi.zero_apply, Pi.neg_apply]
        rw [e1]
        exact mul_nonneg (by positivity) (energy_nonneg hl _)
      _ ≤ ENNReal.ofReal K := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hL (s n) hn
        rw [intervalIntegral.integral_of_le hT', integral_Ioc_eq_integral_Ioo] at h1
        rw [integral_const_mul]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (s n)⁻¹ ^ 2)
        refine h2.trans (le_of_eq ?_)
        have := hn.1.ne'
        field_simp
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Tendsto (fun n => g n t) atTop
      (𝓝 (∑ k ∈ F, ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2))) := by
    filter_upwards [ae_deriv h hT, ae_restrict_mem measurableSet_Ioo] with t ht hm
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 ht).comp hs0'
    have h2 : Tendsto (fun n => G n t) atTop
        (𝓝 (∑ k ∈ F, ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2))) :=
      tendsto_finsetSum _ fun k _ => ENNReal.tendsto_ofReal
        (((tendsto_const_nhds.inner h1).pow 2).const_mul (lam k))
    refine h2.congr' ?_
    have h3 : ∀ᶠ n in atTop, s n < T - t := hs0.eventually_lt_const (by linarith [hm.2])
    filter_upwards [h3] with n hn
    exact (indicator_of_mem (⟨hm.1, by linarith⟩ : t ∈ Ioo 0 (T - s n)) (G n)).symm
  calc ∫⁻ t in Ioo 0 T, ∑ k ∈ F, ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2) =
      ∫⁻ t in Ioo 0 T, liminf (fun n => g n t) atTop :=
        lintegral_congr_ae (hlim.mono fun t ht => ht.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ t in Ioo 0 T, g n t) atTop := lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal K := by
        refine (liminf_le_liminf (Eventually.of_forall hbd)).trans ?_
        simp

private theorem lint_grad {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (hl : ∀ k, 0 ≤ lam k) {T : ℝ}
    {φ φt lφ : ℝ → H} (h : Traj e lam T φ φt lφ) (hT : 0 < T) {K : ℝ}
    (hL : ∀ s ∈ Ioo 0 T, ∫ t in (0 : ℝ)..(T - s), -inner ℝ (lφ (t + s) + (-1 : ℝ) • lφ t)
      (φ (t + s) + (-1 : ℝ) • φ t) ≤ K * s ^ 2) :
    ∫⁻ t in Ioo 0 T, ∑' k, ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2) ≤
      ENNReal.ofReal K := by
  have hm : ∀ k, AEMeasurable (fun t => ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2))
      (volume.restrict (Ioo 0 T)) := fun k =>
    (((aestronglyMeasurable_const.inner h.yt_memLp.aestronglyMeasurable).aemeasurable.pow_const
      2).const_mul (lam k)).ennreal_ofReal
  rw [lintegral_tsum hm, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← lintegral_finsetSum' _ fun k _ => hm k]
  exact lint_grad_fin hl h hT hL F

/-- Uniform bounds for the abstract system. -/
private theorem abstract_apriori {T α β χ A I : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β)
    (hχ : 0 < χ)
    (hA : 0 ≤ A) (hI : 0 ≤ I) : ∃ C, 0 ≤ C ∧
    ∀ {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} (_ : ∀ k, 0 ≤ lam k)
    {b c : H → H} {Φ : H → ℝ} {l₀ : H} {μ μt lμ φ φt lφ σ σt lσ : ℝ → H},
    Sys e lam T α β χ A I b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ →
      (∀ t ∈ Icc 0 T, ‖μ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖σ t‖ ≤ C) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖φt t‖ ≤ C ∧ ‖lφ t‖ ≤ C) ∧
        ∫⁻ t in Ioo 0 T, ∑' k, ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2) < ⊤ := by
  obtain ⟨C₁, hC₁, h1⟩ := stepA (H := H) (ι := ι) hT hα hβ hχ hA hI
  obtain ⟨C₂, hC₂, h2⟩ := stepBC (H := H) (ι := ι) hT hα hβ hχ hA hI hC₁
  obtain ⟨C₃, hC₃, h3⟩ := stepD1 (H := H) (ι := ι) (T := T) (α := α) hβ hχ hA hI hC₁
  obtain ⟨C₄, hC₄, h4⟩ := stepD2 (H := H) (ι := ι) (α := α) (I := I) hT hβ hχ hA hC₂
  refine ⟨C₁ + C₄ + (β * C₄ + (A + C₁ + χ * C₁)), by positivity, ?_⟩
  intro e lam hl b c Φ l₀ μ μt lμ φ φt lφ σ σt lσ h
  obtain ⟨p1, p2⟩ := h1 hl h
  obtain ⟨p3, p4⟩ := h2 hl h p1 p2
  have p5 := h4 hl h p3 p4 (h3 hl h p1)
  have r1 : 0 ≤ β * C₄ + (A + C₁ + χ * C₁) := by positivity
  refine ⟨fun t ht => ?_, ?_, (lint_grad hl h.trφ hT fun s hs => (p5 s hs).2).trans_lt
    ENNReal.ofReal_lt_top⟩
  · obtain ⟨q1, q2, q3⟩ := p1 t ht
    exact ⟨by linarith, by linarith, by linarith⟩
  · filter_upwards [ae_norm_yt_le h.trφ hT hC₄ fun s hs => (p5 s hs).1, h.lφ_le hβ hχ p1]
      with t q1 q2
    have := mul_le_mul_of_nonneg_left q1 hβ.le
    exact ⟨by linarith, by linarith⟩

end Domains.Biology.CancerGenomics.StrongSolution.AprioriAux

end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace Domains.Biology.CancerGenomics.StrongSolution

open AprioriAux

namespace AprioriAux

private theorem prol_le {S : SystemData} (hχ : 0 ≤ S.χ) {Cp K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ r, |S.P r| ≤ Cp) (r m s : ℝ) :
    |prol S K r m s| ≤ Cp * |s| + Cp * |m| + 2 * S.χ * Cp := by
  have h1 := cl_mem (zero_le_one' ℝ) r
  have h2 : |cl K s + S.χ * (1 - cl 1 r) - cl K m| ≤ |s| + S.χ * 2 + |m| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_cl_le hK s) ?_))
      (abs_cl_le hK m))
    rw [abs_mul, abs_of_nonneg hχ]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩) hχ
  have h3 : 0 ≤ Cp := (abs_nonneg _).trans (hP 0)
  rw [prol, abs_mul]
  refine (mul_le_mul (hP r) h2 (abs_nonneg _) h3).trans (le_of_eq ?_)
  ring

/-- An `L²` function dominated by `C|q| + C|m| + D` has the corresponding norm bound. -/
private theorem norm_le_of_dom {Ω : Set (E 3)} {o R m q : L2 Ω}
    (ho : ∀ᵐ x ∂(volume.restrict Ω), o x = 1) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ᵐ x ∂(volume.restrict Ω), |R x| ≤ C * |q x| + C * |m x| + D) :
    ‖R‖ ≤ (C + D * ‖o‖) * (1 + ‖m‖ + ‖q‖) := by
  have h1 : ‖R‖ ≤ ‖C • |q| + C • |m| + D • o‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, ho, Lp.coeFn_add (C • |q| + C • |m|) (D • o),
      Lp.coeFn_add (C • |q|) (C • |m|), Lp.coeFn_smul C |q|, Lp.coeFn_smul C |m|,
      Lp.coeFn_smul D o, Lp.coeFn_abs q, Lp.coeFn_abs m] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h3, Pi.add_apply, h4, Pi.add_apply, h5, h6, h7, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, h8, h9, h2, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    exact h1.trans (le_abs_self _)
  have h2 : ‖C • |q| + C • |m| + D • o‖ ≤ C * ‖q‖ + C * ‖m‖ + D * ‖o‖ := by
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_abs_eq_norm, norm_abs_eq_norm,
      Real.norm_of_nonneg hC, Real.norm_of_nonneg hD]
  have h3 : 0 ≤ D * ‖o‖ * (‖m‖ + ‖q‖) := by positivity
  linarith

private theorem neumann_of_ae {Ω : Set (E 3)} {f : E 3 → ℝ}
    (h : MathlibExt.Analysis.PDE.NeumannCylinder.MemNeumannH2 Ω f) {v : L2 Ω}
    (hv : v =ᵐ[volume.restrict Ω] f) : ∃ w : L2 Ω, IsNeumannLaplacian Ω v w := by
  obtain ⟨h1, Df, L, h2, h3, h4⟩ := h
  refine ⟨h3.toLp L, Lp.memLp v, Lp.memLp _, Df, fun i => ⟨(h2 i).1, fun ψ hψ => ?_⟩,
    fun ψ hψ hc => ?_⟩
  · rw [← (h2 i).2 ψ hψ]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx]
  · have h5 := h4 ψ ⟨hψ, hc, subset_univ _⟩
    have h6 : ∫ x in Ω, h3.toLp L x * ψ x = ∫ x in Ω, L x * ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [h3.coeFn_toLp] with x hx
      rw [hx]
    rw [h6, h5, neg_neg]

end AprioriAux

set_option maxHeartbeats 1000000 in
-- assembles the abstract system from the truncated one, with many `Lp` coercions
/-- **Uniform energy bounds for the truncated system.** The bounds do not depend on the truncation
parameters `ε` and `K` nor on the solution. -/
private theorem exists_apriori {S : SystemData} (hS : S.Assumptions) {u : Control}
    (hu : ∀ i, MemLp (Function.uncurry (u i)) ⊤ (spaceTimeMeasure S.Ω S.T)) {ι : Type*}
    [Countable ι] {e : HilbertBasis ι ℝ (L2 S.Ω)} {lam : ι → ℝ} (hN : NSpec S.Ω e lam) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε K, 0 < ε → ε ≤ ε₀ → 1 ≤ K →
      ∀ μ μt lμ φ φt lφ σ σt lσ, TruncSol S u e lam ε K μ μt lμ φ φt lφ σ σt lσ →
        (∀ t ∈ Icc 0 S.T, ‖μ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖σ t‖ ≤ C) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), ‖φt t‖ ≤ C ∧ ‖lφ t‖ ≤ C) ∧
        (∫⁻ t in Ioo 0 S.T, ∑' k, ENNReal.ofReal (lam k * inner ℝ (e k) (φt t) ^ 2) < ⊤) := by
  have hfin : IsFiniteMeasure (volume.restrict S.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.domain.isBounded.measure_lt_top⟩
  have hχ := hS.χ_pos
  -- constants of the data
  obtain ⟨o, ho⟩ := exists_one (Ω := S.Ω)
  obtain ⟨a, b', ha, hb', hab⟩ := hS.φ₀_separated
  set ρ : ℝ := max |a| |b'| ⊔ 0 with hρ
  obtain ⟨Cp, hCp⟩ := hS.P_bounded 0 (by norm_num)
  have hP : ∀ r, |S.P r| ≤ Cp := fun r => by simpa using hCp r
  have hCp0 : 0 ≤ Cp := (abs_nonneg _).trans (hP 0)
  obtain ⟨Ch, hCh0, hCh⟩ := ae_abs_le_of_memLp_top hS.h_memLp
  obtain ⟨Cu, hCu0, hCu⟩ := ae_abs_le_of_memLp_top (hu 0)
  obtain ⟨Cv, hCv0, hCv⟩ := ae_abs_le_of_memLp_top (hu 1)
  have hf2 : ContDiffOn ℝ 1 (deriv S.F₂) (Icc (-1) 1) := by
    have h1 : ContDiff ℝ (1 + 1) S.F₂ := hS.F₂_contDiff.of_le (by
      rw [one_add_one_eq_two]; norm_cast)
    exact (contDiff_succ_iff_deriv.1 h1).2.2.contDiffOn
  obtain ⟨⟨L₂, hL₂⟩, C₂, hC₂0, hC₂⟩ := clamp_lip zero_le_one hf2
  obtain ⟨c, hc, hcL⟩ := exists_nem (Ω := S.Ω) hL₂ hC₂
  obtain ⟨hF1, hF2, hF3⟩ := F₁_facts hS.F₁_singular
  by_cases hρ1 : 1 ≤ ρ
  · -- impossible: `S.Ω` has positive measure, so `-1 < a ≤ b' < 1`
    exfalso
    have hne : (volume.restrict S.Ω) ≠ 0 := by
      obtain ⟨r, hr1, hr2, -⟩ := hS.domain.exists_definingFunction
      have ho' : IsOpen S.Ω := hr2 ▸ isOpen_lt hr1.continuous continuous_const
      rw [Ne, Measure.restrict_eq_zero]
      exact (ho'.measure_pos _ hS.domain.isConnected.nonempty).ne'
    have : NeZero (volume.restrict S.Ω) := ⟨hne⟩
    obtain ⟨x, hx⟩ := hab.exists
    have h1 : a ≤ b' := hx.1.trans hx.2
    have h2 : |a| < 1 := abs_lt.2 ⟨ha, by linarith⟩
    have h3 : |b'| < 1 := abs_lt.2 ⟨by linarith, hb'⟩
    exact absurd hρ1 (not_le.2 (max_lt (max_lt h2 h3) one_pos))
  rw [not_le] at hρ1
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF1.continuousOn.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩ :
      Icc (-ρ) ρ ⊆ Ioo (-1) 1))
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨by linarith, hρ0⟩)
  -- initial data as elements of `L²(Ω)`
  set M₀ : L2 S.Ω := hS.μ₀_mem.1.1.toLp S.μ₀ with hM₀
  set Φ₀ : L2 S.Ω := hS.φ₀_neumann.1.toLp S.φ₀ with hΦ₀
  set N₀ : L2 S.Ω := hS.σ₀_mem.1.1.toLp S.σ₀ with hN₀
  obtain ⟨l₀, hl₀⟩ := neumann_of_ae hS.φ₀_neumann hS.φ₀_neumann.1.coeFn_toLp
  have hl₀' : IsLap e lam Φ₀ l₀ := (hN.lap_iff _ _).1 hl₀
  have hl := hN.lam_nonneg
  set V : ℝ := ∫ _ in S.Ω, (1 : ℝ) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => zero_le_one
  have en1 := energy_nonneg (e := e) hl M₀
  have en2 := energy_nonneg (e := e) hl Φ₀
  have en3 := energy_nonneg (e := e) hl N₀
  set I : ℝ := ‖M₀‖ + ‖Φ₀‖ + ‖N₀‖ + energy e lam M₀ + energy e lam Φ₀ + energy e lam N₀ +
    m * V + m * ‖o‖ + ‖l₀‖ with hI
  have hI0 : 0 ≤ I := by positivity
  set D : ℝ := 2 * S.χ * Cp + Ch * Cu + Cv with hD
  have hD0 : 0 ≤ D := by positivity
  set A : ℝ := (Cp + D * ‖o‖) + C₂ * ‖o‖ + L₂ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨C, hC0, hmain⟩ := abstract_apriori (H := L2 S.Ω) (ι := ι) hS.T_pos hS.α_pos hS.β_pos hχ
    hA0 hI0
  refine ⟨C, (1 - ρ) / 2, hC0, by linarith, by linarith, ?_⟩
  intro ε K hε hε₀ hK μ μt lμ φ φt lφ σ σt lσ h
  have hε1 : 0 ≤ 1 - ε := by linarith
  -- the Nemytskii operator of the truncated singular part
  have hbm : Monotone (bF S ε) := fun r s hrs => by
    have h1 := cl_mem hε1 r
    have h2 := cl_mem hε1 s
    exact hF2 ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩
      (cl_mono _ hrs)
  obtain ⟨⟨Lb, hLb⟩, Cb, hCb0, hCb⟩ := clamp_lip hε1 (hF1.mono
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩ : Icc (-(1 - ε)) (1 - ε) ⊆ Ioo (-1) 1))
  have hLb' : LipschitzWith Lb (bF S ε) := hLb
  have hb0 : bF S ε 0 = 0 := by rw [bF, cl_eq (by simpa using hε1), hF3]
  have hbρ : ∀ s, |s| ≤ ρ → |bF S ε s| ≤ m := fun s hs => by
    rw [bF, cl_eq (hs.trans (by linarith))]
    exact hm s (abs_le.1 hs)
  obtain ⟨b, hb, hbL⟩ := exists_nem (Ω := S.Ω) hLb' hCb
  obtain ⟨B1, B2, B3⟩ := prim_facts hLb' hbm hb0
  set B : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, bF S ε s with hB
  have hBi : ∀ v : L2 S.Ω, Integrable (fun x => B (v x)) (volume.restrict S.Ω) := fun v => by
    have hBc : Continuous B := intervalIntegral.continuous_primitive
      (fun _ _ => hLb'.continuous.intervalIntegrable _ _) 0
    refine (((Lp.memLp v).integrable (by norm_num)).norm.const_mul Cb).mono'
      (hBc.comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v x)
      (f := bF S ε) (C := Cb) fun s _ => hCb s
    simpa using this
  have hφ0 : φ 0 = Φ₀ := Lp.ext (h.iφ.trans hS.φ₀_neumann.1.coeFn_toLp.symm)
  have hμ0 : μ 0 = M₀ := Lp.ext (h.iμ.trans hS.μ₀_mem.1.1.coeFn_toLp.symm)
  have hσ0 : σ 0 = N₀ := Lp.ext (h.iσ.trans hS.σ₀_mem.1.1.coeFn_toLp.symm)
  have hφρ : ∀ᵐ x ∂(volume.restrict S.Ω), |φ 0 x| ≤ ρ := by
    filter_upwards [h.iφ, hab] with x h1 h2
    rw [h1]
    exact (abs_le_max_abs_abs h2.1 h2.2).trans (le_max_left _ _)
  have hhu : ∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), ∀ᵐ x ∂(volume.restrict S.Ω),
      |S.h t x * u 0 t x| ≤ Ch * Cu := by
    refine Measure.ae_ae_of_ae_prod (p := fun z => |S.h z.1 z.2 * u 0 z.1 z.2| ≤ Ch * Cu) ?_
    filter_upwards [hCh, hCu] with z h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hCh0
  have hu1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), ∀ᵐ x ∂(volume.restrict S.Ω),
      |u 1 t x| ≤ Cv := Measure.ae_ae_of_ae_prod (p := fun z => |u 1 z.1 z.2| ≤ Cv) hCv
  have hAle : ∀ v w : L2 S.Ω, (Cp + D * ‖o‖) * (1 + ‖v‖ + ‖w‖) ≤ A * (1 + ‖v‖ + ‖w‖) :=
    fun v w => by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ C₂ * ‖o‖ := by positivity
      have : (0 : ℝ) ≤ L₂ := L₂.2
      linarith
  have hsys : Sys e lam S.T S.α S.β S.χ A I b c (fun v => ∫ x in S.Ω, B (v x)) l₀
      μ μt lμ φ φt lφ σ σt lσ :=
    { trμ := h.trμ
      trφ := h.trφ
      trσ := h.trσ
      b_lip := ⟨Lb, hbL⟩
      b_mono := fun v w => by
        rw [inner_eq_integral]
        refine integral_nonneg_of_ae ?_
        filter_upwards [hb v, hb w, Lp.coeFn_sub (b v) (b w), Lp.coeFn_sub v w]
          with x h1 h2 h3 h4
        rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2, Pi.zero_apply]
        rcases le_total (v x) (w x) with h5 | h5
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hbm h5)) (sub_nonpos.2 h5)
        · exact mul_nonneg (sub_nonneg.2 (hbm h5)) (sub_nonneg.2 h5)
      b_lap := fun v w hvw => by
        rw [inner_eq_integral]
        refine le_trans (le_of_eq (integral_congr_ae ?_)) (hN.mono _ hbm ⟨Lb, hLb'⟩ v w hvw)
        filter_upwards [hb v] with x h1
        rw [h1]
      c_lip := fun v w => by
        have h1 := hcL.dist_le_mul v w
        rw [dist_eq_norm, dist_eq_norm] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have : 0 ≤ C₂ * ‖o‖ := by positivity
        have : 0 ≤ Cp + D * ‖o‖ := by positivity
        linarith
      c_bdd := fun v => by
        have h1 : ‖c v‖ ≤ C₂ * ‖o‖ := norm_le_of_one ho (by
          filter_upwards [hc v] with x hx
          rw [hx]
          exact hC₂ _)
        have : 0 ≤ Cp + D * ‖o‖ := by positivity
        have : (0 : ℝ) ≤ L₂ := L₂.2
        linarith
      Φ_nonneg := fun v => integral_nonneg fun x => B1 _
      Φ_chain := by
        refine ⟨Lb, fun v w => ?_⟩
        have i1 := integrable_mul (b v) (w - v)
        have i2 := integrable_mul (w - v) (w - v)
        have i3 : Integrable (fun x => B (w x) - B (v x)) (volume.restrict S.Ω) :=
          (hBi w).sub (hBi v)
        rw [inner_eq_integral, ← integral_sub (hBi w) (hBi v), ← integral_sub i3 i1,
          ← real_inner_self_eq_norm_sq,
          inner_eq_integral, ← integral_const_mul]
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (i2.const_mul (Lb : ℝ)) ?_
        filter_upwards [hb v, Lp.coeFn_sub w v] with x h1 h2
        rw [h2, Pi.sub_apply, h1, ← sq]
        exact B2 _ _
      eqφ := by
        filter_upwards [h.eqφ] with t ht
        refine Lp.ext ?_
        filter_upwards [ht, hb (φ t), hc (φ t), Lp.coeFn_add (S.β • φt t + b (φ t)) (c (φ t)),
          Lp.coeFn_add (S.β • φt t) (b (φ t)), Lp.coeFn_smul S.β (φt t),
          Lp.coeFn_add (lφ t + μ t) (S.χ • σ t), Lp.coeFn_add (lφ t) (μ t),
          Lp.coeFn_smul S.χ (σ t)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
        rw [h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, Pi.add_apply, h8, Pi.add_apply, h9, h2,
          h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        change _ + deriv S.F₂ (cl 1 (φ t x)) = _
        rw [cF] at h1
        linarith
      eqμ := by
        filter_upwards [h.eqμ, hhu] with t ht hh
        refine (norm_le_of_dom ho hCp0 hD0 ?_).trans (hAle _ _)
        filter_upwards [ht, hh, Lp.coeFn_sub (S.α • μt t + φt t) (lμ t),
          Lp.coeFn_add (S.α • μt t) (φt t), Lp.coeFn_smul S.α (μt t)] with x h1 h2 h3 h4 h5
        rw [h3, Pi.sub_apply, h4, Pi.add_apply, h5, Pi.smul_apply, smul_eq_mul, h1]
        have h6 := prol_le hχ.le (by linarith : 0 ≤ K) hP (φ t x) (μ t x) (σ t x)
        refine (abs_sub _ _).trans ?_
        rw [hD]
        linarith
      eqσ := by
        filter_upwards [h.eqσ, hu1] with t ht hh
        refine (norm_le_of_dom ho hCp0 hD0 ?_).trans (hAle _ _)
        filter_upwards [ht, hh, Lp.coeFn_add (σt t - lσ t) (S.χ • lφ t),
          Lp.coeFn_sub (σt t) (lσ t), Lp.coeFn_smul S.χ (lφ t)] with x h1 h2 h3 h4 h5
        rw [h3, Pi.add_apply, h4, Pi.sub_apply, h5, Pi.smul_apply, smul_eq_mul, h1]
        have h6 := prol_le hχ.le (by linarith : 0 ≤ K) hP (φ t x) (μ t x) (σ t x)
        have h7 : -S.χ * lφ t x - prol S K (φ t x) (μ t x) (σ t x) + u 1 t x + S.χ * lφ t x =
            u 1 t x - prol S K (φ t x) (μ t x) (σ t x) := by ring
        rw [h7]
        refine (abs_sub _ _).trans ?_
        have : 0 ≤ Ch * Cu := by positivity
        rw [hD]
        linarith
      iμ := by rw [hμ0]; have := mul_nonneg hm0 hV0; rw [hI]; linarith [norm_nonneg M₀,
        norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀, mul_nonneg hm0 (norm_nonneg o)]
      iφ := by rw [hφ0]; have := mul_nonneg hm0 hV0; rw [hI]; linarith [norm_nonneg M₀,
        norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀, mul_nonneg hm0 (norm_nonneg o)]
      iσ := by rw [hσ0]; have := mul_nonneg hm0 hV0; rw [hI]; linarith [norm_nonneg M₀,
        norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀, mul_nonneg hm0 (norm_nonneg o)]
      eμ := by rw [hμ0]; have := mul_nonneg hm0 hV0; rw [hI]; linarith [norm_nonneg M₀,
        norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀, mul_nonneg hm0 (norm_nonneg o)]
      eφ := by rw [hφ0]; have := mul_nonneg hm0 hV0; rw [hI]; linarith [norm_nonneg M₀,
        norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀, mul_nonneg hm0 (norm_nonneg o)]
      eσ := by rw [hσ0]; have := mul_nonneg hm0 hV0; rw [hI]; linarith [norm_nonneg M₀,
        norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀, mul_nonneg hm0 (norm_nonneg o)]
      iΦ := by
        have h1 : ∫ x in S.Ω, B (φ 0 x) ≤ ∫ _ in S.Ω, m := by
          refine integral_mono_ae (hBi _) (integrable_const _) ?_
          filter_upwards [hφρ] with x hx
          exact B3 _ _ _ hx hρ1.le hbρ
        have h2 : ∫ _ in S.Ω, m = m * V := by
          rw [hV, ← integral_const_mul]
          simp
        rw [h2] at h1
        refine h1.trans ?_
        rw [hI]
        linarith [norm_nonneg M₀, norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀,
          mul_nonneg hm0 (norm_nonneg o)]
      ib := by
        have h1 : ‖b (φ 0)‖ ≤ m * ‖o‖ := norm_le_of_one ho (by
          filter_upwards [hb (φ 0), hφρ] with x h1 h2
          rw [h1]
          exact hbρ _ h2)
        refine h1.trans ?_
        rw [hI]
        linarith [norm_nonneg M₀, norm_nonneg Φ₀, norm_nonneg N₀, norm_nonneg l₀,
          mul_nonneg hm0 hV0]
      il := by rw [hφ0]; exact hl₀'
      il₀ := by
        rw [hI]
        linarith [norm_nonneg M₀, norm_nonneg Φ₀, norm_nonneg N₀, mul_nonneg hm0 hV0,
          mul_nonneg hm0 (norm_nonneg o)] }
  exact hmain hl hsys

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.StrongSolution.SmoothAux

variable {Ω : Set (E 3)} {ι : Type*} {e : HilbertBasis ι ℝ (L2 Ω)} {lam : ι → ℝ} {T : ℝ}
  {y yt ly : ℝ → L2 Ω}

private theorem inner_L2 (f g : L2 Ω) : inner ℝ f g = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])

private theorem integrable_mul_L2 (f g : L2 Ω) :
    Integrable (fun x => f x * g x) (volume.restrict Ω) :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private theorem ae_Ioc {p : ℝ → Prop} (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), p s) {t : ℝ}
    (ht : t ≤ T) : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), p s := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t))]
  exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht) h

section Cut
variable [IsFiniteMeasure (volume.restrict Ω)]

private theorem pos_memLp (r : ℝ) (v : L2 Ω) :
    MemLp (fun x => max (v x - r) 0) 2 (volume.restrict Ω) :=
  ((Lp.memLp v).sub (memLp_const r)).pos_part

/-- The positive part `(v - r)⁺` in `L²(Ω)`. -/
private noncomputable def cut (r : ℝ) (v : L2 Ω) : L2 Ω := (pos_memLp r v).toLp _

private theorem cut_coe (r : ℝ) (v : L2 Ω) :
    cut r v =ᵐ[volume.restrict Ω] fun x => max (v x - r) 0 := MemLp.coeFn_toLp _

private theorem cut_lip (r : ℝ) : LipschitzWith 1 (cut (Ω := Ω) r) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (cut r v) (cut r w), Lp.coeFn_sub v w, cut_coe r v, cut_coe r w]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  congr 1
  ring

private theorem cut_real (r a b : ℝ) : |1 / 2 * (max (b - r) 0 * max (b - r) 0) -
    1 / 2 * (max (a - r) 0 * max (a - r) 0) - max (a - r) 0 * (b - a)| ≤
      1 / 2 * ((b - a) * (b - a)) := by
  rw [abs_le]
  rcases le_total (a - r) 0 with h1 | h1 <;> rcases le_total (b - r) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;> constructor <;> nlinarith

private theorem cut_chain (r : ℝ) (v w : L2 Ω) : |1 / 2 * ‖cut r w‖ ^ 2 - 1 / 2 * ‖cut r v‖ ^ 2 -
    inner ℝ (cut r v) (w - v)| ≤ 1 / 2 * ‖w - v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_L2]
  have i1 := (integrable_mul_L2 (cut r w) (cut r w)).const_mul (1 / 2)
  have i2 := (integrable_mul_L2 (cut r v) (cut r v)).const_mul (1 / 2)
  have i12 : Integrable (fun x => 1 / 2 * (cut r w x * cut r w x) -
      1 / 2 * (cut r v x * cut r v x)) (volume.restrict Ω) := i1.sub i2
  have i3 := integrable_mul_L2 (cut r v) (w - v)
  have i4 := (integrable_mul_L2 (w - v) (w - v)).const_mul (1 / 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2,
    ← integral_sub i12 i3, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le i4 ?_
  filter_upwards [Lp.coeFn_sub w v, cut_coe r v, cut_coe r w] with x h2 h3 h4
  rw [h2, h3, h4, Pi.sub_apply]
  exact cut_real r (v x) (w x)

/-- Comparison with constants. -/
private theorem comp (hN : NSpec Ω e lam) (h : Traj e lam T y yt ly) {c r : ℝ} (hc : 0 < c)
    (h0 : ∀ᵐ x ∂(volume.restrict Ω), y 0 x ≤ r)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω),
      r < y t x → c * yt t x - ly t x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), y t x ≤ r := by
  intro t ht
  have h1 := h.chain (Φ := fun v => 1 / 2 * ‖cut r v‖ ^ 2) (g := cut r) (L := 1 / 2)
    ⟨1, cut_lip r⟩ (cut_chain r) t ht
  have h2 : cut r (y 0) = 0 := by
    refine Lp.ext ?_
    filter_upwards [cut_coe r (y 0), h0, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x a b d
    rw [a, d, Pi.zero_apply, max_eq_right (by linarith)]
  have h3 : ∫ s in (0 : ℝ)..t, inner ℝ (cut r (y s)) (yt s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_Ioc heq ht.2, ae_Ioc h.lap ht.2] with s hs hl
    have hm := hN.mono (fun z => max (z - r) 0)
      (fun a b hab => max_le_max (by linarith) le_rfl)
      ⟨1, LipschitzWith.of_dist_le_mul fun a b => by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
        refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
        congr 1
        ring⟩ (y s) (ly s) hl
    have h4 : ∫ x in Ω, c * (cut r (y s) x * yt s x) ≤ ∫ x in Ω, max (y s x - r) 0 * ly s x := by
      refine integral_mono_ae ((integrable_mul_L2 _ _).const_mul c) ?_ ?_
      · exact (pos_memLp r (y s)).integrable_mul (Lp.memLp (ly s))
      · filter_upwards [hs, cut_coe r (y s)] with x h5 h6
        rw [h6]
        rcases le_or_gt (y s x) r with h7 | h7
        · simp [max_eq_right (show y s x - r ≤ 0 by linarith)]
        · have h8 := h5 h7
          have h9 : 0 ≤ max (y s x - r) 0 := le_max_right _ _
          nlinarith
    rw [integral_const_mul, ← inner_L2] at h4
    have h5 : c * inner ℝ (cut r (y s)) (yt s) ≤ 0 := h4.trans hm
    exact nonpos_of_mul_nonpos_right h5 hc
  have h4 : cut r (y t) = 0 := by
    have h5 : ‖cut r (y t)‖ ^ 2 ≤ 0 := by
      simp only [h2, norm_zero] at h1
      nlinarith
    have h6 := sq_nonneg ‖cut r (y t)‖
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 h6))
  have h5 := cut_coe r (y t)
  rw [h4] at h5
  filter_upwards [h5, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x h6 h7
  rw [h7, Pi.zero_apply] at h6
  have := le_max_left (y t x - r) 0
  linarith

omit [IsFiniteMeasure (volume.restrict Ω)] in
private theorem traj_neg (hl : ∀ k, 0 ≤ lam k) (h : Traj e lam T y yt ly) :
    Traj e lam T (fun t => -y t) (fun t => -yt t) (fun t => -ly t) := by
  have h1 := h.add_smul h hl (-2)
  have h2 (v : L2 Ω) : v + (-2 : ℝ) • v = -v := by module
  simpa only [h2] using h1

/-- Two-sided comparison with constants. -/
private theorem comp_abs (hN : NSpec Ω e lam) (h : Traj e lam T y yt ly) {c r : ℝ} (hc : 0 < c)
    (h0 : ∀ᵐ x ∂(volume.restrict Ω), |y 0 x| ≤ r)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω),
      (r < y t x → c * yt t x - ly t x ≤ 0) ∧ (y t x < -r → 0 ≤ c * yt t x - ly t x)) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), |y t x| ≤ r := by
  intro t ht
  have h1 := comp hN h hc (h0.mono fun x hx => (abs_le.1 hx).2)
    (heq.mono fun s hs => hs.mono fun x hx => hx.1) t ht
  have h2 := comp hN (traj_neg hN.lam_nonneg h) (r := r) hc (by
    filter_upwards [h0, Lp.coeFn_neg (y 0)] with x a b
    rw [b, Pi.neg_apply]
    linarith [(abs_le.1 a).1]) (by
    filter_upwards [heq] with s hs
    filter_upwards [hs, Lp.coeFn_neg (y s), Lp.coeFn_neg (yt s), Lp.coeFn_neg (ly s)]
      with x a b c d hr
    rw [b, Pi.neg_apply] at hr
    rw [c, d, Pi.neg_apply, Pi.neg_apply]
    linarith [a.2 (by linarith)]) t ht
  filter_upwards [h1, h2, Lp.coeFn_neg (y t)] with x a b c
  rw [c, Pi.neg_apply] at b
  exact abs_le.2 ⟨by linarith, a⟩

end Cut

end Domains.Biology.CancerGenomics.StrongSolution.SmoothAux

end

section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.StrongSolution.SmoothAux

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {z zt lz : ℝ → H}

/-- Variation of constants for a scalar function. -/
private theorem scalar_duhamel {q : ℝ → ℝ} {t κ : ℝ} (hq : IntervalIntegrable q volume 0 t) :
    ∫ s in (0 : ℝ)..t, q s = ∫ s in (0 : ℝ)..t, Real.exp (-(κ * (t - s))) *
      (q s + κ * ∫ r in (0 : ℝ)..s, q r) := by
  let P (s : ℝ) := ∫ r in (0 : ℝ)..s, q r
  have hP : AbsolutelyContinuousOnInterval P 0 t :=
    hq.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  let F (s : ℝ) := Real.exp (-(κ * (t - s)))
  have hFc : ContDiff ℝ 1 F := by fun_prop
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    hFc.contDiffOn.absolutelyContinuousOnInterval
  have h1 := hF.integral_deriv_mul_eq_sub hP
  have h2 : F t * P t - F 0 * P 0 = ∫ s in (0 : ℝ)..t, q s := by simp [F, P]
  rw [h2] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hq.ae_hasDerivAt_integral] with s hs hmem
  have h3 : deriv P s = q s := (hs (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).deriv
  have h4 : HasDerivAt F (F s * κ) s := by
    have h5 : HasDerivAt (fun s => -(κ * (t - s))) κ s := by
      have h6 : HasDerivAt (fun s => -(κ * (t - s))) (-(κ * (-1))) s :=
        (((hasDerivAt_id s).const_sub t).const_mul κ).neg
      rwa [mul_neg_one, neg_neg] at h6
    exact h5.exp
  rw [h3, h4.deriv]
  simp only [F, P]
  ring

private theorem coord_duhamel [CompleteSpace H] (h : Traj e lam T z zt lz) (h0 : z 0 = 0) (a : ℝ)
    (k : ι) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hae : ∀ {p : ℝ → Prop}, (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), p s) →
      ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), p s) :
    inner ℝ (e k) (z t) = ∫ s in (0 : ℝ)..t, Real.exp (-(a * lam k * (t - s))) *
      inner ℝ (e k) (zt s - a • lz s) := by
  have hi : IntegrableOn zt (Ioo 0 T) := h.yt_memLp.integrable (by norm_num)
  have hi' (s : ℝ) (hs : s ∈ Icc 0 T) : IntervalIntegrable zt volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1]
    exact hi.mono_set (Ioo_subset_Ioo_right hs.2)
  have hc (s : ℝ) (hs : s ∈ Icc 0 T) :
      inner ℝ (e k) (z s) = ∫ r in (0 : ℝ)..s, inner ℝ (e k) (zt r) := by
    rw [h.eq_add s hs, h0, zero_add]
    exact ((innerSL ℝ (e k)).intervalIntegral_comp_comm (hi' s hs)).symm
  have hq : IntervalIntegrable (fun s => inner ℝ (e k) (zt s)) volume 0 t := by
    have h1 := hi' t ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at h1 ⊢
    exact (innerSL ℝ (e k)).integrable_comp h1
  rw [hc t ht, scalar_duhamel (κ := a * lam k) hq, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  refine integral_congr_ae ?_
  filter_upwards [hae h.lap, ae_restrict_mem measurableSet_Ioc] with s hs hmem
  have h2 := hs k
  rw [← hc s ⟨hmem.1.le, hmem.2.trans ht.2⟩, inner_sub_right, inner_smul_right, h2]
  ring

/-- Spectral multiplier on finitely many modes. -/
private noncomputable def mul (e : HilbertBasis ι ℝ H) (F : Finset ι) (m : ι → ℝ)
    (v : H) : H :=
  ∑ k ∈ F, (m k * inner ℝ (e k) v) • e k

private theorem inner_mul (F : Finset ι) (m : ι → ℝ) (v : H) (j : ι) [Decidable (j ∈ F)] :
    inner ℝ (e j) (mul e F m v) = if j ∈ F then m j * inner ℝ (e j) v else 0 := by
  classical
  have h := (orthonormal_iff_ite.1 e.orthonormal)
  simp only [mul, inner_sum, inner_smul_right, h j]
  simp

private theorem norm_mul_le (F : Finset ι) {m : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : ∀ k, |m k| ≤ B)
    (v : H) : ‖mul e F m v‖ ≤ B * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : ‖mul e F m v‖ ^ 2 = ∑ k ∈ F, (m k * inner ℝ (e k) v) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mul, e.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [sq]
  have h2 := e.orthonormal.sum_inner_products_le v (s := F)
  rw [h1, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (sq_nonneg B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hm k)).1 (abs_le.1 (hm k)).2) (sq_nonneg _)

private theorem isLap_mul (F : Finset ι) (m : ι → ℝ) (v : H) :
    IsLap e lam (mul e F m v) (mul e F (fun k => -lam k * m k) v) := by
  classical
  intro j
  rw [inner_mul, inner_mul]
  split_ifs <;> ring

private theorem heat_bounds (hl : ∀ k, 0 ≤ lam k) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (F : Finset ι)
    (v : H) : ‖mul e F (fun k => Real.exp (-(a * lam k * τ))) v‖ ≤ ‖v‖ ∧
      ‖mul e F (fun k => -lam k * Real.exp (-(a * lam k * τ))) v‖ ≤ 1 / (a * τ) * ‖v‖ := by
  constructor
  · refine (norm_mul_le F zero_le_one (fun k => ?_) v).trans (one_mul _).le
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg (mul_nonneg ha.le (hl k)) hτ.le
    linarith
  · refine norm_mul_le F (by positivity) (fun k => ?_) v
    have h1 : 0 ≤ a * lam k * τ := mul_nonneg (mul_nonneg ha.le (hl k)) hτ.le
    have h2 : a * lam k * τ * Real.exp (-(a * lam k * τ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (a * lam k * τ)]
    rw [abs_mul, abs_neg, abs_of_nonneg (hl k), abs_of_pos (Real.exp_pos _),
      le_div_iff₀ (by positivity)]
    calc _ = a * lam k * τ * Real.exp (-(a * lam k * τ)) := by ring
      _ ≤ 1 := h2

/-- Duhamel's formula for finitely many modes, tested against `ψ`. -/
private theorem duhamel [CompleteSpace H] (h : Traj e lam T z zt lz) (h0 : z 0 = 0) (a : ℝ)
    (F : Finset ι) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hae : ∀ {p : ℝ → Prop}, (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), p s) →
      ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), p s) (ψ : H) :
    inner ℝ (∑ k ∈ F, inner ℝ (e k) (z t) • e k) ψ = ∫ s in (0 : ℝ)..t,
      inner ℝ (mul e F (fun k => Real.exp (-(a * lam k * (t - s)))) (zt s - a • lz s)) ψ := by
  have hg : MemLp (fun s => zt s - a • lz s) 2 (volume.restrict (Ioo 0 T)) :=
    h.yt_memLp.sub (h.ly_memLp.const_smul a)
  have hgi : IntervalIntegrable (fun s => zt s - a • lz s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    exact IntegrableOn.mono_set (hg.integrable (by norm_num)) (Ioo_subset_Ioo_right ht.2)
  simp only [mul, sum_inner, real_inner_smul_left]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [coord_duhamel h h0 a k ht hae, intervalIntegral.integral_mul_const]
  · intro k _
    refine IntervalIntegrable.mul_const ?_ _
    refine IntervalIntegrable.continuousOn_mul ?_ (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hgi ⊢
    exact (innerSL ℝ (e k)).integrable_comp hgi

end Abstract

end Domains.Biology.CancerGenomics.StrongSolution.SmoothAux

end

section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.StrongSolution.SmoothAux

variable {Ω : Set (E 3)} {ι : Type*} {e : HilbertBasis ι ℝ (L2 Ω)} {lam : ι → ℝ} {T : ℝ}

section
variable [IsFiniteMeasure (volume.restrict Ω)]

/-- A bound against `L¹` norms of test functions gives a pointwise bound. -/
private theorem le_of_pairing (w : L2 Ω) {B : ℝ}
    (h : ∀ ψ : L2 Ω, inner ℝ w ψ ≤ B * ∫ x in Ω, |ψ x|) :
    ∀ᵐ x ∂(volume.restrict Ω), w x ≤ B := by
  let A : Set (E 3) := {x | B < w x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (Lp.stronglyMeasurable w).measurable
  have hfin : volume.restrict Ω A ≠ ⊤ := measure_ne_top _ _
  let ψ : L2 Ω := indicatorConstLp 2 hA hfin (1 : ℝ)
  have h1 := h ψ
  have h2 : inner ℝ w ψ = ∫ x in A, w x ∂(volume.restrict Ω) := by
    rw [real_inner_comm]
    exact L2.inner_indicatorConstLp_one hA hfin w
  have h3 : ∫ x in Ω, |ψ x| = ∫ _x in A, (1 : ℝ) ∂(volume.restrict Ω) := by
    rw [← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hfin) (c := (1 : ℝ))]
      with x hx
    rw [hx]
    by_cases hxA : x ∈ A <;> simp [hxA]
  have hwi : IntegrableOn w A (volume.restrict Ω) :=
    ((Lp.memLp w).integrable (by norm_num)).integrableOn
  have hci : IntegrableOn (fun _ => B) A (volume.restrict Ω) := (integrable_const B).integrableOn
  rw [h2, h3, ← integral_const_mul, mul_one] at h1
  have h4 : ∫ x in A, (w x - B) ∂(volume.restrict Ω) ≤ 0 := by
    rw [integral_sub hwi hci]
    linarith
  have h5 : 0 ≤ᵐ[(volume.restrict Ω).restrict A] fun x => w x - B := by
    filter_upwards [ae_restrict_mem hA] with x hx
    exact sub_nonneg.2 (le_of_lt hx)
  have h6 := (integral_eq_zero_iff_of_nonneg_ae h5 (hwi.sub hci)).1
    (le_antisymm h4 (integral_nonneg_of_ae h5))
  rw [Filter.EventuallyEq, ae_restrict_iff' hA] at h6
  filter_upwards [h6] with x hx
  by_contra h7
  have h8 : w x - B = 0 := hx (not_le.1 h7)
  exact h7 (by linarith)

omit [IsFiniteMeasure (volume.restrict Ω)] in
private theorem heat_sup (hN : NSpec Ω e lam) (hΩ : MeasurableSet Ω) (hT : 0 < T) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc 0 T, ∀ (F : Finset ι) (v : L2 Ω), ∀ᵐ x ∂(volume.restrict Ω),
      |mul e F (fun k => Real.exp (-(a * lam k * τ))) v x| ≤
        C * (T / τ) ^ (3 / 4 : ℝ) * ‖v‖ := by
  obtain ⟨C, hC, hsup⟩ := hN.sup
  refine ⟨C * (2 + 1 / (a * T)), by positivity, fun τ hτ F v => ?_⟩
  obtain ⟨v', -, hv', hb⟩ := hsup _ _ (isLap_mul (e := e) (lam := lam) F
    (fun k => Real.exp (-(a * lam k * τ))) v)
  obtain ⟨b1, b2⟩ := heat_bounds (e := e) hN.lam_nonneg ha hτ.1 F v
  have hτ0 := hτ.1
  have hX : 1 ≤ T / τ := (one_le_div hτ.1).2 hτ.2
  have hX0 : 0 < T / τ := one_pos.trans_le hX
  have hR : 1 ≤ (T / τ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have r1 : ((T / τ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) = (T / τ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul hX0.le]; norm_num
  have r2 : ((T / τ) ^ (1 / 2 : ℝ)) ^ (-(1 / 2) : ℝ) = (T / τ) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_mul hX0.le]; norm_num
  have r3 : (T / τ) ^ (-(1 / 4) : ℝ) ≤ (T / τ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have r4 : (T / τ) ^ (-(1 / 4) : ℝ) * (1 / (a * τ)) = (T / τ) ^ (3 / 4 : ℝ) * (1 / (a * T)) := by
    have : (T / τ) ^ (3 / 4 : ℝ) = (T / τ) ^ (-(1 / 4) : ℝ) * (T / τ) := by
      conv_rhs => rw [← Real.rpow_one (T / τ), ← Real.rpow_mul hX0.le, one_mul,
        ← Real.rpow_add hX0]
      norm_num
    rw [this]
    field_simp
  filter_upwards [hv', ae_restrict_mem hΩ] with x hx hxΩ
  rw [hx]
  refine (hb _ hR x (subset_closure hxΩ)).trans ?_
  rw [r1, r2]
  have p1 : 0 ≤ (T / τ) ^ (3 / 4 : ℝ) := by positivity
  have p2 : 0 ≤ (T / τ) ^ (-(1 / 4) : ℝ) := by positivity
  calc _ ≤ C * ((T / τ) ^ (3 / 4 : ℝ) * ‖v‖ +
        ((T / τ) ^ (3 / 4 : ℝ) * ‖v‖ + (T / τ) ^ (-(1 / 4) : ℝ) * (1 / (a * τ) * ‖v‖))) := by
        rw [mul_add ((T / τ) ^ (-(1 / 4) : ℝ))]
        gcongr
    _ = C * ((T / τ) ^ (3 / 4 : ℝ) * ‖v‖ + ((T / τ) ^ (3 / 4 : ℝ) * ‖v‖ +
        ((T / τ) ^ (-(1 / 4) : ℝ) * (1 / (a * τ))) * ‖v‖)) := by ring
    _ = _ := by rw [r4]; ring

private theorem integral_sing {t : ℝ} (ht : t ∈ Icc 0 T) (hT : 0 < T) :
    IntervalIntegrable (fun s => (T / (t - s)) ^ (3 / 4 : ℝ)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, (T / (t - s)) ^ (3 / 4 : ℝ) ≤ 4 * T := by
  have h0 : ∀ s ∈ uIcc 0 t, (T / (t - s)) ^ (3 / 4 : ℝ) =
      T ^ (3 / 4 : ℝ) * (t - s) ^ (-(3 / 4) : ℝ) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have h1 : 0 ≤ t - s := by linarith [hs.2]
    rw [Real.div_rpow hT.le h1, Real.rpow_neg h1, div_eq_mul_inv]
  have hi : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(3 / 4) : ℝ)) volume 0 t := by
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(3 / 4) : ℝ)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using (h1.comp_sub_left t).symm
  constructor
  · exact (hi.const_mul _).congr fun s hs => (h0 s (uIoc_subset_uIcc hs)).symm
  · rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(3 / 4) : ℝ)),
      integral_rpow (Or.inl (by norm_num))]
    have h1 : (0 : ℝ) ^ (-(3 / 4) + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [sub_self, sub_zero, h1, sub_zero]
    have h2 : t ^ (-(3 / 4) + 1 : ℝ) ≤ T ^ (-(3 / 4) + 1 : ℝ) :=
      Real.rpow_le_rpow ht.1 ht.2 (by norm_num)
    have h3 : T ^ (3 / 4 : ℝ) * T ^ (-(3 / 4) + 1 : ℝ) = T := by
      rw [← Real.rpow_add hT]; norm_num
    have h4 : 0 ≤ T ^ (3 / 4 : ℝ) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    rw [h3] at h5
    have h6 : (-(3 / 4) + 1 : ℝ) = 1 / 4 := by norm_num
    rw [h6] at h5 ⊢
    linarith

private theorem zero_data_bound (hN : NSpec Ω e lam) (hΩ : MeasurableSet Ω) (hT : 0 < T) {a : ℝ}
    (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z zt lz : ℝ → L2 Ω), Traj e lam T z zt lz → z 0 = 0 →
      ∀ G, 0 ≤ G → (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖zt s - a • lz s‖ ≤ G) →
        ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), |z t x| ≤ C * G := by
  obtain ⟨C, hC, hh⟩ := heat_sup hN hΩ hT ha
  refine ⟨C * (4 * T), by positivity, fun z zt lz h h0 G hG hg t ht => ?_⟩
  obtain ⟨s1, s2⟩ := integral_sing ht hT
  have key (ψ : L2 Ω) : |inner ℝ (z t) ψ| ≤ C * (4 * T) * G * ∫ x in Ω, |ψ x| := by
    have hP : 0 ≤ ∫ x in Ω, |ψ x| := integral_nonneg fun x => abs_nonneg _
    have hF (F : Finset ι) : |inner ℝ (∑ k ∈ F, inner ℝ (e k) (z t) • e k) ψ| ≤
        C * (4 * T) * G * ∫ x in Ω, |ψ x| := by
      rw [duhamel h h0 a F ht (fun hp => ae_Ioc hp ht.2) ψ, ← Real.norm_eq_abs]
      have hb : IntervalIntegrable (fun s => (C * G * ∫ x in Ω, |ψ x|) *
          (T / (t - s)) ^ (3 / 4 : ℝ)) volume 0 t := s1.const_mul _
      refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hb).trans ?_
      · have h1 := ae_Ioc hg ht.2
        rw [ae_restrict_iff' measurableSet_Ioc] at h1
        have h2 : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [h1, h2] with s hs hne hmem
        have hτ : t - s ∈ Ioc 0 T :=
          ⟨sub_pos.2 (lt_of_le_of_ne hmem.2 hne), by linarith [hmem.1, ht.2]⟩
        have h3 := hh (t - s) hτ F (zt s - a • lz s)
        have h4 : 0 ≤ (T / (t - s)) ^ (3 / 4 : ℝ) :=
          Real.rpow_nonneg (div_nonneg hT.le hτ.1.le) _
        rw [inner_L2]
        have hi : Integrable (fun x => C * (T / (t - s)) ^ (3 / 4 : ℝ) * G * |ψ x|)
            (volume.restrict Ω) := ((Lp.memLp ψ).integrable (by norm_num)).abs.const_mul _
        refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
        · filter_upwards [h3] with x hx
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right (hx.trans ?_) (abs_nonneg _)
          gcongr
          exact hs hmem
        · rw [integral_const_mul]
          ring
      · rw [intervalIntegral.integral_const_mul]
        calc _ ≤ (C * G * ∫ x in Ω, |ψ x|) * (4 * T) := by gcongr
          _ = _ := by ring
    have hs : HasSum (fun k => inner ℝ (e k) (z t) • e k) (z t) := by
      simpa only [HilbertBasis.repr_apply_apply] using e.hasSum_repr (z t)
    have hlim : Tendsto (fun F : Finset ι => |inner ℝ (∑ k ∈ F, inner ℝ (e k) (z t) • e k) ψ|)
        atTop (𝓝 |inner ℝ (z t) ψ|) :=
      (Filter.Tendsto.inner (𝕜 := ℝ) hs tendsto_const_nhds).abs
    exact le_of_tendsto hlim (Eventually.of_forall hF)
  have h1 := le_of_pairing (z t) fun ψ => (le_abs_self _).trans (key ψ)
  have h2 := le_of_pairing (-z t) fun ψ => by
    rw [inner_neg_left]
    exact (neg_le_abs _).trans (key ψ)
  filter_upwards [h1, h2, Lp.coeFn_neg (z t)] with x h3 h4 h5
  rw [h5, Pi.neg_apply] at h4
  exact abs_le.2 ⟨by linarith, h3⟩

/-- Sup bound for solutions of the heat equation with bounded initial data and a right-hand side
bounded in `L²(Ω)`. -/
private theorem sup_bound [Countable ι] (hN : NSpec Ω e lam) (hΩ : MeasurableSet Ω) (hT : 0 < T)
    {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (y yt ly : ℝ → L2 Ω), Traj e lam T y yt ly →
      ∀ G m, 0 ≤ G → (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖yt s - a • ly s‖ ≤ G) →
        (∀ᵐ x ∂(volume.restrict Ω), |y 0 x| ≤ m) →
          ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), |y t x| ≤ m + C * G := by
  obtain ⟨C, hC, hz⟩ := zero_data_bound hN hΩ hT ha
  refine ⟨C, hC, fun y yt ly h G m hG hg hm t ht => ?_⟩
  obtain ⟨p, pt, lp, hp, hp0, hpe⟩ := exists_linear hN.lam_nonneg ha hT
    (f := fun _ => (0 : L2 Ω)) MemLp.zero h.finEn
  have h1 := comp_abs hN hp (c := 1 / a) (r := m) (by positivity) (by rwa [hp0]) (by
    filter_upwards [hpe] with s hs
    rw [add_zero] at hs
    filter_upwards [Lp.coeFn_smul a (lp s)] with x hx
    have h2 : 1 / a * pt s x - lp s x = 0 := by
      rw [hs, hx, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [h2]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩) t ht
  have h2 := hz _ _ _ (h.add_smul hp hN.lam_nonneg (-1)) (by rw [hp0]; module) G hG (by
    filter_upwards [hg, hpe] with s h3 h4
    have h5 : yt s + (-1 : ℝ) • pt s - a • (ly s + (-1 : ℝ) • lp s) = yt s - a • ly s := by
      rw [h4]
      module
    rwa [h5]) t ht
  filter_upwards [h1, h2, Lp.coeFn_add (y t) ((-1 : ℝ) • p t), Lp.coeFn_smul (-1 : ℝ) (p t)]
    with x h3 h4 h5 h6
  rw [h5, Pi.add_apply, h6, Pi.smul_apply, smul_eq_mul] at h4
  rw [abs_le] at *
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end

end Domains.Biology.CancerGenomics.StrongSolution.SmoothAux

end

section

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.StrongSolution

namespace SmoothAux

private theorem exists_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : MemLp f ⊤ μ) : ∃ B, 0 ≤ B ∧ ∀ᵐ x ∂μ, |f x| ≤ B := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h1 := h.eLpNorm_ne_top
  rw [eLpNorm_exponent_top h.aestronglyMeasurable] at h1 ⊢
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with x hx
  have h2 := ENNReal.toReal_mono h1 hx
  simpa using h2

private theorem norm_le_of_ae {Ω : Set (E 3)} [IsFiniteMeasure (volume.restrict Ω)] : ∃ N
    : ℝ, 0 ≤ N ∧
    ∀ (v a b c : L2 Ω) (A : ℝ), 0 ≤ A →
      (∀ᵐ x ∂(volume.restrict Ω), |v x| ≤ A * (|a x| + |b x| + |c x| + 1)) →
        ‖v‖ ≤ A * (‖a‖ + ‖b‖ + ‖c‖ + N) := by
  let o : L2 Ω := (memLp_const (1 : ℝ)).toLp _
  refine ⟨‖o‖, norm_nonneg _, fun v a b c A hA h => ?_⟩
  have h1 : ‖v‖ ≤ ‖A • (|a| + |b| + |c| + o)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_smul A (|a| + |b| + |c| + o), Lp.coeFn_add (|a| + |b| + |c|) o,
      Lp.coeFn_add (|a| + |b|) |c|, Lp.coeFn_add |a| |b|, Lp.coeFn_abs a, Lp.coeFn_abs b,
      Lp.coeFn_abs c, MemLp.coeFn_toLp (memLp_const (1 : ℝ) (μ := volume.restrict Ω) (p := 2))]
      with x h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.add_apply, h5, h6, h7, h8,
      smul_eq_mul, Real.norm_eq_abs]
    exact h0.trans (le_abs_self _)
  refine h1.trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans ?_) (norm_abs_eq_norm c).le)) _)
  rw [norm_abs_eq_norm, norm_abs_eq_norm]

private theorem abs_cl_le {K : ℝ} (hK : 0 ≤ K) (r : ℝ) : |cl K r| ≤ |r| := by
  unfold cl
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, abs_le]
    exact ⟨(neg_nonpos.2 h).trans ((le_min hK h).trans (le_max_right _ _)),
      max_le (by linarith) (min_le_right _ _)⟩
  · rw [abs_of_nonpos h, abs_le, neg_neg, min_eq_right (h.trans hK)]
    exact ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩

private theorem cl_mem {K : ℝ} (hK : 0 ≤ K) (r : ℝ) : cl K r ∈ Icc (-K) K :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_prol_le {S : SystemData} {Cp K : ℝ} (hK : 0 ≤ K) (hP : ∀ r, |S.P r| ≤ Cp)
    (hχ : 0 < S.χ) (r m s : ℝ) : |prol S K r m s| ≤ Cp * (|m| + |s| + 2 * S.χ) := by
  have h1 := cl_mem zero_le_one r
  have hCp : 0 ≤ Cp := (abs_nonneg _).trans (hP 0)
  have h2 : |S.χ * (1 - cl 1 r)| ≤ 2 * S.χ := by
    rw [abs_mul, abs_of_pos hχ, abs_of_nonneg (by linarith [h1.2])]
    nlinarith [h1.1]
  rw [prol, abs_mul]
  refine mul_le_mul (hP r) ?_ (abs_nonneg _) hCp
  calc _ ≤ |cl K s| + |S.χ * (1 - cl 1 r)| + |cl K m| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith [abs_cl_le hK s, abs_cl_le hK m]

private theorem exists_barrier {F : ℝ → ℝ} (hF : IsSingularPotential F) (Λ a b : ℝ) (ha : -1 < a)
    (hb : b < 1) : ∃ r, 0 < r ∧ r < 1 ∧ -r ≤ a ∧ b ≤ r ∧ (∀ s, r < s → s < 1 → Λ ≤ deriv F s) ∧
      ∀ s, -1 < s → s < -r → deriv F s ≤ -Λ := by
  obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (tendsto_atTop.1 hF.tendsto_deriv_right Λ)
  obtain ⟨w, hw, hw'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (tendsto_atBot.1 hF.tendsto_deriv_left (-Λ))
  have hl1 : l < 1 := hl
  have hw1 : -1 < w := hw
  obtain ⟨r, h1, h2⟩ := exists_between (show max (max l (-w)) (max (max (-a) b) 0) < 1 by
    simp only [max_lt_iff]
    exact ⟨⟨hl1, by linarith⟩, ⟨by linarith, hb⟩, one_pos⟩)
  simp only [max_lt_iff] at h1
  obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h1
  exact ⟨r, h7, h2, by linarith, h6.le, fun s hs hs1 => hl' ⟨h3.trans hs, hs1⟩,
    fun s hs hs1 => hw' ⟨hs, by linarith⟩⟩

private theorem lt_cl {a r s : ℝ} (h1 : r < a) (h2 : r < s) : r < cl a s :=
  (lt_min h1 h2).trans_le (le_max_right _ _)

private theorem cl_lt {a r s : ℝ} (h1 : r < a) (h2 : s < -r) : cl a s < -r := by
  refine max_lt (by linarith) ?_
  exact (min_le_right _ _).trans_lt h2

end SmoothAux

open SmoothAux

/-- Uniform bounds and separation for solutions of the truncated system. -/
private theorem exists_separation {S : SystemData} (hS : S.Assumptions) {u : Control}
    (hu : ∀ i, MemLp (Function.uncurry (u i)) ⊤ (spaceTimeMeasure S.Ω S.T)) {ι : Type*}
    [Countable ι] {e : HilbertBasis ι ℝ (L2 S.Ω)} {lam : ι → ℝ} (hN : NSpec S.Ω e lam) :
    ∃ M ε₁ r : ℝ, 0 ≤ M ∧ 0 < ε₁ ∧ ε₁ < 1 ∧ 0 < r ∧ r < 1 - ε₁ ∧ ∀ ε K, 0 < ε → ε ≤ ε₁ →
      1 ≤ K → ∀ μ μt lμ φ φt lφ σ σt lσ, TruncSol S u e lam ε K μ μt lμ φ φt lφ σ σt lσ →
        ∀ t ∈ Icc 0 S.T, ∀ᵐ x ∂(volume.restrict S.Ω),
          |μ t x| ≤ M ∧ |σ t x| ≤ M ∧ |φ t x| ≤ r := by
  have hΩ : MeasurableSet S.Ω := by
    obtain ⟨ρ, hρ, hΩ, -⟩ := hS.domain.exists_definingFunction
    rw [hΩ]
    exact (isOpen_lt hρ.continuous continuous_const).measurableSet
  have : IsFiniteMeasure (volume.restrict S.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.domain.isBounded.measure_lt_top⟩
  have hα := hS.α_pos
  have hβ := hS.β_pos
  have hχ := hS.χ_pos
  obtain ⟨C, ε₀, hC, hε₀, hε₀1, hap⟩ := exists_apriori hS hu hN
  obtain ⟨B0, hB0, hu0⟩ := exists_bound (hu 0)
  obtain ⟨B1, hB1, hu1⟩ := exists_bound (hu 1)
  obtain ⟨Bh, hBh, hh⟩ := exists_bound hS.h_memLp
  obtain ⟨m1, hm1, hμ0⟩ := exists_bound hS.μ₀_mem.2
  obtain ⟨m2, hm2, hσ0⟩ := exists_bound hS.σ₀_mem.2
  replace hu0 := Measure.ae_ae_of_ae_prod hu0
  replace hu1 := Measure.ae_ae_of_ae_prod hu1
  replace hh := Measure.ae_ae_of_ae_prod hh
  obtain ⟨Cp, hP⟩ := hS.P_bounded 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hP
  have hCp : 0 ≤ Cp := (abs_nonneg _).trans (hP 0)
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hS.F₂_contDiff.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨N, hN0, hnorm⟩ := norm_le_of_ae (Ω := S.Ω)
  obtain ⟨D1, hD1, hs1⟩ := SmoothAux.sup_bound hN hΩ hS.T_pos (a := 1 / S.α) (by positivity)
  obtain ⟨D2, hD2, hs2⟩ := SmoothAux.sup_bound hN hΩ hS.T_pos (a := 1) one_pos
  let A1 : ℝ := 1 / S.α * (Cp * (1 + 2 * S.χ) + Bh * B0 + 1)
  let A2 : ℝ := S.χ + Cp * (1 + 2 * S.χ) + B1
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  let G1 : ℝ := A1 * (C + C + C + N)
  let G2 : ℝ := A2 * (C + C + C + N)
  have hG1 : 0 ≤ G1 := by positivity
  have hG2 : 0 ≤ G2 := by positivity
  let M : ℝ := max (m1 + D1 * G1) (m2 + D2 * G2)
  have hM : 0 ≤ M := le_max_of_le_left (by positivity)
  obtain ⟨a, b, ha, hb, hab⟩ := hS.φ₀_separated
  obtain ⟨r, hr0, hr1, hra, hrb, hbar1, hbar2⟩ :=
    exists_barrier hS.F₁_singular (M + S.χ * M + C2) a b ha hb
  refine ⟨M, min ε₀ ((1 - r) / 2), r, hM, lt_min hε₀ (by linarith), min_lt_of_left_lt hε₀1, hr0,
    by linarith [min_le_right ε₀ ((1 - r) / 2)], ?_⟩
  intro ε K hε hεl hK μ μt lμ φ φt lφ σ σt lσ h t ht
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨hb1, hb2, -⟩ := hap ε K hε (hεl.trans (min_le_left _ _)) hK _ _ _ _ _ _ _ _ _ h
  have hrε : r < 1 - ε := by linarith [hεl.trans (min_le_right ε₀ ((1 - r) / 2))]
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioo 0 S.T)), s ∈ Icc 0 S.T :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => Ioo_subset_Icc_self hs
  have bμ : ∀ s ∈ Icc 0 S.T, ∀ᵐ x ∂(volume.restrict S.Ω), |μ s x| ≤ M := by
    intro s hs
    refine (hs1 μ μt lμ h.trμ G1 m1 hG1 ?_ ?_ s hs).mono fun x hx => hx.trans (le_max_left _ _)
    · filter_upwards [h.eqμ, hu0, hh, hmem, hb2] with q h1 h2 h3 h4 h5
      obtain ⟨n1, n2, n3⟩ := hb1 q h4
      refine (hnorm _ (φt q) (μ q) (σ q) A1 hA1 ?_).trans ?_
      · filter_upwards [h1, h2, h3, Lp.coeFn_sub (μt q) ((1 / S.α) • lμ q),
          Lp.coeFn_smul (1 / S.α) (lμ q)] with x k1 k2 k3 k4 k5
        rw [k4, Pi.sub_apply, k5, Pi.smul_apply, smul_eq_mul]
        have k6 : μt q x - 1 / S.α * lμ q x = 1 / S.α *
            (prol S K (φ q x) (μ q x) (σ q x) - S.h q x * u 0 q x - φt q x) := by
          rw [← k1]
          field_simp
          ring
        have k7 := abs_prol_le hK0 hP hχ (φ q x) (μ q x) (σ q x)
        have k8 : |S.h q x * u 0 q x| ≤ Bh * B0 := by
          rw [abs_mul]
          exact mul_le_mul k3 k2 (abs_nonneg _) hBh
        rw [k6, abs_mul, abs_of_pos (by positivity : 0 < 1 / S.α), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have k9 : |prol S K (φ q x) (μ q x) (σ q x) - S.h q x * u 0 q x - φt q x| ≤
            Cp * (|μ q x| + |σ q x| + 2 * S.χ) + Bh * B0 + |φt q x| :=
          (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add k7 k8)) _)
        refine k9.trans ?_
        have t1 := abs_nonneg (μ q x)
        have t2 := abs_nonneg (σ q x)
        have t3 := abs_nonneg (φt q x)
        have t4 : 0 ≤ Bh * B0 := by positivity
        have t5 : 0 ≤ Cp * S.χ := by positivity
        have e1 : (Cp * (1 + 2 * S.χ) + Bh * B0 + 1) * (|φt q x| + |μ q x| + |σ q x| + 1) =
            Cp * (|μ q x| + |σ q x| + 2 * S.χ) + Bh * B0 + |φt q x| +
            (Cp * (|φt q x| + 1) + 2 * (Cp * S.χ) * (|φt q x| + |μ q x| + |σ q x|) +
              Bh * B0 * (|φt q x| + |μ q x| + |σ q x|) + (|μ q x| + |σ q x| + 1)) := by ring
        rw [e1]
        have : 0 ≤ Cp * (|φt q x| + 1) + 2 * (Cp * S.χ) * (|φt q x| + |μ q x| + |σ q x|) +
              Bh * B0 * (|φt q x| + |μ q x| + |σ q x|) + (|μ q x| + |σ q x| + 1) := by positivity
        linarith
      · refine mul_le_mul_of_nonneg_left ?_ hA1
        linarith [h5.1]
    · filter_upwards [h.iμ, hμ0] with x k1 k2
      rwa [k1]
  have bσ : ∀ s ∈ Icc 0 S.T, ∀ᵐ x ∂(volume.restrict S.Ω), |σ s x| ≤ M := by
    intro s hs
    refine (hs2 σ σt lσ h.trσ G2 m2 hG2 ?_ ?_ s hs).mono fun x hx => hx.trans (le_max_right _ _)
    · filter_upwards [h.eqσ, hu1, hmem, hb2] with q h1 h2 h4 h5
      obtain ⟨n1, n2, n3⟩ := hb1 q h4
      refine (hnorm _ (lφ q) (μ q) (σ q) A2 hA2 ?_).trans ?_
      · rw [one_smul]
        filter_upwards [h1, h2, Lp.coeFn_sub (σt q) (lσ q)] with x k1 k2 k4
        rw [k4, Pi.sub_apply, k1]
        have k7 := abs_prol_le hK0 hP hχ (φ q x) (μ q x) (σ q x)
        have k8 : |-S.χ * lφ q x| = S.χ * |lφ q x| := by
          rw [abs_mul, abs_neg, abs_of_pos hχ]
        have k9 : |-S.χ * lφ q x - prol S K (φ q x) (μ q x) (σ q x) + u 1 q x| ≤
            S.χ * |lφ q x| + Cp * (|μ q x| + |σ q x| + 2 * S.χ) + B1 :=
          (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add k8.le k7)) k2)
        refine k9.trans ?_
        have t1 := abs_nonneg (μ q x)
        have t2 := abs_nonneg (σ q x)
        have t3 := abs_nonneg (lφ q x)
        have t5 : 0 ≤ Cp * S.χ := by positivity
        have e1 : (S.χ + Cp * (1 + 2 * S.χ) + B1) * (|lφ q x| + |μ q x| + |σ q x| + 1) =
            S.χ * |lφ q x| + Cp * (|μ q x| + |σ q x| + 2 * S.χ) + B1 +
            (S.χ * (|μ q x| + |σ q x| + 1) + Cp * (|lφ q x| + 1) +
              2 * (Cp * S.χ) * (|lφ q x| + |μ q x| + |σ q x|) +
              B1 * (|lφ q x| + |μ q x| + |σ q x|)) := by ring
        rw [e1]
        have : 0 ≤ S.χ * (|μ q x| + |σ q x| + 1) + Cp * (|lφ q x| + 1) +
              2 * (Cp * S.χ) * (|lφ q x| + |μ q x| + |σ q x|) +
              B1 * (|lφ q x| + |μ q x| + |σ q x|) := by positivity
        linarith
      · refine mul_le_mul_of_nonneg_left ?_ hA2
        linarith [h5.2]
    · filter_upwards [h.iσ, hσ0] with x k1 k2
      rwa [k1]
  have bφ := comp_abs hN h.trφ (c := S.β) (r := r) hβ (by
    filter_upwards [h.iφ, hab] with x k1 k2
    rw [k1]
    exact abs_le.2 ⟨hra.trans k2.1, k2.2.trans hrb⟩) (by
    filter_upwards [h.eqφ, hmem] with q h1 h4
    filter_upwards [h1, bμ q h4, bσ q h4] with x k1 k2 k3
    have k4 : |cF S (φ q x)| ≤ C2 := hC2 _ (cl_mem zero_le_one _)
    rw [abs_le] at k2 k3 k4
    have k5 : S.χ * σ q x ≤ S.χ * M := mul_le_mul_of_nonneg_left k3.2 hχ.le
    have k6 : S.χ * (-M) ≤ S.χ * σ q x := mul_le_mul_of_nonneg_left k3.1 hχ.le
    have k7 := cl_mem (K := 1 - ε) (by linarith) (φ q x)
    constructor
    · intro hr
      have k8 := hbar1 (cl (1 - ε) (φ q x)) (lt_cl hrε hr) (by linarith [k7.2])
      have k9 : bF S ε (φ q x) = deriv S.F₁ (cl (1 - ε) (φ q x)) := rfl
      linarith [k2.2, k4.1]
    · intro hr
      have k8 := hbar2 (cl (1 - ε) (φ q x)) (by linarith [k7.1])
        (cl_lt hrε hr)
      have k9 : bF S ε (φ q x) = deriv S.F₁ (cl (1 - ε) (φ q x)) := rfl
      linarith [k2.1, k4.2]) t ht
  filter_upwards [bμ t ht, bσ t ht, bφ] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

namespace Domains.Biology.CancerGenomics.StrongSolution.FinalAux

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} {e : HilbertBasis ι ℝ H} {lam : ι → ℝ}

omit [CompleteSpace H] in
/-- An element whose weighted coordinates are square summable has a Laplacian. -/
private theorem exists_lap {v : H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ F : Finset ι, ∑ k ∈ F, (lam k * inner ℝ (e k) v) ^ 2 ≤ C ^ 2) :
    ∃ w : H, IsLap e lam v w ∧ ‖w‖ ≤ C := by
  have hs : Summable fun k => (lam k * inner ℝ (e k) v) ^ 2 :=
    summable_of_sum_le (fun k => sq_nonneg _) h
  have hm : Memℓp (fun k => -lam k * inner ℝ (e k) v) 2 := by
    refine memℓp_gen ?_
    have h1 : (fun k => ‖-lam k * inner ℝ (e k) v‖ ^ (2 : ℝ≥0∞).toReal) =
        fun k => (lam k * inner ℝ (e k) v) ^ 2 := by
      funext k
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      ring
    rw [h1]
    exact hs
  let f : lp (fun _ : ι => ℝ) 2 := ⟨_, hm⟩
  refine ⟨e.repr.symm f, fun k => ?_, ?_⟩
  · rw [← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  · rw [LinearIsometryEquiv.norm_map]
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
    have h2 : ‖f‖ ^ 2 = ∑' k, (lam k * inner ℝ (e k) v) ^ 2 := by
      have h3 : ‖f‖ ^ (2 : ℝ) = ∑' k, ‖f k‖ ^ (2 : ℝ) := by simpa using h1
      rw [Real.rpow_two] at h3
      rw [h3]
      refine tsum_congr fun k => ?_
      change ‖-lam k * inner ℝ (e k) v‖ ^ (2 : ℝ) = _
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      ring
    have h4 : ‖f‖ ^ 2 ≤ C ^ 2 := by
      rw [h2]
      exact hs.tsum_le_of_sum_le h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hC two_ne_zero).1 h4

omit [CompleteSpace H] in
/-- The Laplacian bound holds at every time. -/
private theorem exists_lap_all {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {y yt ly : ℝ → H}
    (h : Traj e lam T y yt ly)
    (hb : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖ly t‖ ≤ C) :
    ∀ t ∈ Icc 0 T, ∃ w : H, IsLap e lam (y t) w ∧ ‖w‖ ≤ C := by
  intro t ht
  refine exists_lap hC fun F => ?_
  have hc := h.continuousOn
  have hg : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      ∑ k ∈ F, (lam k * inner ℝ (e k) (y s)) ^ 2 ≤ C ^ 2 := by
    filter_upwards [hb, h.lap] with s h1 h2
    have h3 : ∑ k ∈ F, (lam k * inner ℝ (e k) (y s)) ^ 2 =
        ∑ k ∈ F, ‖inner ℝ (e k) (ly s)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, Real.norm_eq_abs, sq_abs]
      ring
    rw [h3]
    exact (e.orthonormal.sum_inner_products_le (ly s)).trans
      (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  let f (s : ℝ) : ℝ := ∑ k ∈ F, (lam k * inner ℝ (e k) (y s)) ^ 2
  have hf : ContinuousOn f (Icc 0 T) := continuousOn_finsetSum _ fun k _ =>
    (continuousOn_const.mul (continuousOn_const.inner hc)).pow 2
  have h5 : EqOn f (fun s => min (f s) (C ^ 2)) (Ioo 0 T) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
      ((hf.mono Ioo_subset_Icc_self).inf continuousOn_const)
    filter_upwards [hg] with s hs using (min_eq_left hs).symm
  have h6 := h5.of_subset_closure hf (hf.inf continuousOn_const) Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne]) ht
  have h7 : f t = min (f t) (C ^ 2) := h6
  change f t ≤ C ^ 2
  rw [h7]
  exact min_le_right _ _
end

/-- A trajectory with bounded Laplacian has a representative continuous on `[0, T] × Ω̄`. -/
private theorem exists_continuous {Ω : Set (E 3)} (ho : IsOpen Ω) {ι : Type*}
    {e : HilbertBasis ι ℝ (L2 Ω)} {lam : ι → ℝ} (hN : NSpec Ω e lam) {T C r : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hr : 0 ≤ r) {y yt ly : ℝ → L2 Ω} (h : Traj e lam T y yt ly)
    (hb : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖ly t‖ ≤ C)
    (hyr : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), |y t x| ≤ r) :
    ∃ y' : ℝ → E 3 → ℝ, ContinuousOn (Function.uncurry y') (Icc 0 T ×ˢ closure Ω) ∧
      (∀ t ∈ Icc 0 T, y' t =ᵐ[volume.restrict Ω] y t) ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |y' t x| ≤ r := by
  classical
  obtain ⟨Cs, hCs, hsup⟩ := hN.sup
  choose! w hw hwC using exists_lap_all hT hC h hb
  choose! y' hy'c hy'e hy'b using fun t (ht : t ∈ Icc 0 T) => hsup (y t) (w t) (hw t ht)
  have eqOn {f g : E 3 → ℝ} (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
      (hfg : f =ᵐ[volume.restrict Ω] g) : EqOn f g (closure Ω) :=
    (Measure.eqOn_open_of_ae_eq hfg ho (hf.mono subset_closure)
      (hg.mono subset_closure)).of_subset_closure hf hg subset_closure subset_rfl
  have hdiff : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ R : ℝ, 1 ≤ R → ∀ x ∈ closure Ω,
      |y' t x - y' s x| ≤ Cs * (R ^ (3 / 2 : ℝ) * ‖y t - y s‖ +
        R ^ (-(1 / 2) : ℝ) * (‖y t - y s‖ + 2 * C)) := by
    intro t ht s hs R hR x hx
    have hl : IsLap e lam (y t - y s) (w t - w s) := fun k => by
      rw [inner_sub_right, inner_sub_right, hw t ht k, hw s hs k]
      ring
    obtain ⟨d, hd, hde, hdb⟩ := hsup _ _ hl
    have h1 : EqOn (fun x => y' t x - y' s x) d (closure Ω) := by
      refine eqOn ((hy'c t ht).sub (hy'c s hs)) hd ?_
      filter_upwards [hy'e t ht, hy'e s hs, hde, Lp.coeFn_sub (y t) (y s)] with x h1 h2 h3 h4
      rw [← h1, ← h2, ← h3, h4]
      rfl
    have h2 := h1 hx
    simp only at h2
    rw [h2]
    refine (hdb R hR x hx).trans (mul_le_mul_of_nonneg_left ?_ hCs)
    have h3 : ‖w t - w s‖ ≤ 2 * C := (norm_sub_le _ _).trans (by
      linarith [hwC t ht, hwC s hs])
    have h4 : 0 < R := by linarith
    gcongr
  refine ⟨y', ?_, fun t ht => (hy'e t ht).symm, fun t ht x hx => ?_⟩
  · rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
    refine Metric.continuousWithinAt_iff.2 fun η hη => ?_
    -- choose `R` with small second term
    have hlim : Tendsto (fun R : ℝ => Cs * (R ^ (-(1 / 2) : ℝ) * (1 + 2 * C))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).mul_const (1 + 2 * C)).const_mul
        Cs
      simpa using this
    obtain ⟨R, hR1, hR2⟩ := ((hlim.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))).and
      (eventually_ge_atTop 1)).exists
    have hR0 : 0 < R := by linarith
    have hcont : Tendsto (fun t => Cs * (R ^ (3 / 2 : ℝ) * ‖y t - y t₀‖)) (𝓝[Icc 0 T] t₀)
        (𝓝 0) := by
      have h1 : Tendsto (fun t => ‖y t - y t₀‖) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 (h.continuousOn t₀ ht₀)
      simpa using (h1.const_mul (R ^ (3 / 2 : ℝ))).const_mul Cs
    have hone : ∀ᶠ t in 𝓝[Icc 0 T] t₀, ‖y t - y t₀‖ < 1 :=
      (tendsto_iff_norm_sub_tendsto_zero.1 (h.continuousOn t₀ ht₀)).eventually
        (gt_mem_nhds one_pos)
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))).and hone)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousWithinAt_iff.1 (hy'c t₀ ht₀ x₀ hx₀) (η / 3)
      (by positivity)
    refine ⟨min δ₁ δ₂, by positivity, ?_⟩
    rintro ⟨t, x⟩ ⟨ht, hx⟩ hd
    rw [Prod.dist_eq, max_lt_iff] at hd
    obtain ⟨h1, h2⟩ := hd₁ ⟨hd.1.trans_le (min_le_left _ _), ht⟩
    have h3 := hd₂ hx (hd.2.trans_le (min_le_right _ _))
    have h4 := hdiff t ht t₀ ht₀ R hR2 x hx
    have h5 : Cs * (R ^ (-(1 / 2) : ℝ) * (‖y t - y t₀‖ + 2 * C)) ≤
        Cs * (R ^ (-(1 / 2) : ℝ) * (1 + 2 * C)) := by gcongr
    simp only [Function.uncurry]
    calc dist (y' t x) (y' t₀ x₀) ≤ dist (y' t x) (y' t₀ x) + dist (y' t₀ x) (y' t₀ x₀) :=
          dist_triangle _ _ _
      _ < η := by
          rw [Real.dist_eq (y' t x)]
          rw [mul_add] at h4
          linarith
  · have h1 : EqOn (y' t) (fun x => cl r (y' t x)) (closure Ω) := by
      refine eqOn (hy'c t ht) ((lipschitzWith_cl r).continuous.comp_continuousOn (hy'c t ht)) ?_
      filter_upwards [hy'e t ht, hyr t ht] with x h2 h3
      rw [cl_eq (h2 ▸ h3)]
    rw [h1 hx]
    exact abs_cl_le hr _

end Domains.Biology.CancerGenomics.StrongSolution.FinalAux

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (smoothDomain_isOpen)

namespace Domains.Biology.CancerGenomics.StrongSolution

/-- Existence of a strong solution. -/
private theorem exists_strongSolution {S : SystemData} (hS : S.Assumptions) {u : Control}
    (hu : ∀ i, MemLp (Function.uncurry (u i)) ⊤ (spaceTimeMeasure S.Ω S.T)) :
    ∃ μ φ σ, IsStrongSolution S u μ φ σ := by
  have hΩ := hS.domain
  have hT := hS.T_pos
  have ho : IsOpen S.Ω := smoothDomain_isOpen hΩ
  obtain ⟨ι, _, e, lam, hN⟩ := exists_nspec hΩ
  obtain ⟨M, ε₁, r, hM, hε₁, hε₁1, hr0, hr1, hsep⟩ := exists_separation hS hu hN
  obtain ⟨C, ε₀, hC, hε₀, hε₀1, hap⟩ := exists_apriori hS hu hN
  set ε := min ε₀ ε₁ with hε
  have hε0 : 0 < ε := lt_min hε₀ hε₁
  have hεle : ε ≤ ε₁ := min_le_right _ _
  set K := max M 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  obtain ⟨μ, μt, lμ, φ, φt, lφ, σ, σt, lσ, h⟩ :=
    exists_truncSol hS hu hN hε0 (hεle.trans_lt hε₁1) (zero_lt_one.trans_le hK1)
  have hs := hsep ε K hε0 hεle hK1 _ _ _ _ _ _ _ _ _ h
  obtain ⟨-, ha2, ha3⟩ := hap ε K hε0 (min_le_left _ _) hK1 _ _ _ _ _ _ _ _ _ h
  obtain ⟨φ', hφc, hφe, hφr⟩ := FinalAux.exists_continuous ho hN hT hC hr0.le h.trφ
    (ha2.mono fun t ht => ht.2) fun t ht => (hs t ht).mono fun x hx => hx.2.2
  obtain ⟨μ', μt', lμ', pμ, eμ, eμt, eμl⟩ := exists_isParabolicTrajectory hΩ hT hN h.trμ
  obtain ⟨σ', σt', lσ', pσ, eσ, eσt, eσl⟩ := exists_isParabolicTrajectory hΩ hT hN h.trσ
  obtain ⟨φ'', φt', lφ', pφ₀, eφ, eφt, eφl⟩ := exists_isParabolicTrajectory hΩ hT hN h.trφ
  have hprod : spaceTimeMeasure S.Ω S.T =
      ((volume : Measure ℝ).prod (volume : Measure (E 3))).restrict (Ioo 0 S.T ×ˢ S.Ω) := by
    rw [spaceTimeMeasure, Measure.prod_restrict]
  have hφm : AEStronglyMeasurable (Function.uncurry φ') (spaceTimeMeasure S.Ω S.T) := by
    rw [hprod]
    exact (hφc.mono (prod_mono Ioo_subset_Icc_self subset_closure)).aestronglyMeasurable
      (measurableSet_Ioo.prod ho.measurableSet)
  have pφ : IsParabolicTrajectory S.Ω S.T φ' φt' lφ' := isParabolicTrajectory_congr pφ₀ hφm
    fun t ht => (hφe t ht).trans (eφ t).symm
  have mμ : AEStronglyMeasurable (Function.uncurry μ') (spaceTimeMeasure S.Ω S.T) :=
    pμ.weakTimeDeriv.1.aestronglyMeasurable
  have mσ : AEStronglyMeasurable (Function.uncurry σ') (spaceTimeMeasure S.Ω S.T) :=
    pσ.weakTimeDeriv.1.aestronglyMeasurable
  have mμt : AEStronglyMeasurable (Function.uncurry μt') (spaceTimeMeasure S.Ω S.T) :=
    pμ.weakTimeDeriv.2.1.aestronglyMeasurable
  have mσt : AEStronglyMeasurable (Function.uncurry σt') (spaceTimeMeasure S.Ω S.T) :=
    pσ.weakTimeDeriv.2.1.aestronglyMeasurable
  have mφt : AEStronglyMeasurable (Function.uncurry φt') (spaceTimeMeasure S.Ω S.T) :=
    pφ.weakTimeDeriv.2.1.aestronglyMeasurable
  have mμl : AEStronglyMeasurable (Function.uncurry lμ') (spaceTimeMeasure S.Ω S.T) :=
    pμ.laplacian_memLp.aestronglyMeasurable
  have mσl : AEStronglyMeasurable (Function.uncurry lσ') (spaceTimeMeasure S.Ω S.T) :=
    pσ.laplacian_memLp.aestronglyMeasurable
  have mφl : AEStronglyMeasurable (Function.uncurry lφ') (spaceTimeMeasure S.Ω S.T) :=
    pφ.laplacian_memLp.aestronglyMeasurable
  have hIoo : ∀ᵐ t ∂(volume.restrict (Ioo 0 S.T)), t ∈ Icc 0 S.T :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => Ioo_subset_Icc_self ht
  have bμ : ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), |Function.uncurry μ' z| ≤ M :=
    (ae_bound_iff_slices mμ).2 (hIoo.mono fun t ht => by
      filter_upwards [hs t ht, eμ t] with x h1 h2
      simp only [Function.uncurry_apply_pair, h2]
      exact h1.1)
  have bσ : ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), |Function.uncurry σ' z| ≤ M :=
    (ae_bound_iff_slices mσ).2 (hIoo.mono fun t ht => by
      filter_upwards [hs t ht, eσ t] with x h1 h2
      simp only [Function.uncurry_apply_pair, h2]
      exact h1.2.1)
  have bφ : ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), |Function.uncurry φ' z| ≤ r :=
    (ae_bound_iff_slices hφm).2 (hIoo.mono fun t ht => by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      exact hφr t ht x (subset_closure hx))
  have cP : Continuous S.P := hS.P_contDiff.continuous
  have cb : Continuous (bF S ε) := (lipschitz_bF hS hε0 (hεle.trans_lt hε₁1)).choose_spec.continuous
  have cc : Continuous (cF S) := (lipschitz_cF hS).choose_spec.continuous
  have ccl (a : ℝ) : Continuous (cl a) := (lipschitzWith_cl a).continuous
  have mprol : AEStronglyMeasurable (fun z : ℝ × E 3 => prol S K (φ' z.1 z.2) (μ' z.1 z.2)
      (σ' z.1 z.2)) (spaceTimeMeasure S.Ω S.T) :=
    (cP.comp_aestronglyMeasurable hφm).mul
      ((((ccl K).comp_aestronglyMeasurable mσ).add (aestronglyMeasurable_const.mul
        (aestronglyMeasurable_const.sub ((ccl 1).comp_aestronglyMeasurable hφm)))).sub
        ((ccl K).comp_aestronglyMeasurable mμ))
  have mh := hS.h_memLp.aestronglyMeasurable
  have mu (i : Fin 2) := (hu i).aestronglyMeasurable
  have q₁ : ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), S.α * μt' z.1 z.2 + φt' z.1 z.2 - lμ' z.1 z.2 =
      prol S K (φ' z.1 z.2) (μ' z.1 z.2) (σ' z.1 z.2) - S.h z.1 z.2 * u 0 z.1 z.2 := by
    refine (ae_iff_slices (((aestronglyMeasurable_const.mul mμt).add mφt).sub mμl)
      (mprol.sub (mh.mul (mu 0)))).2 ?_
    filter_upwards [h.eqμ, hIoo] with t h1 ht
    filter_upwards [h1, eμt t, eφt t, eμl t, hφe t ht, eμ t, eσ t] with x h1 h2 h3 h4 h5 h6 h7
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.uncurry_apply_pair,
      h2, h3, h4, h5, h6, h7]
    exact h1
  have q₂ : ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), S.β * φt' z.1 z.2 - lφ' z.1 z.2 +
      bF S ε (φ' z.1 z.2) + cF S (φ' z.1 z.2) = μ' z.1 z.2 + S.χ * σ' z.1 z.2 := by
    refine (ae_iff_slices ((((aestronglyMeasurable_const.mul mφt).sub mφl).add
      (cb.comp_aestronglyMeasurable hφm)).add (cc.comp_aestronglyMeasurable hφm))
      (mμ.add (aestronglyMeasurable_const.mul mσ))).2 ?_
    filter_upwards [h.eqφ, hIoo] with t h1 ht
    filter_upwards [h1, eφt t, eφl t, hφe t ht, eμ t, eσ t] with x h1 h2 h3 h5 h6 h7
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.uncurry_apply_pair,
      h2, h3, h5, h6, h7]
    exact h1
  have q₃ : ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), σt' z.1 z.2 - lσ' z.1 z.2 =
      -S.χ * lφ' z.1 z.2 - prol S K (φ' z.1 z.2) (μ' z.1 z.2) (σ' z.1 z.2) + u 1 z.1 z.2 := by
    refine (ae_iff_slices (mσt.sub mσl)
      (((aestronglyMeasurable_const.mul mφl).sub mprol).add (mu 1))).2 ?_
    filter_upwards [h.eqσ, hIoo] with t h1 ht
    filter_upwards [h1, eσt t, eσl t, eφl t, hφe t ht, eμ t, eσ t] with x h1 h2 h3 h4 h5 h6 h7
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.uncurry_apply_pair,
      h2, h3, h4, h5, h6, h7]
    exact h1
  have hnorm (f : L2 S.Ω) (f' : E 3 → ℝ) (hf : f' =ᵐ[volume.restrict S.Ω] f) (hfC : ‖f‖ ≤ C) :
      eLpNorm f' 2 (volume.restrict S.Ω) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_congr_ae hf, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hfC
  have h0T : (0 : ℝ) ∈ Icc 0 S.T := ⟨le_rfl, hT.le⟩
  refine ⟨μ', φ', σ', μt', φt', σt', lμ', lφ', lσ', pμ, ⟨pφ, ⟨C, ?_⟩, ?_, hφc⟩, pσ,
    memLp_top_of_bound mμ M bμ, memLp_top_of_bound mσ M bσ, fun t ht x hx => ?_,
    (eμ 0).trans h.iμ, (hφe 0 h0T).trans h.iφ, (eσ 0).trans h.iσ, ?_⟩
  · filter_upwards [ha2] with t ht
    exact ⟨hnorm _ _ (eφt t) ht.1, hnorm _ _ (eφl t) ht.2⟩
  · exact exists_timeDeriv_gradient hΩ hT hN h.trφ.yt_memLp ha3 (ae_of_all _ eφt)
  · have h1 := abs_le.1 (hφr t ht x hx)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · filter_upwards [q₁, q₂, q₃, bμ, bσ, bφ] with z h1 h2 h3 h4 h5 h6
    have k1 : cl K (μ' z.1 z.2) = μ' z.1 z.2 := cl_eq (h4.trans (le_max_left _ _))
    have k2 : cl K (σ' z.1 z.2) = σ' z.1 z.2 := cl_eq (h5.trans (le_max_left _ _))
    have k3 : cl 1 (φ' z.1 z.2) = φ' z.1 z.2 := cl_eq (h6.trans (by linarith))
    have k4 : cl (1 - ε) (φ' z.1 z.2) = φ' z.1 z.2 := cl_eq (h6.trans (by linarith))
    simp only [prol, k1, k2, k3] at h1 h3
    simp only [bF, cF, k3, k4] at h2
    exact ⟨h1, h2, h3⟩

end Domains.Biology.CancerGenomics.StrongSolution

end

section

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

namespace Domains.Biology.CancerGenomics.StrongSolution.UniqAux

/-- Pointwise domination by three functions gives a norm bound. -/
private theorem norm_le_three {Ω : Set (E 3)} {f a b c : L2 Ω} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂(volume.restrict Ω), |f x| ≤ C * (|a x| + |b x| + |c x|)) :
    ‖f‖ ≤ C * (‖a‖ + ‖b‖ + ‖c‖) := by
  have h1 : ‖f‖ ≤ C * ‖|a| + |b| + |c|‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h, Lp.coeFn_add (|a| + |b|) |c|, Lp.coeFn_add |a| |b|, Lp.coeFn_abs a,
      Lp.coeFn_abs b, Lp.coeFn_abs c] with x hx h1 h2 h3 h4 h5
    have h6 : (|a| + |b| + |c| : L2 Ω) x = |a x| + |b x| + |c x| := by
      rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]
    rw [h6, Real.norm_of_nonneg (by positivity : 0 ≤ |a x| + |b x| + |c x|), Real.norm_eq_abs]
    exact hx
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine (norm_add_le _ _).trans ?_
  rw [norm_abs_eq_norm]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_abs_eq_norm, norm_abs_eq_norm]

/-- Integral Grönwall inequality with zero data. -/
private theorem eq_zero_of_le_integral {T C : ℝ} {X : ℝ → ℝ} (hX : ContinuousOn X (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, 0 ≤ X t) (h : ∀ t ∈ Icc 0 T, X t ≤ C * ∫ s in (0 : ℝ)..t, X s) :
    ∀ t ∈ Icc 0 T, X t = 0 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Z : ℝ → ℝ := IccExtend hT ((Icc 0 T).domRestrict X)
  have hZ : Continuous Z := (continuousOn_iff_continuous_domRestrict.1 hX).Icc_extend'
  have hZX : ∀ s ∈ Icc 0 T, Z s = X s := fun s hs => by
    simp [Z, IccExtend_of_mem hT _ hs]
  let Y : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, Z r
  have hY (s : ℝ) : HasDerivAt Y (Z s) s :=
    intervalIntegral.integral_hasDerivAt_right (hZ.intervalIntegrable _ _)
      (hZ.stronglyMeasurableAtFilter _ _) hZ.continuousAt
  have hYX : ∀ s ∈ Icc 0 T, Y s = ∫ r in (0 : ℝ)..s, X r := fun s hs => by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    exact hZX r ⟨hr.1, hr.2.trans hs.2⟩
  have hYz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := Y) (f' := Z) (K := C)
    (a := 0) (b := T) (fun s _ => (hY s).continuousAt.continuousWithinAt)
    (fun s _ => (hY s).hasDerivWithinAt) (by simp [Y]) fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have h1 : 0 ≤ Y s := by
        rw [hYX s hs']
        exact intervalIntegral.integral_nonneg hs.1 fun r hr => h0 r ⟨hr.1, hr.2.trans hs'.2⟩
      rw [hZX s hs', Real.norm_of_nonneg (h0 s hs'), Real.norm_of_nonneg h1, hYX s hs']
      exact h s hs'
  have h1 := h t ht
  rw [← hYX t ht, hYz t ht, mul_zero] at h1
  exact le_antisymm h1 (h0 t ht)

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  {e : HilbertBasis ι ℝ H} {lam : ι → ℝ} {T : ℝ} {y yt ly : ℝ → H}

omit [CompleteSpace H] in
private theorem integrable_inner_yt (hT : 0 ≤ T) (h : Traj e lam T y yt ly) :
    IntervalIntegrable (fun s => inner ℝ (y s) (yt s)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
  have hc := h.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable y (volume.restrict (Ioo 0 T)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hyt : Integrable yt (volume.restrict (Ioo 0 T)) := h.yt_memLp.integrable (by norm_num)
  refine Integrable.mono' (hyt.norm.const_mul B) (hm.inner hyt.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  exact hB s (Ioo_subset_Icc_self hs)

omit [CompleteSpace H] in
/-- The differential inequality for the difference of two solutions. -/
private theorem energy_ineq (hl : ∀ k, 0 ≤ lam k) {α β χ N : ℝ} (hβ : 0 < β)
    {p pt lp m mt lm s st ls n1 n2 : H} (hp : IsLap e lam p lp)
    (hm : IsLap e lam m lm) (hs : IsLap e lam s ls) (e1 : β • pt = lp + n1)
    (e2 : α • mt = lm - pt + n2) (e3 : st = ls - χ • lp - n2)
    (h1 : ‖n1‖ ≤ N * (‖p‖ + ‖m‖ + ‖s‖)) (h2 : ‖n2‖ ≤ N * (‖p‖ + ‖m‖ + ‖s‖)) :
    (1 / β + β * χ ^ 2) * inner ℝ p pt + α * inner ℝ m mt + inner ℝ s st ≤
      ((1 / β + β * χ ^ 2) / β + 1 / β + 2) * N * (‖p‖ + ‖m‖ + ‖s‖) ^ 2 := by
  set Z := ‖p‖ + ‖m‖ + ‖s‖ with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hpZ : ‖p‖ ≤ Z := by rw [hZ]; linarith [norm_nonneg m, norm_nonneg s]
  have hmZ : ‖m‖ ≤ Z := by rw [hZ]; linarith [norm_nonneg p, norm_nonneg s]
  have hsZ : ‖s‖ ≤ Z := by rw [hZ]; linarith [norm_nonneg m, norm_nonneg p]
  have bd {a b : H} (ha : ‖a‖ ≤ Z) (hb : ‖b‖ ≤ N * Z) : |inner ℝ a b| ≤ N * Z ^ 2 := by
    refine (abs_real_inner_le_norm a b).trans ?_
    calc ‖a‖ * ‖b‖ ≤ Z * (N * Z) := by gcongr
      _ = N * Z ^ 2 := by ring
  have b1 := (abs_le.1 (bd hpZ h1)).2
  have b2 := (abs_le.1 (bd hmZ h1)).1
  have b3 := (abs_le.1 (bd hmZ h2)).2
  have b4 := (abs_le.1 (bd hsZ h2)).1
  have hEp := energy_nonneg (e := e) hl p
  have hEm := energy_nonneg (e := e) hl m
  have hEs := energy_nonneg (e := e) hl s
  have c1 := hp.abs_inner_le hl (hm.finEn hl)
  have c2 := hp.abs_inner_le hl (hs.finEn hl)
  have i1 := hp.inner_eq hl
  have i2 := hm.inner_eq hl
  have i3 := hs.inner_eq hl
  set a := √(energy e lam p)
  set b := √(energy e lam m)
  set c := √(energy e lam s)
  have ha : a ^ 2 = energy e lam p := Real.sq_sqrt hEp
  have hb : b ^ 2 = energy e lam m := Real.sq_sqrt hEm
  have hc : c ^ 2 = energy e lam s := Real.sq_sqrt hEs
  have ept : pt = (1 / β) • (lp + n1) := by
    rw [← e1, smul_smul, one_div_mul_cancel hβ.ne', one_smul]
  have f1 : inner ℝ p pt = 1 / β * (-a ^ 2 + inner ℝ p n1) := by
    rw [ept, inner_smul_right, inner_add_right, real_inner_comm lp p, i1, ha]
  have f2 : α * inner ℝ m mt =
      -b ^ 2 - 1 / β * (inner ℝ lp m + inner ℝ m n1) + inner ℝ m n2 := by
    rw [← inner_smul_right, e2, inner_add_right, inner_sub_right, ept, inner_smul_right,
      inner_add_right, real_inner_comm lm m, i2, hb, real_inner_comm lp m]
  have f3 : inner ℝ s st = -c ^ 2 - χ * inner ℝ lp s - inner ℝ s n2 := by
    rw [e3, inner_sub_right, inner_sub_right, inner_smul_right, real_inner_comm ls s, i3, hc,
      real_inner_comm lp s]
  rw [f1, f2, f3]
  have hβ' : 0 < 1 / β := by positivity
  set d := 1 / β with hd
  have hdβ : d * β = 1 := one_div_mul_cancel hβ.ne'
  have g1 : -(d * inner ℝ lp m) ≤ d * (a * b) := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le c1) hβ'.le
    linarith
  have g2 : -(χ * inner ℝ lp s) ≤ |χ| * (a * c) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    gcongr
  have g3 : d * (a * b) ≤ b ^ 2 + d ^ 2 * a ^ 2 := by
    linarith [sq_nonneg (b - d * a / 2), sq_nonneg (d * a),
      (by ring : (b - d * a / 2) ^ 2 = b ^ 2 - d * (a * b) + (d * a) ^ 2 / 4),
      (by ring : (d * a) ^ 2 = d ^ 2 * a ^ 2)]
  have g4 : |χ| * (a * c) ≤ c ^ 2 + χ ^ 2 * a ^ 2 := by
    linarith [sq_nonneg (c - |χ| * a / 2), sq_nonneg (|χ| * a),
      (by ring : (c - |χ| * a / 2) ^ 2 = c ^ 2 - |χ| * (a * c) + (|χ| * a) ^ 2 / 4),
      (by rw [mul_pow, sq_abs] : (|χ| * a) ^ 2 = χ ^ 2 * a ^ 2)]
  have hA : (d + β * χ ^ 2) * d = d ^ 2 + χ ^ 2 := by
    linear_combination χ ^ 2 * hdβ
  have hA0 : 0 ≤ (d + β * χ ^ 2) * d := by positivity
  have g5 : (d + β * χ ^ 2) * d * inner ℝ p n1 ≤ (d + β * χ ^ 2) * d * (N * Z ^ 2) :=
    mul_le_mul_of_nonneg_left b1 hA0
  have g6 : -(d * inner ℝ m n1) ≤ d * (N * Z ^ 2) := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (bd hmZ h1)) hβ'.le
    linarith
  have hdiv : (d + β * χ ^ 2) / β = (d + β * χ ^ 2) * d := by rw [hd]; ring
  rw [hdiv]
  have key : (d + β * χ ^ 2) * (d * (-a ^ 2 + inner ℝ p n1)) =
      -(d ^ 2 + χ ^ 2) * a ^ 2 + (d + β * χ ^ 2) * d * inner ℝ p n1 := by
    linear_combination -a ^ 2 * hA
  rw [key]
  have e1 : -(d ^ 2 + χ ^ 2) * a ^ 2 = -(d ^ 2 * a ^ 2) - χ ^ 2 * a ^ 2 := by ring
  have e2 : ((d + β * χ ^ 2) * d + d + 2) * N * Z ^ 2 =
      (d + β * χ ^ 2) * d * (N * Z ^ 2) + d * (N * Z ^ 2) + 2 * (N * Z ^ 2) := by ring
  rw [e1, e2, mul_add d]
  clear_value a b c d Z
  linarith

/-- Three trajectories with zero initial values that satisfy the difference system vanish. -/
private theorem zero_of_system (hl : ∀ k, 0 ≤ lam k) {α β χ N : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hN : 0 ≤ N)
    (hT : 0 ≤ T) {p pt lp m mt lm s st ls : ℝ → H} (hp : Traj e lam T p pt lp)
    (hm : Traj e lam T m mt lm) (hs : Traj e lam T s st ls) (p0 : p 0 = 0) (m0 : m 0 = 0)
    (s0 : s 0 = 0) (hsys : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ n1 n2 : H,
      β • pt t = lp t + n1 ∧ α • mt t = lm t - pt t + n2 ∧ st t = ls t - χ • lp t - n2 ∧
      ‖n1‖ ≤ N * (‖p t‖ + ‖m t‖ + ‖s t‖) ∧ ‖n2‖ ≤ N * (‖p t‖ + ‖m t‖ + ‖s t‖)) :
    ∀ t ∈ Icc 0 T, p t = 0 ∧ m t = 0 ∧ s t = 0 := by
  set A := 1 / β + β * χ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set C := (A / β + 1 / β + 2) * N with hC
  have hC0 : 0 ≤ C := by positivity
  set κ := 1 / A + 1 / α + 1 with hκ
  let X : ℝ → ℝ := fun t => A * ‖p t‖ ^ 2 + α * ‖m t‖ ^ 2 + ‖s t‖ ^ 2
  have hXc : ContinuousOn X (Icc 0 T) :=
    ((continuousOn_const.mul (hp.continuousOn.norm.pow 2)).add
      (continuousOn_const.mul (hm.continuousOn.norm.pow 2))).add (hs.continuousOn.norm.pow 2)
  have hX0 (t : ℝ) : 0 ≤ X t := by positivity
  have hZX (t : ℝ) : (‖p t‖ + ‖m t‖ + ‖s t‖) ^ 2 ≤ 3 * κ * X t := by
    have h1 : ‖p t‖ ^ 2 ≤ 1 / A * X t := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hA0]
      simp only [X]
      nlinarith [sq_nonneg ‖m t‖, sq_nonneg ‖s t‖]
    have h2 : ‖m t‖ ^ 2 ≤ 1 / α * X t := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hα]
      simp only [X]
      nlinarith [sq_nonneg ‖p t‖, sq_nonneg ‖s t‖]
    have h3 : ‖s t‖ ^ 2 ≤ X t := by
      simp only [X]
      nlinarith [sq_nonneg ‖p t‖, sq_nonneg ‖m t‖]
    have h4 : 3 * κ * X t = 3 * (1 / A * X t + 1 / α * X t + X t) := by rw [hκ]; ring
    rw [h4]
    nlinarith [sq_nonneg (‖p t‖ - ‖m t‖), sq_nonneg (‖p t‖ - ‖s t‖), sq_nonneg (‖m t‖ - ‖s t‖)]
  have hle : ∀ t ∈ Icc 0 T, X t ≤ 2 * (C * (3 * κ)) * ∫ r in (0 : ℝ)..t, X r := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    have i1 := (integrable_inner_yt hT hp).mono_set hsub
    have i2 := (integrable_inner_yt hT hm).mono_set hsub
    have i3 := (integrable_inner_yt hT hs).mono_set hsub
    have e1 := hp.norm_sq_eq t ht
    have e2 := hm.norm_sq_eq t ht
    have e3 := hs.norm_sq_eq t ht
    rw [p0] at e1
    rw [m0] at e2
    rw [s0] at e3
    have hXe : X t = 2 * ∫ r in (0 : ℝ)..t, (A * inner ℝ (p r) (pt r) +
        α * inner ℝ (m r) (mt r) + inner ℝ (s r) (st r)) := by
      rw [intervalIntegral.integral_add ((i1.const_mul A).add (i2.const_mul α)) i3,
        intervalIntegral.integral_add (i1.const_mul A) (i2.const_mul α),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [X]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] at e1 e2 e3
      rw [e1, e2, e3]
      ring
    have hXi : IntervalIntegrable X volume 0 t :=
      (hXc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hmono : ∫ r in (0 : ℝ)..t, (A * inner ℝ (p r) (pt r) +
        α * inner ℝ (m r) (mt r) + inner ℝ (s r) (st r)) ≤
        ∫ r in (0 : ℝ)..t, C * (3 * κ) * X r := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1
        (((i1.const_mul A).add (i2.const_mul α)).add i3) (hXi.const_mul _) ?_
      have hae : ∀ᵐ r ∂(volume.restrict (Icc 0 T)), A * inner ℝ (p r) (pt r) +
          α * inner ℝ (m r) (mt r) + inner ℝ (s r) (st r) ≤ C * (3 * κ) * X r := by
        rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T))]
        filter_upwards [hsys, hp.lap, hm.lap, hs.lap] with r ⟨n1, n2, q1, q2, q3, q4, q5⟩ l1 l2 l3
        refine (energy_ineq hl hβ l1 l2 l3 q1 q2 q3 q4 q5).trans ?_
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_left (hZX r) hC0
      exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hae
    rw [hXe, mul_assoc 2]
    refine mul_le_mul_of_nonneg_left (hmono.trans (le_of_eq ?_)) (by norm_num)
    exact intervalIntegral.integral_const_mul _ _
  intro t ht
  have hz := eq_zero_of_le_integral hXc (fun t _ => hX0 t) hle t ht
  have a1 : 0 ≤ A * ‖p t‖ ^ 2 := by positivity
  have a2 : 0 ≤ α * ‖m t‖ ^ 2 := by positivity
  have a3 : 0 ≤ ‖s t‖ ^ 2 := by positivity
  simp only [X] at hz
  have b1 : A * ‖p t‖ ^ 2 = 0 := by linarith
  have b2 : α * ‖m t‖ ^ 2 = 0 := by linarith
  have b3 : ‖s t‖ ^ 2 = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [hA0.ne'] using b1
  · simpa [hα.ne'] using b2
  · simpa using b3

end Abstract

private theorem coe_diff {Ω : Set (E 3)} {f g : L2 Ω} {f₀ g₀ : E 3 → ℝ}
    (hf : f =ᵐ[volume.restrict Ω] f₀) (hg : g =ᵐ[volume.restrict Ω] g₀) :
    (f + (-1 : ℝ) • g : L2 Ω) =ᵐ[volume.restrict Ω] fun x => f₀ x - g₀ x := by
  filter_upwards [Lp.coeFn_add f ((-1 : ℝ) • g), Lp.coeFn_smul (-1 : ℝ) g, hf, hg]
    with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  ring

private theorem exists_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f ⊤ μ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂μ, |f x| ≤ B := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  filter_upwards [h1] with x hx
  have := ENNReal.toReal_mono hf.eLpNorm_ne_top hx
  simpa using this

/-- The potential derivative is Lipschitz on compact subintervals of `(-1, 1)`. -/
private theorem exists_lipschitz_potential {S : SystemData} (hS : S.Assumptions) {ρ : ℝ}
    (hρ : ρ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Icc (-ρ) ρ, ∀ r' ∈ Icc (-ρ) ρ,
      |(deriv S.F₁ r + deriv S.F₂ r) - (deriv S.F₁ r' + deriv S.F₂ r')| ≤ L * |r - r'| := by
  have h1 : ContDiffOn ℝ 4 (deriv S.F₁) (Ioo (-1) 1) :=
    hS.F₁_singular.contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 : ContDiffOn ℝ 4 (deriv S.F₁) (Icc (-ρ) ρ) :=
    h1.mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨K, hK⟩ := h2.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  obtain ⟨K', hK'⟩ := hS.F₂_lipschitz
  refine ⟨K + K', by positivity, fun r hr r' hr' => ?_⟩
  have a1 := hK.dist_le_mul r hr r' hr'
  have a2 := hK'.dist_le_mul r r'
  rw [Real.dist_eq, Real.dist_eq] at a1 a2
  have e : (deriv S.F₁ r + deriv S.F₂ r) - (deriv S.F₁ r' + deriv S.F₂ r') =
      (deriv S.F₁ r - deriv S.F₁ r') + (deriv S.F₂ r - deriv S.F₂ r') := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add a1 a2)

/-- Bounds on the proliferation function and its increments. -/
private theorem exists_bound_P {S : SystemData} (hS : S.Assumptions) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ r, |S.P r| ≤ C) ∧ ∀ r r', |S.P r - S.P r'| ≤ C * |r - r'| := by
  obtain ⟨C₀, h₀⟩ := hS.P_bounded 0 (by norm_num)
  obtain ⟨C₁, h₁⟩ := hS.P_bounded 1 (by norm_num)
  simp only [iteratedDeriv_zero] at h₀
  simp only [iteratedDeriv_one] at h₁
  have hd : Differentiable ℝ S.P := hS.P_contDiff.differentiable (by norm_num)
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (h₀ 0)
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left _ _), fun r => (h₀ r).trans (le_max_left _ _),
    fun r r' => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := S.P) (s := univ) (x := r') (y := r)
    (C := max C₀ C₁) (fun x _ => hd x) (fun x _ => (h₁ x).trans (le_max_right _ _))
    convex_univ (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using h

/-- Pointwise Lipschitz bound for the proliferation term. -/
private theorem abs_prol_sub_le {P : ℝ → ℝ} {C B χ r r' m m' s s' : ℝ} (hC : 0 ≤ C) (hχ : 0 ≤ χ)
    (hB : 0 ≤ B) (h₀ : ∀ r, |P r| ≤ C) (h₁ : ∀ r r', |P r - P r'| ≤ C * |r - r'|)
    (hr : |r'| ≤ 1) (hm : |m'| ≤ B) (hs : |s'| ≤ B) :
    |P r * (s + χ * (1 - r) - m) - P r' * (s' + χ * (1 - r') - m')| ≤
      C * (1 + 3 * χ + 2 * B) * (|r - r'| + |m - m'| + |s - s'|) := by
  have e : P r * (s + χ * (1 - r) - m) - P r' * (s' + χ * (1 - r') - m') =
      P r * ((s - s') - χ * (r - r') - (m - m')) +
        (P r - P r') * (s' + χ * (1 - r') - m') := by ring
  have b1 : |(s - s') - χ * (r - r') - (m - m')| ≤ |s - s'| + χ * |r - r'| + |m - m'| := by
    refine (abs_sub _ _).trans ?_
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hχ]
  have b2 : |s' + χ * (1 - r') - m'| ≤ 2 * B + 2 * χ := by
    have h1 := abs_le.1 hr
    have h2 := abs_le.1 hm
    have h3 := abs_le.1 hs
    rw [abs_le]
    constructor <;> nlinarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc |P r| * |(s - s') - χ * (r - r') - (m - m')| +
        |P r - P r'| * |s' + χ * (1 - r') - m'|
      ≤ C * (|s - s'| + χ * |r - r'| + |m - m'|) + C * |r - r'| * (2 * B + 2 * χ) := by
        gcongr
        · exact h₀ r
        · exact h₁ r r'
    _ ≤ _ := by
        have p1 : 0 ≤ C * (3 * χ + 2 * B) * |m - m'| := by positivity
        have p2 : 0 ≤ C * (3 * χ + 2 * B) * |s - s'| := by positivity
        have p3 : 0 ≤ C * |r - r'| := by positivity
        linarith

end Domains.Biology.CancerGenomics.StrongSolution.UniqAux

namespace Domains.Biology.CancerGenomics.StrongSolution
open Domains.Biology.CancerGenomics.StrongSolution.UniqAux

/-- Two continuous fields with values in `(-1, 1)` stay in some `[-ρ, ρ]`, `ρ < 1`. -/
private theorem UniqAux.exists_sep_bound {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) {T : ℝ}
    (hT : 0 < T) {φ : ℝ → E 3 → ℝ}
    (hc : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ closure Ω))
    (hv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, φ t x ∈ Ioo (-1) 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |φ t x| ≤ ρ := by
  have hK : IsCompact (Icc 0 T ×ˢ closure Ω) := isCompact_Icc.prod hΩ.isBounded.isCompact_closure
  obtain ⟨x₀, hx₀⟩ := hΩ.isConnected.nonempty
  have hne : (Icc 0 T ×ˢ closure Ω).Nonempty := ⟨(0, x₀), ⟨le_rfl, hT.le⟩, subset_closure hx₀⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne hc.abs
  refine ⟨|φ z.1 z.2|, abs_nonneg _, abs_lt.2 (hv z.1 hz.1 z.2 hz.2), fun t ht x hx => ?_⟩
  exact hmax (a := (t, x)) ⟨ht, hx⟩

/-- The difference system at a fixed time, with the bounds on its lower-order terms. -/
private theorem UniqAux.slice_system {S : SystemData} (hΩm : MeasurableSet S.Ω) (hχ : 0 ≤ S.χ)
    {ρ L C B : ℝ} (hρ : ρ < 1) (hL0 : 0 ≤ L) (hL : ∀ r ∈ Icc (-ρ) ρ, ∀ r' ∈ Icc (-ρ) ρ,
      |(deriv S.F₁ r + deriv S.F₂ r) - (deriv S.F₁ r' + deriv S.F₂ r')| ≤ L * |r - r'|)
    (hC0 : 0 ≤ C) (hP0 : ∀ r, |S.P r| ≤ C) (hP1 : ∀ r r', |S.P r - S.P r'| ≤ C * |r - r'|)
    (hB0 : 0 ≤ B) {p m s pt mt st lp lm ls : L2 S.Ω}
    {φ φ' μ μ' σ σ' φt φt' μt μt' σt σt' lφ lφ' lμ lμ' lσ lσ' q₀ q₁ : E 3 → ℝ}
    (dF : p =ᵐ[volume.restrict S.Ω] fun x => φ x - φ' x)
    (dM : m =ᵐ[volume.restrict S.Ω] fun x => μ x - μ' x)
    (dG : s =ᵐ[volume.restrict S.Ω] fun x => σ x - σ' x)
    (dFt : pt =ᵐ[volume.restrict S.Ω] fun x => φt x - φt' x)
    (dMt : mt =ᵐ[volume.restrict S.Ω] fun x => μt x - μt' x)
    (dGt : st =ᵐ[volume.restrict S.Ω] fun x => σt x - σt' x)
    (dLF : lp =ᵐ[volume.restrict S.Ω] fun x => lφ x - lφ' x)
    (dLM : lm =ᵐ[volume.restrict S.Ω] fun x => lμ x - lμ' x)
    (dLG : ls =ᵐ[volume.restrict S.Ω] fun x => lσ x - lσ' x)
    (a1 : ∀ᵐ x ∂(volume.restrict S.Ω),
      S.α * μt x + φt x - lμ x = S.P (φ x) * (σ x + S.χ * (1 - φ x) - μ x) - q₀ x ∧
        S.β * φt x - lφ x + deriv S.F₁ (φ x) + deriv S.F₂ (φ x) = μ x + S.χ * σ x ∧
        σt x - lσ x = -S.χ * lφ x - S.P (φ x) * (σ x + S.χ * (1 - φ x) - μ x) + q₁ x)
    (a2 : ∀ᵐ x ∂(volume.restrict S.Ω),
      S.α * μt' x + φt' x - lμ' x =
          S.P (φ' x) * (σ' x + S.χ * (1 - φ' x) - μ' x) - q₀ x ∧
        S.β * φt' x - lφ' x + deriv S.F₁ (φ' x) + deriv S.F₂ (φ' x) = μ' x + S.χ * σ' x ∧
        σt' x - lσ' x =
          -S.χ * lφ' x - S.P (φ' x) * (σ' x + S.χ * (1 - φ' x) - μ' x) + q₁ x)
    (a3 : ∀ᵐ x ∂(volume.restrict S.Ω), |μ' x| ≤ B)
    (a4 : ∀ᵐ x ∂(volume.restrict S.Ω), |σ' x| ≤ B)
    (bφ : ∀ x ∈ closure S.Ω, |φ x| ≤ ρ) (bφ' : ∀ x ∈ closure S.Ω, |φ' x| ≤ ρ) :
    ∃ n1 n2 : L2 S.Ω, S.β • pt = lp + n1 ∧ S.α • mt = lm - pt + n2 ∧
      st = ls - S.χ • lp - n2 ∧
      ‖n1‖ ≤ ((1 + S.χ + L) + C * (1 + 3 * S.χ + 2 * B)) * (‖p‖ + ‖m‖ + ‖s‖) ∧
      ‖n2‖ ≤ ((1 + S.χ + L) + C * (1 + 3 * S.χ + 2 * B)) * (‖p‖ + ‖m‖ + ‖s‖) := by
  have hN2 : 0 ≤ C * (1 + 3 * S.χ + 2 * B) := by positivity
  have hN1 : 0 ≤ 1 + S.χ + L := by positivity
  have c1 : (S.β • pt - lp : L2 S.Ω) =ᵐ[volume.restrict S.Ω] fun x =>
      S.β * (φt x - φt' x) - (lφ x - lφ' x) := by
    filter_upwards [Lp.coeFn_sub (S.β • pt) lp, Lp.coeFn_smul S.β pt, dFt, dLF]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  have c2 : (S.α • mt + pt - lm : L2 S.Ω) =ᵐ[volume.restrict S.Ω] fun x =>
      S.α * (μt x - μt' x) + (φt x - φt' x) - (lμ x - lμ' x) := by
    filter_upwards [Lp.coeFn_sub (S.α • mt + pt) lm, Lp.coeFn_add (S.α • mt) pt,
      Lp.coeFn_smul S.α mt, dMt, dFt, dLM] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, smul_eq_mul]
  refine ⟨S.β • pt - lp, S.α • mt + pt - lm, by abel, by abel, ?_, ?_, ?_⟩
  · refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (ls - S.χ • lp) (S.α • mt + pt - lm),
      Lp.coeFn_sub ls (S.χ • lp), Lp.coeFn_smul S.χ lp, c2, dGt, dLG, dLF, a1, a2]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, h7, smul_eq_mul]
    linarith [h8.1, h8.2.2, h9.1, h9.2.2]
  · refine (norm_le_three (C := 1 + S.χ + L) hN1 ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    filter_upwards [c1, dF, dM, dG, a1, a2, ae_restrict_mem hΩm] with x h1 h2 h3 h4 h5 h6 hx
    rw [h1, h2, h3, h4]
    have hx' := subset_closure hx
    have r1 := abs_le.1 (bφ x hx')
    have r2 := abs_le.1 (bφ' x hx')
    have hLx := hL _ ⟨r1.1, r1.2⟩ _ ⟨r2.1, r2.2⟩
    have e1 : S.β * (φt x - φt' x) - (lφ x - lφ' x) =
        (μ x - μ' x) + S.χ * (σ x - σ' x) -
          ((deriv S.F₁ (φ x) + deriv S.F₂ (φ x)) -
            (deriv S.F₁ (φ' x) + deriv S.F₂ (φ' x))) := by
      linarith [h5.2.1, h6.2.1]
    rw [e1]
    refine (abs_sub _ _).trans ?_
    have q1 : |(μ x - μ' x) + S.χ * (σ x - σ' x)| ≤
        |μ x - μ' x| + S.χ * |σ x - σ' x| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hχ]
    have p1 := mul_nonneg hχ (abs_nonneg (μ x - μ' x))
    have p2 := mul_nonneg hχ (abs_nonneg (φ x - φ' x))
    have p3 := mul_nonneg hL0 (abs_nonneg (μ x - μ' x))
    have p4 := mul_nonneg hL0 (abs_nonneg (σ x - σ' x))
    have p5 := abs_nonneg (φ x - φ' x)
    have p6 := abs_nonneg (σ x - σ' x)
    linarith
  · refine (norm_le_three (C := C * (1 + 3 * S.χ + 2 * B)) hN2 ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    filter_upwards [c2, dF, dM, dG, a1, a2, a3, a4, ae_restrict_mem hΩm]
      with x h1 h2 h3 h4 h5 h6 h7 h8 hx
    rw [h1, h2, h3, h4]
    have e2 : S.α * (μt x - μt' x) + (φt x - φt' x) - (lμ x - lμ' x) =
        S.P (φ x) * (σ x + S.χ * (1 - φ x) - μ x) -
          S.P (φ' x) * (σ' x + S.χ * (1 - φ' x) - μ' x) := by
      linarith [h5.1, h6.1]
    rw [e2]
    exact abs_prol_sub_le hC0 hχ hB0 hP0 hP1
      ((bφ' x (subset_closure hx)).trans hρ.le) h7
      h8

/-- **Uniqueness of strong solutions** of the tumour system, given the Neumann eigenbasis. -/
private theorem strongSolution_unique {S : SystemData} (hS : S.Assumptions) {u : Control}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ (L2 S.Ω)} {lam : ι → ℝ}
    (hN : NSpec S.Ω e lam) {μ φ σ μ' φ' σ' : ℝ → E 3 → ℝ} (h : IsStrongSolution S u μ φ σ)
    (h' : IsStrongSolution S u μ' φ' σ') :
    Function.uncurry μ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry μ' ∧
      Function.uncurry φ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry φ' ∧
      Function.uncurry σ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry σ' := by
  have hΩ := hS.domain
  have hT := hS.T_pos
  obtain ⟨μt, φt, σt, lμ, lφ, lσ, tμ, tφ, tσ, bμ, bσ, vφ, iμ, iφ, iσ, eq⟩ := h
  obtain ⟨μt', φt', σt', lμ', lφ', lσ', tμ', tφ', tσ', bμ', bσ', vφ', iμ', iφ', iσ', eq'⟩ := h'
  obtain ⟨M, Mt, LM, hM, cM, cMt, cLM⟩ := exists_traj hΩ hT hN tμ
  obtain ⟨M', Mt', LM', hM', cM', cMt', cLM'⟩ := exists_traj hΩ hT hN tμ'
  obtain ⟨F, Ft, LF, hF, cF, cFt, cLF⟩ := exists_traj hΩ hT hN tφ.parabolic
  obtain ⟨F', Ft', LF', hF', cF', cFt', cLF'⟩ := exists_traj hΩ hT hN tφ'.parabolic
  obtain ⟨G, Gt, LG, hG, cG, cGt, cLG⟩ := exists_traj hΩ hT hN tσ
  obtain ⟨G', Gt', LG', hG', cG', cGt', cLG'⟩ := exists_traj hΩ hT hN tσ'
  have hl := hN.lam_nonneg
  obtain ⟨ρ₁, hρ₁, hρ₁', bφ⟩ := exists_sep_bound hΩ hT tφ.continuousOn vφ
  obtain ⟨ρ₂, hρ₂, hρ₂', bφ'⟩ := exists_sep_bound hΩ hT tφ'.continuousOn vφ'
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_potential hS (max_lt hρ₁' hρ₂')
  obtain ⟨C, hC0, hP0, hP1⟩ := exists_bound_P hS
  obtain ⟨B₁, hB₁, hbμ⟩ := exists_bound bμ'
  obtain ⟨B₂, hB₂, hbσ⟩ := exists_bound bσ'
  set B := max B₁ B₂ with hB
  have hB0 : 0 ≤ B := hB₁.trans (le_max_left _ _)
  have hχ := hS.χ_pos.le
  set N := (1 + S.χ + L) + C * (1 + 3 * S.χ + 2 * B) with hNdef
  have hN2 : 0 ≤ C * (1 + 3 * S.χ + 2 * B) := by positivity
  have hN1 : 0 ≤ 1 + S.χ + L := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hmem : (0 : ℝ) ∈ Icc 0 S.T := ⟨le_rfl, hT.le⟩
  have zero {Y Y' : ℝ → L2 S.Ω} {y y' : ℝ → E 3 → ℝ} {y₀ : E 3 → ℝ}
      (c : Y 0 =ᵐ[volume.restrict S.Ω] y 0) (c' : Y' 0 =ᵐ[volume.restrict S.Ω] y' 0)
      (i : y 0 =ᵐ[volume.restrict S.Ω] y₀) (i' : y' 0 =ᵐ[volume.restrict S.Ω] y₀) :
      Y 0 + (-1 : ℝ) • Y' 0 = 0 := by
    refine Lp.ext ?_
    filter_upwards [coe_diff (c.trans i) (c'.trans i'), Lp.coeFn_zero ℝ 2 (volume.restrict S.Ω)]
      with x h1 h2
    rw [h1, h2, sub_self, Pi.zero_apply]
  have hz := zero_of_system hl hS.α_pos hS.β_pos (χ := S.χ) hN0 hT.le
    (hF.add_smul hF' hl (-1)) (hM.add_smul hM' hl (-1)) (hG.add_smul hG' hl (-1))
    (zero (cF 0 hmem) (cF' 0 hmem) iφ iφ') (zero (cM 0 hmem) (cM' 0 hmem) iμ iμ')
    (zero (cG 0 hmem) (cG' 0 hmem) iσ iσ') (by
      have sl := Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioo 0 S.T))
        (ν := volume.restrict S.Ω) eq
      have sl' := Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioo 0 S.T))
        (ν := volume.restrict S.Ω) eq'
      have sμ := Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioo 0 S.T))
        (ν := volume.restrict S.Ω) hbμ
      have sσ := Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioo 0 S.T))
        (ν := volume.restrict S.Ω) hbσ
      have hΩm : MeasurableSet S.Ω := by
        obtain ⟨ρ, hρ, hΩe, -⟩ := hΩ.exists_definingFunction
        rw [hΩe]
        exact (isOpen_lt hρ.continuous continuous_const).measurableSet
      filter_upwards [ae_restrict_mem measurableSet_Ioo, sl, sl', sμ, sσ, cMt, cMt', cLM, cLM',
        cFt, cFt', cLF, cLF', cGt, cGt', cLG, cLG'] with t ht a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
        a12 a13 a14 a15 a16
      have ht' := Ioo_subset_Icc_self ht
      exact slice_system hΩm hχ (max_lt hρ₁' hρ₂') hL0 hL hC0 hP0 hP1 hB0
        (q₀ := fun x => S.h t x * u 0 t x) (q₁ := fun x => u 1 t x)
        (coe_diff (cF t ht') (cF' t ht')) (coe_diff (cM t ht') (cM' t ht'))
        (coe_diff (cG t ht') (cG' t ht')) (coe_diff a9 a10) (coe_diff a5 a6) (coe_diff a13 a14)
        (coe_diff a11 a12) (coe_diff a7 a8) (coe_diff a15 a16) a1 a2
        (a3.mono fun x hx => le_trans hx (le_max_left _ _))
        (a4.mono fun x hx => le_trans hx (le_max_right _ _))
        (fun x hx => (bφ t ht' x hx).trans (le_max_left _ _))
        (fun x hx => (bφ' t ht' x hx).trans (le_max_right _ _)))
  have fin {Y Y' : ℝ → L2 S.Ω} {y y' : ℝ → E 3 → ℝ}
      (c : ∀ t ∈ Icc 0 S.T, Y t =ᵐ[volume.restrict S.Ω] y t)
      (c' : ∀ t ∈ Icc 0 S.T, Y' t =ᵐ[volume.restrict S.Ω] y' t)
      (hy : AEStronglyMeasurable (Function.uncurry y) (spaceTimeMeasure S.Ω S.T))
      (hy' : AEStronglyMeasurable (Function.uncurry y') (spaceTimeMeasure S.Ω S.T))
      (hzz : ∀ t ∈ Icc 0 S.T, Y t + (-1 : ℝ) • Y' t = 0) :
      Function.uncurry y =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry y' := by
    refine (ae_iff_slices hy hy').2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have hd := coe_diff (c t ht') (c' t ht')
    rw [hzz t ht'] at hd
    filter_upwards [hd, Lp.coeFn_zero ℝ 2 (volume.restrict S.Ω)] with x h1 h2
    rw [h2, Pi.zero_apply] at h1
    exact (sub_eq_zero.1 h1.symm)
  exact ⟨fin cM cM' tμ.weakTimeDeriv.1.aestronglyMeasurable
      tμ'.weakTimeDeriv.1.aestronglyMeasurable fun t ht => (hz t ht).2.1,
    fin cF cF' tφ.parabolic.weakTimeDeriv.1.aestronglyMeasurable
      tφ'.parabolic.weakTimeDeriv.1.aestronglyMeasurable fun t ht => (hz t ht).1,
    fin cG cG' tσ.weakTimeDeriv.1.aestronglyMeasurable
      tσ'.weakTimeDeriv.1.aestronglyMeasurable fun t ht => (hz t ht).2.2⟩

end Domains.Biology.CancerGenomics.StrongSolution

end

open MeasureTheory Set
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SparsePhaseFieldControlWanted

/-- **Existence and uniqueness of strong solutions of the tumour system** (Sprekels and
Tröltzsch, Theorem 2.2). Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`),
and let `u` be a control with both components in `L^∞(Q)`. Then the state system has a strong
solution `(μ, φ, σ)` for `u` (`IsStrongSolution`), and any two strong solutions for `u` agree
almost everywhere on `Q` in each component.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, Theorem 2.2 and (2.4)–(2.6). -/
public theorem strongSolution_existsUnique {S : SystemData} (hS : S.Assumptions)
    {u : Control} (hu : ∀ i, MemLp (Function.uncurry (u i)) ⊤ (spaceTimeMeasure S.Ω S.T)) :
    (∃ μ φ σ, IsStrongSolution S u μ φ σ) ∧
      ∀ μ φ σ μ' φ' σ', IsStrongSolution S u μ φ σ → IsStrongSolution S u μ' φ' σ' →
        Function.uncurry μ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry μ' ∧
          Function.uncurry φ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry φ' ∧
          Function.uncurry σ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry σ' := by
  refine ⟨StrongSolution.exists_strongSolution hS hu, fun μ φ σ μ' φ' σ' h h' => ?_⟩
  obtain ⟨ι, _, e, lam, hN⟩ := StrongSolution.exists_nspec hS.domain
  exact StrongSolution.strongSolution_unique hS hN h h'

end WantedExt.Biology.CancerGenomics.SparsePhaseFieldControlWanted
