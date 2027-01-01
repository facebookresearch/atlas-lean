/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix
import MathlibExt.Probability.Statistics.VectorInference
import MathlibExt.Probability.Statistics.Slutsky

/-!
# Efficiency of data-driven one-step ODE estimation

For a fixed finite grid of root-n consistent preliminary estimates, the selected Newton and
Gauss–Newton estimates have the same first-order expansion in the score at the true parameter.
Their scaled errors converge in distribution to the centered Gaussian with covariance equal
to the inverse least-squares information.
-/

@[expose] public section

namespace WantedExt.Biology.OneStepODEEfficiencyWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace ENNReal Matrix

/-- The parameter space `ℝ^d × ℝ^p ≅ ℝ^{d+p}` with the Euclidean norm: a vector `η = (ξ, θ)` of
`d` initial-state coordinates `ξ` followed by `p` dynamical parameter coordinates `θ`. -/
abbrev Parameter (d p : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin p)

/-- The state space `ℝ^d` of the ODE, with the Euclidean norm. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- For `x(η, t) ∈ ℝ^d`, the `d × (d+p)` matrix `J(η, t)` with entries
`J_{ia} = ∂x_i(η, t)/∂η_a`, the derivative of `η ↦ x(η, t)` at `η` in the standard bases;
`J(η, t) = 0` when that map is not differentiable at `η`. -/
noncomputable def jacobian (d p : ℕ) (x : Parameter d p → ℝ → State d)
    (η : Parameter d p) (t : ℝ) : Matrix (Fin d) (Fin d ⊕ Fin p) ℝ :=
  fun i a => (fderiv ℝ (fun v => x v t) η (EuclideanSpace.single a 1)) i

/-- The observations `Y_j = x(η₀, t_j) + ε_j ∈ ℝ^d`, that is `Y_{ij} = x_i(η₀, t_j) + ε_{ij}`,
where `η₀` is the true parameter, `t_j` the observation times and `ε_{ij}` the measurement
errors. -/
noncomputable def observations {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : State d :=
  x η₀ (times j ω) + WithLp.toLp 2 (fun i => errors (i, j) ω)

/-- The least-squares score `Ψ_n(η) = ∑_{j=0}^{n-1} J(η, t_j)ᵀ (Y_j - x(η, t_j))`. -/
noncomputable def score {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : Parameter d p :=
  ∑ j ∈ Finset.range n,
    (fderiv ℝ (fun v => x v (times j ω)) η).adjoint
      (observations d p x η₀ times errors j ω - x η (times j ω))

/-- The `(d+p) × (d+p)` matrix with entries `∂(Ψ_n)_a/∂η_b (η)`, the derivative of the score
at `η`; it is the zero matrix where `Ψ_n` is not differentiable at `η`. -/
noncomputable def scoreDerivative {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ :=
  fun a b => (fderiv ℝ (score d p x η₀ times errors n ω) η
    (EuclideanSpace.single b 1)) a

/-- `G_n(η) = -∑_{j=0}^{n-1} J(η, t_j)ᵀ J(η, t_j)`, the negative empirical Gram matrix of the
parameter Jacobians at the observation times. -/
noncomputable def gaussNewtonMatrix {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (times : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ :=
  -∑ j ∈ Finset.range n,
    (jacobian d p x η (times j ω)).transpose * jacobian d p x η (times j ω)

/-- One correction step `η - A⁻¹ Ψ_n(η)`, where `A` is either the score derivative
`∂Ψ_n/∂η (η)` (the empirical Newton step) or `G_n(η)` (the Gauss–Newton step); when `A` is
singular, `A⁻¹` is taken to be `0`, so the step returns `η`. -/
noncomputable def oneStep {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (gaussNewton : Bool) (n : ℕ) (ω : Ω) (η : Parameter d p) : Parameter d p :=
  let A := if gaussNewton then gaussNewtonMatrix d p x times n ω η
    else scoreDerivative d p x η₀ times errors n ω η
  η - Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (score d p x η₀ times errors n ω η)

/-- The residual sum of squares
`R_n(η) = ∑_{j=0}^{n-1} ‖Y_j - x(η, t_j)‖² = ∑_{i=1}^{d} ∑_{j=0}^{n-1} (Y_{ij} - x_i(η, t_j))²`. -/
noncomputable def residualSumSquares {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : ℝ :=
  ∑ j ∈ Finset.range n, ‖observations d p x η₀ times errors j ω - x η (times j ω)‖ ^ 2

/-- For smoothing parameters `ρ_n(k)`, `k` in a finite index set of size `N`, the `k`-th
candidate is the one-step correction (Newton or Gauss–Newton) started at the preliminary
estimator `η̂_{ρ_n(k)}`. -/
noncomputable def candidate {Ω : Type*} (d p N : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (grid : ℕ → Fin N → ℝ) (preliminary : ℕ → ℝ → Ω → Parameter d p)
    (r : Bool) (n : ℕ) (k : Fin N) (ω : Ω) : Parameter d p :=
  oneStep d p x η₀ times errors r n ω (preliminary n (grid n k) ω)

/-- Given a data-dependent index `k̂_n` among the `N` smoothing parameters, the `k̂_n`-th
candidate. The efficiency theorem takes `k̂_n` to minimize the residual sum of squares over the
`N` candidates. -/
noncomputable def selected {Ω : Type*} (d p N : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (grid : ℕ → Fin N → ℝ) (preliminary : ℕ → ℝ → Ω → Parameter d p)
    (choose : Bool → ℕ → Ω → Fin N) (r : Bool) (n : ℕ) (ω : Ω) : Parameter d p :=
  candidate d p N x η₀ times errors grid preliminary r n (choose r n ω) ω

/-- Least-squares information: the time-law mean of the Jacobian Gram matrix divided by
noise variance. -/
noncomputable def information (d p : ℕ) (x : Parameter d p → ℝ → State d)
    (timeLaw : Measure ℝ) (σ₂ : ℝ) (η : Parameter d p) :
    Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ :=
  fun a b => σ₂⁻¹ * ∫ t, ∑ i : Fin d,
    jacobian d p x η t i a * jacobian d p x η t i b ∂timeLaw

/-- Root-n consistency, expressed as eventual boundedness in probability of the scaled error. -/
def RootNConsistent {Ω : Type*} [MeasurableSpace Ω] (d p : ℕ) (P : Measure Ω)
    (η₀ : Parameter d p) (estimate : ℕ → Ω → Parameter d p) : Prop :=
  ∀ δ : ENNReal, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
    P {ω | C < ‖Real.sqrt (n : ℝ) • (estimate n ω - η₀)‖} < δ

/-- Root-n scaling of the error about the true parameter. -/
noncomputable def scaledError {Ω : Type*} (d p : ℕ) (η₀ : Parameter d p)
    (estimate : ℕ → Ω → Parameter d p) (n : ℕ) (ω : Ω) : Parameter d p :=
  Real.sqrt (n : ℝ) • (estimate n ω - η₀)

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Pairing two independent processes with independent coordinates preserves independence
across observation indices. -/
private lemma iIndepFun_pair {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X : ℕ → Ω → A} {Y : ℕ → Ω → B}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hmX : ∀ j, AEMeasurable (X j) P) (hmY : ∀ j, AEMeasurable (Y j) P)
    (hXY : IndepFun (fun ω j => X j ω) (fun ω j => Y j ω) P) :
    iIndepFun (fun j ω => (X j ω, Y j ω)) P := by
  classical
  rw [iIndepFun_iff_finset]
  intro s
  let U : Ω → (s → A) := fun ω i => X i ω
  let V : Ω → (s → B) := fun ω i => Y i ω
  have hu : AEMeasurable U P := aemeasurable_pi_iff.2 fun i => hmX i
  have hv : AEMeasurable V P := aemeasurable_pi_iff.2 fun i => hmY i
  have huv : IndepFun U V P := hXY.comp (φ := fun (a : ℕ → A) (i : s) => a i)
    (ψ := fun (b : ℕ → B) (i : s) => b i)
    (by fun_prop) (by fun_prop)
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B s
  exact (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (i : s) ω => (X i ω, Y i ω)) (fun i => (hmX i).prodMk (hmY i))).2 (by
      change P.map (e.symm ∘ fun ω => (U ω, V ω)) =
        Measure.pi fun i : s => P.map (fun ω => (X i ω, Y i ω))
      rw [← AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable (hu.prodMk hv),
        huv.map_prod_eq_prod_map_map hu hv]
      have hx := (hX.restrict s).map_fun_eq_pi_map fun i : s => hmX i
      have hy := (hY.restrict s).map_fun_eq_pi_map fun i : s => hmY i
      change Measure.map e.symm ((P.map U).prod (P.map V)) = _
      rw [show P.map U = _ from hx, show P.map V = _ from hy]
      have hp (i : s) : P.map (fun ω => (X i ω, Y i ω)) =
          (P.map (X i)).prod (P.map (Y i)) :=
        (hXY.comp (measurable_pi_apply (i : ℕ))
          (measurable_pi_apply (i : ℕ))).map_prod_eq_prod_map_map (hmX i) (hmY i)
      simp_rw [hp]
      let instX (i : s) : IsProbabilityMeasure (P.map (X i)) :=
        (Measure.isProbabilityMeasure_map_iff (hmX i)).2 inferInstance
      let instY (i : s) : IsProbabilityMeasure (P.map (Y i)) :=
        (Measure.isProbabilityMeasure_map_iff (hmY i)).2 inferInstance
      exact (measurePreserving_arrowProdEquivProdArrow A B s
        (fun i => P.map (X i)) (fun i => P.map (Y i))).symm.map_eq)

/-- Group all noise coordinates observed at the same time. -/
private lemma errorVector_laws {d : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {e : Fin d × ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (e i) μ P) (hind : iIndepFun e P) :
    let E : ℕ → Ω → (Fin d → ℝ) := fun j ω i => e (i, j) ω
    (∀ j, HasLaw (E j) (Measure.pi fun _ : Fin d => μ) P) ∧ iIndepFun E P := by
  intro E
  have hm (j : ℕ) : AEMeasurable (E j) P :=
    aemeasurable_pi_iff.2 fun i => (hlaw (i, j)).aemeasurable
  have hE (j : ℕ) : HasLaw (E j) (Measure.pi fun _ : Fin d => μ) P := by
    refine ⟨hm j, ?_⟩
    have hi : Function.Injective (fun i : Fin d => (i, j)) := fun a b h => congrArg Prod.fst h
    have h := (hind.precomp hi).map_fun_eq_pi_map fun i => (hlaw (i, j)).aemeasurable
    simpa only [(hlaw _).map_eq] using h
  refine ⟨hE, (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hm).2 ?_⟩
  have hswap : iIndepFun (fun (i : ℕ × Fin d) ω => e (i.2, i.1) ω) P :=
    hind.precomp (Equiv.prodComm ℕ (Fin d)).injective
  have hall := hswap.map_fun_eq_infinitePi_map₀' fun (i : ℕ × Fin d) =>
    (hlaw (i.2, i.1)).aemeasurable
  change P.map (fun ω (i : ℕ × Fin d) => e (i.2, i.1) ω) = _ at hall
  simp only [(hlaw _).map_eq] at hall
  let c := MeasurableEquiv.curry ℕ (Fin d) ℝ
  change P.map (c ∘ fun ω (i : ℕ × Fin d) => e (i.2, i.1) ω) = _
  rw [← AEMeasurable.map_map_of_aemeasurable c.measurable.aemeasurable
    (aemeasurable_pi_iff.2 fun i => (hlaw (i.2, i.1)).aemeasurable), hall]
  simp_rw [(hE _).map_eq, ← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_curry (fun _ _ => μ)

end Sample

section Derivatives

open ContinuousLinearMap

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

omit [CompleteSpace E] [CompleteSpace S] in
/-- Continuity of the first derivative in the parameter and the time jointly. -/
private lemma continuousOn_firstDerivative {x : E → ℝ → S} {U : Set E} {I : Set ℝ}
    (h : ContinuousOn (fun q : E × ℝ => iteratedFDeriv ℝ 1 (x · q.2) q.1) (U ×ˢ I)) :
    ContinuousOn (fun q : E × ℝ => fderiv ℝ (x · q.2) q.1) (U ×ˢ I) := by
  refine ((continuousMultilinearCurryFin1 ℝ E S).continuous.comp_continuousOn h).congr ?_
  intro q _
  ext v
  simp

omit [CompleteSpace E] [CompleteSpace S] in
/-- Continuity of the parameter derivative of the Jacobian as a continuous linear map. -/
private lemma continuousOn_secondDerivative {x : E → ℝ → S} {U : Set E} {I : Set ℝ}
    (h : ContinuousOn (fun q : E × ℝ => iteratedFDeriv ℝ 2 (x · q.2) q.1) (U ×ˢ I)) :
    ContinuousOn (fun q : E × ℝ => fderiv ℝ (fun v => fderiv ℝ (x · q.2) v) q.1)
      (U ×ˢ I) := by
  refine (((continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] S)).continuous.comp
    (continuousMultilinearCurryRightEquiv' ℝ 1 E S).continuous).comp_continuousOn h).congr ?_
  intro q _
  change _ = continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] S)
    (continuousMultilinearCurryRightEquiv' ℝ 1 E S (iteratedFDeriv ℝ 2 (x · q.2) q.1))
  have hh := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := 1)
    (f := (fun v => x v q.2)) (x := q.1)
  simp only [Function.comp_apply] at hh
  rw [hh]
  ext v
  simp

/-- The real adjoint as a continuous linear map between operator spaces. -/
private noncomputable def adjointL : (E →L[ℝ] S) →L[ℝ] S →L[ℝ] E :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) :
    (E →L[ℝ] S) ≃ₗᵢ⋆[ℝ] (S →L[ℝ] E)).toLinearIsometry.toContinuousLinearMap

/-- The derivative of the adjoint Jacobian, with the residual in the first slot. -/
private noncomputable def adjointDerivative (x : E → S) (a : E) :
    S →L[ℝ] E →L[ℝ] E :=
  (adjointL.comp (fderiv ℝ (fderiv ℝ x) a)).flip

/-- The score derivative is affine in the observational noise. -/
private lemma hasFDerivAt_observationScore {x : E → S} {a : E} {y : S}
    (hx : DifferentiableAt ℝ x a)
    (hJ : DifferentiableAt ℝ (fderiv ℝ x) a) :
    HasFDerivAt (fun v => (fderiv ℝ x v).adjoint (y - x v))
      ((fderiv ℝ x a).adjoint.comp (-fderiv ℝ x a) +
        adjointDerivative x a (y - x a)) a := by
  have ha := (adjointL (E := E) (S := S)).hasFDerivAt.comp a hJ.hasFDerivAt
  exact ha.clm_apply (hx.hasFDerivAt.const_sub y)

end Derivatives

section MatrixCoordinates

open Matrix ContinuousLinearMap

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]

/-- The square matrix of an endomorphism in the Euclidean coordinate basis. -/
private noncomputable def coordinates :
    (EuclideanSpace ℝ a →L[ℝ] EuclideanSpace ℝ a) →L[ℝ] Matrix a a ℝ :=
  (toEuclideanCLM (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toContinuousLinearMap

private lemma coordinates_apply (A : EuclideanSpace ℝ a →L[ℝ] EuclideanSpace ℝ a)
    (i j : a) : coordinates A i j = A (EuclideanSpace.single j 1) i := by
  change ((toEuclideanCLM (𝕜 := ℝ)).symm A) i j = _
  generalize h : (toEuclideanCLM (𝕜 := ℝ)).symm A = B
  have hA : toEuclideanCLM (𝕜 := ℝ) B = A := by rw [← h, StarAlgEquiv.apply_symm_apply]
  rw [← hA]
  change B i j = (B *ᵥ WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) i
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply, Finset.sum_ite_eq']

private lemma toEuclideanCLM_coordinates
    (A : EuclideanSpace ℝ a →L[ℝ] EuclideanSpace ℝ a) :
    toEuclideanCLM (𝕜 := ℝ) (coordinates A) = A :=
  StarAlgEquiv.apply_symm_apply _ _

/-- The Gram matrix in Euclidean coordinates. -/
private lemma coordinates_adjoint_comp (J : EuclideanSpace ℝ a →L[ℝ] EuclideanSpace ℝ b) :
    coordinates (J.adjoint.comp J) =
      (Matrix.of (fun i j => J (EuclideanSpace.single j 1) i)).transpose *
        Matrix.of (fun i j => J (EuclideanSpace.single j 1) i) := by
  ext i j
  rw [coordinates_apply]
  have hcoord (v : EuclideanSpace ℝ a) : ⟪v, EuclideanSpace.single i 1⟫ = v i := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  rw [← hcoord, ContinuousLinearMap.comp_apply, adjoint_inner_left]
  simp [Matrix.mul_apply, PiLp.inner_apply]

/-- Rescaling by a nonzero scalar commutes with matrix inversion after inverting the
scalar. This also covers the zero inverse assigned to a singular matrix. -/
private lemma inv_smul_real (A : Matrix a a ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · simpa only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] using
      A.inv_smul' (Units.mk0 c hc) hA
  · have h : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, not_not]
      have hz : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hA
      simp [hz]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
      Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]

end MatrixCoordinates

section Localization

variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Boundedness in probability of a sequence converging in distribution. -/
private lemma boundedInProbability {Z : ℕ → Ω → E} {μ : Measure E}
    [IsProbabilityMeasure μ]
    (hZ : TendstoInDistribution Z atTop id (fun _ => P) μ) :
    ∀ δ : ENNReal, 0 < δ → ∃ C > (0 : ℝ), ∀ᶠ n in atTop, P {ω | C < ‖Z n ω‖} < δ := by
  intro δ hδ
  let s (n : ℕ) : Set E := {x | (n : ℝ) ≤ ‖x‖}
  have hs : (⋂ n : ℕ, s n) = ∅ := by
    ext x
    simp only [s, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact fun h => hn.not_ge (h n)
  have hlim : Tendsto (fun n => μ (s n)) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : NullMeasurableSet (s n) μ :=
      (measurableSet_le measurable_const continuous_norm.measurable).nullMeasurableSet
    have hanti : Antitone s := by
      intro i j hij x hx
      change (j : ℝ) ≤ ‖x‖ at hx
      change (i : ℝ) ≤ ‖x‖
      exact (by exact_mod_cast hij : (i : ℝ) ≤ j).trans hx
    change Tendsto ((⇑μ : Set E → ENNReal) ∘ s) atTop (𝓝 0)
    simpa only [hs, measure_empty] using
      tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 _ hδ).exists
  let B : Set E := {x | (n : ℝ) ≤ ‖x‖}
  have hB : IsClosed B := isClosed_le continuous_const continuous_norm
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hZ.tendsto hB
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  have hev := eventually_lt_of_limsup_lt (hport.trans_lt hn)
  refine ⟨(n : ℝ) + 1, by positivity, hev.mono fun j hj => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable j) hB.measurableSet] at hj
  refine lt_of_le_of_lt (measure_mono ?_) hj
  intro ω hω
  change (n : ℝ) + 1 < ‖Z j ω‖ at hω
  change (n : ℝ) ≤ ‖Z j ω‖
  linarith

/-- An approximation that holds eventually almost surely on every bounded part of two
sequences bounded in probability holds in probability on the whole space. -/
private lemma tendstoInMeasure_of_boundedParts [SecondCountableTopology E]
    {R : ℕ → Ω → E} {u v : ℕ → Ω → ℝ}
    (hR : ∀ n, AEMeasurable (R n) P) (hu : ∀ n, AEMeasurable (u n) P)
    (hv : ∀ n, AEMeasurable (v n) P)
    (huBound : ∀ δ : ENNReal, 0 < δ → ∃ C > (0 : ℝ),
      ∀ᶠ n in atTop, P {ω | C < u n ω} < δ)
    (hvBound : ∀ δ : ENNReal, 0 < δ → ∃ C > (0 : ℝ),
      ∀ᶠ n in atTop, P {ω | C < v n ω} < δ)
    (hsmall : ∀ C > 0, ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop,
      u n ω ≤ C → v n ω ≤ C → ‖R n ω‖ < ε) :
    TendstoInMeasure P R atTop 0 := by
  classical
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [Pi.zero_apply, sub_zero]
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, fun a ha => ?_⟩
  have ha₃ : 0 < a / 3 := ENNReal.div_pos ha.ne' (by norm_num)
  obtain ⟨C₁, hC₁, hu₁⟩ := huBound (a / 3) ha₃
  obtain ⟨C₂, hC₂, hv₂⟩ := hvBound (a / 3) ha₃
  let C := max C₁ C₂
  let W (n : ℕ) := ({ω | u n ω ≤ C} ∩ {ω | v n ω ≤ C}).indicator (R n)
  have hW (n : ℕ) : AEStronglyMeasurable (W n) P :=
    (hR n).aestronglyMeasurable.indicator₀
      ((nullMeasurableSet_le (hu n) aemeasurable_const).inter
        (nullMeasurableSet_le (hv n) aemeasurable_const))
  have hWlim : TendstoInMeasure P W atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae hW
    filter_upwards [hsmall C (lt_of_lt_of_le hC₁ (le_max_left ..))] with ω hω
    apply Metric.tendsto_atTop.2
    intro e he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω e he)
    refine ⟨N, fun n hn => ?_⟩
    by_cases hg : u n ω ≤ C ∧ v n ω ≤ C
    · simpa [W, Set.indicator, hg, dist_eq_norm] using hN n hn hg.1 hg.2
    · simp [W, hg, he]
  have hw := (tendsto_order.1 (tendstoInMeasure_iff_norm.1 hWlim ε hε)).2 _ ha₃
  filter_upwards [hu₁, hv₂, hw] with n h₁ h₂ h₃
  have hsub : {ω | ε ≤ ‖R n ω‖} ⊆
      {ω | C₁ < u n ω} ∪ {ω | C₂ < v n ω} ∪ {ω | ε ≤ ‖W n ω - 0‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at *
    by_cases h₁ : C₁ < u n ω
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : C₂ < v n ω
    · exact Or.inl (Or.inr h₂)
    have hg : u n ω ≤ C ∧ v n ω ≤ C :=
      ⟨(le_of_not_gt h₁).trans (le_max_left ..), (le_of_not_gt h₂).trans (le_max_right ..)⟩
    exact Or.inr (by simpa [W, Set.indicator, hg] using hω)
  refine (measure_mono hsub).trans_lt ?_
  refine (measure_union_le _ _).trans_lt ?_
  refine (add_le_add_left (measure_union_le _ _) _).trans_lt ?_
  have hsum : a / 3 + a / 3 + a / 3 = a := by
    rw [← two_mul, ← add_one_mul, show (2 : ENNReal) + 1 = 3 by norm_num,
      mul_comm, ENNReal.div_mul_cancel] <;> norm_num
  rw [← hsum]
  exact ENNReal.add_lt_add (ENNReal.add_lt_add h₁ h₂) (by simpa using h₃)

end Localization

section Approximation

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a root-n neighborhood, the derivative and inverse correction limits give a uniform
linear expansion of the scaled one-step estimate. -/
private lemma oneStep_approximation {a : E} {f : ℕ → E → E}
    {K : ℕ → E → E →L[ℝ] E} {D L : E →L[ℝ] E}
    (hD : Tendsto (fun q : ℕ × E => fderiv ℝ (f q.1) q.2) (atTop ×ˢ 𝓝 a) (𝓝 D))
    (hK : Tendsto (fun q : ℕ × E => K q.1 q.2) (atTop ×ˢ 𝓝 a) (𝓝 L))
    (hL : ∀ u, L (D u) = u)
    (hf : ∀ᶠ q : ℕ × E in atTop ×ˢ 𝓝 a, DifferentiableAt ℝ (f q.1) q.2)
    (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : E, ‖√(n : ℝ) • (b - a)‖ ≤ C →
      ‖√(n : ℝ) • f n a‖ ≤ C →
      ‖√(n : ℝ) • (b - K n b (f n b) - a) + L (√(n : ℝ) • f n a)‖ < ε := by
  let m := C * (2 + ‖D‖ + ‖L‖)
  have hm : 0 < m := by dsimp [m]; positivity
  let e := min 1 (ε / (2 * m))
  have he : 0 < e := lt_min zero_lt_one (div_pos hε (by positivity))
  have he₁ : e ≤ 1 := min_le_left ..
  have heε : e * m < ε := by
    calc
      e * m ≤ (ε / (2 * m)) * m := mul_le_mul_of_nonneg_right (min_le_right ..) hm.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have h := (hf.and (hD.eventually (Metric.ball_mem_nhds D he))).and
    (hK.eventually (Metric.ball_mem_nhds L he))
  obtain ⟨s, hs, t, ht, hst⟩ := eventually_prod_iff.1 h
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 ht
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs, hroot.eventually (eventually_ge_atTop (C / ρ + 1))] with n hn hnr
  intro b hb hz
  have hη : b ∈ Metric.ball a ρ := by
    simp only [Metric.mem_ball, dist_eq_norm]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
    by_contra! hc
    have hl := mul_le_mul hnr hc hρ.le (by positivity)
    rw [add_mul, div_mul_cancel₀ _ hρ.ne', one_mul] at hl
    linarith
  have htd : ∀ b ∈ Metric.ball a ρ, DifferentiableAt ℝ (f n) b ∧
      ‖fderiv ℝ (f n) b - D‖ ≤ e := by
    intro b hb
    have hh := (hst hn (hρt hb)).1
    exact ⟨hh.1, (by simpa [Metric.mem_ball, dist_eq_norm] using hh.2 :
      ‖fderiv ℝ (f n) b - D‖ < e).le⟩
  have hk : ‖K n b - L‖ ≤ e := by
    have hh := (hst hn (hρt hη)).2
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hh : ‖K n b - L‖ < e).le
  have hk' : ‖K n b‖ ≤ ‖L‖ + 1 := by
    calc
      ‖K n b‖ = ‖(K n b - L) + L‖ := by rw [sub_add_cancel]
      _ ≤ ‖K n b - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ ‖L‖ + 1 := by linarith
  have htaylor : ‖f n b - f n a - D (b - a)‖ ≤ e * ‖b - a‖ := by
    have hh := (convex_ball a ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => f n v - D v)
      (fun v hv => (((htd v hv).1.hasFDerivAt).sub D.hasFDerivAt).hasFDerivWithinAt)
      (fun v hv => (htd v hv).2) (Metric.mem_ball_self hρ) hη
    convert hh using 2
    rw [map_sub]
    abel
  let B := √(n : ℝ) • (b - a)
  let Z := √(n : ℝ) • f n a
  let R := √(n : ℝ) • (f n b - f n a - D (b - a))
  have hR : ‖R‖ ≤ e * C := by
    calc
      ‖R‖ ≤ ‖√(n : ℝ)‖ * (e * ‖b - a‖) := by
        rw [norm_smul]
        gcongr
      _ = e * ‖B‖ := by rw [show ‖B‖ = ‖√(n : ℝ)‖ * ‖b - a‖ from norm_smul ..]; ring
      _ ≤ e * C := by gcongr
  have hdecomp : √(n : ℝ) • f n b = (Z + D B) + R := by
    rw [show D B = √(n : ℝ) • D (b - a) from D.map_smul _ _]
    simp only [Z, R, smul_sub]
    abel
  have heq : √(n : ℝ) • (b - K n b (f n b) - a) + L Z =
      -((K n b - L) (Z + D B)) - K n b R := by
    rw [show b - K n b (f n b) - a = b - a - K n b (f n b) by abel,
      smul_sub, ← map_smul, hdecomp]
    simp only [sub_apply, map_add, hL]
    change B - _ + _ = _
    abel
  rw [heq]
  have hZB : ‖Z + D B‖ ≤ C + ‖D‖ * C :=
    (norm_add_le ..).trans (add_le_add hz ((D.le_opNorm _).trans (by gcongr)))
  calc
    _ ≤ ‖(K n b - L) (Z + D B)‖ + ‖K n b R‖ := by
      simpa only [norm_neg] using norm_sub_le (-((K n b - L) (Z + D B))) (K n b R)
    _ ≤ e * (C + ‖D‖ * C) + (‖L‖ + 1) * (e * C) := by
      apply add_le_add
      · exact ((K n b - L).le_opNorm _).trans (by gcongr)
      · exact ((K n b).le_opNorm _).trans (by gcongr)
    _ = e * m := by dsimp [m]; ring
    _ < ε := heε

end Approximation

section Averaging

open ContinuousLinearMap

variable {E S V : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The empirical average of the first observations. -/
private noncomputable def average {W : Type*} [AddCommMonoid W] [SMul ℝ W]
    (n : ℕ) (f : ℕ → W) : W :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, f j

/-- Continuity of the two coefficients of an affine observation term yields local uniform
convergence of averages from convergence at the true parameter and a bounded noise average. -/
private lemma tendsto_affineAverage {U : Set E} {I : Set ℝ} {a : E} (ha : a ∈ U)
    (hU : IsOpen U) (hI : IsCompact I) {t : ℕ → ℝ} (ht : ∀ j, t j ∈ I) (z : ℕ → S)
    {A : E × ℝ → V} {B : E × ℝ → S →L[ℝ] V}
    (hA : ContinuousOn A (U ×ˢ I)) (hB : ContinuousOn B (U ×ˢ I))
    {D : V} {m : ℝ}
    (hbase : Tendsto (fun n => average n (fun j => A (a, t j) + B (a, t j) (z j))) atTop (𝓝 D))
    (henv : Tendsto (fun n => average n (fun j => 1 + ‖z j‖)) atTop (𝓝 m)) :
    Tendsto (fun q : ℕ × E =>
      average q.1 (fun j => A (q.2, t j) + B (q.2, t j) (z j))) (atTop ×ˢ 𝓝 a) (𝓝 D) := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds ha)
  let K := Metric.closedBall a (r / 2) ×ˢ I
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hI
  have hKU : K ⊆ U ×ˢ I := Set.prod_mono
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU) Set.Subset.rfl
  have hu := hK.uniformContinuousOn_of_continuous ((hA.prodMk hB).mono hKU)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let M := |m| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let e := ε / (2 * M)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 hu e he
  let ρ := min δ (r / 2)
  have hρ : 0 < ρ := lt_min hδ (half_pos hr)
  have h₁ := hbase.eventually (Metric.ball_mem_nhds D (half_pos hε))
  have h₂ := henv.eventually (Metric.ball_mem_nhds m zero_lt_one)
  refine eventually_prod_iff.2 ⟨_, h₁.and h₂, _, Metric.ball_mem_nhds a hρ, ?_⟩
  intro n hn b hb
  have hnb : ‖average n (fun j => A (a, t j) + B (a, t j) (z j)) - D‖ < ε / 2 := by
    simpa only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm] using hn.1
  have hne : average n (fun j => 1 + ‖z j‖) ≤ M := by
    have h : |average n (fun j => 1 + ‖z j‖) - m| < 1 := by
      simpa only [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] using hn.2
    have hh := (abs_lt.1 h).2
    dsimp [M]
    linarith [le_abs_self m]
  have hba := Metric.mem_ball.1 hb
  have hc (j : ℕ) : ‖A (b, t j) - A (a, t j)‖ ≤ e ∧
      ‖B (b, t j) - B (a, t j)‖ ≤ e := by
    have hbK : (b, t j) ∈ K := ⟨Metric.mem_closedBall.2
      (hba.le.trans (min_le_right ..)), ht j⟩
    have haK : (a, t j) ∈ K := ⟨Metric.mem_closedBall_self (by positivity), ht j⟩
    have hd : dist (b, t j) (a, t j) < δ := by
      simpa [Prod.dist_eq, max_eq_left (dist_nonneg : 0 ≤ dist b a)] using
        hba.trans_le (min_le_left δ (r / 2))
    have h := hδu _ hbK _ haK hd
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h
    exact ⟨h.1.le, h.2.le⟩
  have hs (j : ℕ) :
      ‖(A (b, t j) + B (b, t j) (z j)) - (A (a, t j) + B (a, t j) (z j))‖ ≤
        e * (1 + ‖z j‖) := by
    rw [show (A (b, t j) + B (b, t j) (z j)) - (A (a, t j) + B (a, t j) (z j)) =
      (A (b, t j) - A (a, t j)) + (B (b, t j) - B (a, t j)) (z j) by
        simp only [sub_apply]; abel]
    refine (norm_add_le ..).trans ?_
    rw [mul_add, mul_one]
    exact add_le_add (hc j).1 (((B (b, t j) - B (a, t j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hc j).2 (norm_nonneg _)))
  have hdiff : ‖average n (fun j => A (b, t j) + B (b, t j) (z j)) -
      average n (fun j => A (a, t j) + B (a, t j) (z j))‖ ≤ ε / 2 := by
    unfold average
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, e * (1 + ‖z j‖) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hs j))
          (by positivity)
      _ = e * average n (fun j => 1 + ‖z j‖) := by
        rw [← Finset.mul_sum]; simp only [average, smul_eq_mul]; ring
      _ ≤ e * M := by gcongr
      _ = ε / 2 := by dsimp [e]; field_simp
  rw [dist_eq_norm]
  let v := average n (fun j => A (b, t j) + B (b, t j) (z j))
  let w := average n (fun j => A (a, t j) + B (a, t j) (z j))
  change ‖v - D‖ < ε
  have hh : ‖v - D‖ ≤ ‖v - w‖ + ‖w - D‖ := by
    rw [show v - D = (v - w) + (w - D) by abel]
    exact norm_add_le _ _
  exact hh.trans_lt ((add_lt_add_of_le_of_lt hdiff hnb).trans_le (by linarith))

end Averaging

section Moments

open ContinuousLinearMap Matrix

variable {d : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Embed the error coordinates in the Euclidean state space. -/
private noncomputable def noise (e : Fin d → ℝ) : State d := WithLp.toLp 2 e

private lemma continuous_noise : Continuous (noise (d := d)) := by
  unfold noise
  fun_prop

private lemma noise_memLp (h₂ : MemLp (fun e : ℝ => e) 2 ν) :
    MemLp (noise (d := d)) 2 (Measure.pi fun _ : Fin d => ν) := by
  refine memLp_piLp_iff.2 fun i => ?_
  exact h₂.comp_measurePreserving (measurePreserving_eval _ i)

private lemma integral_noise (h₂ : MemLp (fun e : ℝ => e) 2 ν)
    (h₀ : ∫ e, e ∂ν = 0) : ∫ e, noise (d := d) e ∂(Measure.pi fun _ : Fin d => ν) = 0 := by
  ext i
  rw [eval_integral_piLp (fun i => ((noise_memLp h₂).eval_piLp i).integrable one_le_two)]
  simpa [noise, h₀] using (measurePreserving_eval (fun _ : Fin d => ν) i).hasLaw.integral_comp
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun e : ℝ => e) ν)

/-- The variance of a projection of the isotropic noise vector. -/
private lemma integral_noise_inner_sq (h₂ : MemLp (fun e : ℝ => e) 2 ν)
    (h₀ : ∫ e, e ∂ν = 0) {σ₂ : ℝ} (hσ : variance (fun e : ℝ => e) ν = σ₂)
    (w : State d) : ∫ e, ⟪noise e, w⟫ ^ 2 ∂(Measure.pi fun _ : Fin d => ν) =
      σ₂ * ‖w‖ ^ 2 := by
  have hL := (noise_memLp (d := d) h₂).inner_const (𝕜 := ℝ) w
  have hmean : ∫ e, ⟪noise e, w⟫ ∂(Measure.pi fun _ : Fin d => ν) = 0 := by
    have hi : Integrable (noise (d := d)) (Measure.pi fun _ : Fin d => ν) :=
      (noise_memLp h₂).integrable one_le_two
    calc
      _ = ∫ e, (innerSL ℝ w) (noise e) ∂(Measure.pi fun _ : Fin d => ν) :=
        integral_congr_ae (ae_of_all _ fun e => (real_inner_comm (noise e) w).symm)
      _ = 0 := by rw [(innerSL ℝ w).integral_comp_comm hi, integral_noise h₂ h₀, map_zero]
  rw [← variance_of_integral_eq_zero hL.aemeasurable hmean]
  have he : (fun e => ⟪noise e, w⟫) = ∑ i : Fin d, fun e => w i * e i := by
    funext e
    simp [noise, PiLp.inner_apply]
  rw [he, variance_sum_pi (X := fun i e => w i * e) (fun i => h₂.const_mul (w i))]
  calc
    _ = ∑ i : Fin d, (w i) ^ 2 * σ₂ := Finset.sum_congr rfl fun i _ =>
      (variance_const_mul (w i) (fun e : ℝ => e) ν).trans (by rw [hσ])
    _ = _ := by
      rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs, mul_comm]

variable {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]

/-- A bounded continuous family of linear maps applied to the square-integrable noise
has a finite second moment. -/
private lemma memLp_noise_apply {B : ℝ → State d →L[ℝ] V} (hB : Continuous B)
    {M : ℝ} (hM : ∀ t, ‖B t‖ ≤ M) (h₂ : MemLp (fun e : ℝ => e) 2 ν) :
    MemLp (fun q : ℝ × (Fin d → ℝ) => B q.1 (noise q.2)) 2
      (μ.prod (Measure.pi fun _ : Fin d => ν)) := by
  have hc : Continuous (fun q : ℝ × (Fin d → ℝ) => B q.1 (noise q.2)) :=
    (hB.comp continuous_fst).clm_apply (continuous_noise.comp continuous_snd)
  let instMeasurable : MeasurableSpace V := borel V
  have instBorel : BorelSpace V := ⟨rfl⟩
  apply (((noise_memLp h₂).comp_snd μ).norm.const_mul M).mono' hc.measurable.aestronglyMeasurable
  exact ae_of_all _ fun q => ((B q.1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM q.1) (norm_nonneg _))

/-- Integrating any such linear image of the noise gives zero. -/
private lemma integral_noise_apply [CompleteSpace V]
    {B : ℝ → State d →L[ℝ] V} (hB : Continuous B)
    {M : ℝ} (hM : ∀ t, ‖B t‖ ≤ M) (h₂ : MemLp (fun e : ℝ => e) 2 ν)
    (h₀ : ∫ e, e ∂ν = 0) :
    ∫ q : ℝ × (Fin d → ℝ), B q.1 (noise q.2) ∂(μ.prod (Measure.pi fun _ : Fin d => ν)) = 0 := by
  rw [integral_prod _ ((memLp_noise_apply (μ := μ) hB hM h₂).integrable one_le_two)]
  simp_rw [(B _).integral_comp_comm ((noise_memLp h₂).integrable one_le_two),
    integral_noise h₂ h₀, map_zero, integral_zero]

end Moments

section ScoreLimit

open ContinuousLinearMap Matrix
open MathlibExt.Probability.Statistics.VectorInference

variable {a : Type*} [Fintype a] [DecidableEq a] {d : ℕ}
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [DecidableEq a] in
/-- The Gram operator of a bounded continuous Jacobian family is integrable. -/
private lemma integrable_gram {J : ℝ → EuclideanSpace ℝ a →L[ℝ] State d}
    (hJ : Continuous J) {M : ℝ} (hM : ∀ t, ‖J t‖ ≤ M) :
    Integrable (fun t => (J t).adjoint.comp (J t)) μ := by
  have hJ' := (adjointL (E := EuclideanSpace ℝ a) (S := State d)).continuous.comp hJ
  refine (integrable_const (M * M)).mono' ((hJ'.clm_comp hJ).measurable.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  exact (opNorm_comp_le _ _).trans (by
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (hM t) (hM t) (norm_nonneg _) ((norm_nonneg _).trans (hM t)))

omit [IsProbabilityMeasure μ] in
/-- Evaluating the Bochner integral of a family of operators in matrix coordinates. -/
private lemma coordinates_integral {A : ℝ → EuclideanSpace ℝ a →L[ℝ] EuclideanSpace ℝ a}
    (hA : Integrable A μ) (i j : a) :
    coordinates (∫ t, A t ∂μ) i j = ∫ t, coordinates (A t) i j ∂μ := by
  simp_rw [coordinates_apply]
  rw [integral_apply hA]
  exact eval_integral_piLp
    (fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp
      ((apply ℝ _ (EuclideanSpace.single j 1)).integrable_comp hA)) i

omit [IsProbabilityMeasure μ] in
/-- The quadratic form of the population Gram matrix is the mean squared directional
derivative. -/
private lemma gram_quadratic {J : ℝ → EuclideanSpace ℝ a →L[ℝ] State d}
    (hG : Integrable (fun t => (J t).adjoint.comp (J t)) μ) (v : EuclideanSpace ℝ a) :
    v ⬝ᵥ coordinates (∫ t, (J t).adjoint.comp (J t) ∂μ) *ᵥ v =
      ∫ t, ‖J t v‖ ^ 2 ∂μ := by
  rw [← inner_toEuclideanCLM, toEuclideanCLM_coordinates, integral_apply hG]
  have hi : Integrable (fun t => (J t).adjoint.comp (J t) v) μ :=
    (apply ℝ _ v).integrable_comp hG
  change (innerSL ℝ v) (∫ x, (J x).adjoint.comp (J x) v ∂μ) = _
  rw [← (innerSL ℝ v).integral_comp_comm hi]
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right,
    real_inner_self_eq_norm_sq]

/-- The empirical score at the true parameter has covariance equal to the noise variance
times the population Gram matrix. -/
private lemma score_centralLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ × (Fin d → ℝ)}
    (hX : ∀ j, HasLaw (X j) (μ.prod (Measure.pi fun _ : Fin d => ν)) P)
    (hXi : iIndepFun X P)
    {J : ℝ → EuclideanSpace ℝ a →L[ℝ] State d} (hJ : Continuous J)
    {M : ℝ} (hM : ∀ t, ‖J t‖ ≤ M)
    {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : variance (fun e : ℝ => e) ν = σ₂)
    (h₂ : MemLp (fun e : ℝ => e) 2 ν) (h₀ : ∫ e, e ∂ν = 0) :
    let G := coordinates (∫ t, (J t).adjoint.comp (J t) ∂μ)
    let score₀ := fun q : ℝ × (Fin d → ℝ) => (J q.1).adjoint (noise q.2)
    G.IsHermitian ∧ G.PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range n, score₀ (X j ω))
        atTop id (fun _ => P) (multivariateGaussian 0 (σ₂ • G)) := by
  intro G score₀
  have hGi := integrable_gram (μ := μ) hJ hM
  have hGherm : G.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, G, coordinates_integral hGi]
    congr 1
    funext t
    rw [coordinates_adjoint_comp]
    simp [Matrix.mul_apply, mul_comm]
  have hGpos : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hGherm, fun w => ?_⟩
    rw [star_trivial]
    exact (gram_quadratic hGi (WithLp.toLp 2 w)).symm ▸
      integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨hGherm, hGpos, ?_⟩
  let B : ℝ → State d →L[ℝ] EuclideanSpace ℝ a := fun t => (J t).adjoint
  have hB : Continuous B := (adjointL (E := EuclideanSpace ℝ a) (S := State d)).continuous.comp hJ
  have hBM (t : ℝ) : ‖B t‖ ≤ M := by simpa [B] using hM t
  have hg : Measurable score₀ :=
    ((hB.comp continuous_fst).clm_apply (continuous_noise.comp continuous_snd)).measurable
  have hi := memLp_noise_apply (μ := μ) hB hBM h₂
  refine tendstoInDistribution_inv_sqrt_smul_sum_comp hX hXi hg
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hi)
    (integral_noise_apply hB hBM h₂ h₀) measurable_id.aemeasurable fun v => ?_
  have hvar :
      (∫ q, ⟪score₀ q, v⟫ ^ 2 ∂(μ.prod (Measure.pi fun _ : Fin d => ν))) =
        v ⬝ᵥ (σ₂ • G) *ᵥ v := by
    have hinner := hi.inner_const (𝕜 := ℝ) v
    have h := (memLp_two_iff_integrable_sq_norm hinner.aestronglyMeasurable).1 hinner
    have hin : Integrable (fun q => ⟪score₀ q, v⟫ ^ 2)
        (μ.prod (Measure.pi fun _ : Fin d => ν)) := by
      simpa only [Real.norm_eq_abs, sq_abs] using h
    rw [integral_prod _ hin]
    simp_rw [score₀, adjoint_inner_left, integral_noise_inner_sq h₂ h₀ hσ]
    rw [integral_const_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      gram_quadratic hGi]
  rw [hvar]
  exact CDIS.hasLaw_inner_multivariateGaussian (hGpos.smul hσ₂.le) HasLaw.id v

/-- A Gaussian score multiplied by the inverse population Gram operator has the
inverse-information covariance. -/
private lemma gaussian_inverseGram {G : Matrix a a ℝ} (hG : G.PosSemidef) (hS : Gᵀ = G)
    (hu : IsUnit G.det) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹)
      (multivariateGaussian 0 (σ⁻¹ • G)⁻¹) (multivariateGaussian 0 (σ • G)) := by
  refine ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹).continuous.measurable.aemeasurable, ?_⟩
  change (multivariateGaussian 0 (σ • G)).map (toEuclideanLin G⁻¹) = _
  rw [MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ (hG.smul hσ.le), map_zero,
    Matrix.transpose_nonsing_inv, hS, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul G hu, Matrix.one_mul, inv_smul_real G (inv_ne_zero hσ.ne'),
    inv_inv]

end ScoreLimit

section Selection

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace E] {N : ℕ}

/-- Evaluating finitely many a.e. measurable functions at an a.e. measurable index. -/
private lemma aemeasurable_selected {v : Fin N → Ω → E} {k : Ω → Fin N}
    (hv : ∀ j, AEMeasurable (v j) P) (hk : AEMeasurable k P) :
    AEMeasurable (fun ω => v (k ω) ω) P := by
  let eval (q : (Fin N → E) × Fin N) := q.1 q.2
  have hm : Measurable eval := by
    intro s hs
    have he : eval ⁻¹' s =
        ⋃ j : Fin N, (fun q : (Fin N → E) × Fin N => q.1 j) ⁻¹' s ∩ Prod.snd ⁻¹' {j} := by
      ext q
      simp [eval]
    rw [he]
    exact MeasurableSet.iUnion fun j =>
      ((measurable_pi_apply j).comp measurable_fst hs).inter
        (measurable_snd (measurableSet_singleton j))
  exact hm.comp_aemeasurable ((aemeasurable_pi_iff.2 hv).prodMk hk)

/-- A finite data-dependent choice of bounded-in-probability sequences remains bounded
in probability. -/
private lemma boundedInProbability_selected (hN : 0 < N) {v : ℕ → Fin N → Ω → ℝ}
    (hv : ∀ j, ∀ δ : ENNReal, 0 < δ → ∃ C > (0 : ℝ),
      ∀ᶠ n in atTop, P {ω | C < v n j ω} < δ)
    (k : ℕ → Ω → Fin N) :
    ∀ δ : ENNReal, 0 < δ → ∃ C > (0 : ℝ),
      ∀ᶠ n in atTop, P {ω | C < v n (k n ω) ω} < δ := by
  classical
  intro δ hδ
  let a := min δ 1
  have ha : 0 < a := lt_min hδ zero_lt_one
  have hat : a ≠ ∞ := ne_of_lt ((min_le_right ..).trans_lt ENNReal.one_lt_top)
  let τ := (a / 2) / (N : ENNReal)
  have hτ : 0 < τ := ENNReal.div_pos (ENNReal.half_pos ha.ne').ne' (by simp)
  choose C hC hEv using fun j => hv j τ hτ
  let c := 1 + ∑ j, C j
  have hc : ∀ j, C j ≤ c := fun j =>
    (Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨c, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hC j).le), ?_⟩
  filter_upwards [eventually_all.2 hEv] with n hn
  calc
    P {ω | c < v n (k n ω) ω} ≤ P (⋃ j, {ω | C j < v n j ω}) := by
      apply measure_mono
      intro ω hω
      exact Set.mem_iUnion.2 ⟨k n ω, (hc _).trans_lt hω⟩
    _ ≤ ∑ j, P {ω | C j < v n j ω} := measure_iUnion_fintype_le P _
    _ ≤ ∑ _ : Fin N, τ := Finset.sum_le_sum fun j _ => (hn j).le
    _ = a / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, τ]
      rw [mul_comm, ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (by simp)]
    _ < δ := (ENNReal.half_lt_self ha.ne' hat).trans_le (min_le_left ..)

end Selection

/-- Normalizing both the matrix and the score leaves the correction unchanged. -/
private lemma normalized_step {a : Type*} [Fintype a] [DecidableEq a] {n : ℕ}
    (hn : n ≠ 0) (M : Matrix a a ℝ) (s : EuclideanSpace ℝ a) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((n : ℝ)⁻¹ • M)⁻¹ ((n : ℝ)⁻¹ • s) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [inv_smul_real M (inv_ne_zero hn'), inv_inv, map_smul]
  simp [smul_smul, hn']

open MathlibExt.Probability.Statistics.VectorInference (ae_tendsto_average)

set_option maxHeartbeats 3200000 in
-- The score limit and the local limits of both correction matrices elaborate in one declaration.
/-- **Efficiency of the data-driven one-step ODE estimator.** For a fixed nonempty finite
smoothing grid, every deterministic grid sequence supplies a root-n consistent start.
Both the empirical Newton update and the Gauss–Newton update, selected by residual sum of
squares, converge after root-n scaling to the centered Gaussian with inverse least-squares
information covariance. This is the nonlinear least-squares limit covariance discussed in
Remark 2 of the source, with reference to van der Vaart, Example 5.27.

Parameter regularity is imposed on an open neighborhood of the compact parameter set, with
joint continuity in parameter and time of parameter derivatives through order three; no
additional time smoothness is imposed. The true parameter belongs to the compact parameter set.
Estimators and selectors are measurable, and any residual-minimizing tie choice is allowed.
When a finite-sample correction matrix `A` is singular, `A⁻¹` is taken to be `0`. Assume
`T > 0` and `d > 0`; for every `η = (ξ, θ)` in the neighborhood, `x(η, ·)` solves
`ẋ = F(x, θ)`, `x(η, 0) = ξ` on `[0, T]`; the observation times are i.i.d. with a law supported
on `[0, T]`; the errors are i.i.d. with mean `0`, finite second moment and variance `σ² > 0`,
independent of the times; and the information matrix at `η₀` is nonsingular.

Source: I. Dattner and S. Gugushvili, "Application of one-step method to parameter estimation
in ODE models", Statistica Neerlandica (2018), equations (4)–(13), Theorem 1 and Remarks 2 and 4,
https://doi.org/10.1111/stan.12124. -/
public theorem tendstoInDistribution_dataDriven_oneStep
    {Ω : Type*} [MeasurableSpace Ω] (d p N : ℕ) (hd : 0 < d) (hN : 0 < N)
    (P : Measure Ω) [IsProbabilityMeasure P] (timeLaw errorLaw : Measure ℝ)
    [IsProbabilityMeasure timeLaw] [IsProbabilityMeasure errorLaw]
    (T σ₂ : ℝ) (hT : 0 < T) (hσ₂ : 0 < σ₂)
    (H U : Set (Parameter d p)) (hH : IsCompact H) (hU : IsOpen U) (hHU : H ⊆ U)
    (η₀ : Parameter d p) (hη₀ : η₀ ∈ H)
    (F : State d → EuclideanSpace ℝ (Fin p) → State d)
    (x : Parameter d p → ℝ → State d)
    (hinitial : ∀ η ∈ U, x η 0 = WithLp.toLp 2 (fun i => η (Sum.inl i)))
    (hode : ∀ η ∈ U, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (x η) (F (x η t) (WithLp.toLp 2 (fun i => η (Sum.inr i))))
        (Set.Icc 0 T) t)
    (hC₃ : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 3 (fun η => x η t) U)
    (hjoint : ∀ k : ℕ, k ≤ 3 → ContinuousOn
      (fun q : Parameter d p × ℝ => iteratedFDeriv ℝ k (fun η => x η q.2) q.1)
      (U ×ˢ Set.Icc 0 T))
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (htimes : ∀ j, HasLaw (times j) timeLaw P) (htimes_indep : iIndepFun times P)
    (hsupport : timeLaw (Set.Icc 0 T) = 1)
    (herrors : ∀ a, HasLaw (errors a) errorLaw P) (herrors_indep : iIndepFun errors P)
    (hnoise_time : IndepFun (fun ω a => errors a ω) (fun ω j => times j ω) P)
    (hmean : ∫ e : ℝ, e ∂errorLaw = 0) (hsecond : MemLp (fun e : ℝ => e) 2 errorLaw)
    (hvariance : variance (fun e : ℝ => e) errorLaw = σ₂)
    (hinfo : (information d p x timeLaw σ₂ η₀).det ≠ 0)
    (grid : ℕ → Fin N → ℝ) (preliminary : ℕ → ℝ → Ω → Parameter d p)
    (hpre_meas : ∀ n k, AEMeasurable (preliminary n (grid n k)) P)
    (hroot : ∀ choices : ℕ → Fin N, RootNConsistent d p P η₀
      (fun n => preliminary n (grid n (choices n))))
    (hcandidate_meas : ∀ r n k,
      AEMeasurable (candidate d p N x η₀ times errors grid preliminary r n k) P)
    (choose : Bool → ℕ → Ω → Fin N) (hchoose_meas : ∀ r n, AEMeasurable (choose r n) P)
    (hminimum : ∀ r n, ∀ᵐ ω ∂P, ∀ k : Fin N,
      residualSumSquares d p x η₀ times errors n ω
        (selected d p N x η₀ times errors grid preliminary choose r n ω) ≤
      residualSumSquares d p x η₀ times errors n ω
        (candidate d p N x η₀ times errors grid preliminary r n k ω)) :
    ∀ r : Bool, TendstoInDistribution
      (scaledError d p η₀ (selected d p N x η₀ times errors grid preliminary choose r))
      atTop id (fun _ => P) (multivariateGaussian 0 (information d p x timeLaw σ₂ η₀)⁻¹)
    := by
  classical
  -- The expansion only needs local regularity of the regression map at the true parameter.
  have _ := hd
  have _ := hH
  have _ := hinitial
  have _ := hode
  -- Every measurable grid selector inherits the common expansion.
  have _ := hminimum
  let E := Parameter d p
  let S := State d
  let V := E →L[ℝ] E
  let I := Set.Icc 0 T
  let cut (t : ℝ) := max 0 (min T t)
  have hcutc : Continuous cut := continuous_const.max (continuous_const.min continuous_id)
  have hcut (t : ℝ) : cut t ∈ I :=
    ⟨le_max_left .., max_le hT.le (min_le_left ..)⟩
  have hcut_id {t : ℝ} (ht : t ∈ I) : cut t = t := by
    dsimp [cut]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have ha : η₀ ∈ U := hHU hη₀
  have hνI : ∀ᵐ t ∂timeLaw, t ∈ I := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hsupport
  have htI : ∀ᵐ ω ∂P, ∀ j, times j ω ∈ I :=
    ae_all_iff.2 fun j => ((htimes j).ae_iff
      (measurableSet_setOfPred.1 measurableSet_Icc)).2 hνI
  let e (j : ℕ) (ω : Ω) (i : Fin d) := errors (i, j) ω
  obtain ⟨he, he_indep⟩ := errorVector_laws herrors herrors_indep
  change ∀ j, HasLaw (e j) (Measure.pi fun _ : Fin d => errorLaw) P at he
  change iIndepFun e P at he_indep
  have hte : IndepFun (fun ω j => times j ω) (fun ω j => e j ω) P :=
    hnoise_time.symm.comp (φ := id)
      (ψ := fun a : (Fin d × ℕ → ℝ) => fun j i => a (i, j)) measurable_id
      (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_apply (i, j))
  let X (j : ℕ) (ω : Ω) := (times j ω, e j ω)
  have hX (j : ℕ) : HasLaw (X j) (timeLaw.prod (Measure.pi fun _ : Fin d => errorLaw)) P :=
    (hte.comp (measurable_pi_apply j) (measurable_pi_apply j)).hasLaw_prod (htimes j) (he j)
  have hXi : iIndepFun X P := iIndepFun_pair htimes_indep he_indep
    (fun j => (htimes j).aemeasurable) (fun j => (he j).aemeasurable) hte
  -- The derivative of each score contribution splits into two continuous coefficients.
  let J (q : E × ℝ) : E →L[ℝ] S := fderiv ℝ (x · q.2) q.1
  let B (q : E × ℝ) : S →L[ℝ] V := adjointDerivative (x · q.2) q.1
  let G (q : E × ℝ) : V := (J q).adjoint.comp (J q)
  let A (q : E × ℝ) : V := -G q + B q (x η₀ q.2 - x q.1 q.2)
  have hJc : ContinuousOn J (U ×ˢ I) := continuousOn_firstDerivative (hjoint 1 (by decide))
  have hBc : ContinuousOn B (U ×ˢ I) := by
    unfold B adjointDerivative
    let composeAdjoint := ContinuousLinearMap.compL ℝ E (E →L[ℝ] S) (S →L[ℝ] E) adjointL
    exact (ContinuousLinearMap.flipₗᵢ ℝ E S E).continuous.comp_continuousOn
      (composeAdjoint.continuous.comp_continuousOn
        (continuousOn_secondDerivative (hjoint 2 (by decide))))
  have hGc : ContinuousOn G (U ×ˢ I) :=
    (adjointL.continuous.comp_continuousOn hJc).clm_comp hJc
  have hxc : ContinuousOn (fun q : E × ℝ => x q.1 q.2) (U ×ˢ I) :=
    ((continuousMultilinearCurryFin0 ℝ E S).continuous.comp_continuousOn
      (hjoint 0 (by decide))).congr fun q _ => by simp
  have hxc₀ : ContinuousOn (fun q : E × ℝ => x η₀ q.2) (U ×ˢ I) :=
    hxc.comp (continuous_const.prodMk continuous_snd).continuousOn fun q hq => ⟨ha, hq.2⟩
  have hAc : ContinuousOn A (U ×ˢ I) := hGc.neg.add (hBc.clm_apply (hxc₀.sub hxc))
  have hcutCompose {Y : Type} [TopologicalSpace Y] {f : E × ℝ → Y}
      (hf : ContinuousOn f (U ×ˢ I)) : Continuous (fun t => f (η₀, cut t)) :=
    continuousOn_univ.1 (hf.comp (continuous_const.prodMk hcutc).continuousOn
      fun t _ => ⟨ha, hcut t⟩)
  have hbound {Y : Type} [NormedAddCommGroup Y] {f : E × ℝ → Y}
      (hf : ContinuousOn f (U ×ˢ I)) : ∃ M : ℝ, ∀ t, ‖f (η₀, cut t)‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨ha, ht⟩)
    exact ⟨M, fun t => hM (cut t) (hcut t)⟩
  obtain ⟨M, hM⟩ := hbound hJc
  obtain ⟨MB, hMB⟩ := hbound (Y := S →L[ℝ] V) (f := B) hBc
  let G₀ : V := ∫ t, G (η₀, cut t) ∂timeLaw
  let Q : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ := coordinates G₀
  have hGi : Integrable (fun t => G (η₀, cut t)) timeLaw :=
    integrable_gram (hcutCompose hJc) hM
  have hInfo : information d p x timeLaw σ₂ η₀ = σ₂⁻¹ • Q := by
    ext i j
    change σ₂⁻¹ * (∫ t, ∑ k : Fin d, jacobian d p x η₀ t k i *
      jacobian d p x η₀ t k j ∂timeLaw) = σ₂⁻¹ * coordinates G₀ i j
    rw [show coordinates G₀ i j = _ from coordinates_integral hGi i j]
    congr 1
    apply integral_congr_ae
    filter_upwards [hνI] with t ht
    rw [show coordinates (G (η₀, cut t)) = _ from
      coordinates_adjoint_comp (J (η₀, cut t)), hcut_id ht]
    simp [J, jacobian, Matrix.mul_apply, Function.swap]
    rfl
  have hQ : IsUnit Q.det := isUnit_iff_ne_zero.2 fun h => hinfo (by
    rw [hInfo, Matrix.det_smul, h, mul_zero])
  let D : V := -G₀
  let L : V := Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q)⁻¹
  have hDQ : Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) = D := by
    rw [map_neg, toEuclideanCLM_coordinates]
  have hDQ' : coordinates D = -Q := by simp [D, Q]
  have hQneg : IsUnit (-Q).det := by
    rw [← neg_one_smul ℝ Q, Matrix.det_smul]
    exact ((isUnit_neg_one : IsUnit (-1 : ℝ)).pow _).mul hQ
  have hL (v : E) : L (D v) = v := by
    rw [← hDQ]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q)⁻¹ *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q)) v = v
    rw [← map_mul, Matrix.nonsing_inv_mul _ hQneg, map_one]
    rfl
  have hLneg (v : E) : -L v = Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹ v := by
    have hi : (-Q)⁻¹ = -Q⁻¹ := by
      simpa using inv_smul_real Q (c := -1) (by norm_num)
    simp [L, hi]
  obtain ⟨hQs, hQpos, hCLT⟩ :=
    score_centralLimit hX hXi (hcutCompose hJc) hM hσ₂ hvariance hsecond hmean
  let f (n : ℕ) (ω : Ω) (v : E) := (n : ℝ)⁻¹ • score d p x η₀ times errors n ω v
  let Z (n : ℕ) (ω : Ω) := √(n : ℝ) • f n ω η₀
  have hZ : TendstoInDistribution Z atTop id (fun _ => P) (multivariateGaussian 0 (σ₂ • Q)) := by
    refine hCLT.congr (fun n => ?_) (ae_of_all _ fun _ => rfl)
    filter_upwards [htI] with ω hω
    have hscore : score d p x η₀ times errors n ω η₀ =
        ∑ j ∈ Finset.range n, (J (η₀, cut (times j ω))).adjoint (noise (e j ω)) := by
      unfold score
      apply Finset.sum_congr rfl
      intro j _
      simp [observations, J, noise, e, hcut_id (hω j)]
      rfl
    simp only [Z, f, smul_smul]
    rw [← div_eq_mul_inv, Real.sqrt_div_self, hscore]
  have hWeak : TendstoInDistribution
      (fun n ω => -L (Z n ω)) atTop id (fun _ => P)
        (multivariateGaussian 0 (information d p x timeLaw σ₂ η₀)⁻¹) := by
    rw [hInfo]
    have hS : Qᵀ = Q := by
      have hh : Qᵀ = Qᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      exact hh.trans hQs
    have hg := gaussian_inverseGram hQpos hS hQ hσ₂
    have hc := hZ.continuous_comp (Matrix.toEuclideanCLM (𝕜 := ℝ) Q⁻¹).continuous
    exact (hc.congr_hasLaw hg HasLaw.id).congr
      (fun _ => ae_of_all _ fun ω => (hLneg (Z _ ω)).symm) (ae_of_all _ fun _ => rfl)
  have hEint : Integrable (fun q : ℝ × (Fin d → ℝ) =>
      1 + ‖noise q.2‖) (timeLaw.prod (Measure.pi fun _ : Fin d => errorLaw)) :=
    (integrable_const _).add (((noise_memLp hsecond).comp_snd timeLaw).integrable one_le_two).norm
  have hAvgE := ae_tendsto_average hX hXi (g := fun q : ℝ × (Fin d → ℝ) => 1 + ‖noise q.2‖)
    (continuous_const.add (continuous_noise.comp continuous_snd).norm).measurable.stronglyMeasurable
    hEint
  have hAvgG := ae_tendsto_average htimes htimes_indep
    (hcutCompose hGc).measurable.stronglyMeasurable hGi
  have hBint := (memLp_noise_apply (μ := timeLaw) (ν := errorLaw)
    (B := fun t => B (η₀, cut t)) (hcutCompose hBc) hMB hsecond).integrable one_le_two
  have hBmean : ∫ q : ℝ × (Fin d → ℝ), B (η₀, cut q.1) (noise q.2)
      ∂(timeLaw.prod (Measure.pi fun _ : Fin d => errorLaw)) = 0 :=
    integral_noise_apply (hcutCompose hBc) hMB hsecond hmean
  have hAvgB := ae_tendsto_average hX hXi
    (g := fun q : ℝ × (Fin d → ℝ) => B (η₀, cut q.1) (noise q.2))
    (((hcutCompose hBc).comp continuous_fst).clm_apply
      (continuous_noise.comp continuous_snd)).measurable.stronglyMeasurable hBint
  rw [hBmean] at hAvgB
  let M (r : Bool) (n : ℕ) (ω : Ω) (v : E) :=
    if r then gaussNewtonMatrix d p x times n ω v else scoreDerivative d p x η₀ times errors n ω v
  let Mbar (r : Bool) (n : ℕ) (ω : Ω) (v : E) := (n : ℝ)⁻¹ • M r n ω v
  have hlocal (r : Bool) : ∀ᵐ ω ∂P,
      (∀ᶠ q : ℕ × E in atTop ×ˢ 𝓝 η₀, DifferentiableAt ℝ (f q.1 ω) q.2) ∧
      Tendsto (fun q : ℕ × E => fderiv ℝ (f q.1 ω) q.2) (atTop ×ˢ 𝓝 η₀) (𝓝 D) ∧
      Tendsto (fun q : ℕ × E => Mbar r q.1 ω q.2) (atTop ×ˢ 𝓝 η₀) (𝓝 (-Q)) := by
    filter_upwards [htI, hAvgE, hAvgG, hAvgB] with ω ht hEnv hG hB
    let t := fun j => times j ω
    let z := fun j => noise (e j ω)
    have htcut (j : ℕ) : cut (times j ω) = times j ω := hcut_id (ht j)
    have hG' : Tendsto (fun n => average n (fun j => -G (η₀, t j))) atTop (𝓝 D) := by
      refine hG.neg.congr fun n => ?_
      simp [average, t, htcut, Finset.sum_neg_distrib]
    have hB' : Tendsto (fun n => average n (fun j => B (η₀, t j) (z j))) atTop (𝓝 0) := by
      refine hB.congr fun n => ?_
      simp [average, X, t, z, htcut]
    have hEnv' : Tendsto (fun n => average n (fun j => 1 + ‖z j‖)) atTop
        (𝓝 (∫ q : ℝ × (Fin d → ℝ), 1 + ‖noise q.2‖
          ∂(timeLaw.prod (Measure.pi fun _ : Fin d => errorLaw)))) := hEnv
    have hNewtBase : Tendsto (fun n => average n (fun j => A (η₀, t j) + B (η₀, t j) (z j)))
        atTop (𝓝 D) := by
      refine (by simpa only [add_zero] using hG'.add hB' :
        Tendsto (fun n => _ + _) atTop (𝓝 D)).congr fun n => ?_
      simp [A, average, Finset.sum_add_distrib, smul_add]
    have hGNBase : Tendsto (fun n => average n (fun j =>
        -G (η₀, t j) + (0 : S →L[ℝ] V) (z j))) atTop (𝓝 D) := by simpa using hG'
    have hNlim := tendsto_affineAverage ha hU isCompact_Icc ht z hAc hBc hNewtBase hEnv'
    have hGNlim := tendsto_affineAverage (B := fun _ => 0) ha hU isCompact_Icc ht z
      hGc.neg continuousOn_const hGNBase hEnv'
    have hDf (n : ℕ) {v : E} (hv : v ∈ U) :
        HasFDerivAt (f n ω)
          (average n fun j => A (v, t j) + B (v, t j) (z j)) v := by
      have hterm (j : ℕ) :
          HasFDerivAt (fun w : E => (J (w, t j)).adjoint
            (observations d p x η₀ times errors j ω - x w (t j)))
            (A (v, t j) + B (v, t j) (z j)) v := by
        have hC := (hC₃ (t j) (ht j)).contDiffAt (hU.mem_nhds hv)
        have hs := hasFDerivAt_observationScore (y := observations d p x η₀ times errors j ω)
          (hC.differentiableAt (by decide))
          ((hC.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
        have hres : observations d p x η₀ times errors j ω - x v (t j) =
            (x η₀ (t j) - x v (t j)) + z j := by
          change x η₀ (t j) + z j - x v (t j) = _
          abel
        rw [ContinuousLinearMap.comp_neg, hres, map_add, ← add_assoc] at hs
        exact hs
      have hsum := HasFDerivAt.sum (u := Finset.range n) fun j _ => hterm j
      have heq : f n ω = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, fun w : E =>
          (J (w, t j)).adjoint (observations d p x η₀ times errors j ω - x w (t j)) := by
        funext w
        rw [Pi.smul_apply, Finset.sum_apply]
        rfl
      rw [heq]
      exact hsum.const_smul (n : ℝ)⁻¹
    have hUev : ∀ᶠ q : ℕ × E in atTop ×ˢ 𝓝 η₀, q.2 ∈ U :=
      eventually_prod_iff.2 ⟨fun _ => True, eventually_true _, (· ∈ U), hU.mem_nhds ha,
        fun _ _ h => h⟩
    have hfLim : Tendsto (fun q : ℕ × E => fderiv ℝ (f q.1 ω) q.2)
        (atTop ×ˢ 𝓝 η₀) (𝓝 D) :=
      hNlim.congr' (hUev.mono fun q hq => (hDf q.1 hq).fderiv.symm)
    refine ⟨hUev.mono (fun q hq => (hDf q.1 hq).differentiableAt), hfLim, ?_⟩
    rw [← hDQ']
    cases r
    · refine (coordinates.continuous.continuousAt.tendsto.comp hfLim).congr fun q => ?_
      simp only [Function.comp_apply, Mbar, M, Bool.false_eq_true, ite_false]
      have hf' := congrFun (fderiv_const_smul_field (𝕜 := ℝ) ((q.1 : ℝ)⁻¹)
        (f := score d p x η₀ times errors q.1 ω)) q.2
      change coordinates (fderiv ℝ (fun v => (q.1 : ℝ)⁻¹ • score d p x η₀ times errors q.1 ω v) q.2)
        = (q.1 : ℝ)⁻¹ • scoreDerivative d p x η₀ times errors q.1 ω q.2
      change coordinates (fderiv ℝ (((q.1 : ℝ)⁻¹) • score d p x η₀ times errors q.1 ω) q.2) = _
      rw [hf', Pi.smul_apply, map_smul]
      congr 1
    · refine (coordinates.continuous.continuousAt.tendsto.comp hGNlim).congr fun q => ?_
      simp only [Function.comp_apply, Mbar, M, ite_true, zero_apply, add_zero,
        average, map_smul, map_sum, Pi.neg_apply, map_neg, ← Finset.sum_neg_distrib,
        gaussNewtonMatrix]
      congr 2
      funext j
      exact congrArg Neg.neg (coordinates_adjoint_comp (J (q.2, t j)))
  intro r
  let b (n : ℕ) (ω : Ω) := preliminary n (grid n (choose r n ω)) ω
  let Y := scaledError d p η₀ (selected d p N x η₀ times errors grid preliminary choose r)
  have hbmeas : ∀ n, AEMeasurable (b n) P := fun n =>
    aemeasurable_selected (hpre_meas n) (hchoose_meas r n)
  have hY (n : ℕ) : AEMeasurable (Y n) P := by
    change AEMeasurable (√(n : ℝ) •
      fun ω => candidate d p N x η₀ times errors grid preliminary r n (choose r n ω) ω - η₀) P
    exact ((aemeasurable_selected (hcandidate_meas r n) (hchoose_meas r n)).sub_const
      η₀).const_smul _
  have hStart : ∀ δ : ENNReal, 0 < δ → ∃ C > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, P {ω | C < ‖√(n : ℝ) • (b n ω - η₀)‖} < δ :=
    boundedInProbability_selected hN
      (v := fun n k ω => ‖√(n : ℝ) • (preliminary n (grid n k) ω - η₀)‖)
      (fun k => hroot (fun _ => k)) (choose r)
  have hscaledStart (n : ℕ) : AEMeasurable
      (fun ω => ‖√(n : ℝ) • (b n ω - η₀)‖) P := by
    change AEMeasurable (fun ω => ‖(√(n : ℝ) • (fun ω => b n ω - η₀)) ω‖) P
    exact (((hbmeas n).sub_const η₀).const_smul _).norm
  refine tendstoInDistribution_of_tendstoInMeasure_sub Y id hWeak ?_ hY
  refine tendstoInMeasure_of_boundedParts
    (u := fun n : ℕ => fun ω => ‖√(n : ℝ) • (b n ω - η₀)‖) (v := fun n ω => ‖Z n ω‖)
    (fun n => (hY n).sub (hWeak.forall_aemeasurable n))
    hscaledStart
    (fun n => (hZ.forall_aemeasurable n).norm)
    hStart (boundedInProbability hZ) ?_
  intro C hC
  filter_upwards [hlocal r] with ω ⟨hfDiff, hfLim, hMlim⟩
  intro ε hε
  let K (n : ℕ) (v : E) : V := Matrix.toEuclideanCLM (𝕜 := ℝ) (Mbar r n ω v)⁻¹
  have hInv : ContinuousAt (Inv.inv : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ → _) (-Q) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hQneg.ne_zero)
  let toOperator : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ ≃ₗ[ℝ] V :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv
  have hOperator : Continuous toOperator := toOperator.toLinearMap.continuous_of_finiteDimensional
  have hK : Tendsto (fun q : ℕ × E => K q.1 q.2) (atTop ×ˢ 𝓝 η₀) (𝓝 L) :=
    hOperator.continuousAt.tendsto.comp (hInv.tendsto.comp hMlim)
  filter_upwards [oneStep_approximation (f := fun n => f n ω) (K := K)
    hfLim hK hL hfDiff C hC ε hε,
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro hstarter hscore
  have heq : K n (b n ω) (f n ω (b n ω)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (M r n ω (b n ω))⁻¹
        (score d p x η₀ times errors n ω (b n ω)) :=
    normalized_step hnpos.ne' _ _
  change ‖√(n : ℝ) • (b n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) (M r n ω (b n ω))⁻¹
    (score d p x η₀ times errors n ω (b n ω)) - η₀) - -L (Z n ω)‖ < ε
  rw [← heq, sub_neg_eq_add]
  exact hn (b n ω) hstarter hscore

end WantedExt.Biology.OneStepODEEfficiencyWanted
