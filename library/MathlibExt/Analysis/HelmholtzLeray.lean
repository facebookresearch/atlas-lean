/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.MeasureTheory.Integral.YoungConvolution

/-!
# Divergence-free Sobolev spaces and the Helmholtz–Leray projection

For a bounded open Lipschitz set `U ⊆ ℝⁿ`, `n = 2` or `3`, this module describes the closures of
the smooth compactly supported divergence-free fields in `L²` and in `H¹₀`.

## Main definitions

All names are in `MathlibExt.Analysis.HelmholtzLerayWanted`.

* `VelocityL2`, `GradientL2`: the `L²` spaces of velocity and of matrix fields on `U`.
* `IsTestVelocity`, `testVelocities`, `testVelocityGraphs`: the test velocities, their classes in
  `L²`, and the graph of the gradient on them.
* `H`, `helmholtzLerayProjection`: the closed `L²` span of the test velocities and the orthogonal
  projection onto it.

## Main results

* `MathlibExt.Analysis.HelmholtzLerayWanted.divergence_free_spaces_helmholtz_leray`: for
  `n = 2 ∨ n = 3` and `IsBoundedLipschitzDomain U`, `H U` is the closure of the test velocities
  and consists of the weakly divergence-free fields with zero normal component, `(H U)ᗮ` consists
  of the weak gradients of `H¹(U)` functions, and the closure of the graph of the gradient on test
  velocities is the graph of an injective bounded operator from a closed space of gradients, with
  range the divergence-free fields with components in `H¹₀(U)`.

## Proof

* A weakly divergence-free field with zero normal component, or a divergence-free `H¹₀` field,
  extended by zero, is weakly divergence-free on `ℝⁿ`. It is mollified and then composed with
  finitely many outward shears
  `x ↦ x - t θ(x) ν`, one for each boundary chart. The Piola transform of a shear keeps the
  divergence equal to zero, and the shears move the support into `U`; the limits hold in `L²`, and
  for the gradients as well when the field has a weak gradient in `L²`.
* So `H U` is the orthogonal complement of the gradients of the smooth compactly supported
  functions on `ℝⁿ`. The range of the gradient is closed by an estimate of the `L²` norm by the
  gradient and finitely many mean values, proved on patches from which all segments to a fixed ball
  stay in `U`.
* The Poincaré inequality for functions supported in `U`, by translation, makes the gradient
  bounded below on the closure of the velocity graphs, which gives the operator of the last clause.

Source: R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
Chapter I, §1.4, Theorems 1.4–1.6, pp. 15–19.
-/

set_option linter.style.longFile 2900

@[expose] public section

namespace MathlibExt.Analysis.HelmholtzLerayWanted

open MeasureTheory Topology
open scoped ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (IsWeakDivergenceOn HasZeroNormalComponentOn)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

/-- Velocity fields in `L²(U; ℝⁿ)`, modulo equality almost everywhere on `U`. -/
noncomputable abbrev VelocityL2 {n : ℕ} (U : Set (E n)) := Lp (E n) 2 (volume.restrict U)

/-- Matrix fields in `L²(U; ℝⁿˣⁿ)`, with the Frobenius inner product. -/
noncomputable abbrev GradientL2 {n : ℕ} (U : Set (E n)) :=
  Lp (EuclideanSpace ℝ (Fin n × Fin n)) 2 (volume.restrict U)

/-- Smooth compactly supported divergence-free velocity test fields on `U`. -/
def IsTestVelocity {n : ℕ} (U : Set (E n)) (φ : E n → E n) : Prop :=
  (∀ i, IsTestFunctionOn U (fun x => φ x i)) ∧
    ∀ x ∈ U, ∑ i, partialDeriv i (fun y => φ y i) x = 0

/-- The test velocity space as a set of almost everywhere equivalence classes. -/
def testVelocities {n : ℕ} (U : Set (E n)) : Set (VelocityL2 U) :=
  {u | ∃ φ : E n → E n, IsTestVelocity U φ ∧ ⇑u =ᵐ[volume.restrict U] φ}

/-- The graph of the gradient on test velocities; `(i,j)` denotes `∂ⱼφᵢ`. -/
def testVelocityGraphs {n : ℕ} (U : Set (E n)) :
    Set (VelocityL2 U × GradientL2 U) :=
  {p | ∃ φ : E n → E n, IsTestVelocity U φ ∧ ⇑p.1 =ᵐ[volume.restrict U] φ ∧
    ∀ i j, (fun x => p.2 x (i, j)) =ᵐ[volume.restrict U]
      partialDeriv j (fun x => φ x i)}

/-- The closed `L²` subspace generated by test velocities. The wanted result identifies
its carrier with the closure of the test space itself. -/
noncomputable def H {n : ℕ} (U : Set (E n)) : Submodule ℝ (VelocityL2 U) :=
  (Submodule.span ℝ (testVelocities U)).topologicalClosure

/-- The Helmholtz–Leray projection into the closed velocity subspace `H`. -/
noncomputable def helmholtzLerayProjection {n : ℕ} (U : Set (E n)) :
    VelocityL2 U →L[ℝ] H U := by
  letI : CompleteSpace (H U) :=
    Submodule.topologicalClosure.completeSpace (Submodule.span ℝ (testVelocities U))
  exact (H U).orthogonalProjectionOnto

/-! ### Shears and their Piola transforms -/

section Shear

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ}

/-- The shear `x ↦ x - t θ(x) ν`. -/
private noncomputable def shear (θ : E n → ℝ) (ν : E n) (t : ℝ) (x : E n) : E n := x - (t * θ x) • ν

/-- Divergence of a field through its derivative. -/
private noncomputable def dvg (f : E n → E n) (x : E n) : ℝ :=
  ∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) i

/-- Piola transform of `f` under the shear. -/
private noncomputable def piola (θ : E n → ℝ) (ν : E n) (t : ℝ) (f : E n → E n) (x : E n) : E n :=
  (1 - t * fderiv ℝ θ x ν) • f (shear θ ν t x) +
    (t * fderiv ℝ θ x (f (shear θ ν t x))) • ν

private theorem sum_apply_single (L : E n →L[ℝ] ℝ) (v : E n) :
    ∑ i, L (EuclideanSpace.single i 1) * v i = L v := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp [map_sum, mul_comm]

private theorem shear_contDiff {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (ν : E n) (t : ℝ) :
    ContDiff ℝ ∞ (shear θ ν t) := by
  unfold shear
  fun_prop

private theorem shear_hasFDerivAt {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (ν : E n) (t : ℝ) (x : E n) :
    HasFDerivAt (shear θ ν t)
      (ContinuousLinearMap.id ℝ (E n) - (t • fderiv ℝ θ x).smulRight ν) x := by
  have h := ((hθ.differentiable (by simp) x).hasFDerivAt.const_mul t).smul_const ν
  exact (hasFDerivAt_id x).sub h

private theorem piola_contDiff {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (ν : E n) (t : ℝ) {f : E n → E n}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (piola θ ν t f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ θ) := hθ.fderiv_right (by simp)
  have h2 := hf.comp (shear_contDiff hθ ν t)
  have h3 : ContDiff ℝ ∞ (fun x => fderiv ℝ θ x ν) := h1.clm_apply contDiff_const
  have h4 : ContDiff ℝ ∞ (fun x => fderiv ℝ θ x (f (shear θ ν t x))) := h1.clm_apply h2
  exact ((contDiff_const.sub (contDiff_const.mul h3)).smul h2).add
    ((contDiff_const.mul h4).smul contDiff_const)

/-- Derivative of the Piola transform. -/
private theorem piola_hasFDerivAt {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (ν : E n) (t : ℝ)
    {f : E n → E n}
    (hf : ContDiff ℝ ∞ f) (x v : E n) :
    fderiv ℝ (piola θ ν t f) x v =
      (1 - t * fderiv ℝ θ x ν) • fderiv ℝ f (shear θ ν t x) (v - (t * fderiv ℝ θ x v) • ν)
      - (t * fderiv ℝ (fderiv ℝ θ) x v ν) • f (shear θ ν t x)
      + (t * (fderiv ℝ (fderiv ℝ θ) x v (f (shear θ ν t x)) +
          fderiv ℝ θ x (fderiv ℝ f (shear θ ν t x) (v - (t * fderiv ℝ θ x v) • ν)))) • ν := by
  have h1 : HasFDerivAt (fderiv ℝ θ) (fderiv ℝ (fderiv ℝ θ) x) x :=
    (((hθ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt (fun x => f (shear θ ν t x)) _ x :=
    ((hf.differentiable (by simp) (shear θ ν t x)).hasFDerivAt).comp x (shear_hasFDerivAt hθ ν t x)
  have h3 : HasFDerivAt (fun x => fderiv ℝ θ x ν) _ x := h1.clm_apply (hasFDerivAt_const ν x)
  have h4 : HasFDerivAt (fun x => fderiv ℝ θ x (f (shear θ ν t x))) _ x := h1.clm_apply h2
  have h5 := (((h3.const_mul t).const_sub 1).smul h2).add ((h4.const_mul t).smul_const ν)
  have h6 : fderiv ℝ (piola θ ν t f) x = _ := h5.fderiv
  rw [h6]
  simp
  module

private theorem piola_dvg {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (ν : E n) (t : ℝ) {f : E n → E n}
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, dvg f x = 0) (x : E n) : dvg (piola θ ν t f) x = 0 := by
  have hsymm : fderiv ℝ (fderiv ℝ θ) x (f (shear θ ν t x)) ν =
      fderiv ℝ (fderiv ℝ θ) x ν (f (shear θ ν t x)) :=
    (ContDiffAt.isSymmSndFDerivAt (n := ∞) hθ.contDiffAt (by simp)) _ _
  have hd' := hd (shear θ ν t x)
  unfold dvg at hd' ⊢
  set A := fderiv ℝ f (shear θ ν t x) with hA
  set F := f (shear θ ν t x) with hF
  set D := fderiv ℝ θ x with hD
  set H := fderiv ℝ (fderiv ℝ θ) x with hH
  have e1 : ∑ i, (D (EuclideanSpace.single i 1)) * (A ν) i = D (A ν) := sum_apply_single D _
  have e2 : ∑ i, (H (EuclideanSpace.single i 1) ν) * F i = H F ν :=
    sum_apply_single (H.flip ν) F
  have e3 : ∑ i, (H (EuclideanSpace.single i 1) F) * ν i = H ν F :=
    sum_apply_single (H.flip F) ν
  have e4 : ∑ i, D (A (EuclideanSpace.single i 1)) * ν i = D (A ν) :=
    sum_apply_single (D.comp A) ν
  have e5 : ∑ i, (D (EuclideanSpace.single i 1)) * ν i = D ν := sum_apply_single D _
  have key : ∀ i, fderiv ℝ (piola θ ν t f) x (EuclideanSpace.single i 1) i =
      (1 - t * D ν) * A (EuclideanSpace.single i 1) i
      - (1 - t * D ν) * t * (D (EuclideanSpace.single i 1) * (A ν) i)
      - t * (H (EuclideanSpace.single i 1) ν * F i)
      + t * (H (EuclideanSpace.single i 1) F * ν i)
      + t * (D (A (EuclideanSpace.single i 1)) * ν i)
      - t * t * D (A ν) * (D (EuclideanSpace.single i 1) * ν i) := by
    intro i
    rw [piola_hasFDerivAt hθ ν t hf]
    simp only [map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ← hA, ← hF, ← hD, ← hH]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, e3, e4, e5,
    hd', hsymm]
  ring

end Shear

/-! ### Lipschitz charts and outward shears -/

section Geo

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ} {U : Set (E n)}

/-- In a Lipschitz boundary chart, closure membership is characterized by the non-strict
epigraph inequality `γ y ≤ ⟪y, ν⟫`. -/
private theorem chart_closure {x₀ ν : E n} {r : ℝ} {K : ℝ≥0} {γ : E n → ℝ} (hν : ‖ν‖ = 1)
    (hγ : LipschitzWith K γ) (hinv : ∀ (y : E n) (c : ℝ), γ (y + c • ν) = γ y)
    (hU : U ∩ Metric.ball x₀ r = {y | y ∈ Metric.ball x₀ r ∧ γ y < ⟪y, ν⟫})
    {y : E n} (hy : y ∈ Metric.ball x₀ r) : y ∈ closure U ↔ γ y ≤ ⟪y, ν⟫ := by
  have hνν : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  constructor
  · intro hc
    have h1 : y ∈ closure (Metric.ball x₀ r ∩ U) := Metric.isOpen_ball.inter_closure ⟨hy, hc⟩
    rw [inter_comm] at h1
    have h2 : closure (U ∩ Metric.ball x₀ r) ⊆ {z | γ z ≤ ⟪z, ν⟫} := by
      apply closure_minimal
      · rw [hU]
        exact fun z hz => hz.2.le
      · exact isClosed_le hγ.continuous (continuous_id.inner continuous_const)
    exact h2 h1
  · intro hle
    have ht : Tendsto (fun s : ℝ => y + s • ν) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous (fun s : ℝ => y + s • ν) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [ht (Metric.isOpen_ball.mem_nhds hy), self_mem_nhdsWithin] with s hs hs0
    have : y + s • ν ∈ U ∩ Metric.ball x₀ r := by
      rw [hU]
      refine ⟨hs, ?_⟩
      rw [hinv, inner_add_left, inner_smul_left, hνν]
      have : (0 : ℝ) < s := hs0
      simp
      linarith
    exact this.1

/-- Cutoffs and directions for the outward shears. -/
private theorem exists_shears (hU : IsBoundedLipschitzDomain U) :
    ∃ (m : ℕ) (θ : Fin m → E n → ℝ) (ν : Fin m → E n) (t₀ : ℝ), 0 < t₀ ∧
      (∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i)) ∧
      (∀ x ∈ frontier U, ∃ i, θ i x ≠ 0) ∧
      (∀ i, ∀ t ∈ Ioo 0 t₀, ∀ x, x - (t * θ i x) • ν i ∈ closure U →
        x ∈ closure U ∧ (x ∈ frontier U → θ i x = 0)) := by
  obtain ⟨hUo, hUb, hch⟩ := hU
  have hK : IsCompact (frontier U) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure))
  choose! r hr ν hν K γ hγ hinv hloc using hch
  obtain ⟨s, hcov⟩ := hK.elim_nhds_subcover' (fun x _ => Metric.ball x (r x / 4))
    (fun x hx => Metric.ball_mem_nhds x (by have := hr x hx; positivity))
  classical
  let B : ∀ x : frontier U, ContDiffBump (x : E n) := fun x =>
    ⟨r x / 4, r x / 2, by have := hr x x.2; positivity, by have := hr x x.2; linarith⟩
  have hmin : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ i : s, t₀ ≤ r (i : frontier U) / 2 := by
    by_cases hne : Nonempty s
    · obtain ⟨i, hi⟩ := Finite.exists_min (fun i : s => r ((i : frontier U) : E n) / 2)
      exact ⟨_, by have := hr _ (i : frontier U).2; positivity, hi⟩
    · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩
  obtain ⟨t₀, ht₀, hmin⟩ := hmin
  let e := (s.equivFin).symm
  refine ⟨s.card, fun i => B (e i), fun i => ν (e i : frontier U), t₀, ht₀,
    fun i => ⟨(B (e i)).contDiff, (B (e i)).hasCompactSupport⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
    refine ⟨e.symm ⟨i, hi⟩, ?_⟩
    have he : e (e.symm ⟨i, hi⟩) = ⟨i, hi⟩ := e.apply_symm_apply _
    change B (e (e.symm ⟨i, hi⟩)) x ≠ 0
    rw [he]
    change B i x ≠ 0
    rw [(B i).one_of_mem_closedBall (Metric.ball_subset_closedBall hxi)]
    exact one_ne_zero
  · intro i t ht x hx
    set p : frontier U := (e i : frontier U) with hp
    change x - (t * B p x) • ν p ∈ closure U at hx
    change x ∈ closure U ∧ (x ∈ frontier U → B p x = 0)
    by_cases h0 : B p x = 0
    · simp only [h0, mul_zero, zero_smul, sub_zero] at hx
      exact ⟨hx, fun _ => h0⟩
    · have hpos : 0 < B p x := lt_of_le_of_ne (B p).nonneg (Ne.symm h0)
      have hxb : x ∈ Metric.ball (p : E n) (r p / 2) := by
        have : x ∈ Function.support (B p) := h0
        rwa [(B p).support_eq] at this
      have hrp := hr p p.2
      have hxb' : x ∈ Metric.ball (p : E n) (r p) := Metric.ball_subset_ball (by linarith) hxb
      have hyb : x - (t * B p x) • ν p ∈ Metric.ball (p : E n) (r p) := by
        rw [Metric.mem_ball, dist_eq_norm] at hxb ⊢
        have h1 : ‖(t * B p x) • ν p‖ < r p / 2 := by
          rw [norm_smul, hν p p.2, mul_one, Real.norm_of_nonneg (by have := ht.1; positivity)]
          have := (B p).le_one (x := x)
          have := hmin (e i)
          have := ht.1
          have := ht.2
          nlinarith
        calc _ = ‖(x - p) - (t * B p x) • ν p‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
          _ < _ := by linarith
      have hνν : ⟪ν p, ν p⟫ = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hν p p.2]; norm_num
      have hlt : γ p x < ⟪x, ν p⟫ := by
        have h1 := (chart_closure (hν p p.2) (hγ p p.2) (hinv p p.2) (hloc p p.2) hyb).1 hx
        rw [sub_eq_add_neg, ← neg_smul, hinv p p.2, inner_add_left, inner_smul_left, hνν] at h1
        have := mul_pos ht.1 hpos
        simp at h1
        linarith
      have hxU : x ∈ U := by
        have : x ∈ U ∩ Metric.ball (p : E n) (r p) := by
          rw [hloc p p.2]; exact ⟨hxb', hlt⟩
        exact this.1
      exact ⟨subset_closure hxU, fun hf => (hf.2 (by rwa [hUo.interior_eq])).elim⟩

end Geo

/-! ### Composition with shears in `L²` -/

section Comp

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Density principle for uniformly Lipschitz families on `L²`. -/
private theorem dens {T : ℕ → (E n → F) → E n → F} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ᶠ k in atTop, ∀ f g : E n → F, MemLp f 2 volume → MemLp g 2 volume →
      eLpNorm (T k f - T k g) 2 volume ≤ C * eLpNorm (f - g) 2 volume)
    (hc : ∀ g : E n → F, Continuous g → HasCompactSupport g →
      Tendsto (fun k => eLpNorm (T k g - g) 2 volume) atTop (𝓝 0))
    {f : E n → F} (hf : MemLp f 2 volume) :
    Tendsto (fun k => eLpNorm (T k f - f) 2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ⊤
  · exact .of_forall fun k => by rw [hδt]; exact le_top
  have hC1 : C + 1 ≠ ⊤ := by simp [hC]
  have hC0 : C + 1 ≠ 0 := by simp
  obtain ⟨g, hgc, hg, hgcont, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ε := δ / 2 / (C + 1)) (by simp [hδ.ne', hC])
  filter_upwards [hT, (ENNReal.tendsto_nhds_zero.1 (hc g hgcont hgc)) (δ / 2)
    (ENNReal.half_pos hδ.ne')] with k hk hk2
  have e : T k f - f = (T k f - T k g) + ((T k g - g) + (g - f)) := by abel
  have hfg : eLpNorm (g - f) 2 volume = eLpNorm (f - g) 2 volume := eLpNorm_sub_comm ..
  calc eLpNorm (T k f - f) 2 volume
      ≤ eLpNorm (T k f - T k g) 2 volume + eLpNorm ((T k g - g) + (g - f)) 2 volume := by
        rw [e]
        exact eLpNorm_add_le (by norm_num)
    _ ≤ C * eLpNorm (f - g) 2 volume + (δ / 2 + eLpNorm (f - g) 2 volume) := by
        gcongr
        · exact hk f g hf hgm
        · refine (eLpNorm_add_le (by norm_num)).trans ?_
          rw [hfg]
          gcongr
    _ = (C + 1) * eLpNorm (f - g) 2 volume + δ / 2 := by ring
    _ ≤ (C + 1) * (δ / 2 / (C + 1)) + δ / 2 := by gcongr
    _ = δ := by rw [ENNReal.mul_div_cancel hC0 hC1, ENNReal.add_halves]

omit [NormedSpace ℝ F] in
/-- Uniform convergence of measurable functions to a continuous function `g`, with eventual
support in a common closed ball `Metric.closedBall 0 R`, implies `L²` convergence. -/
private theorem uniform_l2 {g : E n → F} (hg : Continuous g)
    {h : ℕ → E n → F} (hhm : ∀ k, AEStronglyMeasurable (h k) volume)
    (hh : ∀ δ > 0, ∀ᶠ k in atTop, ∀ x, dist (h k x) (g x) ≤ δ)
    {R : ℝ} (hR : ∀ᶠ k in atTop, ∀ x ∉ Metric.closedBall (0 : E n) R, h k x = 0 ∧ g x = 0) :
    Tendsto (fun k => eLpNorm (h k - g) 2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  set V := volume (Metric.closedBall (0 : E n) R) ^ (1 / (2 : ℝ≥0∞).toReal) with hV
  have hVt : V ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by simp) (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c * V ≤ δ := by
    by_cases hδt : δ = ⊤
    · exact ⟨1, one_pos, by rw [hδt]; exact le_top⟩
    · have hd : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
      refine ⟨δ.toReal / (V.toReal + 1), by positivity, ?_⟩
      have hV2 : ENNReal.ofReal (δ.toReal / (V.toReal + 1)) * V =
          ENNReal.ofReal (δ.toReal / (V.toReal + 1) * V.toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hVt]
      rw [hV2]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [ENNReal.toReal_nonneg (a := V), hd]
  filter_upwards [hh c hc0, hR] with k hk hkR
  exact (eLpNorm_sub_le_of_dist_bdd volume (by norm_num)
    measurableSet_closedBall.nullMeasurableSet hc0.le
    ((hhm k).sub hg.aestronglyMeasurable) hk
    (fun x hx => by_contra fun hx' => hx (hkR x hx').1)
    (fun x hx => by_contra fun hx' => hx (hkR x hx').2)).trans hc

private theorem volume_eq_hausdorff : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    (volume : Measure (E n)) = c • Measure.hausdorffMeasure (n : ℝ) := by
  have : (Measure.hausdorffMeasure (n : ℝ) : Measure (E n)).IsAddHaarMeasure := by
    have := MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E n)
    rwa [finrank_euclideanSpace_fin] at this
  refine ⟨_, ?_, ?_, Measure.isAddLeftInvariant_eq_smul volume (Measure.hausdorffMeasure (n : ℝ))⟩
  · have := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (volume : Measure (E n))
      (Measure.hausdorffMeasure (n : ℝ))
    simpa using this.ne'
  · simp

private theorem shear_antilipschitz {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (ν : E n) : ∃ t₁ > 0, ∀ t : ℝ, |t| ≤ t₁ → AntilipschitzWith 2 (shear θ ν t) := by
  obtain ⟨K, hK⟩ := (hθ.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hc one_ne_zero
  refine ⟨1 / (2 * (K * ‖ν‖ + 1)), by positivity, fun t ht => ?_⟩
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  have h1 : dist (θ x) (θ y) ≤ K * dist x y := hK.dist_le_mul x y
  have h2 : dist x y ≤ dist (shear θ ν t x) (shear θ ν t y) + |t| * (K * dist x y) * ‖ν‖ := by
    have e : x - y = (shear θ ν t x - shear θ ν t y) + (t * (θ x - θ y)) • ν := by
      simp only [shear]; module
    rw [dist_eq_norm, dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [← e, norm_smul, norm_mul, Real.norm_eq_abs, ← dist_eq_norm (θ x), ← dist_eq_norm x]
    gcongr
  have h3 : |t| * (K * ‖ν‖ + 1) ≤ 1 / 2 := by
    calc _ ≤ 1 / (2 * (K * ‖ν‖ + 1)) * (K * ‖ν‖ + 1) := by gcongr
      _ = 1 / 2 := by field_simp
  have h4 : |t| * (K * dist x y) * ‖ν‖ ≤ 1 / 2 * dist x y := by
    have := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := x) (y := y))
    nlinarith [mul_nonneg (abs_nonneg t) (dist_nonneg (x := x) (y := y))]
  push_cast
  linarith

private theorem map_shear_le {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (ν : E n) : ∃ t₁ > 0, ∀ t : ℝ, |t| ≤ t₁ →
      (volume : Measure (E n)).map (shear θ ν t) ≤ (2 : ℝ≥0∞) ^ n • volume := by
  obtain ⟨t₁, ht₁, h⟩ := shear_antilipschitz hθ hc ν
  obtain ⟨c, hc0, hct, hv⟩ := volume_eq_hausdorff (n := n)
  refine ⟨t₁, ht₁, fun t ht => Measure.le_iff.2 fun s hs => ?_⟩
  rw [Measure.map_apply (shear_contDiff hθ ν t).continuous.measurable hs, hv]
  simp only [smul_apply, smul_eq_mul]
  have := (h t ht).hausdorffMeasure_preimage_le (d := n) (by positivity) s
  calc _ ≤ c * ((2 : ℝ≥0) ^ (n : ℝ) * Measure.hausdorffMeasure (n : ℝ) s) := by gcongr
    _ = _ := by
      rw [ENNReal.rpow_natCast]
      push_cast
      ring

omit [NormedSpace ℝ F] in
private theorem eLpNorm_comp_shear_le {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (ν : E n) : ∃ t₁ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t : ℝ, |t| ≤ t₁ →
      (∀ f : E n → F, AEStronglyMeasurable f volume →
        AEStronglyMeasurable (fun x => f (shear θ ν t x)) volume ∧
        eLpNorm (fun x => f (shear θ ν t x)) 2 volume ≤ C * eLpNorm f 2 volume) := by
  obtain ⟨t₁, ht₁, h⟩ := map_shear_le hθ hc ν
  have h2 : (2 : ℝ≥0∞) ^ n ≠ ⊤ := by simp
  refine ⟨t₁, ht₁, ((2 : ℝ≥0∞) ^ n) ^ (1 / (2 : ℝ≥0∞)).toReal,
    ENNReal.rpow_ne_top_of_nonneg (by simp) h2, fun t ht f hf => ?_⟩
  have hm : AEMeasurable (shear θ ν t) volume :=
    (shear_contDiff hθ ν t).continuous.measurable.aemeasurable
  have hf' : AEStronglyMeasurable f (volume.map (shear θ ν t)) :=
    (hf.smul_measure _).mono_measure (h t ht)
  refine ⟨hf'.comp_aemeasurable hm, ?_⟩
  have e := eLpNorm_map_measure (p := 2) hf' hm
  change eLpNorm (f ∘ shear θ ν t) 2 volume ≤ _
  rw [← e]
  refine (eLpNorm_mono_measure f (h t ht)).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hf]
  rfl

/-- Composition with small shears converges in `L²`. -/
private theorem comp_shear_tendsto {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (ν : E n) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {f : E n → F} (hf : MemLp f 2 volume) :
    Tendsto (fun k => eLpNorm ((fun x => f (shear θ ν (t k) x)) - f) 2 volume) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁, C, hC, hb⟩ := eLpNorm_comp_shear_le (F := F) hθ hc ν
  have hsmall : ∀ᶠ k in atTop, |t k| ≤ t₁ := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 ht).eventually (gt_mem_nhds ht₁)
    filter_upwards [this] with k hk using le_of_lt hk
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hc
  -- replace the parameters by admissible ones
  let s : ℕ → ℝ := fun k => if |t k| ≤ t₁ then t k else 0
  have hs : ∀ k, |s k| ≤ t₁ := fun k => by
    by_cases hk : |t k| ≤ t₁ <;> simp [s, hk, ht₁.le]
  have hst : s =ᶠ[atTop] t := by filter_upwards [hsmall] with k hk; simp [s, hk]
  have hs0 : Tendsto s atTop (𝓝 0) := ht.congr' hst.symm
  suffices h : Tendsto (fun k => eLpNorm ((fun x => f (shear θ ν (s k) x)) - f) 2 volume)
      atTop (𝓝 0) by
    refine h.congr' ?_
    filter_upwards [hst] with k hk
    rw [hk]
  refine dens (T := fun k f x => f (shear θ ν (s k) x)) hC (.of_forall fun k f g hf hg => ?_)
    (fun g hg hgc => ?_) hf
  · exact ((hb _ (hs k)) (f - g) (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)).2
  · have hdist : ∀ k x, dist (shear θ ν (s k) x) x ≤ |s k| * (M * ‖ν‖) := fun k x => by
      rw [dist_eq_norm, shear, sub_sub_cancel_left, norm_neg, norm_smul, norm_mul, Real.norm_eq_abs,
        mul_assoc]
      gcongr
      exact hM x
    have hlim : Tendsto (fun k => |s k| * (M * ‖ν‖)) atTop (𝓝 0) := by
      simpa using (hs0.abs).mul_const (M * ‖ν‖)
    obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E n)
    refine uniform_l2 (R := R + 1) hg
      (fun k => ((hb _ (hs k)) g hg.aestronglyMeasurable).1) (fun δ hδ => ?_) ?_
    · obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuous_iff.1
        (hgc.uniformContinuous_of_continuous hg) δ hδ
      filter_upwards [hlim.eventually (gt_mem_nhds hρ)] with k hk x
      exact (hu ((hdist k x).trans_lt hk)).le
    · filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with k hk x hx
      have hz : ∀ y, dist y x ≤ 1 → g y = 0 := fun y hy => by
        refine image_eq_zero_of_notMem_tsupport fun hy' => hx ?_
        have h1 := hR hy'
        rw [Metric.mem_closedBall] at h1 ⊢
        linarith [dist_triangle x y 0, dist_comm x y]
      exact ⟨hz _ ((hdist k x).trans hk.le), hz _ (by simp)⟩

end Comp

/-! ### Iterated shears -/

section Seq

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ}

/-- Data of one shear: a cutoff and a direction. -/
private abbrev Dat (n : ℕ) := (E n → ℝ) × E n

/-- Iterated shears. -/
private noncomputable def shears (t : ℝ) : List (Dat n) → E n → E n
  | [], x => x
  | p :: l, x => shears t l (shear p.1 p.2 t x)

/-- Iterated Piola transforms, the head acting last. -/
private noncomputable def piolas (t : ℝ) (f : E n → E n) : List (Dat n) → E n → E n
  | [] => f
  | p :: l => piola p.1 p.2 t (piolas t f l)

private theorem shears_continuous {l : List (Dat n)} (hl : ∀ p ∈ l, ContDiff ℝ ∞ p.1) (t : ℝ) :
    Continuous (shears t l) := by
  induction l with
  | nil => exact continuous_id
  | cons p l ih =>
    exact (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)).comp
      (shear_contDiff (hl p List.mem_cons_self) p.2 t).continuous

private theorem piolas_contDiff {l : List (Dat n)} (hl : ∀ p ∈ l, ContDiff ℝ ∞ p.1) (t : ℝ)
    {f : E n → E n} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (piolas t f l) := by
  induction l with
  | nil => exact hf
  | cons p l ih =>
    exact piola_contDiff (hl p List.mem_cons_self) p.2 t
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

private theorem piolas_dvg {l : List (Dat n)} (hl : ∀ p ∈ l, ContDiff ℝ ∞ p.1) (t : ℝ)
    {f : E n → E n} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, dvg f x = 0) (x : E n) :
    dvg (piolas t f l) x = 0 := by
  induction l generalizing x with
  | nil => exact hd x
  | cons p l ih =>
    have hl' : ∀ q ∈ l, ContDiff ℝ ∞ q.1 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    exact piola_dvg (hl p List.mem_cons_self) p.2 t (piolas_contDiff hl' t hf) (ih hl') x

private theorem piolas_eq_zero {l : List (Dat n)} (t : ℝ) {f : E n → E n} {x : E n}
    (hx : f (shears t l x) = 0) : piolas t f l x = 0 := by
  induction l generalizing x with
  | nil => exact hx
  | cons p l ih =>
    have h : piolas t f l (shear p.1 p.2 t x) = 0 := ih hx
    simp [piolas, piola, h]

private theorem shears_mem {U : Set (E n)} {l : List (Dat n)} {t : ℝ}
    (hl : ∀ p ∈ l, ∀ x, x - (t * p.1 x) • p.2 ∈ closure U →
      x ∈ closure U ∧ (x ∈ frontier U → p.1 x = 0)) {x : E n} (hx : shears t l x ∈ closure U) :
    x ∈ closure U ∧ (x ∈ frontier U → ∀ p ∈ l, p.1 x = 0) := by
  induction l generalizing x with
  | nil => exact ⟨hx, fun _ p hp => by simp at hp⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hx
    obtain ⟨h3, h4⟩ := hl p List.mem_cons_self x h1
    refine ⟨h3, fun hf q hq => ?_⟩
    have h0 := h4 hf
    have hsh : shear p.1 p.2 t x = x := by simp [shear, h0]
    rw [hsh] at h2
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h0
    · exact h2 hf q hq

private theorem shears_dist {l : List (Dat n)}
    (hl : ∀ p ∈ l, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1)
    (t : ℝ) : ∃ M : ℝ, ∀ x, dist (shears t l x) x ≤ M := by
  induction l with
  | nil => exact ⟨0, fun x => by simp [shears]⟩
  | cons p l ih =>
    obtain ⟨M, hM⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hl p List.mem_cons_self
    obtain ⟨A, hA⟩ := h1.continuous.bounded_above_of_compact_support h2
    refine ⟨M + |t| * A * ‖p.2‖, fun x => ?_⟩
    refine (dist_triangle _ (shear p.1 p.2 t x) _).trans (add_le_add (hM _) ?_)
    rw [dist_eq_norm, shear, sub_sub_cancel_left, norm_neg, norm_smul, norm_mul, Real.norm_eq_abs]
    gcongr
    exact hA x

/-- Compactness step of `exists_margin`. -/
private theorem margin_aux {U : Set (E n)} (hUo : IsOpen U) {Ψ : E n → E n} (hcont : Continuous Ψ)
    (hcomp : ∀ ε, IsCompact (Ψ ⁻¹' Metric.cthickening ε (closure U)))
    (hin : Ψ ⁻¹' closure U ⊆ U) :
    ∃ ε > 0, IsCompact (Ψ ⁻¹' Metric.cthickening ε (closure U)) ∧
      Ψ ⁻¹' Metric.cthickening ε (closure U) ⊆ U := by
  have hQc : IsCompact ((Ψ ⁻¹' Metric.cthickening 1 (closure U)) \ U) := (hcomp 1).diff hUo
  rcases ((Ψ ⁻¹' Metric.cthickening 1 (closure U)) \ U).eq_empty_or_nonempty with hQe | hQn
  · exact ⟨1, one_pos, hcomp 1, sdiff_eq_empty.1 hQe⟩
  by_cases hUe : (closure U).Nonempty
  · have hd : Continuous fun x => Metric.infDist (Ψ x) (closure U) :=
      (Metric.continuous_infDist_pt (closure U)).comp hcont
    obtain ⟨x₀, hx₀, hmin⟩ := hQc.exists_isMinOn hQn hd.continuousOn
    have hnot : Ψ x₀ ∉ closure U := fun h => hx₀.2 (hin (mem_preimage.2 h))
    have hpos : 0 < Metric.infDist (Ψ x₀) (closure U) :=
      (isClosed_closure.notMem_iff_infDist_pos hUe).1 hnot
    obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < Metric.infDist (Ψ x₀) (closure U) := by
      refine ⟨min 1 (Metric.infDist (Ψ x₀) (closure U) / 2), lt_min one_pos (half_pos hpos),
        min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self hpos)⟩
    refine ⟨ε, hε, hcomp ε, fun x hx => ?_⟩
    by_contra hxU
    have hx1 : Ψ x ∈ Metric.cthickening ε (closure U) := hx
    have hx2 : Ψ x ∈ Metric.cthickening 1 (closure U) := Metric.cthickening_mono hε1 _ hx1
    have h1 : Metric.infDist (Ψ x₀) (closure U) ≤ Metric.infDist (Ψ x) (closure U) :=
      isMinOn_iff.1 hmin x ⟨hx2, hxU⟩
    have h2 : Metric.infDist (Ψ x) (closure U) ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε.le (Metric.mem_cthickening_iff.1 hx1)
    linarith
  · obtain ⟨x, hx, -⟩ := hQn
    rw [not_nonempty_iff_eq_empty] at hUe
    simp [hUe] at hx

/-- After the shears a small neighbourhood of `closure U` comes from a compact part of `U`. -/
private theorem exists_margin {U : Set (E n)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {l : List (Dat n)} (hl : ∀ p ∈ l, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1) {t : ℝ}
    (hcov : ∀ x ∈ frontier U, ∃ p ∈ l, p.1 x ≠ 0)
    (hsh : ∀ p ∈ l, ∀ x, x - (t * p.1 x) • p.2 ∈ closure U →
      x ∈ closure U ∧ (x ∈ frontier U → p.1 x = 0)) :
    ∃ ε > 0, IsCompact (shears t l ⁻¹' Metric.cthickening ε (closure U)) ∧
      shears t l ⁻¹' Metric.cthickening ε (closure U) ⊆ U := by
  have hcont := shears_continuous (fun p hp => (hl p hp).1) t
  obtain ⟨M, hM⟩ := shears_dist hl t
  have hcomp : ∀ ε, IsCompact (shears t l ⁻¹' Metric.cthickening ε (closure U)) := fun ε => by
    refine Metric.isCompact_of_isClosed_isBounded
      (Metric.isClosed_cthickening.preimage hcont) ?_
    obtain ⟨R, hR⟩ := (hUb.closure.cthickening (δ := ε)).subset_closedBall (0 : E n)
    refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := M + R)).subset fun x hx => ?_
    have h1 := hR hx
    have h2 := hM x
    rw [Metric.mem_closedBall] at h1 ⊢
    linarith [dist_triangle x (shears t l x) 0, dist_comm x (shears t l x)]
  have hin : shears t l ⁻¹' closure U ⊆ U := fun x hx => by
    obtain ⟨h1, h2⟩ := shears_mem hsh hx
    by_contra hxU
    have hf : x ∈ frontier U := ⟨h1, by rwa [hUo.interior_eq]⟩
    obtain ⟨p, hp, hp0⟩ := hcov x hf
    exact hp0 (h2 hf p hp)
  exact margin_aux hUo hcont hcomp hin

end Seq

/-! ### `L²` convergence of Piola transforms -/

section Step

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Convergence in `L²(ℝⁿ)`. -/
private def Conv (f : ℕ → E n → F) (u : E n → F) : Prop :=
  Tendsto (fun k => eLpNorm (f k - u) 2 volume) atTop (𝓝 0)

private theorem Conv.bdd {f : ℕ → E n → F} {u : E n → F} (h : Conv f u) :
    ∀ᶠ k in atTop, eLpNorm (f k) 2 volume ≤ eLpNorm u 2 volume + 1 := by
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h) 1 one_pos] with k hk
  have e : f k = u + (f k - u) := by abel
  calc eLpNorm (f k) 2 volume = eLpNorm (u + (f k - u)) 2 volume := by rw [← e]
    _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans (by gcongr)

/-- Small relative perturbations keep the limit. -/
private theorem Conv.perturb {a b : ℕ → E n → F} {c : ℕ → E n → G} {u : E n → F} {w : E n → G}
    (ha : Conv a u) (hc : Conv c w) (hu : MemLp u 2 volume) (hw : MemLp w 2 volume)
    (hac : ∀ k, Continuous (a k)) (hbc : ∀ k, Continuous (b k)) (hcc : ∀ k, Continuous (c k))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) {M : ℝ}
    (h : ∀ᶠ k in atTop, ∀ x, ‖b k x - a k x‖ ≤ |s k| * M * (‖a k x‖ + ‖c k x‖)) : Conv b u := by
  set D := (eLpNorm u 2 volume + 1) + (eLpNorm w 2 volume + 1) with hD
  have hDt : D ≠ ⊤ := by
    simp [hD, hu.eLpNorm_lt_top.ne, hw.eLpNorm_lt_top.ne]
  have hlim : Tendsto (fun k => ‖s k * M‖ₑ * D + eLpNorm (a k - u) 2 volume) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖s k * M‖ₑ) atTop (𝓝 0) := by
      have := (hs.mul_const M).eNorm
      simpa using this
    have h2 := ENNReal.Tendsto.mul_const (b := D) h1 (Or.inr hDt)
    simpa using h2.add ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun k => bot_le) ?_
  filter_upwards [h, ha.bdd, hc.bdd] with k hk h1 h2
  have e : b k - u = (b k - a k) + (a k - u) := by abel
  rw [e]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  calc eLpNorm (b k - a k) 2 volume
      ≤ eLpNorm ((s k * M) • ((fun x => ‖a k x‖) + fun x => ‖c k x‖)) 2 volume := by
        refine eLpNorm_mono_ae ((hbc k).sub (hac k)).aestronglyMeasurable (.of_forall fun x => ?_)
        refine (hk x).trans ?_
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (add_nonneg (norm_nonneg (a k x)) (norm_nonneg (c k x)))]
        gcongr
        exact le_abs_self M
    _ = ‖s k * M‖ₑ * eLpNorm ((fun x => ‖a k x‖) + fun x => ‖c k x‖) 2 volume :=
        eLpNorm_const_smul ..
    _ ≤ ‖s k * M‖ₑ * D := by
        gcongr
        refine (eLpNorm_add_le (by norm_num)).trans ?_
        rw [eLpNorm_norm _ (hac k).aestronglyMeasurable,
          eLpNorm_norm _ (hcc k).aestronglyMeasurable]
        exact add_le_add h1 h2

/-- Composition with vanishing shears keeps limits. -/
private theorem Conv.comp_shear [NormedSpace ℝ F] {f : ℕ → E n → F} {u : E n → F} (h : Conv f u)
    (hu : MemLp u 2 volume) (hf : ∀ k, Continuous (f k))
    {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (ν : E n)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Conv (fun k x => f k (shear θ ν (t k) x)) u := by
  obtain ⟨t₁, ht₁, C, hC, hb⟩ := eLpNorm_comp_shear_le (F := F) hθ hc ν
  have hlim : Tendsto (fun k => C * eLpNorm (f k - u) 2 volume +
      eLpNorm ((fun x => u (shear θ ν (t k) x)) - u) 2 volume) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := C) h (Or.inr hC)
    simpa using h2.add (comp_shear_tendsto hθ hc ν ht hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun k => bot_le) ?_
  have := (tendsto_zero_iff_norm_tendsto_zero.1 ht).eventually (gt_mem_nhds ht₁)
  filter_upwards [this] with k hk
  have e : (fun x => f k (shear θ ν (t k) x)) - u =
      (fun x => (f k - u) (shear θ ν (t k) x)) + ((fun x => u (shear θ ν (t k) x)) - u) := by
    funext x; simp
  rw [e]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  exact ((hb (t k) (le_of_lt hk)) (f k - u)
    ((hf k).aestronglyMeasurable.sub hu.aestronglyMeasurable)).2

/-- One Piola step keeps `L²` limits. -/
private theorem piola_conv {f : ℕ → E n → E n} {u : E n → E n} (h : Conv f u)
    (hu : MemLp u 2 volume)
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (ν : E n) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Conv (fun k => piola θ ν (t k) (f k)) u := by
  obtain ⟨M, hM⟩ := (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 := h.comp_shear hu (fun k => (hf k).continuous) hθ hc ν ht
  have hcont : ∀ k, Continuous fun x => f k (shear θ ν (t k) x) := fun k =>
    (hf k).continuous.comp (shear_contDiff hθ ν (t k)).continuous
  refine h1.perturb h1 hu hu hcont (fun k => (piola_contDiff hθ ν (t k) (hf k)).continuous)
    hcont ht (M := M * ‖ν‖) (.of_forall fun k x => ?_)
  set a := f k (shear θ ν (t k) x) with ha
  have e : piola θ ν (t k) (f k) x - a =
      t k • ((fderiv ℝ θ x a) • ν - (fderiv ℝ θ x ν) • a) := by
    simp only [piola, ← ha]; module
  rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h2 : ‖fderiv ℝ θ x a‖ ≤ M * ‖a‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (by gcongr; exact hM x)
  have h3 : ‖fderiv ℝ θ x ν‖ ≤ M * ‖ν‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (by gcongr; exact hM x)
  calc _ ≤ M * ‖a‖ * ‖ν‖ + M * ‖ν‖ * ‖a‖ := by gcongr
    _ = _ := by ring

private theorem tri7 (a b c d e f g : F) :
    ‖a - b + c - d + e + f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have h1 := norm_sub_le (a - b + c - d + e + f) g
  have h2 := norm_add_le (a - b + c - d + e) f
  have h3 := norm_add_le (a - b + c - d) e
  have h4 := norm_sub_le (a - b + c) d
  have h5 := norm_add_le (a - b) c
  have h6 := norm_sub_le a b
  linarith

/-- One Piola step keeps `H¹` limits. -/
private theorem piola_conv_fderiv {f : ℕ → E n → E n} {u : E n → E n} {w : E n → E n →L[ℝ] E n}
    (h : Conv f u) (hu : MemLp u 2 volume) (hD : Conv (fun k => fderiv ℝ (f k)) w)
    (hw : MemLp w 2 volume)
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (ν : E n) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Conv (fun k => fderiv ℝ (piola θ ν (t k) (f k))) w := by
  obtain ⟨M, hM⟩ := (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hθ' : ContDiff ℝ ∞ (fderiv ℝ θ) := hθ.fderiv_right (by simp)
  obtain ⟨N, hN⟩ := (hθ'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hc.fderiv ℝ).fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have h1 := h.comp_shear hu (fun k => (hf k).continuous) hθ hc ν ht
  have h2 := hD.comp_shear hw (fun k => (hf k).continuous_fderiv (by simp)) hθ hc ν ht
  have hc1 : ∀ k, Continuous fun x => f k (shear θ ν (t k) x) := fun k =>
    (hf k).continuous.comp (shear_contDiff hθ ν (t k)).continuous
  have hc2 : ∀ k, Continuous fun x => fderiv ℝ (f k) (shear θ ν (t k) x) := fun k =>
    ((hf k).continuous_fderiv (by simp)).comp (shear_contDiff hθ ν (t k)).continuous
  have hsmall := (tendsto_zero_iff_norm_tendsto_zero.1 ht).eventually (ge_mem_nhds one_pos)
  refine h2.perturb h1 hw hu hc2
    (fun k => (piola_contDiff hθ ν (t k) (hf k)).continuous_fderiv (by simp)) hc1 ht
    (M := 2 * N * ‖ν‖ + 4 * M * ‖ν‖ * (1 + M * ‖ν‖)) ?_
  filter_upwards [hsmall] with k hk x
  rw [Real.norm_eq_abs] at hk
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set a := f k (shear θ ν (t k) x) with ha
  set A := fderiv ℝ (f k) (shear θ ν (t k) x) with hA
  set d := fderiv ℝ θ x with hd
  set H := fderiv ℝ (fderiv ℝ θ) x with hH
  set τ := t k with hτ
  have b1 : ∀ z : E n, ‖d z‖ ≤ M * ‖z‖ := fun z => (d.le_opNorm z).trans (by gcongr; exact hM x)
  have b2 : ∀ y z : E n, ‖H y z‖ ≤ N * ‖y‖ * ‖z‖ := fun y z => by
    have q1 : ‖H y‖ ≤ N * ‖y‖ := (H.le_opNorm y).trans (by gcongr; exact hN x)
    exact ((H y).le_opNorm z).trans (by gcongr)
  have b3 : ∀ z : E n, ‖A z‖ ≤ ‖A‖ * ‖z‖ := A.le_opNorm
  have e : (fderiv ℝ (piola θ ν τ (f k)) x - A) v =
      τ • ((-(d v)) • A ν - (d ν) • A v + (τ * d ν * d v) • A ν - (H v ν) • a + (H v a) • ν
        + (d (A v)) • ν - (τ * d v * d (A ν)) • ν) := by
    rw [sub_apply, piola_hasFDerivAt hθ ν τ (hf k)]
    simp only [← ha, ← hA, ← hd, ← hH, map_sub, map_smul, smul_eq_mul]
    module
  rw [e, norm_smul, Real.norm_eq_abs]
  refine le_trans ?_ (le_of_eq (show |τ| * ((2 * N * ‖ν‖ + 4 * M * ‖ν‖ * (1 + M * ‖ν‖)) *
    ((‖A‖ + ‖a‖) * ‖v‖)) = _ by ring))
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)
  set P := ‖ν‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  have n1 : ‖(-(d v)) • A ν‖ ≤ M * ‖v‖ * (‖A‖ * P) := by
    rw [norm_smul, norm_neg]; gcongr; exacts [b1 v, b3 ν]
  have n2 : ‖(d ν) • A v‖ ≤ M * P * (‖A‖ * ‖v‖) := by
    rw [norm_smul]; gcongr; exacts [b1 ν, b3 v]
  have n3 : ‖(τ * d ν * d v) • A ν‖ ≤ 1 * (M * P) * (M * ‖v‖) * (‖A‖ * P) := by
    rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs τ]; gcongr; exacts [b1 ν, b1 v, b3 ν]
  have n4 : ‖(H v ν) • a‖ ≤ N * ‖v‖ * P * ‖a‖ := by
    rw [norm_smul]; gcongr; exact b2 v ν
  have n5 : ‖(H v a) • ν‖ ≤ N * ‖v‖ * ‖a‖ * P := by
    rw [norm_smul]; gcongr; exact b2 v a
  have n6 : ‖(d (A v)) • ν‖ ≤ M * (‖A‖ * ‖v‖) * P := by
    rw [norm_smul]; gcongr; exact (b1 _).trans (by gcongr; exact b3 v)
  have n7 : ‖(τ * d v * d (A ν)) • ν‖ ≤ 1 * (M * ‖v‖) * (M * (‖A‖ * P)) * P := by
    rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs τ]; gcongr
    exacts [b1 v, (b1 _).trans (by gcongr; exact b3 ν)]
  refine (tri7 _ _ _ _ _ _ _).trans ?_
  have p1 : 0 ≤ M * P * (‖A‖ * ‖v‖) := by positivity
  have p2 : 0 ≤ N * P * (‖A‖ * ‖v‖) := by positivity
  have p3 : 0 ≤ M * P * (‖a‖ * ‖v‖) := by positivity
  have p4 : 0 ≤ M * P * (M * P) * (‖A‖ * ‖v‖) := by positivity
  have p5 : 0 ≤ M * P * (M * P) * (‖a‖ * ‖v‖) := by positivity
  linarith [n1, n2, n3, n4, n5, n6, n7, p1, p2, p3, p4, p5]

/-- Iterated Piola transforms keep the limits. -/
private theorem piolas_conv {l : List (Dat n)}
    (hl : ∀ p ∈ l, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1)
    {f : ℕ → E n → E n} {u : E n → E n} (h : Conv f u) (hu : MemLp u 2 volume)
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Conv (fun k => piolas (t k) (f k) l) u ∧
      ∀ w : E n → E n →L[ℝ] E n, MemLp w 2 volume → Conv (fun k => fderiv ℝ (f k)) w →
        Conv (fun k => fderiv ℝ (piolas (t k) (f k) l)) w := by
  induction l with
  | nil => exact ⟨h, fun w _ hD => hD⟩
  | cons p l ih =>
    have hl' : ∀ q ∈ l, ContDiff ℝ ∞ q.1 ∧ HasCompactSupport q.1 := fun q hq =>
      hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := ih hl'
    obtain ⟨hp, hpc⟩ := hl p List.mem_cons_self
    have hs : ∀ k, ContDiff ℝ ∞ (piolas (t k) (f k) l) := fun k =>
      piolas_contDiff (fun q hq => (hl' q hq).1) _ (hf k)
    exact ⟨piola_conv h1 hu hs hp hpc p.2 ht, fun w hw hD =>
      piola_conv_fderiv h1 hu (h2 w hw hD) hw hs hp hpc p.2 ht⟩

end Step

/-! ### Mollification -/

section Moll

open MeasureTheory Topology Filter Set ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace NNReal Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mollification by a normalized bump. -/
private noncomputable def moll (B : ContDiffBump (0 : E n)) (u : E n → F) : E n → F :=
  B.normed volume ⋆[lsmul ℝ ℝ] u

private theorem moll_apply (B : ContDiffBump (0 : E n)) (u : E n → F) (x : E n) :
    moll B u x = ∫ y, B.normed volume (x - y) • u y := by
  rw [moll, convolution_lsmul_swap]

private theorem moll_integrable (B : ContDiffBump (0 : E n)) {u : E n → F} (hu : MemLp u 2 volume)
    (x : E n) : Integrable (fun y => B.normed volume (x - y) • u y) volume := by
  have h := (B.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    B.continuous_normed (hu.locallyIntegrable (by norm_num)) x
  have h2 := h.integrable_swap
  simpa using h2

private theorem moll_contDiff (B : ContDiffBump (0 : E n)) {u : E n → F} (hu : MemLp u 2 volume) :
    ContDiff ℝ ∞ (moll B u) :=
  B.hasCompactSupport_normed.contDiff_convolution_left _ B.contDiff_normed
    (hu.locallyIntegrable (by norm_num))

private theorem moll_norm_le (B : ContDiffBump (0 : E n)) {u : E n → F} (hu : MemLp u 2 volume) :
    eLpNorm (moll B u) 2 volume ≤ eLpNorm u 2 volume := by
  have hK : eLpNorm (B.normed volume) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm B.continuous_normed.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm B.integrable_normed]
    simp only [Real.norm_of_nonneg (B.nonneg_normed _), ContDiffBump.integral_normed,
      ENNReal.ofReal_one]
  have hy := YoungConvolution.eLpNorm_convolution_le
    (B.continuous_normed (μ := volume)).aestronglyMeasurable hu.aestronglyMeasurable.norm
    (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, hK, one_mul] at hy
  rw [eLpNorm_norm _ hu.aestronglyMeasurable] at hy
  refine le_trans ?_ hy
  refine eLpNorm_mono_real (moll_contDiff B hu).continuous.aestronglyMeasurable fun x => ?_
  rw [moll_apply, convolution_lsmul_swap]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (.of_forall
    fun y => ?_)))
  simp only [norm_smul, Real.norm_of_nonneg (B.nonneg_normed _), smul_eq_mul]

private theorem moll_sub (B : ContDiffBump (0 : E n)) {u w : E n → F} (hu : MemLp u 2 volume)
    (hw : MemLp w 2 volume) : moll B u - moll B w = moll B (u - w) := by
  funext x
  rw [Pi.sub_apply, moll_apply, moll_apply, moll_apply,
    ← integral_sub (moll_integrable B hu x) (moll_integrable B hw x)]
  simp only [Pi.sub_apply, smul_sub]

private theorem moll_eq_zero (B : ContDiffBump (0 : E n)) {u : E n → F} {x : E n}
    (h : ∀ y, dist y x < B.rOut → u y = 0) : moll B u x = 0 := by
  rw [moll_apply]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_cases hy : dist y x < B.rOut
  · simp [h y hy]
  · have : x - y ∉ Function.support (B.normed volume) := by
      rw [B.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm]; exact hy
    simp [Function.notMem_support.1 this]

private theorem moll_tendsto [CompleteSpace F] {B : ℕ → ContDiffBump (0 : E n)}
    (hr : Tendsto (fun k => (B k).rOut) atTop (𝓝 0)) {u : E n → F} (hu : MemLp u 2 volume) :
    Tendsto (fun k => eLpNorm (moll (B k) u - u) 2 volume) atTop (𝓝 0) := by
  refine dens (T := fun k => moll (B k)) ENNReal.one_ne_top (.of_forall fun k f g hf hg => ?_)
    (fun g hg hgc => ?_) hu
  · rw [moll_sub _ hf hg, one_mul]
    exact moll_norm_le _ (hf.sub hg)
  · have hgm : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
    obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E n)
    refine uniform_l2 (R := R + 1) hg
      (fun k => (moll_contDiff _ hgm).continuous.aestronglyMeasurable) (fun δ hδ => ?_) ?_
    · obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuous_iff.1
        (hgc.uniformContinuous_of_continuous hg) δ hδ
      filter_upwards [hr.eventually (gt_mem_nhds hρ)] with k hk x
      exact ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable
        fun y hy => (hu ((Metric.mem_ball.1 hy).trans hk)).le
    · filter_upwards [hr.eventually (gt_mem_nhds one_pos)] with k hk x hx
      have hz : ∀ y, dist y x < 1 → g y = 0 := fun y hy => by
        refine image_eq_zero_of_notMem_tsupport fun hy' => hx ?_
        have h1 := hR hy'
        rw [Metric.mem_closedBall] at h1 ⊢
        linarith [dist_triangle x y 0, dist_comm x y]
      exact ⟨moll_eq_zero _ fun y hy => hz y (hy.trans hk), hz _ (by simp)⟩

/-- `w` is the weak total derivative of `u` on `ℝⁿ`. -/
private def WeakD (u : E n → F) (w : E n → E n →L[ℝ] F) : Prop :=
  ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ v,
    ∫ x, fderiv ℝ ψ x v • u x = -∫ x, ψ x • w x v

private theorem reflect_test (B : ContDiffBump (0 : E n)) (x : E n) :
    ContDiff ℝ ∞ (fun y => B.normed volume (x - y)) ∧
    HasCompactSupport (fun y => B.normed volume (x - y)) ∧
    ∀ y v, fderiv ℝ (fun y => B.normed volume (x - y)) y v =
      -fderiv ℝ (B.normed volume) (x - y) v := by
  have hs : ContDiff ℝ ∞ (B.normed volume) := B.contDiff_normed
  refine ⟨hs.comp (contDiff_const.sub contDiff_id),
    B.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x), fun y v => ?_⟩
  have h1 := (hs.differentiable (by simp) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x)
  have h2 : fderiv ℝ (fun y => B.normed volume (x - y)) y = _ := h1.fderiv
  rw [h2]; simp

private theorem moll_fderiv (B : ContDiffBump (0 : E n)) {u : E n → F} (hu : MemLp u 2 volume)
    (x v : E n) :
    fderiv ℝ (moll B u) x v = ∫ y, fderiv ℝ (B.normed volume) (x - y) v • u y := by
  have hs : ContDiff ℝ ∞ (B.normed volume) := B.contDiff_normed
  have hc : HasCompactSupport (B.normed (volume : Measure (E n))) := B.hasCompactSupport_normed
  have hli := hu.locallyIntegrable (by norm_num)
  have h := (hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hs.of_le (by simp)) hli x).fderiv
  rw [moll, h, convolution_def]
  have hint := (hc.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL (E n))
    (hs.continuous_fderiv (by simp)) hli x
  rw [ContinuousLinearMap.integral_apply hint]
  rw [← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [precompL_apply]

private theorem moll_fderiv_weak (B : ContDiffBump (0 : E n)) {u : E n → F} {w : E n → E n →L[ℝ] F}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (h : WeakD u w) :
    fderiv ℝ (moll B u) = moll B w := by
  funext x
  ext v
  obtain ⟨h1, h2, h3⟩ := reflect_test B x
  rw [moll_fderiv B hu, moll_apply, ContinuousLinearMap.integral_apply (moll_integrable B hw x)]
  have h4 := h _ h1 h2 v
  simp only [h3, neg_smul, integral_neg, neg_inj] at h4
  simpa using h4

end Moll

/-! ### Approximation by solenoidal test fields -/

section Approx

open MeasureTheory Topology Filter Set ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace NNReal Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ}

private theorem moll_dvg (B : ContDiffBump (0 : E n)) {u : E n → E n} (hu : MemLp u 2 volume)
    (hdiv : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (u x) = 0) (x : E n) : dvg (moll B u) x = 0 := by
  have hs : ContDiff ℝ ∞ (B.normed volume) := B.contDiff_normed
  have hc : HasCompactSupport (B.normed (volume : Measure (E n))) := B.hasCompactSupport_normed
  have hint : ∀ v, Integrable (fun y => fderiv ℝ (B.normed volume) (x - y) v • u y) volume := by
    intro v
    have hcv : HasCompactSupport (fun z => fderiv ℝ (B.normed (volume : Measure (E n))) z v) :=
      (hc.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] ℝ => T v) (by simp)
    have h := hcv.convolutionExists_left (lsmul ℝ ℝ)
      ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hu.locallyIntegrable (by norm_num)) x
    simpa using h.integrable_swap
  have hi : ∀ i, fderiv ℝ (moll B u) x (EuclideanSpace.single i 1) i =
      ∫ y, fderiv ℝ (B.normed volume) (x - y) (EuclideanSpace.single i 1) * u y i := by
    intro i
    rw [moll_fderiv B hu]
    have h := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).integral_comp_comm
      (hint (EuclideanSpace.single i 1))
    simpa using h.symm
  have hi2 : ∀ i, Integrable (fun y => fderiv ℝ (B.normed volume) (x - y)
      (EuclideanSpace.single i 1) * u y i) volume := fun i => by
    simpa using (EuclideanSpace.proj i : E n →L[ℝ] ℝ).integrable_comp
      (hint (EuclideanSpace.single i 1))
  obtain ⟨h1, h2, h3⟩ := reflect_test B x
  unfold dvg
  rw [Finset.sum_congr rfl fun i _ => hi i, ← integral_finsetSum _ fun i _ => hi2 i]
  have h4 := hdiv _ h1 h2
  simp only [h3, integral_neg, neg_eq_zero] at h4
  rw [← h4]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact sum_apply_single _ _

/-- Weakly solenoidal fields on `ℝⁿ` vanishing off `closure U` are limits of test fields. -/
private theorem approx {U : Set (E n)} (hU : IsBoundedLipschitzDomain U) {u : E n → E n}
    (hu : MemLp u 2 volume) (h0 : ∀ x ∉ closure U, u x = 0)
    (hdiv : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (u x) = 0) :
    ∃ v : ℕ → E n → E n, (∀ k, ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ U ∧ ∀ x, dvg (v k) x = 0) ∧ Conv v u ∧
      ∀ w : E n → E n →L[ℝ] E n, MemLp w 2 volume → WeakD u w →
        Conv (fun k => fderiv ℝ (v k)) w := by
  obtain ⟨m, θ, ν, t₀, ht₀, hθ, hcov, hsh⟩ := exists_shears hU
  let l : List (Dat n) := List.ofFn fun i => (θ i, ν i)
  have hl : ∀ p ∈ l, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1 := fun p hp => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hθ i
  have hlcov : ∀ x ∈ frontier U, ∃ p ∈ l, p.1 x ≠ 0 := fun x hx => by
    obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨(θ i, ν i), (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hi⟩
  let t : ℕ → ℝ := fun k => t₀ / 2 * (1 / ((k : ℝ) + 1))
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t₀ / 2)
  have htm : ∀ k, t k ∈ Ioo 0 t₀ := fun k => by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    refine ⟨by positivity, ?_⟩
    calc t k ≤ t₀ / 2 * 1 := by dsimp only [t]; gcongr
      _ < t₀ := by linarith
  have hm := fun k => exists_margin hU.1 hU.2.1 hl (t := t k) hlcov (fun p hp x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hsh i (t k) (htm k) x hx)
  choose ε hε hcomp hsub using hm
  let r : ℕ → ℝ := fun k => min (ε k) (1 / ((k : ℝ) + 1))
  have hr : ∀ k, 0 < r k := fun k => lt_min (hε k) (by positivity)
  let B : ℕ → ContDiffBump (0 : E n) := fun k =>
    ⟨r k / 2, r k, half_pos (hr k), half_lt_self (hr k)⟩
  have hB : Tendsto (fun k => (B k).rOut) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun k => (hr k).le)
      (fun k => min_le_right _ _)
  have hf : ∀ k, ContDiff ℝ ∞ (moll (B k) u) := fun k => moll_contDiff _ hu
  have hconv := piolas_conv hl (moll_tendsto hB hu) hu hf ht
  have hts : ∀ k, tsupport (piolas (t k) (moll (B k) u) l) ⊆
      shears (t k) l ⁻¹' Metric.cthickening (ε k) (closure U) := fun k => by
    refine closure_minimal (fun x hx => ?_) (hcomp k).isClosed
    by_contra hx'
    refine hx (piolas_eq_zero _ (moll_eq_zero _ fun y hy => h0 y fun hyU => hx' ?_))
    refine Metric.mem_cthickening_of_dist_le _ y _ _ hyU ?_
    rw [dist_comm]
    exact hy.le.trans (min_le_left _ _)
  refine ⟨fun k => piolas (t k) (moll (B k) u) l, fun k => ⟨?_, ?_, ?_, ?_⟩, hconv.1, ?_⟩
  · exact piolas_contDiff (fun p hp => (hl p hp).1) _ (hf k)
  · exact (hcomp k).of_isClosed_subset (isClosed_tsupport _) (hts k)
  · exact (hts k).trans (hsub k)
  · exact piolas_dvg (fun p hp => (hl p hp).1) _ (hf k) (moll_dvg _ hu hdiv)
  · intro w hw hD
    refine hconv.2 w hw ?_
    have e : (fun k => fderiv ℝ (moll (B k) u)) = fun k => moll (B k) w := by
      funext k; exact moll_fderiv_weak _ hu hw hD
    rw [e]
    exact moll_tendsto hB hw

end Approx

/-! ### Closed ranges and patches -/

section Rng

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

/-- A finite-rank perturbation of a lower bound gives closed range of the second projection. -/
private theorem closed_snd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (M : Submodule ℝ (X × Y)) (hM : IsClosed (M : Set (X × Y))) {m : ℕ}
    (ℓ : Fin m → X →L[ℝ] ℝ) (C : ℝ)
    (hb : ∀ p ∈ M, ‖p.1‖ ≤ C * (‖p.2‖ + ∑ i, ‖ℓ i p.1‖)) :
    IsClosed (M.map (LinearMap.snd ℝ X Y) : Set Y) := by
  have instLocalAuto1 : CompleteSpace M := hM.completeSpace_coe
  let S : M →L[ℝ] Y × (Fin m → ℝ) :=
    ((ContinuousLinearMap.snd ℝ X Y).prod
      ((ContinuousLinearMap.pi ℓ).comp (ContinuousLinearMap.fst ℝ X Y))).comp M.subtypeL
  have hS1 : ∀ p : M, (S p).1 = p.1.2 := fun p => rfl
  have hS2 : ∀ p : M, ∀ i, (S p).2 i = ℓ i p.1.1 := fun p i => rfl
  have hanti : AntilipschitzWith (Real.toNNReal (|C| * (1 + m) + 1)) S := by
    refine AddMonoidHomClass.antilipschitz_of_bound S fun p => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 : ‖p.1.2‖ ≤ ‖S p‖ := by rw [← hS1]; exact norm_fst_le _
    have h2 : ∀ i, ‖ℓ i p.1.1‖ ≤ ‖S p‖ := fun i => by
      rw [← hS2]; exact (norm_le_pi_norm _ i).trans (norm_snd_le _)
    have h3 : ∑ i, ‖ℓ i p.1.1‖ ≤ m * ‖S p‖ := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
    have h4 : ‖p.1.1‖ ≤ |C| * (1 + m) * ‖S p‖ := by
      refine (hb p.1 p.2).trans ?_
      calc _ ≤ |C| * (‖p.1.2‖ + ∑ i, ‖ℓ i p.1.1‖) := by
            gcongr; exact le_abs_self C
        _ ≤ |C| * (‖S p‖ + m * ‖S p‖) := by gcongr
        _ = _ := by ring
    change ‖p.1‖ ≤ _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · linarith [norm_nonneg (S p)]
    · have : 0 ≤ |C| * (1 + m) * ‖S p‖ := by positivity
      linarith
  have hcl : IsClosed (S.range : Set (Y × (Fin m → ℝ))) := by
    have h := hanti.isClosed_range S.uniformContinuous
    have e : (S.range : Set (Y × (Fin m → ℝ))) = Set.range S := LinearMap.coe_range _
    rw [e]
    exact h
  let K : Submodule ℝ (Y × (Fin m → ℝ)) := (LinearMap.inr ℝ Y (Fin m → ℝ)).range
  have hsup : IsClosed ((S.range ⊔ K : Submodule ℝ _) : Set (Y × (Fin m → ℝ))) :=
    Submodule.isClosed_sup_finiteDimensional _ _ hcl
  have hpre := hsup.preimage (f := fun y : Y => ((y, 0) : Y × (Fin m → ℝ))) (by fun_prop)
  convert hpre using 1
  ext y
  simp only [SetLike.mem_coe, Submodule.mem_map, mem_preimage, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨S ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, (0, -(S ⟨p, hp⟩).2), ⟨_, rfl⟩, ?_⟩
    ext <;> simp [hS1]
  · rintro ⟨_, ⟨p, rfl⟩, _, ⟨z, rfl⟩, h⟩
    refine ⟨p.1, p.2, ?_⟩
    have := congrArg Prod.fst h
    simpa [hS1] using this

/-- Segment-integral estimate for a measurable nonnegative function `F` integrated along
segments from `W` to `B`. -/
private theorem patch_poincare {n : ℕ} {F : E n → ℝ≥0∞} (hF : Measurable F) {W B : Set (E n)} :
    ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in W, ∫⁻ z in B, F (y + t • (z - y)) ≤
      2 ^ n * (volume W + volume B) * ∫⁻ x, F x := by
  have hscale : ∀ c : ℝ, 1 / 2 ≤ c → ∀ a : E n, ∫⁻ y, F (a + c • y) ≤ 2 ^ n * ∫⁻ x, F x := by
    intro c hc a
    have hc0 : 0 < c := by linarith
    have h1 : ∫⁻ y, F (a + c • y) = ∫⁻ y, F (c • y) := by
      have := lintegral_add_left_eq_self (μ := (volume : Measure (E n)))
        (fun y => F (c • y)) (c⁻¹ • a)
      rw [← this]
      refine lintegral_congr fun y => ?_
      rw [smul_add, smul_inv_smul₀ hc0.ne']
    have h2 : ∫⁻ y, F (c • y) = ENNReal.ofReal |(c ^ n)⁻¹| * ∫⁻ x, F x := by
      rw [← lintegral_map (μ := (volume : Measure (E n))) hF (measurable_const_smul c),
        Measure.map_addHaar_smul volume hc0.ne', finrank_euclideanSpace_fin, lintegral_smul_measure,
        smul_eq_mul]
    rw [h1, h2]
    gcongr
    rw [abs_of_pos (by positivity)]
    calc ENNReal.ofReal (c ^ n)⁻¹ ≤ ENNReal.ofReal (2 ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← inv_pow]
          gcongr
          rw [inv_le_comm₀ hc0 (by norm_num)]
          linarith
      _ = 2 ^ n := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  have hmain : ∀ t ∈ Icc (0 : ℝ) 1, ∫⁻ y in W, ∫⁻ z in B, F (y + t • (z - y)) ≤
      2 ^ n * (volume W + volume B) * ∫⁻ x, F x := by
    intro t ht
    rcases le_total (1 / 2) t with h | h
    · calc _ ≤ ∫⁻ y in W, 2 ^ n * ∫⁻ x, F x := by
            gcongr with y
            refine (setLIntegral_le_lintegral _ _).trans ?_
            refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hscale t h ((1 - t) • y))
            congr 1; module
        _ = 2 ^ n * volume W * ∫⁻ x, F x := by rw [setLIntegral_const]; ring
        _ ≤ _ := by gcongr; exact le_self_add
    · have hm : Measurable (fun p : E n × E n => F (p.1 + t • (p.2 - p.1))) :=
        hF.comp (by fun_prop)
      rw [lintegral_lintegral_swap hm.aemeasurable]
      calc _ ≤ ∫⁻ z in B, 2 ^ n * ∫⁻ x, F x := by
            gcongr with z
            refine (setLIntegral_le_lintegral _ _).trans ?_
            refine le_trans (le_of_eq (lintegral_congr fun y => ?_))
              (hscale (1 - t) (by linarith) (t • z))
            congr 1; module
        _ = 2 ^ n * volume B * ∫⁻ x, F x := by rw [setLIntegral_const]; ring
        _ ≤ _ := by gcongr; exact le_add_self
  calc _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, 2 ^ n * (volume W + volume B) * ∫⁻ x, F x :=
        setLIntegral_mono measurable_const hmain
    _ = _ := by simp

end Rng

/-! ### Patches of a Lipschitz domain -/

section PG

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ} {U : Set (E n)}

/-- Every point of `closure U` has a patch whose segments to a fixed ball stay in `U`. -/
private theorem exists_patch (hU : IsBoundedLipschitzDomain U) {x₀ : E n} (hx₀ : x₀ ∈ closure U) :
    ∃ ρ > 0, ∃ z₀ : E n, Metric.ball z₀ ρ ⊆ U ∧
      ∀ y ∈ U ∩ Metric.ball x₀ ρ, ∀ z ∈ Metric.ball z₀ ρ, ∀ t ∈ Icc (0 : ℝ) 1,
        y + t • (z - y) ∈ U := by
  obtain ⟨hUo, -, hch⟩ := hU
  by_cases hin : x₀ ∈ U
  · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hUo x₀ hin
    refine ⟨ρ, hρ, x₀, hb, fun y hy z hz t ht => hb ?_⟩
    exact (convex_ball x₀ ρ).add_smul_sub_mem hy.2 hz ht
  have hf : x₀ ∈ frontier U := ⟨hx₀, by rwa [hUo.interior_eq]⟩
  obtain ⟨r, hr, ν, hν, K, γ, hγ, hinv, hloc⟩ := hch x₀ hf
  have hνν : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  -- `z₀ = x₀ + (r/4) ν`; the radius is small compared with `r / (K + 1)`
  set ρ : ℝ := r / (16 * (K + 1)) with hρd
  have hK : (0 : ℝ) ≤ K := K.2
  have hρ : 0 < ρ := by positivity
  have hρr : 16 * (K + 1) * ρ = r := by rw [hρd]; field_simp
  have hρ8 : 16 * ρ ≤ r := by nlinarith [mul_nonneg hK hρ.le]
  set z₀ := x₀ + (r / 4) • ν with hz₀
  have hzb : ∀ z ∈ Metric.ball z₀ ρ, z ∈ Metric.ball x₀ r := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have e : z - x₀ = (z - z₀) + (r / 4) • ν := by rw [hz₀]; abel
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hyb : ∀ y ∈ Metric.ball x₀ ρ, y ∈ Metric.ball x₀ r := fun y hy =>
    Metric.ball_subset_ball (by linarith) hy
  have hmem : ∀ p ∈ Metric.ball x₀ r, γ p < ⟪p, ν⟫ → p ∈ U := fun p hp h => by
    have : p ∈ U ∩ Metric.ball x₀ r := by rw [hloc]; exact ⟨hp, h⟩
    exact this.1
  -- the main cone estimate
  have hcone : ∀ y : E n, y ∈ Metric.ball x₀ ρ → γ y ≤ ⟪y, ν⟫ → ∀ z ∈ Metric.ball z₀ ρ,
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < t ∨ γ y < ⟪y, ν⟫ → y + t • (z - y) ∈ U := by
    intro y hy hγy z hz t ht hpos
    refine hmem _ ((convex_ball x₀ r).add_smul_sub_mem (hyb y hy) (hzb z hz) ht) ?_
    set w := (z - z₀) - (y - x₀) with hw
    have hwn : ‖w‖ ≤ 2 * ρ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy hz
      refine (norm_sub_le _ _).trans ?_
      linarith
    have e : y + t • (z - y) = (y + t • w) + (t * (r / 4)) • ν := by
      rw [hw, hz₀]; module
    rw [e, hinv, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hνν]
    simp only [conj_trivial, mul_one]
    have h1 : γ (y + t • w) ≤ γ y + K * (t * (2 * ρ)) := by
      have := hγ.dist_le_mul (y + t • w) y
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1] at this
      have h2 : (K : ℝ) * (t * ‖w‖) ≤ K * (t * (2 * ρ)) := by have := ht.1; gcongr
      linarith [le_abs_self (γ (y + t • w) - γ y)]
    have h3 : -(2 * ρ) ≤ ⟪w, ν⟫ := by
      have := abs_real_inner_le_norm w ν
      rw [hν, mul_one] at this
      linarith [neg_abs_le ⟪w, ν⟫]
    have h4 : t * (-(2 * ρ)) ≤ t * ⟪w, ν⟫ := by have := ht.1; gcongr
    have h5 : t * (r / 4) = t * (4 * (K + 1) * ρ) := by rw [← hρr]; ring
    have h6 : 0 ≤ t * ρ := mul_nonneg ht.1 hρ.le
    have h7 : 0 ≤ t * ρ * K := mul_nonneg h6 hK
    rcases hpos with h | h
    · have h8 : 0 < t * ρ := mul_pos h hρ
      nlinarith
    · nlinarith
  have hx₀b : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hγ₀ : γ x₀ ≤ ⟪x₀, ν⟫ := (chart_closure hν hγ hinv hloc hx₀b).1 hx₀
  refine ⟨ρ, hρ, z₀, fun z hz => ?_, fun y hy z hz t ht => ?_⟩
  · have := hcone x₀ (Metric.mem_ball_self hρ) hγ₀ z hz 1 ⟨zero_le_one, le_rfl⟩ (Or.inl one_pos)
    simpa using this
  · have hy' : γ y < ⟪y, ν⟫ := by
      have : y ∈ U ∩ Metric.ball x₀ r := ⟨hy.1, hyb y hy.2⟩
      rw [hloc] at this
      exact this.2
    exact hcone y hy.2 hy'.le z hz t ht (Or.inr hy')

/-- Pointwise oscillation along a segment. -/
private theorem osc_le {v : E n → ℝ} (hv : ContDiff ℝ ∞ v) (y z : E n) :
    ENNReal.ofReal ((v y - v z) ^ 2) ≤ ENNReal.ofReal (‖z - y‖ ^ 2) *
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ v (y + t • (z - y))‖ ^ 2) := by
  set g : ℝ → ℝ := fun t => ‖fderiv ℝ v (y + t • (z - y))‖ with hg
  have hgc : Continuous g := ((hv.continuous_fderiv (by simp)).comp (by fun_prop)).norm
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => v (y + t • (z - y)))
      (fderiv ℝ v (y + t • (z - y)) (z - y)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => y + t • (z - y)) (z - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y
    exact ((hv.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
  have hdc : Continuous fun t : ℝ => fderiv ℝ v (y + t • (z - y)) (z - y) :=
    ((hv.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have h1 : v z - v y = ∫ t in (0 : ℝ)..1, fderiv ℝ v (y + t • (z - y)) (z - y) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hdc.intervalIntegrable _ _)]
    simp
  have h2 : |v z - v y| ≤ ‖z - y‖ * ∫ t in (0 : ℝ)..1, g t := by
    rw [h1, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun t _ => ?_)
      ((continuous_const.mul hgc).intervalIntegrable _ _)
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm _ _
  have h3 : (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by
    set A := ∫ t in (0 : ℝ)..1, g t with hA
    have h4 : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - A) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have h5 : ∫ t in (0 : ℝ)..1, (g t - A) ^ 2 =
        (∫ t in (0 : ℝ)..1, g t ^ 2) - 2 * A * A + A ^ 2 := by
      have e : ∀ t, (g t - A) ^ 2 = g t ^ 2 - 2 * A * g t + A ^ 2 := fun t => by ring
      simp only [e]
      have i1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 :=
        (hgc.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => 2 * A * g t) volume 0 1 :=
        (continuous_const.mul hgc).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
        intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
      simp [hA]
    nlinarith
  have h6 : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (g t ^ 2) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t ^ 2) := by
    have i1 : IntegrableOn (fun t => g t ^ 2) (Icc (0 : ℝ) 1) volume :=
      (hgc.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun t => sq_nonneg _)]
  rw [h6, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : 0 ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _
  calc (v y - v z) ^ 2 = |v z - v y| ^ 2 := by rw [sq_abs]; ring
    _ ≤ (‖z - y‖ * ∫ t in (0 : ℝ)..1, g t) ^ 2 := by gcongr
    _ = ‖z - y‖ ^ 2 * (∫ t in (0 : ℝ)..1, g t) ^ 2 := by ring
    _ ≤ _ := by gcongr

end PG

/-! ### Oscillation on a patch -/

section Glob

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ} {U : Set (E n)}

/-- Squared gradient mass on `U`. -/
private noncomputable def gmass (U : Set (E n)) (v : E n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2)

/-- Double-integral oscillation bound on one patch. -/
private theorem patch_double (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {W B : Set (E n)}
    (hW : MeasurableSet W) (hB : MeasurableSet B) (hWU : W ⊆ U) (hBU : B ⊆ U)
    (hseg : ∀ y ∈ W, ∀ z ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : E n → ℝ, ContDiff ℝ ∞ v →
      ∫⁻ y in W, ∫⁻ z in B, ENNReal.ofReal ((v y - v z) ^ 2) ≤ C * gmass U v := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  set D := Metric.diam U with hD
  refine ⟨ENNReal.ofReal (D ^ 2) * (2 ^ n * (volume W + volume B)), ?_, fun v hv => ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ?_)
    exact ENNReal.add_ne_top.2 ⟨measure_ne_top_of_subset hWU hUt, measure_ne_top_of_subset hBU hUt⟩
  set F : E n → ℝ≥0∞ := U.indicator fun x => ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2) with hF
  have hFm : Measurable F := Measurable.indicator
    (((hv.continuous_fderiv (by simp)).norm.pow 2).measurable.ennreal_ofReal) hUo.measurableSet
  have hFi : ∫⁻ x, F x = gmass U v := lintegral_indicator hUo.measurableSet _
  have hm3 : Measurable (fun p : (E n × E n) × ℝ => F (p.1.1 + p.2 • (p.1.2 - p.1.1))) :=
    hFm.comp (by fun_prop)
  have hpt : ∀ y ∈ W, ∀ z ∈ B, ENNReal.ofReal ((v y - v z) ^ 2) ≤
      ENNReal.ofReal (D ^ 2) * ∫⁻ t in Icc (0 : ℝ) 1, F (y + t • (z - y)) := by
    intro y hy z hz
    refine (osc_le hv y z).trans ?_
    gcongr ?_ * ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hUb (hBU hz) (hWU hy)
    · refine le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_)
      exact (indicator_of_mem (hseg y hy z hz t ht)
        (fun x => ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2))).symm
  calc ∫⁻ y in W, ∫⁻ z in B, ENNReal.ofReal ((v y - v z) ^ 2)
      ≤ ∫⁻ y in W, ∫⁻ z in B,
          ENNReal.ofReal (D ^ 2) * ∫⁻ t in Icc (0 : ℝ) 1, F (y + t • (z - y)) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hW).2 (.of_forall fun y hy => ?_))
        exact lintegral_mono_ae ((ae_restrict_iff' hB).2 (.of_forall fun z hz => hpt y hy z hz))
    _ = ENNReal.ofReal (D ^ 2) *
          ∫⁻ y in W, ∫⁻ z in B, ∫⁻ t in Icc (0 : ℝ) 1, F (y + t • (z - y)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (D ^ 2) *
          ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in W, ∫⁻ z in B, F (y + t • (z - y)) := by
        congr 1
        have e1 : ∀ y, ∫⁻ z in B, ∫⁻ t in Icc (0 : ℝ) 1, F (y + t • (z - y)) =
            ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ z in B, F (y + t • (z - y)) := fun y => by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact hFm.comp (by fun_prop)
        simp only [e1]
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have hm : Measurable fun q : (E n × ℝ) × E n => F (q.1.1 + q.1.2 • (q.2 - q.1.1)) :=
          hFm.comp (by fun_prop)
        exact hm.lintegral_prod_right'
    _ ≤ ENNReal.ofReal (D ^ 2) * (2 ^ n * (volume W + volume B) * ∫⁻ x, F x) := by
        gcongr
        exact patch_poincare hFm
    _ = _ := by rw [hFi]; ring

/-- Jensen for the mean: patch estimate for `v - mean`. -/
private theorem patch_mean {B : Set (E n)} (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤)
    {v : E n → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v) (y : E n) :
    ENNReal.ofReal ((v y - (volume B).toReal⁻¹ * ∫ z in B, v z) ^ 2) ≤
      (volume B)⁻¹ * ∫⁻ z in B, ENNReal.ofReal ((v y - v z) ^ 2) := by
  have hm : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hBt
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBt.lt_top⟩
  set m := (volume B).toReal with hmd
  have hi : Integrable v (volume.restrict B) := (hv.integrable_of_hasCompactSupport hvc).restrict
  have hi2 : Integrable (fun z => v z ^ 2) (volume.restrict B) := by
    refine Integrable.restrict ((hv.pow 2).integrable_of_hasCompactSupport ?_)
    exact hvc.comp_left (g := fun a : ℝ => a ^ 2) (by simp)
  set A := ∫ z in B, v z with hA
  have hr : (volume.restrict B).real univ = m := by simp [Measure.real, hmd]
  have hexp : ∀ c : ℝ, ∫ z in B, (c - v z) ^ 2 = m * c ^ 2 - 2 * c * A + ∫ z in B, v z ^ 2 := by
    intro c
    have e : ∀ z, (c - v z) ^ 2 = c ^ 2 - 2 * c * v z + v z ^ 2 := fun z => by ring
    have j1 : Integrable (fun _ : E n => c ^ 2) (volume.restrict B) := integrable_const _
    have j2 : Integrable (fun z => 2 * c * v z) (volume.restrict B) := hi.const_mul _
    simp only [e]
    have k1 : ∫ z in B, (c ^ 2 - 2 * c * v z + v z ^ 2) =
        (∫ z in B, (c ^ 2 - 2 * c * v z)) + ∫ z in B, v z ^ 2 := integral_add (j1.sub j2) hi2
    have k2 : ∫ z in B, (c ^ 2 - 2 * c * v z) =
        (∫ _ in B, c ^ 2) - ∫ z in B, 2 * c * v z := integral_sub j1 j2
    rw [k1, k2, integral_const_mul, integral_const, hr, smul_eq_mul]
  have hii : Integrable (fun z => (v y - v z) ^ 2) (volume.restrict B) := by
    have e : (fun z => (v y - v z) ^ 2) = fun z => v y ^ 2 - 2 * v y * v z + v z ^ 2 := by
      funext z; ring
    rw [e]
    exact ((integrable_const _).sub (hi.const_mul _)).add hi2
  rw [← ofReal_integral_eq_lintegral_ofReal hii (.of_forall fun z => sq_nonneg _),
    ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hB0), ENNReal.toReal_inv, ← hmd,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ ∫ z in B, (m⁻¹ * A - v z) ^ 2 := integral_nonneg fun z => sq_nonneg _
  rw [hexp] at h0 ⊢
  have hmi : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have h1 : 0 ≤ m⁻¹ * (m * (m⁻¹ * A) ^ 2 - 2 * (m⁻¹ * A) * A + ∫ z in B, v z ^ 2) := by positivity
  have e1 : m⁻¹ * (m * (m⁻¹ * A) ^ 2 - 2 * (m⁻¹ * A) * A + ∫ z in B, v z ^ 2) =
      -(m⁻¹ * A) ^ 2 + m⁻¹ * ∫ z in B, v z ^ 2 := by field_simp; ring
  have e2 : m⁻¹ * (m * v y ^ 2 - 2 * v y * A + ∫ z in B, v z ^ 2) =
      v y ^ 2 - 2 * v y * (m⁻¹ * A) + m⁻¹ * ∫ z in B, v z ^ 2 := by field_simp
  rw [e2]
  rw [e1] at h1
  nlinarith

end Glob

/-! ### Subspaces of test velocities -/

section Soft

open MeasureTheory Topology
open scoped ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (IsWeakDivergenceOn HasZeroNormalComponentOn)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ} {U : Set (E n)}

private theorem partial_comp {φ : E n → E n} (hφ : ContDiff ℝ ∞ φ) (i j : Fin n) (x : E n) :
    partialDeriv j (fun y => φ y i) x = fderiv ℝ φ x (EuclideanSpace.single j 1) i := by
  have h := ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt.comp x
    (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => φ y i) x = _ := h
  rw [partialDeriv, h2]
  simp

/-- Vector form of the test velocity condition. -/
private theorem isTestVelocity_iff {φ : E n → E n} : IsTestVelocity U φ ↔
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ x, dvg φ x = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hs : ContDiff ℝ ∞ φ := contDiff_euclidean.2 fun i => (h1 i).1
    have hsub : tsupport φ ⊆ ⋃ i, tsupport (fun x => φ x i) := by
      refine closure_minimal (fun x hx => ?_)
        (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
      by_contra hc
      refine hx (PiLp.ext fun i => ?_)
      by_contra hi
      exact hc (Set.mem_iUnion.2 ⟨i, subset_closure hi⟩)
    have hU : tsupport φ ⊆ U := hsub.trans (Set.iUnion_subset fun i => (h1 i).2.2)
    refine ⟨hs, (isCompact_iUnion fun i => (h1 i).2.1).of_isClosed_subset
      (isClosed_tsupport _) hsub, hU, fun x => ?_⟩
    by_cases hx : x ∈ U
    · rw [← h2 x hx]
      exact Finset.sum_congr rfl fun i _ => (partial_comp hs i i x).symm
    · have h0 : fderiv ℝ φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (hU (tsupport_fderiv_subset ℝ h))
      simp [dvg, h0]
  · rintro ⟨hs, hc, hU, hd⟩
    refine ⟨fun i => ⟨contDiff_euclidean.1 hs i,
      hc.comp_left (g := fun v : E n => v i) (by simp), ?_⟩, fun x _ => ?_⟩
    · exact (closure_mono (s := Function.support fun x => φ x i) (t := Function.support φ)
        fun x hx h => hx (by simp [h])).trans hU
    · rw [← hd x]
      exact Finset.sum_congr rfl fun i _ => partial_comp hs i i x

private theorem IsTestVelocity.lin {φ ψ : E n → E n} (hφ : IsTestVelocity U φ)
    (hψ : IsTestVelocity U ψ)
    (a b : ℝ) : IsTestVelocity U (a • φ + b • ψ) := by
  rw [isTestVelocity_iff] at *
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  obtain ⟨k1, k2, k3, k4⟩ := hψ
  have hsub : tsupport (a • φ + b • ψ) ⊆ tsupport φ ∪ tsupport ψ := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hc.1,
      image_eq_zero_of_notMem_tsupport hc.2])
  refine ⟨(contDiff_const.smul h1).add (contDiff_const.smul k1),
    (h2.isCompact.union k2.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (Set.union_subset h3 k3), fun x => ?_⟩
  have d1 := (h1.differentiable (by simp) x).hasFDerivAt
  have d2 := (k1.differentiable (by simp) x).hasFDerivAt
  have h := ((d1.const_smul a).add (d2.const_smul b)).fderiv
  have e4 := h4 x
  have e5 := k4 x
  unfold dvg at *
  rw [h]
  simp only [add_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, e4, e5]
  simp

/-- Test velocities as a subspace. -/
private def TV (U : Set (E n)) : Submodule ℝ (VelocityL2 U) where
  carrier := testVelocities U
  zero_mem' := ⟨0, isTestVelocity_iff.2 ⟨contDiff_const, HasCompactSupport.zero,
    by simp [tsupport], fun x => by simp [dvg]⟩, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro u v ⟨φ, hφ, hu⟩ ⟨ψ, hψ, hv⟩
    refine ⟨_, hφ.lin hψ 1 1, ?_⟩
    filter_upwards [Lp.coeFn_add u v, hu, hv] with x h1 h2 h3
    change (u + v : VelocityL2 U) x = _
    rw [h1]
    simp [h2, h3]
  smul_mem' := by
    rintro c u ⟨φ, hφ, hu⟩
    refine ⟨_, hφ.lin hφ c 0, ?_⟩
    filter_upwards [Lp.coeFn_smul c u, hu] with x h1 h2
    change (c • u : VelocityL2 U) x = _
    rw [h1]
    simp [h2]

private theorem H_coe : (H U : Set (VelocityL2 U)) = closure (testVelocities U) := by
  have h : Submodule.span ℝ (testVelocities U) = TV U := (TV U).span_eq
  rw [H, h, Submodule.topologicalClosure_coe]
  rfl

/-- Test graphs as a subspace. -/
private def TG (U : Set (E n)) : Submodule ℝ (VelocityL2 U × GradientL2 U) where
  carrier := testVelocityGraphs U
  zero_mem' := by
    refine ⟨0, isTestVelocity_iff.2 ⟨contDiff_const, HasCompactSupport.zero,
      by simp [tsupport], fun x => by simp [dvg]⟩, Lp.coeFn_zero _ _ _, fun i j => ?_⟩
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n × Fin n)) 2 (volume.restrict U)]
      with x h1
    change (0 : GradientL2 U) x (i, j) = _
    have e : (fun x : E n => (0 : E n → E n) x i) = fun _ => 0 := by funext y; simp
    rw [h1, e]
    simp [partialDeriv]
  add_mem' := by
    rintro p q ⟨φ, hφ, hu, hu'⟩ ⟨ψ, hψ, hv, hv'⟩
    have s1 := (isTestVelocity_iff.1 hφ).1
    have s2 := (isTestVelocity_iff.1 hψ).1
    have s3 := (isTestVelocity_iff.1 (hφ.lin hψ 1 1)).1
    refine ⟨_, hφ.lin hψ 1 1, ?_, fun i j => ?_⟩
    · filter_upwards [Lp.coeFn_add p.1 q.1, hu, hv] with x h1 h2 h3
      change (p.1 + q.1 : VelocityL2 U) x = _
      rw [h1]
      simp [h2, h3]
    · filter_upwards [Lp.coeFn_add p.2 q.2, hu' i j, hv' i j] with x h1 h2 h3
      change (p.2 + q.2 : GradientL2 U) x (i, j) = _
      rw [h1, partial_comp s3, ((((s1.differentiable (by simp) x).hasFDerivAt.const_smul
        (1 : ℝ)).add ((s2.differentiable (by simp) x).hasFDerivAt.const_smul (1 : ℝ)))).fderiv]
      rw [partial_comp s1] at h2
      rw [partial_comp s2] at h3
      simp [h2, h3]
  smul_mem' := by
    rintro c p ⟨φ, hφ, hu, hu'⟩
    have s1 := (isTestVelocity_iff.1 hφ).1
    have s3 := (isTestVelocity_iff.1 (hφ.lin hφ c 0)).1
    refine ⟨_, hφ.lin hφ c 0, ?_, fun i j => ?_⟩
    · filter_upwards [Lp.coeFn_smul c p.1, hu] with x h1 h2
      change (c • p.1 : VelocityL2 U) x = _
      rw [h1]
      simp [h2]
    · filter_upwards [Lp.coeFn_smul c p.2, hu' i j] with x h1 h2
      change (c • p.2 : GradientL2 U) x (i, j) = _
      rw [h1, partial_comp s3, ((((s1.differentiable (by simp) x).hasFDerivAt.const_smul
        c).add ((s1.differentiable (by simp) x).hasFDerivAt.const_smul (0 : ℝ)))).fderiv]
      rw [partial_comp s1] at h2
      simp [h2]

end Soft

/-! ### Local and global `L²` estimates -/

section Est

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ} {U : Set (E n)}

/-- Squared mass on `S`. -/
private noncomputable def sqm (S : Set (E n)) (v : E n → ℝ) : ℝ≥0∞ := ∫⁻ x in S, ENNReal.ofReal
    (v x ^ 2)

/-- Local estimate near a point of `closure U`, with one mean value. -/
private theorem local_est (hU : IsBoundedLipschitzDomain U) {x₀ : E n} (hx₀ : x₀ ∈ closure U) :
    ∃ W ∈ 𝓝 x₀, ∃ B : Set (E n), MeasurableSet B ∧ B ⊆ U ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ v : E n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        sqm (U ∩ W) v ≤ C * (gmass U v + ENNReal.ofReal ((∫ z in B, v z) ^ 2)) := by
  obtain ⟨ρ, hρ, z₀, hB, hseg⟩ := exists_patch hU hx₀
  obtain ⟨hUo, hUb, -⟩ := hU
  set W := Metric.ball x₀ ρ
  set B := Metric.ball z₀ ρ with hBd
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hWm : MeasurableSet (U ∩ W) := (hUo.inter Metric.isOpen_ball).measurableSet
  obtain ⟨C, hC, hest⟩ := patch_double hUo hUb hWm hBm inter_subset_left hB hseg
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume z₀ hρ).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hWt : volume (U ∩ W) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left
    hUb.measure_lt_top.ne
  set m := (volume B).toReal with hm
  refine ⟨W, Metric.ball_mem_nhds _ hρ, B, hBm, hB,
    2 * ((volume B)⁻¹ * C) + 2 * (volume (U ∩ W) * ENNReal.ofReal (m⁻¹ ^ 2)), ?_,
    fun v hv hvc => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hB0) hC), ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top hWt ENNReal.ofReal_ne_top)⟩
  set A := ∫ z in B, v z with hA
  have hpt : ∀ y, ENNReal.ofReal (v y ^ 2) ≤
      2 * ENNReal.ofReal ((v y - m⁻¹ * A) ^ 2) + 2 * ENNReal.ofReal ((m⁻¹ * A) ^ 2) := fun y => by
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (v y - 2 * (m⁻¹ * A))]
  calc sqm (U ∩ W) v
      ≤ ∫⁻ y in U ∩ W, (2 * ENNReal.ofReal ((v y - m⁻¹ * A) ^ 2) +
          2 * ENNReal.ofReal ((m⁻¹ * A) ^ 2)) := lintegral_mono fun y => hpt y
    _ = 2 * (∫⁻ y in U ∩ W, ENNReal.ofReal ((v y - m⁻¹ * A) ^ 2)) +
          2 * (volume (U ∩ W) * ENNReal.ofReal ((m⁻¹ * A) ^ 2)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
          setLIntegral_const, mul_assoc, mul_comm (ENNReal.ofReal ((m⁻¹ * A) ^ 2)) (volume (U ∩ W))]
    _ ≤ 2 * ((volume B)⁻¹ * (C * gmass U v)) +
          2 * (volume (U ∩ W) * ENNReal.ofReal ((m⁻¹ * A) ^ 2)) := by
        gcongr
        calc _ ≤ ∫⁻ y in U ∩ W, (volume B)⁻¹ * ∫⁻ z in B, ENNReal.ofReal ((v y - v z) ^ 2) :=
              lintegral_mono fun y => patch_mean hB0 hBt hv.continuous hvc y
          _ = (volume B)⁻¹ * ∫⁻ y in U ∩ W, ∫⁻ z in B, ENNReal.ofReal ((v y - v z) ^ 2) :=
              lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)
          _ ≤ _ := by gcongr; exact hest v hv
    _ ≤ _ := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
        have a1 : 2 * ((volume B)⁻¹ * (C * gmass U v)) = 2 * ((volume B)⁻¹ * C) * gmass U v := by
          ring
        have a2 : 2 * (volume (U ∩ W) * (ENNReal.ofReal (m⁻¹ ^ 2) * ENNReal.ofReal (A ^ 2))) =
            2 * (volume (U ∩ W) * ENNReal.ofReal (m⁻¹ ^ 2)) * ENNReal.ofReal (A ^ 2) := by ring
        rw [a1, a2, mul_add, add_mul, add_mul]
        gcongr
        · exact le_self_add
        · exact le_add_self

/-- Global estimate with finitely many mean values. -/
private theorem global_est (hU : IsBoundedLipschitzDomain U) :
    ∃ (m : ℕ) (B : Fin m → Set (E n)) (C : ℝ≥0∞), C ≠ ⊤ ∧
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ U) ∧
      ∀ v : E n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        sqm U v ≤ C * (gmass U v + ∑ i, ENNReal.ofReal ((∫ z in B i, v z) ^ 2)) := by
  have hK : IsCompact (closure U) := hU.2.1.isCompact_closure
  have hloc := fun x (hx : x ∈ closure U) => local_est hU hx
  choose! W hW B hBm hBU C hC hest using hloc
  obtain ⟨s, hs, hcov⟩ := hK.elim_nhds_subcover W hW
  let e := s.equivFin.symm
  have hmem : ∀ i, ((e i : s) : E n) ∈ closure U := fun i => hs _ (e i).2
  refine ⟨s.card, fun i => B (e i), ∑ i, C (e i), ENNReal.sum_ne_top.2 fun i _ => hC _ (hmem i),
    fun i => ⟨hBm _ (hmem i), hBU _ (hmem i)⟩, fun v hv hvc => ?_⟩
  have hsub : U ⊆ ⋃ i, U ∩ W (e i) := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
    refine mem_iUnion.2 ⟨e.symm ⟨p, hp⟩, hx, ?_⟩
    have he : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply _
    rw [he]
    exact hxp
  calc sqm U v ≤ ∫⁻ x in ⋃ i, U ∩ W (e i), ENNReal.ofReal (v x ^ 2) := lintegral_mono_set hsub
    _ ≤ ∑' i, sqm (U ∩ W (e i)) v := lintegral_iUnion_le _ _
    _ = ∑ i, sqm (U ∩ W (e i)) v := tsum_fintype _
    _ ≤ ∑ i, C (e i) * (gmass U v + ∑ j, ENNReal.ofReal ((∫ z in B (e j), v z) ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => (hest _ (hmem i) v hv hvc).trans ?_
        gcongr
        exact Finset.single_le_sum (f := fun j => ENNReal.ofReal ((∫ z in B (e j), v z) ^ 2))
          (fun _ _ => bot_le) (Finset.mem_univ i)
    _ = _ := by rw [Finset.sum_mul]

end Est

/-! ### The range of the gradient -/

section Grad

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)

variable {n : ℕ} {U : Set (E n)}

/-- The gradient as a vector field. -/
private noncomputable def gradF (v : E n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 fun i => partialDeriv i v x

private theorem gradF_apply (v : E n → ℝ) (x : E n)
    (i : Fin n) : gradF v x i = partialDeriv i v x := rfl

private theorem inner_gradF (v : E n → ℝ) (x a : E n) : ⟪a, gradF v x⟫ = fderiv ℝ v x a := by
  rw [← sum_apply_single (fderiv ℝ v x) a, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradF, partialDeriv]

private theorem norm_gradF (v : E n → ℝ) (x : E n) : ‖gradF v x‖ = ‖fderiv ℝ v x‖ := by
  refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_)
  · by_cases h0 : ‖gradF v x‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖gradF v x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 := inner_gradF v x (gradF v x)
      rw [real_inner_self_eq_norm_sq] at h1
      have h2 := (fderiv ℝ v x).le_opNorm (gradF v x)
      rw [← h1, Real.norm_of_nonneg (sq_nonneg _), sq] at h2
      exact le_of_mul_le_mul_right h2 hpos
  · rw [← inner_gradF, mul_comm]
    exact norm_inner_le_norm a (gradF v x)

private theorem gradF_continuous {v : E n → ℝ} (hv : ContDiff ℝ ∞ v) : Continuous (gradF v) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (hv.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem gradF_compact {v : E n → ℝ} (hv : HasCompactSupport v) : HasCompactSupport
    (gradF v) := by
  refine (hv.fderiv ℝ).mono fun x hx h => hx ?_
  rw [← norm_eq_zero, norm_gradF, h, norm_zero]

/-- Smooth compactly supported scalar functions. -/
private def Tst (n : ℕ) : Submodule ℝ (E n → ℝ) where
  carrier := {v | ContDiff ℝ ∞ v ∧ HasCompactSupport v}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  smul_mem' c v h := ⟨contDiff_const.smul h.1, h.2.comp_left (g := fun a : ℝ => c * a) (by simp)⟩

private theorem tstL (v : Tst n) : MemLp v.1 2 (volume.restrict U) :=
  (v.2.1.continuous.memLp_of_hasCompactSupport v.2.2).restrict U

private theorem tstG (v : Tst n) : MemLp (gradF v.1) 2 (volume.restrict U) :=
  ((gradF_continuous v.2.1).memLp_of_hasCompactSupport (gradF_compact v.2.2)).restrict U

/-- The graph map `v ↦ (v, ∇v)`. -/
private noncomputable def graphMap (U : Set (E n)) :
    Tst n →ₗ[ℝ] (Lp ℝ 2 (volume.restrict U)) × VelocityL2 U where
  toFun v := ((tstL v).toLp v.1, (tstG v).toLp (gradF v.1))
  map_add' v w := by
    refine Prod.ext (MemLp.toLp_add (tstL v) (tstL w)) ?_
    refine (MemLp.toLp_congr (tstG (v + w)) ((tstG v).add (tstG w)) (.of_forall fun x => ?_)).trans
      (MemLp.toLp_add (tstG v) (tstG w))
    refine PiLp.ext fun i => ?_
    have h := ((v.2.1.differentiable (by simp) x).hasFDerivAt.add
      (w.2.1.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (v.1 + w.1) x _ = _
    rw [h]; rfl
  map_smul' c v := by
    refine Prod.ext (MemLp.toLp_const_smul c (tstL v)) ?_
    refine (MemLp.toLp_congr (tstG (c • v)) ((tstG v).const_smul c) (.of_forall fun x => ?_)).trans
      (MemLp.toLp_const_smul c (tstG v))
    refine PiLp.ext fun i => ?_
    have h := ((v.2.1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
    change fderiv ℝ (c • v.1) x _ = _
    rw [h]; rfl

private theorem norm_toLp_sq {F : Type*} [NormedAddCommGroup F] {f : E n → F}
    (hf : MemLp f 2 (volume.restrict U)) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ x in U, ENNReal.ofReal (‖f x‖ ^ 2) := by
  rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Second components of the closure of smooth graphs form a closed subspace. -/
private theorem closed_gradients (hU : IsBoundedLipschitzDomain U) :
    IsClosed (((graphMap U).range.topologicalClosure.map
      (LinearMap.snd ℝ (Lp ℝ 2 (volume.restrict U)) (VelocityL2 U)) :
        Submodule ℝ (VelocityL2 U)) : Set (VelocityL2 U)) := by
  obtain ⟨m, B, C, hC, hB, hest⟩ := global_est hU
  have hUt : volume U ≠ ⊤ := hU.2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUt.lt_top⟩
  -- integration over `B i` as a functional
  let ℓ : Fin m → Lp ℝ 2 (volume.restrict U) →L[ℝ] ℝ := fun i =>
    innerSL ℝ (indicatorConstLp 2 (hB i).1 (measure_ne_top (volume.restrict U) (B i)) (1 : ℝ))
  have hℓ : ∀ i (v : Tst n), ℓ i ((tstL v).toLp v.1) = ∫ z in B i, v.1 z := fun i v => by
    have h := L2.inner_indicatorConstLp_one (𝕜 := ℝ) (hB i).1
      (measure_ne_top (volume.restrict U) (B i)) ((tstL v).toLp v.1 : Lp ℝ 2 (volume.restrict U))
    refine h.trans ?_
    rw [Measure.restrict_restrict (hB i).1, inter_eq_left.2 (hB i).2]
    refine setIntegral_congr_ae (hB i).1 ?_
    have h2 := (tstL v).coeFn_toLp (μ := volume.restrict U)
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.1.measurableSet] at h2
    filter_upwards [h2] with x hx hxB using hx ((hB i).2 hxB)
  refine closed_snd _ (Submodule.isClosed_topologicalClosure _) ℓ (Real.sqrt C.toReal) ?_
  have hcl : IsClosed {p : (Lp ℝ 2 (volume.restrict U)) × VelocityL2 U |
      ‖p.1‖ ≤ Real.sqrt C.toReal * (‖p.2‖ + ∑ i, ‖ℓ i p.1‖)} := by
    refine isClosed_le (by fun_prop) (continuous_const.mul (continuous_snd.norm.add ?_))
    exact continuous_finsetSum _ fun i _ => ((ℓ i).continuous.comp continuous_fst).norm
  intro p hp
  refine (closure_minimal ?_ hcl) hp
  rintro _ ⟨v, rfl⟩
  change ‖(tstL v).toLp v.1‖ ≤ _ * (‖(tstG v).toLp (gradF v.1)‖ +
    ∑ i, ‖ℓ i ((tstL v).toLp v.1)‖)
  set a := ‖(tstL v).toLp (μ := volume.restrict U) v.1‖ with ha
  set b := ‖(tstG v).toLp (μ := volume.restrict U) (gradF v.1)‖ with hb
  have h1 := hest v.1 v.2.1 v.2.2
  have e1 : sqm U v.1 = ENNReal.ofReal (a ^ 2) := by
    rw [ha, norm_toLp_sq]; simp [sqm]
  have e2 : gmass U v.1 = ENNReal.ofReal (b ^ 2) := by
    rw [hb, norm_toLp_sq]; simp only [gmass, norm_gradF]
  have e3 : ∀ i, (∫ z in B i, v.1 z) ^ 2 = ‖ℓ i ((tstL v).toLp v.1)‖ ^ 2 := fun i => by
    rw [hℓ, Real.norm_eq_abs, sq_abs]
  simp only [e3] at h1
  rw [e1, e2, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _),
    ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)))] at h1
  set S := ∑ i, ‖ℓ i ((tstL v).toLp v.1)‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have h2 : ∑ i, ‖ℓ i ((tstL v).toLp v.1)‖ ^ 2 ≤ S ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  refine h1.trans ?_
  gcongr
  nlinarith [mul_nonneg hb0 hS0]

end Grad

/-! ### The space `H` and its complement -/

section MainA

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (IsWeakDivergenceOn HasZeroNormalComponentOn)

variable {n : ℕ} {U : Set (E n)}

private theorem partial_cont {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_cs {f : E n → ℝ} (hf : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (partialDeriv i f) :=
  (hf.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) (by simp)

private theorem partial_supp (f : E n → ℝ) (i : Fin n) : tsupport (partialDeriv i f) ⊆ tsupport f :=
  (closure_mono (s := Function.support (partialDeriv i f)) (t := Function.support (fderiv ℝ f))
    fun x hx h => hx (by simp [partialDeriv, h])).trans (tsupport_fderiv_subset ℝ)

private theorem ibp {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin n) :
    ∫ x, f x * partialDeriv i g x = -∫ x, partialDeriv i f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((partial_cont hf i).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul (partial_cont hg i)).integrable_of_hasCompactSupport
      (partial_cs hc i).mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- Integration by parts on `U` when one factor is supported in `U`. -/
private theorem ibpU {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport f ⊆ U ∨ tsupport g ⊆ U) (i : Fin n) :
    ∫ x in U, f x * partialDeriv i g x = -∫ x in U, partialDeriv i f x * g x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := U), ibp hf hg hc]
  · intro x hx
    rcases hs with h | h
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (h (partial_supp f i h')), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (h h'), mul_zero]
  · intro x hx
    rcases hs with h | h
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (h h'), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (h (partial_supp g i h')), mul_zero]

private theorem inner_toLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : Lp F 2 (volume.restrict U)) {a : E n → F} (ha : MemLp a 2 (volume.restrict U)) :
    ⟪u, ha.toLp a⟫ = ∫ x in U, ⟪u x, a x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx]

private theorem csL {F : Type*} [NormedAddCommGroup F] {a : E n → F} (ha : Continuous a)
    (hc : HasCompactSupport a) : MemLp a 2 (volume.restrict U) :=
  (ha.memLp_of_hasCompactSupport hc).restrict U

private theorem singleL {ι : Type*} [Fintype ι] [DecidableEq ι] {f : E n → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (i : ι) :
    MemLp (fun x => EuclideanSpace.single i (f x)) 2 (volume.restrict U) :=
  csL ((PiLp.continuous_toLp 2 _).comp ((continuous_single i).comp hf))
    (hc.comp_left (g := fun a : ℝ => EuclideanSpace.single i a) (by simp))

private theorem inner_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict U)) {f : E n → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (i : ι) :
    ⟪u, (singleL (U := U) hf hc i).toLp _⟫ = ∫ x in U, u x i * f x := by
  rw [inner_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [EuclideanSpace.inner_single_right, mul_comm]

private theorem inner_scalar (u : Lp ℝ 2 (volume.restrict U)) {f : E n → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ⟪u, (csL (U := U) hf hc).toLp _⟫ = ∫ x in U, u x * f x := by
  rw [inner_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [mul_comm]

/-- Weak derivatives pass to the closure of the scalar graphs. -/
private theorem graph_weak {p : Lp ℝ 2 (volume.restrict U) × VelocityL2 U}
    (hp : p ∈ (graphMap U).range.topologicalClosure) (i : Fin n) :
    IsWeakPartialDerivOn U i p.1 (fun x => p.2 x i) := by
  intro ψ hψ
  have hcl : IsClosed {p : (Lp ℝ 2 (volume.restrict U)) × VelocityL2 U |
      ⟪p.1, (csL (U := U) (partial_cont hψ.1 i) (partial_cs hψ.2.1 i)).toLp _⟫ =
        -⟪p.2, (singleL (U := U) hψ.1.continuous hψ.2.1 i).toLp _⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h := closure_minimal (s := ((graphMap U).range : Set _)) ?_ hcl hp
  · have h' : ⟪p.1, _⟫ = -⟪p.2, _⟫ := h
    rwa [inner_scalar _ (partial_cont hψ.1 i) (partial_cs hψ.2.1 i),
      inner_single _ hψ.1.continuous hψ.2.1] at h'
  · rintro _ ⟨v, rfl⟩
    change ⟪(tstL (U := U) v).toLp v.1, _⟫ = -⟪(tstG (U := U) v).toLp (gradF v.1), _⟫
    rw [inner_scalar _ (partial_cont hψ.1 i) (partial_cs hψ.2.1 i),
      inner_single _ hψ.1.continuous hψ.2.1]
    refine Eq.trans (integral_congr_ae ?_) ((ibpU (U := U) v.2.1 hψ.1 hψ.2.1 (.inr hψ.2.2) i).trans
      (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [(tstL (U := U) v).coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [(tstG (U := U) v).coeFn_toLp] with x hx
      rw [hx, gradF_apply]

/-- Weak derivatives pass to the closure of the velocity graphs, for tests on all of `ℝⁿ`. -/
private theorem tg_weak {p : VelocityL2 U × GradientL2 U} (hp : p ∈ closure (testVelocityGraphs U))
    (i j : Fin n) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x in U, p.1 x i * partialDeriv j ψ x = -∫ x in U, p.2 x (i, j) * ψ x := by
  have hcl : IsClosed {p : VelocityL2 U × GradientL2 U |
      ⟪p.1, (singleL (U := U) (partial_cont hψ j) (partial_cs hc j) i).toLp _⟫ =
        -⟪p.2, (singleL (U := U) hψ.continuous hc (i, j)).toLp _⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h := closure_minimal ?_ hcl hp
  · have h' : ⟪p.1, _⟫ = -⟪p.2, _⟫ := h
    rwa [inner_single _ (partial_cont hψ j) (partial_cs hc j),
      inner_single _ hψ.continuous hc] at h'
  · rintro q ⟨φ, hφ, h1, h2⟩
    change ⟪q.1, _⟫ = -⟪q.2, _⟫
    rw [inner_single _ (partial_cont hψ j) (partial_cs hc j),
      inner_single _ hψ.continuous hc]
    refine Eq.trans (integral_congr_ae ?_) ((ibpU (U := U) (hφ.1 i).1 hψ hc
      (.inl (hφ.1 i).2.2) j).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [h1] with x hx
      rw [hx]
    · filter_upwards [h2 i j] with x hx
      rw [hx]

/-- A test velocity is orthogonal to every field with a square-integrable weak potential whose
weak derivative may be tested against the components of the velocity. -/
private theorem test_orth {φ : E n → E n} (hφ : IsTestVelocity U φ) {q : E n → ℝ}
    (hq : MemLp q 2 (volume.restrict U)) {g : VelocityL2 U}
    (hg : ∀ i, IsWeakPartialDerivOn U i q (fun x => g x i)) :
    ∫ x in U, ⟪g x, φ x⟫ = 0 := by
  have hint : ∀ i, Integrable (fun x => g x i * φ x i) (volume.restrict U) := fun i =>
    ((memLp_piLp_iff.1 (Lp.memLp g)) i).integrable_mul
      (csL (hφ.1 i).1.continuous (hφ.1 i).2.1)
  have hint2 : ∀ i, Integrable (fun x => q x * partialDeriv i (fun y => φ y i) x)
      (volume.restrict U) := fun i =>
    hq.integrable_mul (csL (partial_cont (hφ.1 i).1 i) (partial_cs (hφ.1 i).2.1 i))
  have e : ∀ x, ⟪g x, φ x⟫ = ∑ i, g x i * φ x i := fun x => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hd := (isTestVelocity_iff.1 hφ).2.2.2
  have hs := (isTestVelocity_iff.1 hφ).1
  calc ∫ x in U, ⟪g x, φ x⟫ = ∑ i, ∫ x in U, g x i * φ x i := by
        rw [← integral_finsetSum _ fun i _ => hint i]; simp only [e]
    _ = ∑ i, -∫ x in U, q x * partialDeriv i (fun y => φ y i) x :=
        Finset.sum_congr rfl fun i _ => by rw [hg i _ (hφ.1 i), neg_neg]
    _ = -∫ x in U, ∑ i, q x * partialDeriv i (fun y => φ y i) x := by
        rw [Finset.sum_neg_distrib, integral_finsetSum _ fun i _ => hint2 i]
    _ = 0 := by
        rw [neg_eq_zero]
        refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
        have h0 := hd x
        simp only [← Finset.mul_sum]
        rw [dvg] at h0
        simp only [partial_comp hs, h0, mul_zero, Pi.zero_apply]

private theorem memH_orth {u : VelocityL2 U} (hu : u ∈ H U) (v : Tst n) :
    ⟪u, (tstG (U := U) v).toLp (gradF v.1)⟫ = 0 := by
  have hu' : u ∈ closure (testVelocities U) := by rw [← H_coe]; exact hu
  have hcl : IsClosed {u : VelocityL2 U | ⟪u, (tstG (U := U) v).toLp (gradF v.1)⟫ = 0} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hcl hu'
  rintro w ⟨φ, hφ, hw⟩
  change ⟪w, _⟫ = 0
  have hmem : graphMap U v ∈ (graphMap U).range.topologicalClosure :=
    subset_closure ⟨v, rfl⟩
  have h := test_orth hφ (Lp.memLp (graphMap U v).1) (g := (graphMap U v).2)
    (graph_weak hmem)
  rw [real_inner_comm, L2.inner_def]
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hw] with x hx
  rw [hx]; rfl

/-- `L²` convergence on `ℝⁿ` gives convergence of the classes on `U`. -/
private theorem conv_toLp {F : Type*} [NormedAddCommGroup F] {f : ℕ → E n → F}
    {u : Lp F 2 (volume.restrict U)} {w : E n → F} (hw : w =ᵐ[volume.restrict U] u)
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict U)) (h : Conv f w) :
    Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 u) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_mono_measure (f k - w) Measure.restrict_le_self)
  filter_upwards [(hf k).coeFn_toLp, hw] with x h1 h2
  simp [h1, h2]

private theorem fderiv_eq_gradF (v : E n → ℝ) (x a : E n) : fderiv ℝ v x a = ⟪a, gradF v x⟫ :=
  (inner_gradF v x a).symm

/-- A field orthogonal to all gradients of test functions on `ℝⁿ` belongs to `H`. -/
private theorem memH_of_orth (hU : IsBoundedLipschitzDomain U) {u : VelocityL2 U}
    (hu : ∀ v : Tst n, ⟪u, (tstG (U := U) v).toLp (gradF v.1)⟫ = 0) : u ∈ H U := by
  have hUm := hU.1.measurableSet
  have hm : MemLp (U.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 (Lp.memLp u)
  obtain ⟨v, hv, hconv, -⟩ := approx hU hm
    (fun x hx => indicator_of_notMem (fun h => hx (subset_closure h)) _) (fun ψ hψ hc => by
      have h := hu ⟨ψ, hψ, hc⟩
      rw [inner_toLp] at h
      rw [← h, ← integral_indicator hUm]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ U <;> simp [hx, inner_gradF])
  have hL : ∀ k, MemLp (v k) 2 (volume.restrict U) := fun k =>
    csL (hv k).1.continuous (hv k).2.1
  have ht := conv_toLp (indicator_ae_eq_restrict hUm.nullMeasurableSet) hL hconv
  have hmem : u ∈ closure (testVelocities U) :=
    mem_closure_of_tendsto ht (.of_forall fun k =>
      ⟨v k, isTestVelocity_iff.2 (hv k), (hL k).coeFn_toLp⟩)
  rw [← H_coe] at hmem
  exact hmem

private theorem memH_iff (hU : IsBoundedLipschitzDomain U) {u : VelocityL2 U} :
    u ∈ H U ↔ ∀ v : Tst n, ⟪u, (tstG (U := U) v).toLp (gradF v.1)⟫ = 0 :=
  ⟨memH_orth, memH_of_orth hU⟩

private theorem inner_grad (u : VelocityL2 U) (v : Tst n) :
    ⟪u, (tstG (U := U) v).toLp (gradF v.1)⟫ = ∫ x in U, ∑ i, u x i * partialDeriv i v.1 x := by
  rw [inner_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ⟪_, _⟫ = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [gradF_apply, mul_comm]

/-- A weak divergence that vanishes is almost everywhere zero. -/
private theorem ae_zero_of_tests (hU : IsOpen U) {h : E n → ℝ} (hl : LocallyIntegrableOn h U)
    (h0 : ∀ ψ : E n → ℝ, IsTestFunctionOn U ψ → ∫ x in U, h x * ψ x = 0) :
    h =ᵐ[volume.restrict U] 0 := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun g hg hgc hgU => ?_
  rw [← h0 g ⟨hg, hgc, hgU⟩, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hgU h'), mul_zero]]
  simp only [smul_eq_mul, mul_comm]

private theorem comp_loc (u : VelocityL2 U) (i : Fin n) : LocallyIntegrableOn (fun x => u x i) U :=
  locallyIntegrableOn_of_locallyIntegrable_restrict
    ((memLp_piLp_iff.1 (Lp.memLp u) i).locallyIntegrable (by norm_num))

private theorem H_char (hU : IsBoundedLipschitzDomain U) (u : VelocityL2 U) : u ∈ H U ↔
    IsWeakDivergenceOn U (fun i x => u x i) 0 ∧
      HasZeroNormalComponentOn U (fun i x => u x i) := by
  rw [memH_iff hU]
  constructor
  · intro h
    have hdiv : IsWeakDivergenceOn U (fun i x => u x i) 0 :=
      ⟨comp_loc u, locallyIntegrableOn_zero, fun ψ hψ => by
        have h1 := h ⟨ψ, hψ.1, hψ.2.1⟩
        rw [inner_grad] at h1
        simpa using h1⟩
    refine ⟨hdiv, memLp_piLp_iff.1 (Lp.memLp u), 0, MemLp.zero, hdiv, fun v hv hc => ?_⟩
    have h1 := h ⟨v, hv, hc⟩
    rw [inner_grad] at h1
    simpa using h1
  · rintro ⟨h1, -, h, hh, h2, h3⟩ v
    have h0 : h =ᵐ[volume.restrict U] 0 := ae_zero_of_tests hU.1 h2.2.1 fun ψ hψ => by
      have a1 := h1.2.2 ψ hψ
      have a2 := h2.2.2 ψ hψ
      rw [a1] at a2
      simpa using a2.symm
    rw [inner_grad, ← h3 v.1 v.2.1 v.2.2]
    refine integral_congr_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]

private theorem Hperp_char (hU : IsBoundedLipschitzDomain U) (g : VelocityL2 U) : g ∈ (H U)ᗮ ↔
    ∃ q : E n → ℝ, MemH1On U q ∧ ∀ i, IsWeakPartialDerivOn U i q (fun x => g x i) := by
  constructor
  · intro hg
    let G : Submodule ℝ (VelocityL2 U) := (graphMap U).range.topologicalClosure.map
      (LinearMap.snd ℝ (Lp ℝ 2 (volume.restrict U)) (VelocityL2 U))
    have hG : IsClosed (G : Set (VelocityL2 U)) := closed_gradients hU
    have hsub : Gᗮ ≤ H U := fun u hu => (memH_iff hU).2 fun v => by
      rw [real_inner_comm]
      exact hu _ ⟨graphMap U v, subset_closure ⟨v, rfl⟩, rfl⟩
    have hgG : g ∈ G := by
      have h1 : g ∈ Gᗮᗮ := Submodule.orthogonal_le hsub hg
      rw [Submodule.orthogonal_orthogonal_eq_closure] at h1
      exact hG.closure_subset h1
    obtain ⟨p, hp, rfl⟩ := hgG
    exact ⟨p.1, ⟨Lp.memLp p.1, fun i => ⟨fun x => p.2 x i,
      memLp_piLp_iff.1 (Lp.memLp p.2) i, graph_weak hp i⟩⟩, graph_weak hp⟩
  · rintro ⟨q, hq, hw⟩ u hu
    have hu' : u ∈ closure (testVelocities U) := by rw [← H_coe]; exact hu
    have hcl : IsClosed {u : VelocityL2 U | ⟪u, g⟫ = 0} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hcl hu'
    rintro w ⟨φ, hφ, h1⟩
    change ⟪w, g⟫ = 0
    rw [real_inner_comm, L2.inner_def, ← test_orth hφ hq.1 hw]
    refine integral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [hx]

end MainA

/-! ### The Poincaré inequality and the inverse of the gradient -/

section MainP

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (IsWeakDivergenceOn HasZeroNormalComponentOn)

variable {n : ℕ} {U : Set (E n)}

/-- Poincaré inequality for functions supported in a bounded open set, by translation. -/
private theorem poincare_test (hn : 0 < n) (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      sqm U φ ≤ ENNReal.ofReal (D ^ 2) * gmass U φ := by
  obtain ⟨R, hR, hRU⟩ := hUb.exists_pos_norm_le
  let e : E n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨2 * R + 1, by positivity, fun φ hφ hs => ?_⟩
  set D := 2 * R + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  have hDe : ‖D • e‖ = D := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hD0]
  have hout : ∀ x ∈ U, φ (x + D • e) = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have h1 := hRU _ (hs h)
      have h2 := hRU _ hx
      have h3 : ‖D • e‖ ≤ ‖x + D • e‖ + ‖x‖ := by
        have := norm_sub_le (x + D • e) x
        simpa using this
      rw [hDe] at h3
      linarith
  let F : E n → ℝ≥0∞ := fun x => ENNReal.ofReal (‖fderiv ℝ φ x‖ ^ 2)
  have hF : Measurable F :=
    (ENNReal.continuous_ofReal.comp ((hφ.continuous_fderiv (by simp)).norm.pow 2)).measurable
  have hgl : gmass U φ = ∫⁻ x, F x := by
    rw [gmass, ← lintegral_indicator hUo.measurableSet]
    congr 1
    refine indicator_eq_self.2 fun x hx => ?_
    by_contra hxU
    refine hx ?_
    have h0 : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hxU (hs (tsupport_fderiv_subset ℝ h))
    simp [h0]
  have hm : Measurable fun p : E n × ℝ => F (p.1 + p.2 • (D • e)) := hF.comp (by fun_prop)
  calc sqm U φ
      ≤ ∫⁻ x in U, ENNReal.ofReal (D ^ 2) * ∫⁻ t in Icc (0 : ℝ) 1, F (x + t • (D • e)) := by
        refine setLIntegral_mono' hUo.measurableSet fun x hx => ?_
        have h := osc_le hφ x (x + D • e)
        rw [hout x hx, sub_zero, add_sub_cancel_left, hDe] at h
        exact h
    _ = ENNReal.ofReal (D ^ 2) * ∫⁻ x in U, ∫⁻ t in Icc (0 : ℝ) 1, F (x + t • (D • e)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (D ^ 2) * ∫⁻ x, ∫⁻ t in Icc (0 : ℝ) 1, F (x + t • (D • e)) := by
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (D ^ 2) * ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x, F (x + t • (D • e)) := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = _ := by
        rw [hgl]
        simp only [lintegral_add_right_eq_self F]
        simp

private theorem norm_Lp_sq {F : Type*} [NormedAddCommGroup F] (u : Lp F 2 (volume.restrict U)) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x in U, ENNReal.ofReal (‖u x‖ ^ 2) := by
  have h := norm_toLp_sq (U := U) (Lp.memLp u)
  rwa [Lp.toLp_coeFn] at h

/-- Poincaré inequality on the closure of the velocity graphs. -/
private theorem tg_poincare (hn : 0 < n) (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ closure (testVelocityGraphs U), ‖p.1‖ ≤ D * ‖p.2‖ := by
  obtain ⟨D, hD, hP⟩ := poincare_test hn hUo hUb
  refine ⟨D, hD, fun p hp => ?_⟩
  have hcl : IsClosed {p : VelocityL2 U × GradientL2 U | ‖p.1‖ ≤ D * ‖p.2‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hcl hp
  rintro q ⟨φ, hφ, h1, h2⟩
  change ‖q.1‖ ≤ D * ‖q.2‖
  have e1 : ENNReal.ofReal (‖q.1‖ ^ 2) = ∑ i, sqm U (fun x => φ x i) := by
    rw [norm_Lp_sq]
    simp only [sqm]
    have hm : ∀ i, Measurable fun x => ENNReal.ofReal (φ x i ^ 2) := fun i =>
      (ENNReal.continuous_ofReal.comp ((hφ.1 i).1.continuous.pow 2)).measurable
    rw [← lintegral_finsetSum _ fun i _ => hm i]
    refine lintegral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [hx, EuclideanSpace.real_norm_sq_eq,
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  have e2 : ENNReal.ofReal (‖q.2‖ ^ 2) = ∑ i, gmass U (fun x => φ x i) := by
    rw [norm_Lp_sq]
    simp only [gmass]
    have hm : ∀ i, Measurable fun x =>
        ENNReal.ofReal (‖fderiv ℝ (fun y => φ y i) x‖ ^ 2) := fun i =>
      (ENNReal.continuous_ofReal.comp
        (((hφ.1 i).1.continuous_fderiv (by simp)).norm.pow 2)).measurable
    rw [← lintegral_finsetSum _ fun i _ => hm i]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => h2 i j] with x hx
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
      ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← norm_gradF, EuclideanSpace.real_norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hx i j, gradF_apply]
  have h3 : ENNReal.ofReal (‖q.1‖ ^ 2) ≤ ENNReal.ofReal ((D * ‖q.2‖) ^ 2) := by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), e1, e2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hP _ (hφ.1 i).1 (hφ.1 i).2.2
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h3
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

/-- A closed graph over its second factor, with a norm bound, is a bounded operator on a closed
subspace. -/
private theorem exists_inverse {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : Submodule ℝ (X × Y))
    (hT : IsClosed (T : Set (X × Y))) (D : ℝ) (hb : ∀ p ∈ T, ‖p.1‖ ≤ D * ‖p.2‖) :
    ∃ V : ClosedSubmodule ℝ Y, ∃ J : V →L[ℝ] X, CompleteSpace V ∧
      (∀ v : V, (J v, (v : Y)) ∈ T) ∧ ∀ p ∈ T, ∃ v : V, J v = p.1 ∧ (v : Y) = p.2 := by
  let S : T →ₗ[ℝ] Y := (LinearMap.snd ℝ X Y) ∘ₗ T.subtype
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h2 : (p : X × Y).2 = 0 := hp
    have h1 := hb p p.2
    rw [h2, norm_zero, mul_zero] at h1
    exact Subtype.ext (Prod.ext (norm_le_zero_iff.1 h1) h2)
  have hr : LinearMap.range S = T.map (LinearMap.snd ℝ X Y) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hcl : IsClosed (LinearMap.range S : Set Y) := by
    rw [hr]
    exact closed_snd T hT (m := 0) (fun i => i.elim0) D (by simpa using hb)
  let e := LinearEquiv.ofInjective S hS
  have he : ∀ v, S (e.symm v) = v := fun v => congrArg Subtype.val (e.apply_symm_apply v)
  let J : LinearMap.range S →L[ℝ] X :=
    ((LinearMap.fst ℝ X Y ∘ₗ T.subtype) ∘ₗ e.symm.toLinearMap).mkContinuous D fun v => by
      have h := hb _ (e.symm v).2
      have h2 : ((e.symm v : T) : X × Y).2 = v := he v
      rw [h2] at h
      exact h
  refine ⟨⟨LinearMap.range S, hcl⟩, J, hcl.completeSpace_coe, fun v => ?_, fun p hp => ?_⟩
  · have h3 : ((e.symm v : T) : X × Y) = (J v, (v : Y)) := Prod.ext rfl (he v)
    exact h3 ▸ (e.symm v).2
  · refine ⟨e ⟨p, hp⟩, ?_, rfl⟩
    change ((e.symm (e ⟨p, hp⟩) : T) : X × Y).1 = p.1
    rw [e.symm_apply_apply]

/-- Matrix entries of an operator. -/
private noncomputable def toMat (n : ℕ) : (E n →L[ℝ] E n) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n × Fin n => ℝ).symm :
      ((Fin n × Fin n) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) ∘L
    ContinuousLinearMap.pi fun p => (EuclideanSpace.proj p.1 : E n →L[ℝ] ℝ) ∘L
      ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single p.2 (1 : ℝ))

private theorem toMat_apply (T : E n →L[ℝ] E n) (i j : Fin n) :
    toMat n T (i, j) = T (EuclideanSpace.single j 1) i := rfl

/-- The operator with given matrix entries. -/
private noncomputable def ofMat (n : ℕ) : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] (E n →L[ℝ] E n) :=
  ∑ p : Fin n × Fin n, (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] ℝ).smulRight
    ((EuclideanSpace.proj p.2 : E n →L[ℝ] ℝ).smulRight (EuclideanSpace.single p.1 (1 : ℝ)))

private theorem ofMat_apply (M : EuclideanSpace ℝ (Fin n × Fin n)) (v : E n) (i : Fin n) :
    ofMat n M v i = ∑ j, M (i, j) * v j := by
  simp only [ofMat, sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private theorem toMat_ofMat (M : EuclideanSpace ℝ (Fin n × Fin n)) : toMat n (ofMat n M) = M := by
  refine PiLp.ext fun p => ?_
  obtain ⟨i, j⟩ := p
  rw [toMat_apply, ofMat_apply]
  simp

end MainP

/-! ### The closure of the velocity graphs -/

section MainB

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (IsWeakDivergenceOn HasZeroNormalComponentOn)

variable {n : ℕ} {U : Set (E n)}

private theorem closure_fst {p : VelocityL2 U × GradientL2 U} (hp : p ∈ closure
    (testVelocityGraphs U)) :
    p.1 ∈ H U := by
  have h : p.1 ∈ closure (testVelocities U) :=
    map_mem_closure continuous_fst hp fun q hq => by
      obtain ⟨φ, h, h1, -⟩ := hq
      exact ⟨φ, h, h1⟩
  rw [← H_coe] at h
  exact h

private theorem h10_of_closure {p : VelocityL2 U × GradientL2 U}
    (hp : p ∈ closure (testVelocityGraphs U)) (i : Fin n) : MemH10On U (fun x => p.1 x i) := by
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  choose φ hφ h1 h2 using hq
  have l1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_fst.tendsto _).comp hlim)
  have l2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_snd.tendsto _).comp hlim)
  have m1 := memLp_piLp_iff.1 (Lp.memLp p.1) i
  have m2 := fun j => memLp_piLp_iff.1 (Lp.memLp p.2) (i, j)
  refine ⟨m1, fun j x => p.2 x (i, j), fun j => ⟨m2 j, fun ψ hψ => tg_weak hp i j hψ.1 hψ.2.1⟩,
    fun k x => φ k x i, fun k => (hφ k).1 i, ?_, fun j => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l1 (fun _ => zero_le)
      fun k => eLpNorm_mono_ae
        (((hφ k).1 i).1.continuous.aestronglyMeasurable.sub m1.aestronglyMeasurable) ?_
    filter_upwards [h1 k] with x hx
    have h := PiLp.norm_apply_le ((q k).1 x - p.1 x) i
    rw [hx] at h
    simpa [hx] using h
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l2 (fun _ => zero_le)
      fun k => eLpNorm_mono_ae ((partial_cont ((hφ k).1 i).1 j).aestronglyMeasurable.sub
        (m2 j).aestronglyMeasurable) ?_
    filter_upwards [h2 k i j] with x hx
    have h := PiLp.norm_apply_le ((q k).2 x - p.2 x) (i, j)
    simpa [hx] using h

private theorem int_tendsto {f : ℕ → E n → ℝ} {g a : E n → ℝ}
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (ha : Continuous a) (hac : HasCompactSupport a)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in U, f k x * a x) atTop (𝓝 (∫ x in U, g x * a x)) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  have h2 := h1.inner (tendsto_const_nhds (x := (csL (U := U) ha hac).toLp a)) (𝕜 := ℝ)
  simp only [inner_scalar _ ha hac] at h2
  have e : ∀ {b : E n → ℝ} (hb : MemLp b 2 (volume.restrict U)),
      ∫ x in U, hb.toLp b x * a x = ∫ x in U, b x * a x := fun hb => by
    refine integral_congr_ae ?_
    filter_upwards [hb.coeFn_toLp] with x hx
    rw [hx]
  simpa only [e] using h2

/-- For `H¹₀` functions the weak derivative may be tested on all of `ℝⁿ`. -/
private theorem h10_weak {q D : E n → ℝ} {φ : ℕ → E n → ℝ} {j : Fin n}
    (hq : MemLp q 2 (volume.restrict U)) (hD : MemLp D 2 (volume.restrict U))
    (hφ : ∀ k, IsTestFunctionOn U (φ k))
    (h0 : Tendsto (fun k => eLpNorm (φ k - q) 2 (volume.restrict U)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => eLpNorm (partialDeriv j (φ k) - D) 2 (volume.restrict U))
      atTop (𝓝 0)) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x in U, q x * partialDeriv j ψ x = -∫ x in U, D x * ψ x := by
  refine tendsto_nhds_unique (int_tendsto (fun k => csL (hφ k).1.continuous (hφ k).2.1) hq
    (partial_cont hψ j) (partial_cs hc j) h0) ?_
  refine (int_tendsto (fun k => csL (partial_cont (hφ k).1 j) (partial_cs (hφ k).2.1 j)) hD
    hψ.continuous hc h1).neg.congr fun k => ?_
  exact (ibpU (hφ k).1 hψ hc (.inl (hφ k).2.2) j).symm

end MainB

/-! ### The space `V` -/

section MainC

open MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (IsWeakDivergenceOn HasZeroNormalComponentOn)

variable {n : ℕ} {U : Set (E n)}


private theorem mat_loc {g : E n → ℝ} (hg : MemLp g 2
    (volume.restrict U)) : LocallyIntegrableOn g U :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable (by norm_num))

/-- Divergence-free `H¹₀` fields lie in the closure of the velocity graphs. -/
private theorem closure_of_h10 (hU : IsBoundedLipschitzDomain U) {u : VelocityL2 U}
    (h : ∀ i, MemH10On U (fun x => u x i))
    (hd : IsWeakDivergenceOn U (fun i x => u x i) 0) :
    ∃ G : GradientL2 U, (u, G) ∈ closure (testVelocityGraphs U) := by
  have hUm := hU.1.measurableSet
  choose hu Du hDu φ hφ hc0 hc1 using h
  have hw : ∀ i j {ψ : E n → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in U, u x i * partialDeriv j ψ x = -∫ x in U, Du i j x * ψ x := fun i j ψ hψ hc =>
    h10_weak (hu i) (hDu i j).1 (hφ i) (hc0 i) (hc1 i j) hψ hc
  let g : E n → EuclideanSpace ℝ (Fin n × Fin n) := fun x => WithLp.toLp 2 fun p => Du p.1 p.2 x
  have hg : MemLp g 2 (volume.restrict U) := memLp_piLp_iff.2 fun p => (hDu p.1 p.2).1
  let w : E n → E n →L[ℝ] E n := U.indicator fun x => ofMat n (g x)
  have hwm : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 ((ofMat n).comp_memLp' hg)
  have hum : MemLp (U.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 (Lp.memLp u)
  -- products with test functions are integrable
  have i1 : ∀ i j {ψ : E n → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => u x i * partialDeriv j ψ x) (volume.restrict U) := fun i j ψ hψ hc =>
    (hu i).integrable_mul (csL (partial_cont hψ j) (partial_cs hc j))
  have i2 : ∀ i j {ψ : E n → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => Du i j x * ψ x) (volume.restrict U) := fun i j ψ hψ hc =>
    (hDu i j).1.integrable_mul (csL hψ.continuous hc)
  -- the trace of the weak gradient vanishes
  have hsum : ∀ {ψ : E n → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x in U, ∑ i, u x i * partialDeriv i ψ x = -∫ x in U, (∑ i, Du i i x) * ψ x :=
    fun {ψ} hψ hc => by
      simp only [Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => i1 i i hψ hc,
        integral_finsetSum _ fun i _ => i2 i i hψ hc, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hw i i hψ hc
  have htr : (fun x => ∑ i, Du i i x) =ᵐ[volume.restrict U] 0 :=
    ae_zero_of_tests hU.1 (mat_loc (memLp_finsetSum _ fun i _ => (hDu i i).1)) fun ψ hψ => by
      have a1 := hsum hψ.1 hψ.2.1
      have a2 := hd.2.2 ψ hψ
      rw [a2] at a1
      simpa using a1.symm
  have hdiv : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (U.indicator u x) = 0 := fun ψ hψ hc => by
    have e1 : ∫ x, fderiv ℝ ψ x (U.indicator u x) =
        ∫ x in U, ∑ i, u x i * partialDeriv i ψ x := by
      rw [← integral_indicator hUm]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
        rw [← sum_apply_single]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · simp [hx]
    rw [e1, hsum hψ hc, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [htr] with x hx
    rw [hx]; simp
  have hD : WeakD (U.indicator u) w := fun ψ hψ hc v => by
    have c1 : Continuous fun x => fderiv ℝ ψ x v :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have c2 : HasCompactSupport fun x => fderiv ℝ ψ x v :=
      (hc.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] ℝ => T v) (by simp)
    have j1 : Integrable (fun x => fderiv ℝ ψ x v • U.indicator u x) volume :=
      (hum.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport c1 c2
    have hwv : MemLp (fun x => w x v) 2 volume :=
      (ContinuousLinearMap.apply ℝ (E n) v).comp_memLp' hwm
    have j2 : Integrable (fun x => ψ x • w x v) volume :=
      (hwv.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        hψ.continuous hc
    refine PiLp.ext fun i => ?_
    have k1 := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).integral_comp_comm j1
    have k2 := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).integral_comp_comm j2
    have l1 : ∫ x, (EuclideanSpace.proj i : E n →L[ℝ] ℝ) (fderiv ℝ ψ x v • U.indicator u x) =
        ∑ j, v j * ∫ x in U, u x i * partialDeriv j ψ x := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (i1 i j hψ hc).const_mul _, ← integral_indicator hUm]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
        rw [← sum_apply_single (fderiv ℝ ψ x) v]
        simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul, partialDeriv]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp [hx]
    have l2 : ∫ x, (EuclideanSpace.proj i : E n →L[ℝ] ℝ) (ψ x • w x v) =
        ∑ j, v j * ∫ x in U, Du i j x * ψ x := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (i2 i j hψ hc).const_mul _, ← integral_indicator hUm]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · simp only [w, indicator_of_mem hx]
        simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, ofMat_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [g]; ring
      · simp [w, hx]
    rw [l1] at k1
    rw [l2] at k2
    change (EuclideanSpace.proj i : E n →L[ℝ] ℝ) _ = -(EuclideanSpace.proj i : E n →L[ℝ] ℝ) _
    rw [← k1, ← k2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hw i j hψ hc]; ring
  obtain ⟨v, hv, hconv, hgrad⟩ := approx hU hum
    (fun x hx => indicator_of_notMem (fun h => hx (subset_closure h)) _) hdiv
  have hconv' := hgrad w hwm hD
  have hL : ∀ k, MemLp (v k) 2 (volume.restrict U) := fun k =>
    csL (hv k).1.continuous (hv k).2.1
  have hc : ∀ k, Continuous (fderiv ℝ (v k)) := fun k => (hv k).1.continuous_fderiv (by simp)
  have hM : ∀ k, MemLp (fun x => toMat n (fderiv ℝ (v k) x)) 2 (volume.restrict U) := fun k =>
    csL ((toMat n).continuous.comp (hc k))
      (((hv k).2.1.fderiv ℝ).comp_left (g := toMat n) (map_zero _))
  have t1 := conv_toLp (indicator_ae_eq_restrict hUm.nullMeasurableSet) hL hconv
  have hcm : Conv (fun k x => toMat n (fderiv ℝ (v k) x)) fun x => toMat n (w x) := by
    have hz : Tendsto (fun k => ENNReal.ofReal ‖toMat n‖ *
        eLpNorm (fderiv ℝ (v k) - w) 2 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hconv' (.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le)
      fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (.of_forall fun x => ?_) 2
    · exact ((toMat n).continuous.comp (hc k)).aestronglyMeasurable.sub
        ((toMat n).continuous.comp_aestronglyMeasurable hwm.aestronglyMeasurable)
    · simp only [Pi.sub_apply, ← map_sub]
      exact (toMat n).le_opNorm _
  have hwg : (fun x => toMat n (w x)) =ᵐ[volume.restrict U] hg.toLp g := by
    filter_upwards [hg.coeFn_toLp, ae_restrict_mem hUm] with x h1 h2
    rw [h1]
    simp only [w, indicator_of_mem h2, toMat_ofMat]
  have t2 := conv_toLp hwg hM hcm
  refine ⟨hg.toLp g, mem_closure_of_tendsto (t1.prodMk_nhds t2) (.of_forall fun k =>
    ⟨v k, isTestVelocity_iff.2 (hv k), (hL k).coeFn_toLp, fun i j => ?_⟩)⟩
  filter_upwards [(hM k).coeFn_toLp] with x hx
  change ((hM k).toLp _ : GradientL2 U) x (i, j) = _
  rw [hx, toMat_apply, partial_comp (hv k).1]

/-- An element of the closure of the velocity graphs with zero velocity has zero gradient. -/
private theorem snd_eq_zero (hU : IsOpen U) {G : GradientL2 U}
    (h : ((0 : VelocityL2 U), G) ∈ closure (testVelocityGraphs U)) : G = 0 := by
  have hm := memLp_piLp_iff.1 (Lp.memLp G)
  have h0 : ∀ i j, (fun x => G x (i, j)) =ᵐ[volume.restrict U] 0 :=
    fun i j => ae_zero_of_tests hU (mat_loc (hm (i, j))) fun ψ hψ => by
      have h1 := tg_weak h i j hψ.1 hψ.2.1
      have h2 : ∫ x in U, (0 : VelocityL2 U) x i * partialDeriv j ψ x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero (E n) 2 (volume.restrict U)] with x hx
        rw [hx]
        simp
      exact neg_eq_zero.1 (h1.symm.trans h2)
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => h0 i j,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin n × Fin n)) 2 (volume.restrict U)] with x h1 h2
  rw [h2]
  exact PiLp.ext fun p => h1 p.1 p.2

/-- The inner product of matrix fields. -/
private theorem inner_mat (a b : GradientL2 U) :
    ⟪a, b⟫ = ∫ x in U, ∑ i, ∑ j, a x (i, j) * b x (i, j) := by
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ⟪_, _⟫ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- The range of the velocity operator. -/
private theorem range_iff (hU : IsBoundedLipschitzDomain U) (u : VelocityL2 U) :
    (∃ G : GradientL2 U, (u, G) ∈ closure (testVelocityGraphs U)) ↔
      (∀ i, MemH10On U (fun x => u x i)) ∧ IsWeakDivergenceOn U (fun i x => u x i) 0 :=
  ⟨fun ⟨_, hG⟩ => ⟨h10_of_closure hG, ((H_char hU _).1 (closure_fst hG)).1⟩,
    fun h => closure_of_h10 hU h.1 h.2⟩

set_option maxHeartbeats 1600000 in
-- the subspace and `Lp` instances of the operator type are expensive to unify
/-- The gradient-space model of `V`. -/
private theorem exists_V (hn : 0 < n) (hU : IsBoundedLipschitzDomain U) :
    ∃ V : ClosedSubmodule ℝ (GradientL2 U), ∃ J : V →L[ℝ] VelocityL2 U,
      Function.Injective J ∧ CompleteSpace V ∧
      {p : VelocityL2 U × GradientL2 U |
        ∃ v : V, J v = p.1 ∧ (v : GradientL2 U) = p.2} =
          closure (testVelocityGraphs U) ∧
      (∀ v : V, ∀ i j, IsWeakPartialDerivOn U j (fun x => J v x i)
        (fun x => (v : GradientL2 U) x (i, j))) ∧
      (∀ v w : V, ⟪v, w⟫ =
        ∫ x in U, ∑ i, ∑ j,
          (v : GradientL2 U) x (i, j) * (w : GradientL2 U) x (i, j)) ∧
      (∀ u : VelocityL2 U, (∃ v : V, J v = u) ↔
        (∀ i, MemH10On U (fun x => u x i)) ∧
          IsWeakDivergenceOn U (fun i x => u x i) 0) := by
  obtain ⟨D, -, hD⟩ := tg_poincare hn hU.1 hU.2.1
  have hTG : ((TG U).topologicalClosure : Set (VelocityL2 U × GradientL2 U)) =
      closure (testVelocityGraphs U) := Submodule.topologicalClosure_coe _
  obtain ⟨V, J, hV, hJ, hJ'⟩ := exists_inverse (TG U).topologicalClosure
    (Submodule.isClosed_topologicalClosure _) D fun p hp => hD p (hTG.subset hp)
  have hmem : ∀ v : V, (J v, (v : GradientL2 U)) ∈ closure (testVelocityGraphs U) := fun v =>
    hTG.subset (hJ v)
  have hinv : ∀ p ∈ closure (testVelocityGraphs U), ∃ v : V, J v = p.1 ∧
      (v : GradientL2 U) = p.2 := fun p hp => hJ' p (hTG.superset hp)
  have hset : {p : VelocityL2 U × GradientL2 U |
      ∃ v : V, J v = p.1 ∧ (v : GradientL2 U) = p.2} = closure (testVelocityGraphs U) := by
    refine Set.Subset.antisymm ?_ hinv
    rintro ⟨a, b⟩ ⟨v, h1, h2⟩
    change J v = a at h1
    change (v : GradientL2 U) = b at h2
    subst h1 h2
    exact hmem v
  have hzero : ∀ v : V, J v = 0 → v = 0 := fun v hv =>
    Subtype.ext (snd_eq_zero hU.1 (hv ▸ hmem v))
  refine ⟨V, J, (injective_iff_map_eq_zero J).2 hzero, hV, hset,
    fun v i j ψ hψ => tg_weak (hmem v) i j hψ.1 hψ.2.1,
    fun v w => inner_mat (v : GradientL2 U) (w : GradientL2 U), fun u => ?_⟩
  rw [← range_iff hU]
  exact ⟨fun ⟨v, hv⟩ => ⟨v, hv ▸ hmem v⟩, fun ⟨G, hG⟩ => (hinv _ hG).imp fun v hv => hv.1⟩

end MainC

/-- **Divergence-free Sobolev spaces and the Helmholtz–Leray projection.**
For a bounded open Lipschitz set `U ⊆ ℝⁿ`, `n = 2` or `3`, `H` is precisely the `L²` closure
of the smooth compactly supported divergence-free test fields. It is Hilbert with the
velocity integral as inner product, and `helmholtzLerayProjection` is its orthogonal
projection, giving the complementary decomposition `L² = H ⊕ Hᗮ`.

The Sobolev closure `V` is realized isometrically by its weak gradients as a closed
subspace of `GradientL2 U`. Its injective bounded linear velocity map `J` has graph exactly
the closure of `testVelocityGraphs U` in the product `L²` topology, which is convergence
of both velocities and gradients in `L²`, hence the `H¹₀` closure. Its inner product is
the gradient integral. The range of `J` consists exactly of the divergence-free fields
whose components satisfy `MemH10On`. The space `H` consists exactly of weakly divergence-free
fields with zero normal component, and `Hᗮ` consists exactly of weak gradients of `H¹(U)`
scalar functions.

Here the normal trace is expressed by `HasZeroNormalComponentOn`: the weak Green identity
against all globally smooth compactly supported scalar tests. For `L²` fields with
`L²` weak divergence on a Lipschitz set, this is the vanishing normal trace in
`H⁻¹ᐟ²(∂U)`. All fields and derivatives are interpreted modulo equality almost everywhere
on `U`; matrix entries are `∂ⱼuᵢ`. No connectedness or pressure normalization is imposed.

Source: R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea,
2001, Chapter I, §1.4, Theorems 1.4–1.6, pp. 15–19,
https://doi.org/10.1090/chel/343. -/
public theorem divergence_free_spaces_helmholtz_leray {n : ℕ} (hn : n = 2 ∨ n = 3)
    {U : Set (E n)} (hU : IsBoundedLipschitzDomain U) :
    (H U : Set (VelocityL2 U)) = closure (testVelocities U) ∧
    CompleteSpace (H U) ∧
    (∀ u v : H U, ⟪u, v⟫ =
      ∫ x in U, ⟪(u : VelocityL2 U) x, (v : VelocityL2 U) x⟫) ∧
    (∀ u : VelocityL2 U,
      u - (helmholtzLerayProjection U u : VelocityL2 U) ∈ (H U)ᗮ) ∧
    IsCompl (H U) (H U)ᗮ ∧
    (∀ u : VelocityL2 U, u ∈ H U ↔
      IsWeakDivergenceOn U (fun i x => u x i) 0 ∧
        HasZeroNormalComponentOn U (fun i x => u x i)) ∧
    (∀ g : VelocityL2 U, g ∈ (H U)ᗮ ↔
      ∃ q : E n → ℝ, MemH1On U q ∧
        ∀ i, IsWeakPartialDerivOn U i q (fun x => g x i)) ∧
    ∃ V : ClosedSubmodule ℝ (GradientL2 U), ∃ J : V →L[ℝ] VelocityL2 U,
      Function.Injective J ∧ CompleteSpace V ∧
      {p : VelocityL2 U × GradientL2 U |
        ∃ v : V, J v = p.1 ∧ (v : GradientL2 U) = p.2} =
          closure (testVelocityGraphs U) ∧
      (∀ v : V, ∀ i j, IsWeakPartialDerivOn U j (fun x => J v x i)
        (fun x => (v : GradientL2 U) x (i, j))) ∧
      (∀ v w : V, ⟪v, w⟫ =
        ∫ x in U, ∑ i, ∑ j,
          (v : GradientL2 U) x (i, j) * (w : GradientL2 U) x (i, j)) ∧
      (∀ u : VelocityL2 U, (∃ v : V, J v = u) ↔
        (∀ i, MemH10On U (fun x => u x i)) ∧
          IsWeakDivergenceOn U (fun i x => u x i) 0)
    := by
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> norm_num
  have instLocalAuto2 : CompleteSpace (H U) :=
    Submodule.topologicalClosure.completeSpace (Submodule.span ℝ (testVelocities U))
  refine ⟨H_coe, inferInstance, fun u v => ?_, fun u => ?_, (H U).isCompl_orthogonal,
    H_char hU, Hperp_char hU, exists_V hn0 hU⟩
  · change ⟪(u : VelocityL2 U), (v : VelocityL2 U)⟫ = _
    rw [L2.inner_def]
  · exact (H U).sub_starProjection_mem_orthogonal u

end MathlibExt.Analysis.HelmholtzLerayWanted
