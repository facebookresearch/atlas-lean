/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Not every Riemannian metric admits a dually flat structure

Some smooth Riemannian metric on an open subset of `ℝⁿ` admits no smooth totally symmetric
cubic tensor making both shifted connections flat. This answers the existence part of Amari's
question in coordinates, not the classification part.
-/

public section

namespace MathlibExt.Geometry.DuallyFlatStructureAMR59Problem0003Wanted

open scoped ContDiff

/-- The partial derivative `∂ᵢ f(x)` of a real function on `ℝⁿ`. -/
@[expose]
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The Christoffel symbols `Γᵏᵢⱼ = ½ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)` of the Levi-Civita connection
of a metric `g` on an open subset of `ℝⁿ` (`gᵏˡ` the inverse matrix). -/
@[expose]
noncomputable def christoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ k l * (partialDeriv i (fun y => g y j l) x +
    partialDeriv j (fun y => g y i l) x - partialDeriv l (fun y => g y i j) x)

/-- The coefficients `Γᵏᵢⱼ + (s/2) gᵏˡ Tᵢⱼₗ` of the connection obtained from the Levi-Civita
connection of `g` and the `(0,3)`-tensor `T`. The definition accepts any matrix field `g` and any
three-index array `T`; where `g` is a smooth Riemannian metric and `T` a smooth totally symmetric
cubic tensor, the shifts `s = -1` (giving `∇`) and `s = 1` (giving `∇*`) are torsion-free and dual
with respect to `g`. -/
@[expose]
noncomputable def shiftedConnection {n : ℕ} (s : ℝ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  christoffel g x k i j + s / 2 * ∑ l, (g x)⁻¹ k l * T x i j l

/-- The curvature `Rˡₖᵢⱼ = ∂ᵢ Γˡⱼₖ - ∂ⱼ Γˡᵢₖ + Γᵐⱼₖ Γˡᵢₘ - Γᵐᵢₖ Γˡⱼₘ` of the connection with
coefficients `Γ x l i j = Γˡᵢⱼ` (`∇_{∂ᵢ} ∂ⱼ = Γˡᵢⱼ ∂ₗ`), i.e. `R(∂ᵢ, ∂ⱼ) ∂ₖ = Rˡₖᵢⱼ ∂ₗ`. -/
@[expose]
noncomputable def curvature {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (l k i j : Fin n) : ℝ :=
  partialDeriv i (fun y => Γ y l j k) x - partialDeriv j (fun y => Γ y l i k) x +
    ∑ m, (Γ x m j k * Γ x l i m - Γ x m i k * Γ x l j m)

/-- Amari's question (first part), for Riemannian metrics on open subsets of `ℝⁿ`: every smooth
Riemannian metric `g` (smooth entries, positive definite) admits a smooth totally symmetric
`(0,3)`-tensor `T` such that
`(g, ∇, ∇*)` is dually flat, i.e. both `∇ = ∇^{LC} - ½ g⁻¹T` and its dual `∇* = ∇^{LC} + ½ g⁻¹T`
have vanishing curvature. -/
@[expose] def everyMetricAdmitsDuallyFlatStructure : Prop :=
  ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U) → (∀ x ∈ U, (g x).PosDef) →
      ∃ T : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ,
        (∀ i j k, ContDiffOn ℝ ∞ (fun y => T y i j k) U) ∧
        (∀ x i j k, T x i j k = T x j i k ∧ T x i j k = T x i k j) ∧
        ∀ x ∈ U, ∀ l k i j, curvature (shiftedConnection (-1) g T) x l k i j = 0 ∧
          curvature (shiftedConnection 1 g T) x l k i j = 0

noncomputable section

private def coord (i : Fin 4) : Fin 4 := if i < 2 then 1 else 3

private def metric (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + Matrix.vecMulVec (x ∘ coord) (x ∘ coord)

private lemma metric_posDef (x : Fin 4 → ℝ) : (metric x).PosDef := by
  apply Matrix.PosDef.one.add_posSemidef
  simpa using Matrix.posSemidef_vecMulVec_self_star (x ∘ coord)

private lemma metric_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x => metric x i j) := by
  exact contDiff_const.add ((contDiff_apply ℝ _ (coord i)).mul (contDiff_apply ℝ _ (coord j)))

private lemma metric_zero : metric 0 = 1 := by
  ext i j
  simp [metric, Matrix.vecMulVec]

open scoped Matrix.Norms.Operator in
private lemma differentiable_inv_entry (i j : Fin 4) :
    DifferentiableAt ℝ (fun x => (metric x)⁻¹ i j) 0 := by
  have h : DifferentiableAt ℝ metric 0 := by
    have he : DifferentiableAt ℝ (fun x i j => metric x i j) 0 :=
      differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b =>
        (metric_smooth a b).differentiable (by simp) 0
    exact (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.differentiableAt.comp 0 he
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiableAt.comp 0
    (h.inverse (by rw [metric_zero]; exact isUnit_one))

-- The first partials of the metric are linear functions of the base point.
private def dMetric (i j k : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (Pi.single i 1 : Fin 4 → ℝ) (coord k) • ContinuousLinearMap.proj (coord j) +
  (Pi.single i 1 : Fin 4 → ℝ) (coord j) • ContinuousLinearMap.proj (coord k)

private lemma partial_metric (i j k : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv i (fun y => metric y j k) x = dMetric i j k x := by
  change fderiv ℝ (fun y : Fin 4 → ℝ => (1 : Matrix (Fin 4) (Fin 4) ℝ) j k +
    y (coord j) * y (coord k)) x (Pi.single i 1) = _
  rw [fderiv_const_add, fderiv_fun_mul (differentiableAt_apply _ _) (differentiableAt_apply _ _),
    (hasFDerivAt_apply ..).fderiv, (hasFDerivAt_apply ..).fderiv]
  simp [dMetric, mul_comm]

-- Twice the Christoffel symbols with the upper index lowered.
private def lower (i j k : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  dMetric i j k + dMetric j i k - dMetric k i j

private lemma christoffel_zero (l j k : Fin 4) : christoffel metric 0 l j k = 0 := by
  simp [christoffel, partial_metric]

-- The derivative of the inverse metric drops out since the lowered symbols vanish at zero.
private lemma hasFDerivAt_christoffel (l j k : Fin 4) :
    HasFDerivAt (fun y => christoffel metric y l j k) ((1 / 2 : ℝ) • lower j k l) 0 := by
  have h (m : Fin 4) : HasFDerivAt (fun x => (metric x)⁻¹ l m * lower j k m x)
      ((1 : Matrix (Fin 4) (Fin 4) ℝ) l m • lower j k m) 0 := by
    simpa [metric_zero] using
      (differentiable_inv_entry l m).hasFDerivAt.fun_mul (lower j k m).hasFDerivAt
  simp_rw [christoffel, partial_metric]
  simpa [Matrix.one_apply, ite_smul, lower] using
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun m _ => h m)).const_mul (1 / 2 : ℝ)

-- Negative curvature matrices at the origin, written entirely in terms of the linear forms.
private def obstruction (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun l k => (lower i k l (Pi.single j 1) - lower j k l (Pi.single i 1)) / 2

private lemma commutators_of_flat (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ i j k, DifferentiableAt ℝ (fun y => T y i j k) 0)
    (flat : ∀ l k i j, curvature (shiftedConnection (-1) metric T) 0 l k i j = 0 ∧
      curvature (shiftedConnection 1 metric T) 0 l k i j = 0) :
    ∃ A : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ, ∀ i j, ⁅A i, A j⁆ = obstruction i j := by
  let B (l i k : Fin 4) (x : Fin 4 → ℝ) := ∑ m, (metric x)⁻¹ l m * T x i k m
  have hB (l i k : Fin 4) : DifferentiableAt ℝ (B l i k) 0 :=
    .fun_sum fun m _ => (differentiable_inv_entry l m).fun_mul (hT i k m)
  let A (i : Fin 4) := Matrix.of fun l k => (1 / 2 : ℝ) * B l i k 0
  have val (s : ℝ) (l j k : Fin 4) : shiftedConnection s metric T 0 l j k = s * A j l k := by
    rw [shiftedConnection, christoffel_zero, zero_add, div_eq_mul_one_div, mul_assoc]
    rfl
  have deriv (s : ℝ) (l j k i : Fin 4) :
      partialDeriv i (fun x => shiftedConnection s metric T x l j k) 0 =
        1 / 2 * lower j k l (Pi.single i 1) + s / 2 * partialDeriv i (B l j k) 0 := by
    exact congrArg (fun f : (Fin 4 → ℝ) →L[ℝ] ℝ => f (Pi.single i 1))
      ((hasFDerivAt_christoffel l j k).fun_add ((hB l j k).hasFDerivAt.const_mul (s / 2))).fderiv
  refine ⟨A, fun i j => ?_⟩
  ext l k
  obtain ⟨hm, hp⟩ := flat l k i j
  simp only [curvature, deriv, val, one_mul, neg_one_mul, neg_mul_neg, Finset.sum_sub_distrib]
    at hm hp
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, obstruction, Matrix.of_apply]
  simp only [mul_comm] at hm hp ⊢
  linarith only [hm, hp]

-- Move the outer bracket across the trace pairing, then apply Jacobi.
private lemma trace_commutators {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    (⁅A, B⁆ * ⁅C, D⁆).trace + (⁅A, C⁆ * ⁅D, B⁆).trace + (⁅A, D⁆ * ⁅B, C⁆).trace = 0 := by
  have move (X Y : Matrix (Fin n) (Fin n) ℝ) : (⁅A, X⁆ * Y).trace = (A * ⁅X, Y⁆).trace := by
    rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      ← Matrix.trace_mul_cycle A Y X, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [move, move, move, ← Matrix.trace_add, ← Matrix.trace_add, ← mul_add, ← mul_add,
    @lie_jacobi _ LieRing.ofAssociativeRing B C D, mul_zero, Matrix.trace_zero]

private lemma obstruction_trace :
    (obstruction 0 1 * obstruction 2 3).trace + (obstruction 0 2 * obstruction 3 1).trace +
      (obstruction 0 3 * obstruction 1 2).trace = -5 / 2 := by
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    obstruction, lower, dMetric, Pi.single_apply, coord]

end

/-- The answer to Amari's question about existence is negative. For some $n \in \mathbb{N}$,
there are an open set $U \subseteq \mathbb{R}^n$ and a real $n \times n$ matrix field $g$ on
$\mathbb{R}^n$ with smooth entries on $U$ and positive definite at every point of $U$, for which
no array $T = (T_{ijk})$ of real functions on $\mathbb{R}^n$ satisfies all three conditions:

- Each $T_{ijk}$ is smooth on $U$.
- At every point of $\mathbb{R}^n$, $T_{ijk} = T_{jik} = T_{ikj}$ for all indices.
- For both signs, the connection with coefficients
  $\Gamma^k_{ij} \pm \tfrac12 \sum_l g^{kl} T_{ijl}$ has zero curvature throughout $U$.

Here $\Gamma^k_{ij}$ are the Levi-Civita symbols of $g$ and $g^{kl}$ are the entries of $g^{-1}$.

Sources:
- Problem provenance: [UnsolvedMath Contributors, *UnsolvedMath: A Curated Collection of Open
  Mathematics Problems* (ulamai/UnsolvedMath v1.8.0, CC BY 4.0, record UM-06000003, AMR-059-0003)
  (not read; unverified)][unsolvedMath180]. Original attribution for this record: S. Amari
  in H. Furuhata, H. Matsuzoe and H. Urakawa, *Open problems in affine differential geometry and
  related topics*, Interdiscip. Inform. Sci. 4 (1998), no. 2 (item 1(c)) (not read; unverified).
- [S. Amari and J. Armstrong, *Curvature of Hessian manifolds*, Differential Geom. Appl. 33
  (2014), 1–12 (§1 Problem 1 and §2 Theorem 1)
  (not read; unverified)][amariArmstrong2014curvature]. -/
public theorem everyMetricAdmitsDuallyFlatStructure_refuted :
    ¬ everyMetricAdmitsDuallyFlatStructure := by
  intro h
  obtain ⟨T, hT, _, flat⟩ := h 4 Set.univ metric isOpen_univ
    (fun i j => (metric_smooth i j).contDiffOn) (fun x _ => metric_posDef x)
  obtain ⟨A, hA⟩ := commutators_of_flat T
    (fun i j k => (contDiffOn_univ.mp (hT i j k)).differentiable (by simp) 0)
    (flat 0 (Set.mem_univ _))
  have hz := trace_commutators (A 0) (A 1) (A 2) (A 3)
  simp only [hA, obstruction_trace] at hz
  norm_num at hz

end MathlibExt.Geometry.DuallyFlatStructureAMR59Problem0003Wanted
