/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Primary and auxiliary Gaussian bilinear min-max problems

`gaussianBilinearMinMaxValues` gives the two optimal-value functions. The fields used to compare
these problems are centered Gaussian fields, with their second moments and covariance difference
specified in `gaussianBilinearMinMax_covariance`.
-/

@[expose] public section

open Matrix MeasureTheory WithLp
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- The primary and auxiliary min-max value functions for sets `sW ⊆ ℝⁿ`, `sU ⊆ ℝᵐ` and
continuous `ψ : sW × sU → ℝ`. At a matrix `G`, the primary objective is
$u^\top G w + \psi(w,u)$. At vectors `g`, `h`, the auxiliary objective is
$\|w\|_2\langle g,u\rangle + \|u\|_2\langle h,w\rangle + \psi(w,u)$.
Both take the supremum over `sU` first, then the infimum over `sW`. The extrema are attained
when both sets are nonempty and compact. For other sets the functions use the real infimum and
supremum conventions: an empty or unbounded extremum in the relevant direction is set to zero.
The functions take deterministic inputs; the Gaussian laws of the matrix or vectors are not
needed to define the values.

Source: [C. Thrampoulidis, S. Oymak, and B. Hassibi, *Regularized Linear Regression: A Precise
Analysis of the Estimation Error* (§§2–3)][thrampoulidis2015regularized] (not read; unverified). -/
noncomputable def gaussianBilinearMinMaxValues {m n : ℕ}
    (sW : Set (EuclideanSpace ℝ (Fin n))) (sU : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : C(sW × sU, ℝ)) :
    (Matrix (Fin m) (Fin n) ℝ → ℝ) ×
      (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) :=
  (fun G ↦ ⨅ w : sW, ⨆ u : sU, u.1.ofLp ⬝ᵥ (G *ᵥ w.1.ofLp) + ψ (w, u),
   fun g h ↦ ⨅ w : sW, ⨆ u : sU, ‖w.1‖ * ⟪g, u.1⟫ + ‖u.1‖ * ⟪h, w.1⟫ + ψ (w, u))

private lemma stdGaussian_inner_moment {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) :
    ∫ z, ⟪a, z⟫ * ⟪b, z⟫ ∂stdGaussian _ = ⟪a, b⟫ := by
  calc
    _ = covarianceBilin (stdGaussian _) a b := by
      symm
      simpa only [id_eq, integral_id_stdGaussian, sub_zero] using
        covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ ι)) IsGaussian.memLp_two_id a b
    _ = _ := by rw [covarianceBilin_stdGaussian, innerSL_apply_apply]

private lemma stdGaussian_inner_process {ι T : Type*} [Fintype ι]
    (a : T → EuclideanSpace ℝ ι) :
    IsGaussianProcess (fun t z ↦ ⟪a t, z⟫) (stdGaussian _) := by
  constructor
  intro I
  let L := ContinuousLinearMap.pi (fun i : I ↦ innerSL ℝ (a i))
  exact IsGaussian.hasGaussianLaw_id.map L

-- The field coordinates are independent standard normals under the two joint laws.
lemma gaussianBilinearMinMax_covariance {m n : ℕ} :
    let μX := stdGaussian (EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Unit))
    let μY := stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin n))
    let X := fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
        (z : EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Unit)) ↦
      p.2.ofLp ⬝ᵥ (Matrix.of (fun i j ↦ z (.inl (i, j))) *ᵥ p.1.ofLp) +
        z (.inr ()) * ‖p.1‖ * ‖p.2‖
    let Y := fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
        (z : EuclideanSpace ℝ (Fin m ⊕ Fin n)) ↦
      ‖p.1‖ * ⟪toLp 2 (fun i ↦ z (.inl i)), p.2⟫ + ‖p.2‖ * ⟪toLp 2 (fun j ↦ z (.inr j)), p.1⟫
    IsGaussianProcess X μX ∧ IsGaussianProcess Y μY ∧
      ∀ p q,
        let d := (‖p.1‖ * ‖q.1‖ - ⟪p.1, q.1⟫) * (‖p.2‖ * ‖q.2‖ - ⟪p.2, q.2⟫)
        (∫ z, X p z ∂μX) = 0 ∧ (∫ z, Y p z ∂μY) = 0 ∧
        (∫ z, X p z ^ 2 ∂μX) = 2 * ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ∧
        (∫ z, Y p z ^ 2 ∂μY) = 2 * ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ∧
        (∫ z, X p z * X q z ∂μX) - (∫ z, Y p z * Y q z ∂μY) = d ∧
        0 ≤ d ∧ ((p.1 = q.1 ∨ p.2 = q.2) → d = 0) := by
  classical
  intro μX μY X Y
  let a (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    toLp 2 (Sum.elim (fun ij : Fin m × Fin n ↦ p.2 ij.1 * p.1 ij.2)
      (fun _ : Unit ↦ ‖p.1‖ * ‖p.2‖))
  let b (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    toLp 2 (Sum.elim (fun i ↦ ‖p.1‖ * p.2 i) (fun j ↦ ‖p.2‖ * p.1 j))
  have hX : X = fun p z ↦ ⟪a p, z⟫ := by
    funext p z
    simp only [X, a, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hY : Y = fun p z ↦ ⟪b p, z⟫ := by
    funext p z
    simp only [Y, b, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have ha (p q) : ⟪a p, a q⟫ =
      ⟪p.1, q.1⟫ * ⟪p.2, q.2⟫ + (‖p.1‖ * ‖p.2‖) * (‖q.1‖ * ‖q.2‖) := by
    simp only [a, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    congr 1
    · rw [mul_comm, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · exact mul_comm _ _
  have hb (p q) : ⟪b p, b q⟫ =
      (‖p.1‖ * ‖q.1‖) * ⟪p.2, q.2⟫ + (‖p.2‖ * ‖q.2‖) * ⟪p.1, q.1⟫ := by
    simp only [b, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hX, hY]
  refine ⟨stdGaussian_inner_process a, stdGaussian_inner_process b, fun p q ↦ ?_⟩
  refine ⟨integral_strongDual_stdGaussian (innerSL ℝ (a p)),
    integral_strongDual_stdGaussian (innerSL ℝ (b p)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [μX, pow_two, stdGaussian_inner_moment, ha, real_inner_self_eq_norm_sq]
    ring
  · simp only [μY, pow_two, stdGaussian_inner_moment, hb, real_inner_self_eq_norm_sq]
    ring
  · rw [stdGaussian_inner_moment, stdGaussian_inner_moment, ha, hb]
    ring
  · exact mul_nonneg (sub_nonneg.mpr (real_inner_le_norm _ _))
      (sub_nonneg.mpr (real_inner_le_norm _ _))
  · rintro (h | h)
    · rw [h, real_inner_self_eq_norm_sq, pow_two, sub_self, zero_mul]
    · rw [h, real_inner_self_eq_norm_sq, pow_two, sub_self, mul_zero]

end ProbabilityTheory
