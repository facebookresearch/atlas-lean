/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation.Basic
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Distributions.GaussianConditioning

/-!
# Gaussian laws of rotated responses

Rotate the full vectorized model first. Vanishing cross-covariances of the joint Gaussian
then give independence, both between the rows and, after whitening, between all entries.
-/

public section

namespace WantedExt.Biology.MultivariateMixedModelAssociationWanted

open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Kronecker

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {n d : ℕ} {K U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
  {Vg Ve : Matrix (Fin d) (Fin d) ℝ} {Y G E : Ω → Matrix (Fin n) (Fin d) ℝ}
  {μ : Matrix (Fin n) (Fin d) ℝ} {D : Fin n → Matrix (Fin d) (Fin d) ℝ}

private lemma matrix_law {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m C) P) (hC : C.PosSemidef) (M : Matrix κ ι ℝ) :
    HasLaw (fun ω => toEuclideanLin M (X ω))
      (multivariateGaussian (toEuclideanLin M m) (M * C * Mᵀ)) P := by
  refine HasLaw.fun_comp (μ := multivariateGaussian m C) ?_ hX
  exact ⟨(M.toEuclideanLin.continuous_of_finiteDimensional).aemeasurable,
    MetaMathlibExt.map_toEuclideanLin_multivariateGaussian M m hC⟩

lemma rotated_law [IsProbabilityMeasure P] (hK : K.PosSemidef) (hg : Vg.PosSemidef)
    (he : Ve.PosDef) (hG : Measurable (fun ω => vec (G ω)))
    (hE : Measurable (fun ω => vec (E ω)))
    (hGE : IndepFun (fun ω => vec (G ω)) (fun ω => vec (E ω)) P)
    (hGlaw : HasLaw (fun ω => vec (G ω)) (multivariateGaussian 0 (Vg ⊗ₖ K)) P)
    (hElaw : HasLaw (fun ω => vec (E ω))
      (multivariateGaussian 0 (Ve ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hU : Uᵀ * U = 1) (hdec : K = U * diagonal lam * Uᵀ) (μ : Matrix (Fin n) (Fin d) ℝ) :
    let D := blockDiagonal (fun i => rowCov (lam i) Vg Ve)
    D.PosSemidef ∧ HasLaw (fun ω => vec (Uᵀ * (μ + G ω + E ω)))
      (multivariateGaussian (vec (Uᵀ * μ)) D) P := by
  have hg' := hg.kronecker hK
  have he' := he.posSemidef.kronecker (PosSemidef.one (n := Fin n))
  have hsum := MetaMathlibExt.map_linear_add_of_indepFun hG hE hGE hg' he'
    hGlaw.map_eq hElaw.map_eq 1
  have hone (z : EuclideanSpace ℝ (Fin d × Fin n)) : toEuclideanLin 1 z = z := by
    change toLp 2 ((1 : Matrix _ _ ℝ) *ᵥ ofLp z) = z
    rw [one_mulVec]
  simp only [hone, zero_add, Matrix.one_mul, transpose_one, Matrix.mul_one] at hsum
  have hl : HasLaw (fun ω => vec (G ω) + vec (E ω))
      (multivariateGaussian 0 (Vg ⊗ₖ K + Ve ⊗ₖ 1)) P := ⟨(hG.add hE).aemeasurable, hsum⟩
  have ht : HasLaw (vec μ + ·) (multivariateGaussian (vec μ) (Vg ⊗ₖ K + Ve ⊗ₖ 1))
      (multivariateGaussian 0 (Vg ⊗ₖ K + Ve ⊗ₖ 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [MetaMathlibExt.map_add_multivariateGaussian, add_zero]
  have ht' : HasLaw (fun ω => vec (μ + G ω + E ω))
      (multivariateGaussian (vec μ) (Vg ⊗ₖ K + Ve ⊗ₖ 1)) P := by
    simp only [add_assoc]
    exact ht.fun_comp hl
  let T := (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Uᵀ
  have hrot := matrix_law ht' (hg'.add he') T
  have hps := (hg'.add he').mul_mul_conjTranspose_same T
  rw [conjTranspose_eq_transpose_of_trivial] at hps
  unfold T at hrot hps
  rw [rotate_covariance hU hdec] at hps hrot
  have hv (M : Matrix (Fin n) (Fin d) ℝ) : toEuclideanLin T (vec M) = vec (Uᵀ * M) := by
    change toLp 2 (T *ᵥ M.vec) = toLp 2 (Uᵀ * M).vec
    rw [vec_mul_eq_mulVec]
  unfold T at hv
  exact ⟨hps, by simpa only [hv] using hrot⟩

private lemma eval_cov {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m C) P) (hC : C.PosSemidef) (a b : ι) :
    cov[fun ω => X ω a, fun ω => X ω b; P] = C a b := by
  rw [hX.covariance_fun_comp (f := fun x => x a) (g := fun x => x b) (by fun_prop)
    (by fun_prop), covariance_eval_multivariateGaussian hC]

lemma rows_independent (hD : (blockDiagonal D).PosSemidef)
    (hl : HasLaw (fun ω => vec (Y ω)) (multivariateGaussian (vec μ) (blockDiagonal D)) P) :
    iIndepFun (fun i ω => toLp 2 (Y ω i)) P ∧
      ∀ i, HasLaw (fun ω => toLp 2 (Y ω i)) (multivariateGaussian (toLp 2 (μ i)) (D i)) P := by
  constructor
  · let L : EuclideanSpace ℝ (Fin d × Fin n) →ₗ[ℝ] Fin n → Fin d → ℝ :=
      { toFun := fun z i k => z (k, i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
    have hj : HasGaussianLaw (fun ω i k => Y ω i k) P :=
      hl.hasGaussianLaw.map_fun L.toContinuousLinearMap
    have hi := HasGaussianLaw.iIndepFun_of_covariance_eval
      (X := fun i k ω => Y ω i k) hj (fun i j hij k l =>
        (eval_cov hl hD (k, i) (l, j)).trans (blockDiagonal_apply_ne D k l hij))
    exact hi.comp (fun _ => toLp 2) (by fun_prop)
  · intro i
    let M : Matrix (Fin d) (Fin d × Fin n) ℝ :=
      Matrix.of fun k p => if (k, i) = p then 1 else 0
    have hm (z : Matrix (Fin n) (Fin d) ℝ) : toEuclideanLin M (vec z) = toLp 2 (z i) := by
      ext k
      change (M *ᵥ z.vec) k = z i k
      simp [mulVec, dotProduct, M, ite_mul, Matrix.vec]
    have hd : M * blockDiagonal D * Mᵀ = D i := by
      ext k l
      simp [Matrix.mul_apply, M, ite_mul, mul_ite]
    simpa only [hm, hd] using matrix_law hl hD M

lemma entries_independent (hD : (blockDiagonal D).PosSemidef)
    (hl : HasLaw (fun ω => vec (Y ω)) (multivariateGaussian (vec μ) (blockDiagonal D)) P)
    {S : Matrix (Fin d) (Fin d) ℝ} {v : Fin n → Fin d → ℝ}
    (hs : ∀ i, S * D i * Sᵀ = diagonal (v i)) (hv : ∀ i k, 0 < v i k) :
    iIndepFun (fun p : Fin n × Fin d => fun ω => (S *ᵥ Y ω p.1) p.2) P ∧
    ∀ i k, HasLaw (fun ω => (S *ᵥ Y ω i) k)
      (gaussianReal ((S *ᵥ μ i) k) (Real.toNNReal (v i k))) P := by
  let T := blockDiagonal (fun _ : Fin n => S)
  have ht : T * blockDiagonal D * Tᵀ = diagonal (fun p => v p.2 p.1) := by
    unfold T
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    simp only [hs, blockDiagonal_diagonal]
  have hps : (diagonal (fun p : Fin d × Fin n => v p.2 p.1)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun p => (hv p.2 p.1).le
  have hm (z : Matrix (Fin n) (Fin d) ℝ) (k : Fin d) (i : Fin n) :
      toEuclideanLin T (vec z) (k, i) = (S *ᵥ z i) k := by
    change (T *ᵥ z.vec) (k, i) = _
    simp [T, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Matrix.vec, ite_mul]
  have h := matrix_law hl hD T
  rw [ht] at h
  constructor
  · let L : EuclideanSpace ℝ (Fin d × Fin n) →ₗ[ℝ] (Fin n × Fin d → ℝ) :=
      { toFun := fun z p => z p.swap, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    have hj : HasGaussianLaw (fun ω (p : Fin n × Fin d) => toEuclideanLin T (vec (Y ω)) p.swap) P :=
      h.hasGaussianLaw.map_fun L.toContinuousLinearMap
    have hi := HasGaussianLaw.iIndepFun_of_covariance_eq_zero
      (X := fun (p : Fin n × Fin d) ω => toEuclideanLin T (vec (Y ω)) p.swap) hj (fun p q hpq =>
        (eval_cov h hps p.swap q.swap).trans
          (diagonal_apply_ne _ (fun heq => hpq (Prod.swap_injective heq))))
    simpa only [Prod.swap, hm] using hi
  · intro i k
    have hh := (measurePreserving_eval_multivariateGaussian
      (μ := toEuclideanLin T (vec μ)) (i := (k, i)) hps).hasLaw.fun_comp h
    simpa only [hm, diagonal_apply_eq] using hh

end WantedExt.Biology.MultivariateMixedModelAssociationWanted
