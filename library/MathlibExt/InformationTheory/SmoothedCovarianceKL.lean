/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.InformationTheory.VectorGaussianKernelKL
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Relative entropy after adding identity Gaussian noise
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ENNReal MatrixOrder

namespace InformationTheory

open MathlibExt.InformationTheory.VectorGaussianKernelKL

-- First work with arbitrary square factors. In particular there is no need
-- to diagonalize the two covariance matrices in a common basis.
private lemma noisy_gram_kl {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) :
    klDiv (multivariateGaussian 0 (1 + A * Aᵀ))
        (multivariateGaussian 0 (1 + B * Bᵀ)) ≤
      ENNReal.ofReal ((∑ i, ∑ j, (A i j - B i j) ^ 2) / 2) := by
  classical
  let γ : Measure (EuclideanSpace ℝ ι) :=
    multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  let F (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    toEuclideanLin M p.1 + p.2
  have hF (M : Matrix ι ι ℝ) : Measurable (F M) :=
    ((MetaMathlibExt.continuous_toEuclideanLin M).measurable.comp measurable_fst).add
      measurable_snd
  have ind : IndepFun Prod.fst Prod.snd (γ.prod γ) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have marginal (M : Matrix ι ι ℝ) :
      (γ.prod γ).map (F M) = multivariateGaussian 0 (1 + M * Mᵀ) := by
    have h := MetaMathlibExt.map_linear_add_of_indepFun
      (P := γ.prod γ) (x := Prod.fst) (w := Prod.snd)
      (m := (0 : EuclideanSpace ℝ ι)) (c := (0 : EuclideanSpace ℝ ι))
      (S := (1 : Matrix ι ι ℝ)) (Q := (1 : Matrix ι ι ℝ))
      measurable_fst measurable_snd ind Matrix.PosSemidef.one Matrix.PosSemidef.one
      (by change (γ.prod γ).map Prod.fst = γ; simp)
      (by change (γ.prod γ).map Prod.snd = γ; simp) M
    simpa only [F, map_zero, zero_add, Matrix.mul_one, add_comm (M * Mᵀ) 1] using h
  let H := A - B
  let L := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (p.1, F H p)
  let J := γ ⊗ₘ MetaMathlibExt.noiseKernel (toEuclideanLin H)
    (MetaMathlibExt.continuous_toEuclideanLin H).measurable γ
  have hL : Measurable L := measurable_fst.prodMk (hF H)
  have joint : J = (γ.prod γ).map L :=
    compProd_noiseKernel_eq_map (toEuclideanLin H)
      (MetaMathlibExt.continuous_toEuclideanLin H).measurable γ γ
  have compose : F B ∘ L = F A := by
    funext p
    have hsub : toEuclideanLin H p.1 = toEuclideanLin A p.1 - toEuclideanLin B p.1 := by
      ext i
      change (((A - B) *ᵥ ofLp p.1) i) =
        (A *ᵥ ofLp p.1) i - (B *ᵥ ofLp p.1) i
      rw [Matrix.sub_mulVec]
      rfl
    change toEuclideanLin B p.1 + (toEuclideanLin H p.1 + p.2) =
      toEuclideanLin A p.1 + p.2
    rw [hsub]
    abel
  have pushed : J.map (F B) = multivariateGaussian 0 (1 + A * Aᵀ) := by
    rw [joint, Measure.map_map (hF B) hL, compose, marginal]
  have trH : (H * Hᵀ).trace = ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
    simp [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
  have cost : klDiv J (γ.prod γ) =
      ENNReal.ofReal ((∑ i, ∑ j, (A i j - B i j) ^ 2) / 2) := by
    dsimp only [J, γ]
    rw [klDiv_compProd_noiseKernel H 0 1 1 Matrix.PosDef.one Matrix.PosDef.one
      _ IsGaussian.memLp_two_id,
      gaussianKernelKLReal_gaussianInput H 0 1 1 0 1 Matrix.PosSemidef.one]
    simp [trH, Matrix.trace_one]
  calc
    _ = klDiv (J.map (F B)) ((γ.prod γ).map (F B)) := by rw [pushed, marginal]
    _ ≤ klDiv J (γ.prod γ) := klDiv_map_le _ _ (hF B)
    _ = _ := cost

/-- **Gaussian smoothing bounds covariance KL by squared root-factor distance.**

For positive semidefinite real matrices $S,T$ on a finite coordinate set, the
KL divergence in nats from $N(0,I+S)$ to $N(0,I+T)$ is at most one half of
the sum of the squared entrywise differences of their positive square roots.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.16(c), (VI.23), p. 668, asks to prove the bound for
positive semidefinite covariance perturbations. The proof here uses a shared latent Gaussian
and data processing rather than a common eigenbasis.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem smoothed_covariance_kl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) (hS : S.PosSemidef) (hT : T.PosSemidef) :
    klDiv (multivariateGaussian 0 (1 + S)) (multivariateGaussian 0 (1 + T)) ≤
      ENNReal.ofReal
        ((∑ i, ∑ j, (CFC.sqrt S i j - CFC.sqrt T i j) ^ 2) / 2) := by
  classical
  rcases isEmpty_or_nonempty ι with he | hn
  · let _ : IsEmpty ι := he
    have e : S = T := Subsingleton.elim _ _
    subst T
    rw [klDiv_self]; exact zero_le
  · let _ : Nonempty ι := hn
    have gram (U : Matrix ι ι ℝ) (hU : U.PosSemidef) :
        CFC.sqrt U * (CFC.sqrt U)ᵀ = U := by
      have ht : (CFC.sqrt U)ᵀ = CFC.sqrt U :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg U)).isHermitian.isSymm
      rw [ht]
      exact CFC.sqrt_mul_sqrt_self U (ha := hU.nonneg)
    simpa only [gram S hS, gram T hT] using noisy_gram_kl (CFC.sqrt S) (CFC.sqrt T)

end InformationTheory
