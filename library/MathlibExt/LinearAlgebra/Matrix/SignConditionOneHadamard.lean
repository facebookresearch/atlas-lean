/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SignConditionNumber
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # When the minimum condition number of sign matrices is one -/

namespace Matrix.SignConditionNumber

-- Scalar Gram matrices are exactly those whose squared singular values are all that scalar.
private theorem gram_eq_scalar_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Aᴴ * A = c • 1 ↔ ∀ i : Fin n, (toEuclideanLin A).singularValues i ^ 2 = c := by
  let T := toEuclideanLin A
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  have hact (i : Fin n) : (T.adjoint ∘ₗ T) (b i) = T.singularValues i ^ 2 • b i := by
    rw [T.sq_singularValues_fin hd i]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hd i
  have hg : toEuclideanLin (Aᴴ * A) = T.adjoint ∘ₗ T := by
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← (toEuclideanLin (𝕜 := ℝ)).injective.eq_iff, hg, map_smul, Matrix.toLpLin_one]
  constructor
  · intro h i
    apply smul_left_injective ℝ (b.toBasis.ne_zero i)
    change T.singularValues i ^ 2 • b i = c • b i
    exact (hact i).symm.trans (LinearMap.congr_fun h (b i))
  · intro h
    apply b.toBasis.ext
    intro i
    change (T.adjoint ∘ₗ T) (b i) = c • b i
    rw [hact, h i]

private theorem gram_diag {n : ℕ} (A : SignMatrix n) (j : Fin n) :
    (A.realizeᴴ * A.realize) j j = (n : ℝ) := by
  have h (i : Fin n) : A.realize i j * A.realize i j = 1 := by
    rcases A.realize_entries i j with he | he <;> simp [he]
  simp [Matrix.mul_apply, h]

private theorem condition_one_iff {n : ℕ} (hn : 0 < n) (A : SignMatrix n) :
    conditionNumber A.realize = 1 ↔ A.realize.IsHadamard := by
  let T := toEuclideanLin A.realize
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro he
    have hmin : T.singularValues (n - 1) ≠ 0 := by
      intro hz
      rw [conditionNumber_eq_top_of_smallest_eq_zero _ hz] at he
      exact ENNReal.top_ne_one he
    rw [conditionNumber_eq_ratio_of_smallest_ne_zero _ hmin, ENNReal.ofReal_eq_one] at he
    have hends : T.singularValues 0 = T.singularValues (n - 1) := (div_eq_one_iff_eq hmin).mp he
    have hc (i : Fin n) : T.singularValues i = T.singularValues 0 := by
      apply le_antisymm (T.singularValues_antitone (Nat.zero_le _))
      rw [hends]
      exact T.singularValues_antitone (by omega : i.val ≤ n - 1)
    have hG := (gram_eq_scalar_iff A.realize (T.singularValues 0 ^ 2)).mpr
      (fun i => congrArg (· ^ 2) (hc i))
    have hscalar : T.singularValues 0 ^ 2 = (n : ℝ) := by
      have hv := congrArg (fun G : Matrix (Fin n) (Fin n) ℝ => G i₀ i₀) hG
      calc
        T.singularValues 0 ^ 2 = (A.realizeᴴ * A.realize) i₀ i₀ := by simpa using hv.symm
        _ = n := gram_diag A i₀
    rw [hscalar] at hG
    apply isHadamard_conjTranspose_iff.mp
    apply IsHadamard.of_mul_conjTranspose
    · intro i j
      exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (by simpa using A.realize_entries j i)
    · simpa using hG
    · exact IsRegular.of_ne_zero (by simpa using hn'.ne')
  · intro hH
    have hs := (gram_eq_scalar_iff A.realize (n : ℝ)).mp (by simpa using hH.conjTranspose_mul)
    have hlo : T.singularValues (n - 1) ^ 2 = (n : ℝ) := hs i₁
    have hhi : T.singularValues 0 ^ 2 = (n : ℝ) := hs i₀
    have hmin : T.singularValues (n - 1) ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide)] at hlo
      linarith
    have he := (sq_eq_sq₀ (T.singularValues_nonneg 0) (T.singularValues_nonneg (n - 1))).mp
      (hhi.trans hlo.symm)
    rw [conditionNumber_eq_ratio_of_smallest_ne_zero _ hmin]
    change ENNReal.ofReal (T.singularValues 0 / T.singularValues (n - 1)) = 1
    simp [he, hmin]

/-- **The minimum sign-matrix condition number is one exactly in Hadamard orders.**
For every positive integer $n$, the least spectral condition number among real $n\times n$
sign matrices equals $1$ if and only if a real Hadamard matrix of order $n$ exists.

Source: B. Alexeev, J. Jasper and D. G. Mixon, *Asymptotically optimal approximate Hadamard
matrices*, [arXiv:2511.14653v2](https://arxiv.org/pdf/2511.14653v2), §1, p. 1, immediately
after the definition of the minimum condition number. -/
public theorem minimumConditionNumber_eq_one_iff_exists_isHadamard (n : ℕ) (hn : 0 < n) :
    minimumConditionNumber ⟨n, hn⟩ = 1 ↔ ∃ A : SignMatrix n, Matrix.IsHadamard A.realize := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := minimumConditionNumber_attained ⟨n, hn⟩
    exact ⟨A, (condition_one_iff hn A).mp (hA.symm.trans h)⟩
  · rintro ⟨A, hA⟩
    apply le_antisymm _ (one_le_minimumConditionNumber _)
    calc
      minimumConditionNumber ⟨n, hn⟩ ≤ conditionNumber A.realize :=
        Finset.inf'_le _ (Finset.mem_univ A)
      _ = 1 := (condition_one_iff hn A).mpr hA

end Matrix.SignConditionNumber
