/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.SchmidtExpansionRecognition

namespace MathlibExtTest.Analysis.InnerProductSpace.SchmidtExpansionRecognition

open Module

-- Twice the identity on a complex plane has two occurrences of 2, not merely an eigenvalue 4
-- for its Gram operator. The expansion below does not assume the singular values are known.
example : let E := EuclideanSpace ℂ (Fin 2)
    let T : End ℂ E := (2 : ℂ) • LinearMap.id
    (Finset.univ.filter fun j : Fin (finrank ℂ E) ↦ T.singularValues j = 2).card = 2 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let T : End ℂ E := (2 : ℂ) • LinearMap.id
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hT (v : E) : T v = ∑ i, ((2 : ℂ) * inner ℂ (b i) v) • b i := by
    change (2 : ℂ) • v = _
    simp only [← smul_smul, ← Finset.smul_sum, b.sum_repr']
  have hm := T.hasEigenvector_and_card_singularValues_of_schmidt_expansion
    (s := fun _ : Fin 2 ↦ 2) (by norm_num) b.orthonormal b.orthonormal hT
  simpa using (hm.2 2 (by norm_num)).symm

-- A one-term rectangular expansion produces a Gram eigenvector in the domain, even though the
-- corresponding orthonormal family need not span either space.
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (v : E) (w : F) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hT : ∀ x, T x = (3 * inner ℝ v x) • w) :
    End.HasEigenvector (T.adjoint ∘ₗ T) (9 : ℝ) v := by
  have he : Orthonormal ℝ (fun _ : Unit ↦ v) := orthonormal_subsingleton_iff.mpr fun _ ↦ hv
  have hf : Orthonormal ℝ (fun _ : Unit ↦ w) := orthonormal_subsingleton_iff.mpr fun _ ↦ hw
  have h := T.hasEigenvector_and_card_singularValues_of_schmidt_expansion
    (s := fun _ : Unit ↦ 3) (by norm_num) he hf (by simpa using hT)
  convert h.1 () using 1
  norm_num

end MathlibExtTest.Analysis.InnerProductSpace.SchmidtExpansionRecognition
