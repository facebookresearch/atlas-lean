/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GramContraction

open Matrix
open scoped ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Matrix.GramContraction

-- Even when the two inputs coincide, norm domination suffices if the outputs respect that relation.
example {K E F : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
    [NormedAddCommGroup F] [InnerProductSpace K F] (x : E) (y : F) (h : ‖y‖ ≤ ‖x‖) :
    ∃ T : E →L[K] F, ‖T‖ ≤ 1 ∧ T x = y := by
  let u : Fin 2 → E := fun _ ↦ x
  let v : Fin 2 → F := fun _ ↦ y
  have hd : (gram K u - gram K v).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_gram K u).sub (isHermitian_gram K v))
    intro c
    simp only [sub_mulVec, dotProduct_sub, star_dotProduct_gram_mulVec, u, v, ← Finset.sum_smul,
      inner_self_eq_norm_sq_to_K, sub_nonneg, ← RCLike.ofReal_pow, RCLike.ofReal_le_ofReal,
      norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h (norm_nonneg (∑ i, c i))) 2
  obtain ⟨T, hT, hTv⟩ := (posSemidef_gram_sub_gram_iff_exists_contraction u v).mp hd
  exact ⟨T, hT, hTv 0⟩

-- Individual norms are equal, but conjugating the second vector violates a complex-linear relation.
example : ¬ (gram ℂ (![1, Complex.I] : Fin 2 → ℂ) - gram ℂ ![1, -Complex.I]).PosSemidef := by
  intro hd
  obtain ⟨T, _, hT⟩ := (posSemidef_gram_sub_gram_iff_exists_contraction _ _).mp hd
  have h1 : T 1 = 1 := hT 0
  have hI : T Complex.I = -Complex.I := hT 1
  have hlin := T.map_smul Complex.I 1
  simp only [smul_eq_mul, mul_one, h1] at hlin
  have heq : Complex.I = -Complex.I := hlin.symm.trans hI
  have := congrArg Complex.im heq
  norm_num at this

end MathlibExtTest.LinearAlgebra.Matrix.GramContraction
