/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.HankelMoment

namespace Matrix

-- Only the moments used by the matrix need to be integers.
example : ∃ z : ℤ, (z : ℚ) = (hankelFin 2 (fun k ↦ if k < 3 then (k : ℚ) else 1 / 2)).det := by
  apply exists_intCast_eq_det_hankelFin
  intro k hk
  exact ⟨k, by simp [show k < 3 by omega]⟩

-- At size zero the determinant is the empty product, independent of every moment.
example {R : Type*} [CommRing R] (s : ℕ → R) : (hankelFin 0 s).det = 1 := det_fin_zero

-- Even a strictly positive single mass cannot make the two by two determinant positive.
example (w x : ℝ) : (hankelFin 2 (fun k ↦ w * x ^ k)).det = 0 := by
  simp [det_fin_two, hankelFin]
  ring

-- A zero-weight extra node, even at a repeated value, does not spoil strict positivity.
example {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : Function.Injective (x ∘ Fin.castSucc)) :
    0 < (hankelFin n (fun k ↦ ∑ t, (if t = Fin.last n then 0 else 1) * x t ^ k)).det := by
  refine (posDef_hankelFin_of_distinct_nodes x _ ?_ Fin.castSucc hx ?_).det_pos
  · intro t
    split <;> norm_num
  · intro i
    simp

-- Nonnegative weights need neither distinctness nor a nonempty index type.
example {ι : Type*} [Fintype ι] (n : ℕ) (x w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ (hankelFin n (fun k ↦ ∑ i, w i * x i ^ k)).det :=
  (posSemidef_hankelFin_sum_mul_pow n x w hw).det_nonneg

#print axioms exists_intCast_eq_det_hankelFin
#print axioms hankelFin_eq_gram_of_sum_mul_pow
#print axioms posSemidef_hankelFin_sum_mul_pow
#print axioms posDef_hankelFin_of_distinct_nodes

end Matrix
