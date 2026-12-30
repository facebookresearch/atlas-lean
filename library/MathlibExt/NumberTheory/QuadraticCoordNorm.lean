/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare

/-! # The norm in the basis `1, θ` of a quadratic number field -/

namespace MetaMathlibExt
open Matrix
open scoped Matrix

public lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (m : ℤ) (hm : ¬IsSquare m) (θ : K) (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+b*θ) = a^2-m*b^2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    by_cases hs : s=0
    · subst s; simpa using h
    · exfalso; have hs' : (s:K)≠0 := by exact_mod_cast hs
      have he : θ=(((-r/s:ℚ):K)) := by
        push_cast; apply (eq_div_iff hs').mpr; linear_combination h
      have hh : (-r/s)^2=(m:ℚ) := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      exact hm (Rat.isSquare_intCast_iff.mp ⟨_,by simpa [sq] using hh.symm⟩)
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),θ] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,m*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*θ)*1=(a:K)*1+(b:K)*θ; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hθ
  have hM : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hM,det_fin_two]; dsimp [M]; ring

end MetaMathlibExt
