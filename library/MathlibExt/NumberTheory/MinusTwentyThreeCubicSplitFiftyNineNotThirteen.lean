/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Defs
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum.IsSquare

/-! # Cubic splitting and quadratic norms at 13 and 59 -/

namespace MetaMathlibExt
open Ideal NumberField Matrix
open scoped NumberField nonZeroDivisors Matrix

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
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

/-- **A discriminant-minus-23 cubic and the quadratic norm distinguish 13 from 59.**
The polynomial $X^3-X+1$ is irreducible over $\mathbb Z/13$, and over $\mathbb Z/59$ it equals
$(X+4)(X+13)(X-17)$. Let $K$ be a number field of degree two over $\mathbb Q$ and let
$\theta\in K$ satisfy $\theta^2=-23$. Then no element of the ring of integers of $K$ has norm
13 over $\mathbb Z$, and $6+\theta$ lies in the ring of integers and has norm 59.

Source: F. Lemmermeyer, *Algebraic Number Theory*, lecture notes, edition of 14 December 2006,
§4.2, worked example immediately before Proposition 4.4, p. 52 (not read; unverified), for the
two cubic computations and the element of norm 59. The absence of an element of norm 13 is
deduced here. -/
public theorem minus_twenty_three_cubic_split_fifty_nine_not_thirteen
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (hθ : θ ^ 2 = -23) :
    Irreducible ((Polynomial.X : Polynomial (ZMod 13)) ^ 3 - Polynomial.X + 1) ∧
      ((Polynomial.X : Polynomial (ZMod 59)) ^ 3 - Polynomial.X + 1 =
        (Polynomial.X + 4) * (Polynomial.X + 13) * (Polynomial.X - 17)) ∧
      (∀ z : 𝓞 K, Algebra.norm ℤ z ≠ 13) ∧
      ∃ z : 𝓞 K, (z : K) = 6 + θ ∧ Algebra.norm ℤ z = 59 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have sf : Squarefree (-23:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have ht : θ^2=((-23:ℤ):K) := by simpa using hθ
  have coord (x : K) : x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x=a+b*((1+θ)/2) := by
    simpa using mem_integralClosure_iff_of_sq_eq hK ht sf (by decide) x
  have nr := coord_norm hK (-23) (by norm_num) θ ht
  refine ⟨?_,?_,?_,?_⟩
  · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have E : ((Polynomial.X : Polynomial (ZMod 13))^3-Polynomial.X+1).natDegree=3 := by
        compute_degree; decide
      rw [E]; decide
    · intro x; simp only [Polynomial.IsRoot,Polynomial.eval_add,Polynomial.eval_sub,
        Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
      exact (show ∀ x : ZMod 13, x^3-x+1≠0 by decide +kernel) x
  · have H : (Polynomial.X + 4) * (Polynomial.X + 13) * (Polynomial.X - 17) =
        (Polynomial.X : Polynomial (ZMod 59))^3-237*Polynomial.X-884 := by ring
    rw [H]; have a : (237:Polynomial (ZMod 59))=1 := by
      exact congrArg Polynomial.C (by decide +kernel : (237:ZMod 59)=1)
    have b : (884:Polynomial (ZMod 59))= -1 := by
      have E := congrArg (Polynomial.C (R := ZMod 59)) (by decide +kernel : (884:ZMod 59)= -1)
      rw [map_neg,map_one] at E; exact E
    rw [a,b]; ring
  · intro z N; obtain ⟨a,b,h⟩ := (coord _).mp z.property
    have H : 4*Algebra.norm ℤ z=(2*a+b)^2+23*b^2 := by
      apply Int.cast_injective (α:=ℚ); push_cast; rw [Algebra.coe_norm_int]
      change (z:K)=_ at h; rw [h]
      rw [show (a:K)+b*((1+θ)/2)=((a+(b:ℚ)/2:ℚ):K)+((b/2:ℚ):K)*θ by push_cast; ring,nr]
      norm_num; ring
    rw [N] at H
    have L : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> by_contra! H' <;> nlinarith [sq_nonneg (2*a+b)]
    obtain ⟨L,U⟩ := L
    interval_cases b <;> norm_num at H <;>
      first | exact (by norm_num : ¬ IsSquare (29:ℤ)) ⟨2*a+1,by nlinarith only [H]⟩
            | exact (by norm_num : ¬ IsSquare (29:ℤ)) ⟨2*a-1,by nlinarith only [H]⟩
            | exact (by norm_num : ¬ IsSquare (13:ℤ)) ⟨a,by nlinarith only [H]⟩
  · let z : 𝓞 K := ⟨6+θ,(coord _).mpr ⟨5,2,by push_cast; ring⟩⟩
    refine ⟨z,rfl,?_⟩; apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (6+θ)=59; have H := nr 6 1; norm_num at H; exact H

end MetaMathlibExt
