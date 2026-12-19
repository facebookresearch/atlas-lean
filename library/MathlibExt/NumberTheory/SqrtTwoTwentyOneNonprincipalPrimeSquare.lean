/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticNormTrace
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum.IsSquare

/-!
# The nonprincipal prime square above five in the field of square root of 221

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/ant06/anth04a.pdf),
  Fall 2006, problem 5, p. 1.
-/

namespace MetaMathlibExt
open Ideal NumberField
open scoped NumberField nonZeroDivisors

private lemma square_ideal {R : Type*} [CommRing R] (t : R) (ht : t ^ 2 = 221) :
    span ({5,1+t} : Set R)^2=span {14-t} := by
  let P : Ideal R := span {5,1+t}
  have ha : (5:R) ∈ P := subset_span (by simp)
  have hb : 1+t ∈ P := subset_span (by simp)
  apply le_antisymm
  · rw [sq,span_pair_mul_span_pair,span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,mem_span_singleton]
    refine ⟨⟨-(14+t),?_⟩,⟨-47-3*t,?_⟩,⟨-47-3*t,?_⟩,⟨-142-10*t,?_⟩⟩
    all_goals first | linear_combination -ht | linear_combination -3*ht | linear_combination -9*ht
  · apply (span_singleton_le_iff_mem _).mpr
    change 14-t ∈ P^2
    have h1 := Ideal.pow_mem_pow ha 2; have h2 := Ideal.pow_mem_pow hb 2
    have h3 : 5*(1+t) ∈ P^2 := by rw [sq]; exact mul_mem_mul ha hb
    have H := (P^2).sub_mem ((P^2).sub_mem ((P^2).mul_mem_left 2 h2)
      ((P^2).mul_mem_left 17 h1)) h3
    convert H using 1; linear_combination -2*ht

/-- **A nonprincipal prime over five whose square is principal in the field of square root of 221.**
In the ring of integers of $K=\mathbb Q(\sqrt{221})$, put $t=\sqrt{221}$ and $P=(5,1+t)$.
This prime ideal has absolute norm five. It is not principal, but $P^2=(14-t)$, so the class
of $P$ has multiplicative order two.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/ant06/anth04a.pdf),
problem 5, p. 1, identifies the prime above five, its nonprincipality and its principal square. -/
public theorem sqrt_221_nonprincipal_prime_square {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (θ : K) (hθ : θ ^ 2 = 221) :
    ∃ t : 𝓞 K, (t:K)=θ ∧ let P := span ({5,1+t} : Set (𝓞 K))
      P.IsPrime ∧ absNorm P=5 ∧ P^2=span {14-t} ∧ ¬P.IsPrincipal ∧
        ∃ hP : P ∈ (Ideal (𝓞 K))⁰, orderOf (ClassGroup.mk0 ⟨P,hP⟩)=2 := by
  have sf : Squarefree (221:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have coord (x : K) : x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x=a+b*((1+θ)/2) := by
    simpa using mem_integralClosure_iff_of_sq_eq hK (m:=221) (by simpa using hθ) sf (by decide) x
  let t : 𝓞 K := ⟨θ,(coord θ).mpr ⟨-1,2,by push_cast; ring⟩⟩
  have ht : t^2=221 := by apply RingOfIntegers.ext; exact hθ
  let P : Ideal (𝓞 K) := span {5,1+t}
  have sqP : P^2=span {14-t} := square_ideal t ht
  have normQ := QuadraticField.norm_add_mul_of_sq_eq hK 221 (by norm_num) θ (by simpa using hθ)
  have hNz : Algebra.norm ℤ (14-t) = -25 := by
    apply Int.cast_injective (α := ℚ); rw [Algebra.coe_norm_int]; push_cast
    change Algebra.norm ℚ (14-θ)= -25
    have E := normQ 14 (-1); norm_num at E; simpa [sub_eq_add_neg] using E
  have hpN : absNorm P=5 := by
    apply Nat.pow_left_injective (by decide : 2≠0); change absNorm P^2=25
    rw [← map_pow,sqP,absNorm_span_singleton,hNz]; decide
  have np : ¬P.IsPrincipal := by
    rintro ⟨u,hu⟩; change P=span {u} at hu
    obtain ⟨a,b,h⟩ := (coord _).mp u.property
    have hN : 4*Algebra.norm ℤ u=(2*a+b)^2-221*b^2 := by
      apply Int.cast_injective (α:=ℚ); push_cast; rw [Algebra.coe_norm_int]
      change (u:K) = _ at h; rw [h]
      have E := normQ (a+(b:ℚ)/2) ((b:ℚ)/2)
      rw [show (a:K)+b*((1+θ)/2)=((a+(b:ℚ)/2:ℚ):K)+((b/2:ℚ):K)*θ by push_cast; ring,E]
      push_cast; ring
    rw [hu,absNorm_span_singleton,Int.natAbs_eq_iff] at hpN
    rcases hpN with e|e <;> rw [e] at hN <;>
      have H := congrArg (fun x : ℤ ↦ (x:ZMod 13)) hN <;> push_cast at H
    · exact (show ∀ x y : ZMod 13, 4*5≠(2*x+y)^2-221*y^2 by decide +kernel) a b H
    · exact (show ∀ x y : ZMod 13, 4*(-5)≠(2*x+y)^2-221*y^2 by decide +kernel) a b H
  have hnon : P ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero (fun h ↦ np (h ▸ bot_isPrincipal))
  refine ⟨t,rfl,isPrime_of_irreducible_absNorm ?_,hpN,sqP,np,hnon,?_⟩
  · change Irreducible (absNorm P); rw [hpN]; exact Nat.prime_five.prime.irreducible
  · apply orderOf_eq_prime _ (fun h ↦ np ((ClassGroup.mk0_eq_one_iff hnon).mp h))
    rw [← map_pow,SubmonoidClass.mk_pow,ClassGroup.mk0_eq_one_iff]; exact ⟨_,sqP⟩

end MetaMathlibExt
