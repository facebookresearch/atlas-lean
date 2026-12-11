/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Singular characteristics of the Klein plane quartic

## References

* F. Lemmermeyer, [*Elliptic Curves*, Homework 2 solutions](http://www.fen.bilkent.edu.tr/~franz/ta/ehw02a.pdf),
  Spring 2004, problem 4, p. 2.
-/

namespace MetaMathlibExt
open MvPolynomial
private noncomputable abbrev F (K : Type*) [Field K] : MvPolynomial (Fin 3) K :=
  X 0^3*X 1+X 1^3*X 2+X 2^3*X 0
private lemma derivs {K : Type*} [Field K] (v : Fin 3 → K) :
    (∀ i, eval v (pderiv i (F K))=0) ↔
      3*v 0^2*v 1+v 2^3=0 ∧ 3*v 1^2*v 2+v 0^3=0 ∧ 3*v 2^2*v 0+v 1^3=0 := by
  have d (i : Fin 3) : eval v (pderiv i (F K)) =
      ![3*v 0^2*v 1+v 2^3,3*v 1^2*v 2+v 0^3,3*v 2^2*v 0+v 1^3] i := by
    fin_cases i <;> simp [F,pderiv_X] <;> ring
  simp_rw [d]; constructor
  · intro h; exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h₁,h₂,h₃⟩ i; fin_cases i <;> assumption

/-- **The Klein plane quartic is singular exactly in characteristic seven.**
Over a field $K$, let $F=X^3Y+Y^3Z+Z^3X$. A singular projective point is represented by a
nonzero homogeneous coordinate vector on which $F$ and its three formal partial derivatives
vanish. Such a point exists precisely when $7=0$ in $K$; then $[1:2:4]$ is a singular point.

Source: F. Lemmermeyer, [*Elliptic Curves*, Homework 2 solutions](http://www.fen.bilkent.edu.tr/~franz/ta/ehw02a.pdf),
problem 4, p. 2, proves the characteristic criterion and exhibits this singular point. -/
public theorem klein_quartic_singular_characteristic_seven (K : Type*) [Field K] :
    let f : MvPolynomial (Fin 3) K := X 0^3*X 1+X 1^3*X 2+X 2^3*X 0
    let S (v : Fin 3 → K) := v≠0 ∧ eval v f=0 ∧ ∀ i, eval v (pderiv i f)=0
    ((∃ v, S v) ↔ (7:K)=0) ∧ ((7:K)=0 → S ![1,2,4]) := by
  have wit (h : (7:K)=0) : (![1,2,4] : Fin 3 → K)≠0 ∧ eval ![1,2,4] (F K)=0 ∧
      ∀ i, eval ![1,2,4] (pderiv i (F K))=0 := by
    refine ⟨fun he ↦ one_ne_zero (congrFun he 0),?_,(derivs _).mpr ⟨?_,?_,?_⟩⟩
    · simp [F]; linear_combination 14*h
    · change 3*1^2*2+4^3=(0:K); linear_combination 10*h
    · change 3*2^2*4+1^3=(0:K); linear_combination 7*h
    · change 3*4^2*1+2^3=(0:K); linear_combination 8*h
  refine ⟨⟨?_,fun h ↦ ⟨_,wit h⟩⟩,wit⟩; rintro ⟨v,hv,hf,hd⟩
  obtain ⟨hx,hy,hz⟩ := (derivs v).mp hd
  change eval v (F K)=0 at hf; simp only [F,map_add,map_mul,map_pow,eval_X] at hf
  by_contra h
  have van : (7:K)*(v 0^3*v 1)=0 := by
    linear_combination 3*v 0*hx+v 1*hy-3*hf
  rcases mul_eq_zero.mp ((mul_eq_zero.mp van).resolve_left h) with h0|h1
  · have h0' : v 0=0 := by simpa using h0
    rw [h0'] at hx hz; simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      mul_zero,zero_mul,zero_add] at hx hz
    apply hv; funext i; fin_cases i <;> simp_all
  · rw [h1] at hx hy; simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      mul_zero,zero_mul,zero_add] at hx hy
    apply hv; funext i; fin_cases i <;> simp_all

end MetaMathlibExt
