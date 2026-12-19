/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# The order of a product of two integral involutions modulo an integer

The product of the two involutions is the shear sending a column vector $(x,y)$ to
$(x+y,y)$: a linear map of the whole module. On every slice $y=c$ it translates $x$ by $c$,
in particular by one when $y=1$. The upper-right entry of its $n$-th power records the integer
$n$ in the coefficient ring itself.
-/

namespace MathlibExt.NumberTheory
open Matrix
open scoped MatrixGroups

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
private def a (R : Type*) [CommRing R] : Mat R := !![-1,1;0,1]
private def b (R : Type*) [CommRing R] : Mat R := !![-1,0;0,1]
private lemma data (R : Type*) [CommRing R] (h : (-1 : R) ≠ 1) :
    ∃ A B : GL (Fin 2) R, (A:Mat R)=a R ∧ (B:Mat R)=b R ∧ orderOf A=2 ∧ orderOf B=2 ∧
      ∀ n : ℕ, (((A*B)^n : GL (Fin 2) R):Mat R)=!![1,(n:R);0,1] := by
  have aa : a R*a R=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a,Matrix.mul_apply,Fin.sum_univ_two]
  have bb : b R*b R=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b,Matrix.mul_apply,Fin.sum_univ_two]
  let A : (Mat R)ˣ := ⟨_,_,aa,aa⟩; let B : (Mat R)ˣ := ⟨_,_,bb,bb⟩
  refine ⟨A,B,rfl,rfl,orderOf_eq_prime (by rw [pow_two]; apply Units.ext; exact aa) ?_,
    orderOf_eq_prime (by rw [pow_two]; apply Units.ext; exact bb) ?_,?_⟩
  · intro e; exact h (congrArg (fun U : (Mat R)ˣ ↦ U.val 0 0) e)
  · intro e; exact h (congrArg (fun U : (Mat R)ˣ ↦ U.val 0 0) e)
  · intro n; induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ,Units.val_mul,ih]; change _*(a R*b R)=_
      ext i j; fin_cases i <;> fin_cases j <;> simp [a,b,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

/-- **Two integral reflections have a product of exact order m modulo every m at least three.**
Let $m\ge3$ be a natural number. Over the integers there are invertible $2\times2$ matrices
$A=\begin{pmatrix}-1&1\\0&1\end{pmatrix}$ (an oblique reflection) and
$B=\begin{pmatrix}-1&0\\0&1\end{pmatrix}$ (an orthogonal reflection), each of order $2$,
whose product $AB$ has infinite order (`orderOf` zero). Over $\mathbb Z/m\mathbb Z$ the
matrices with the same entries are invertible, each of order $2$, and $AB$ has order exactly
$m$.

Source: Keith Conrad, *Orders of elements in a group*, Example 6.4, p. 9,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/order.pdf>, for the statement modulo $m$.
Example 6.3, p. 9, works with real coefficients; the integral statement is derived here from
its power formula. -/
public theorem two_reflections_modulo_m (m : ℕ) (hm : 3 ≤ m) :
    let result (R : Type) [CommRing R] (n : ℕ) := ∃ A B : GL (Fin 2) R,
      (A : Matrix (Fin 2) (Fin 2) R)=!![-1,1;0,1] ∧ (B : Matrix (Fin 2) (Fin 2) R)=!![-1,0;0,1] ∧
      orderOf A=2 ∧ orderOf B=2 ∧ orderOf (A*B)=n
    result ℤ 0 ∧ result (ZMod m) m := by
  intro result
  have iffPow {R : Type} [CommRing R] {g : GL (Fin 2) R}
      (eq : ∀ n : ℕ, ((g^n : GL (Fin 2) R):Mat R)=!![1,(n:R);0,1]) (n : ℕ) :
      g^n=1 ↔ (n:R)=0 := by
    constructor
    · intro e; have t := eq n; rw [e] at t
      exact (congrArg (fun M : Mat R ↦ M 0 1) t).symm
    · intro e; apply Units.ext; rw [eq,e]; ext i j; fin_cases i <;> fin_cases j <;> simp
  constructor
  · obtain ⟨A,B,x,y,r,s,p⟩ := data ℤ (by decide)
    refine ⟨A,B,x,y,r,s,orderOf_eq_zero_iff'.mpr ?_⟩
    intro n hn; rw [ne_eq,iffPow p n]; exact_mod_cast hn.ne'
  · have ne : (-1:ZMod m)≠1 := fun h => by
      rcases ZMod.neg_one_eq_one_iff.mp h with h | h <;> omega
    obtain ⟨A,B,x,y,r,s,p⟩ := data (ZMod m) ne
    refine ⟨A,B,x,y,r,s,(orderOf_eq_iff (by omega)).mpr ⟨(iffPow p m).mpr (ZMod.natCast_self _),?_⟩⟩
    intro n lt pos; rw [ne_eq,iffPow p n,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pos lt

end MathlibExt.NumberTheory
