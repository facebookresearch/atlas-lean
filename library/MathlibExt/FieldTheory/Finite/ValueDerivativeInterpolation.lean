/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Values and first derivatives over a finite field

`ValueSlope.tables` realizes two arbitrary tables by one polynomial, using two ordinary
Lagrange interpolants.
-/

open Polynomial Finset

namespace ValueSlope

/-- **Interpolation of values and formal derivatives.** Over a finite field $K$ of size $q$,
any functions $U,V : K \to K$ are the values of a single polynomial $h \in K[X]$ and its
formal derivative: $h(a)=U(a)$ and $h'(a)=V(a)$ for every $a \in K$. The polynomial can be
chosen of degree less than $2q$, with degree $\bot$ allowed for the zero polynomial.

Source: [H. Al-Ezeh, A. A. Al-Maktry and S. Frisch, *Polynomial functions on rings of dual
numbers over residue class rings of the integers* (arXiv:1910.00238v4, §2, formal derivative
before Lemma 2.7, p. 3; §4, Lemma 4.9, p. 10)][alezeh2021dualnumbers] (not read; unverified). -/
public theorem tables {K : Type*} [Field K] [Fintype K] (U V : K → K) :
    ∃ h : K[X], h.degree < ↑(2 * Fintype.card K) ∧
      ∀ a : K, h.eval a = U a ∧ h.derivative.eval a = V a := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have interp (f : K → K) : ∃ p : K[X], p.degree < ↑q ∧ ∀ a, p.eval a = f a := by
    let p := Lagrange.interpolate univ id f
    have h := (Lagrange.eq_interpolate_iff (s := univ) (v := id) f (f := p)
      (Set.injOn_id _)).mpr rfl
    exact ⟨p, by simpa [q] using h.1, fun a ↦ h.2 a (mem_univ a)⟩
  obtain ⟨p, hp, ep⟩ := interp U
  obtain ⟨r, hr, er⟩ := interp (fun a ↦ p.derivative.eval a - V a)
  let m := (X : K[X]) ^ q - X
  have em (a : K) : m.eval a = 0 := by simp [m, q, FiniteField.pow_card]
  have dm : derivative m = -1 := by
    simp only [m, q, derivative_sub, derivative_X_pow, FiniteField.cast_card_eq_zero, C_0,
      zero_mul, derivative_X, zero_sub]
  refine ⟨p + m * r, ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    refine max_lt (hp.trans (by exact_mod_cast (show q < 2 * q by omega))) ?_
    apply lt_of_le_of_lt (degree_mul_le _ _)
    rw [show m.degree = ↑q from degree_X_pow_sub_X hq, two_mul, Nat.cast_add]
    exact WithBot.add_lt_add_left (by simp) hr
  · intro a
    simp only [eval_add, eval_mul, ep, em, zero_mul, add_zero, map_add, derivative_mul, dm,
      eval_neg, neg_one_mul, er, ← sub_eq_add_neg, sub_sub_cancel, and_self]

end ValueSlope
