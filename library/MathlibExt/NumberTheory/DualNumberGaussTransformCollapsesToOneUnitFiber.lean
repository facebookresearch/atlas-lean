/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Fourier transform of $\chi(a)\psi(cb/a)$ on $F\times F$

Motivation: writing a dual number over $F$ as $a+b\varepsilon$ with $\varepsilon^2=0$, the
function $\chi(a)\psi(cb/a)$ (extended by zero when $a=0$) can be read as a character of the
units of the dual numbers, and $\psi(ua+vb)$ as an additive character. The theorem below is
the coordinate computation of the corresponding transform; no dual-number statement is made
in Lean. -/

namespace MetaMathlibExt
open Finset

/-- **Fourier transform of $\chi(a)\psi(cb/a)$ on $F\times F$.** Let $F$ be a finite field
with $q$ elements, $\chi$ a multiplicative character of $F$ (with $\chi(0)=0$), $\psi$ a
nontrivial additive character of $F$, and $c\ne0$ (division uses $x/0=0$). For all $u,v\in F$,
$\sum_{a,b\in F}\chi(a)\psi(cb/a)\psi(ua+vb)$ equals $0$ when $v=0$ and
$q\,\chi(-c/v)\,\psi(-uc/v)$ when $v\ne0$.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf),
Theorem 2.2 and (2.2), p. 2; [*Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Definition 4.13 and Theorem 4.21, pp. 13, 17. The explicit transform is derived here. -/
public theorem sum_mulChar_addChar_div_mul_addChar {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {c : F} (hc : c ≠ 0) (u v : F) :
    (∑ a : F, ∑ b : F, χ a * ψ (c*b/a) * ψ (u*a+v*b)) =
      if v=0 then 0 else (Fintype.card F:ℂ)*χ (-c/v)*ψ (-u*c/v) := by
  classical
  have ortho (z : F) (hz : z≠0) : (∑ b : F, ψ (b*z))=0 := by
    have B := Equiv.sum_comp (Equiv.mulRight₀ z hz) ψ
    exact B.trans (AddChar.sum_eq_zero_of_ne_one hψ)
  have inner (a : F) : (∑ b : F, χ a * ψ (c*b/a) * ψ (u*a+v*b))=
      if c/a+v=0 then (Fintype.card F:ℂ)*χ a*ψ (u*a) else 0 := by
    have A (b : F) : χ a*ψ (c*b/a)*ψ (u*a+v*b)=χ a*ψ (u*a)*ψ (b*(c/a+v)) := by
      rw [mul_assoc,mul_assoc,← ψ.map_add_eq_mul,← ψ.map_add_eq_mul]; congr 2; ring
    simp_rw [A,← Finset.mul_sum]; split_ifs with h
    · simp [h]; ring
    · rw [ortho _ h,mul_zero]
  simp_rw [inner]; by_cases V : v=0
  · subst v; simp [hc,χ.map_nonunit (not_isUnit_zero)]
  · rw [ite_eq_right V]
    have neq : -c/v≠0 := div_ne_zero (neg_ne_zero.mpr hc) V
    have sole (a : F) : c/a+v=0 ↔ a= -c/v := by
      by_cases ha : a=0
      · subst a; simp [V,neq.symm]
      · rw [eq_div_iff V]; field_simp [ha]; constructor <;> intro h <;> linear_combination h
    simp_rw [sole]; rw [Finset.sum_ite_eq' univ]; simp only [mem_univ,ite_true]
    rw [show u*(-c/v)= -u*c/v by ring]

end MetaMathlibExt
