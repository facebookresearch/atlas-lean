/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Comaximal evaluation ideals from coprime polynomial reductions

## References

* T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
  Exercise 3.3, p. 74, and Appendix D, Solution 3.3.
-/

namespace MetaMathlibExt
open Polynomial

/-- **Coprime polynomial reductions give comaximal evaluation ideals.**
Let $m$ be a natural number, $f,g$ integer polynomials, $R$ a commutative ring, and $a\in R$.
If the reductions of $f$ and $g$ in $(\mathbb Z/m\mathbb Z)[X]$ generate the unit ideal, then
$(m,f(a))+(m,g(a))=R$. Polynomial evaluation uses the canonical map from the integers to $R$.
At $m=0$, the coefficient ring for reduction is $\mathbb Z$.

Source: T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
Exercise 3.3, p. 74, and Appendix D, Solution 3.3. The arbitrary modulus and commutative ring
formulation is derived here by mapping a Bézout identity to the quotient by the ideal sum. -/
public theorem coprime_reductions_comaximal_evaluation_ideals {R : Type*} [CommRing R]
    (m : ℕ) (f g : ℤ[X]) (a : R)
    (h : IsCoprime (f.map (Int.castRingHom (ZMod m))) (g.map (Int.castRingHom (ZMod m)))) :
    Ideal.span {(m:R),aeval a f} ⊔ Ideal.span {(m:R),aeval a g} = ⊤ := by
  let I := Ideal.span {(m:R),aeval a f}; let J := Ideal.span {(m:R),aeval a g}
  let π := Ideal.Quotient.mk (I ⊔ J); let S := R ⧸ (I ⊔ J)
  have hm : (m:S)=0 := by
    rw [← map_natCast π]; apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show I ≤ I ⊔ J from le_sup_left) (Ideal.subset_span (by simp))
  let j := ZMod.castHom (ringChar.dvd hm) S
  let E := eval₂RingHom j (π a)
  have comp (u : ℤ[X]) : E (u.map (Int.castRingHom (ZMod m))) = π (aeval a u) := by
    change eval₂ j (π a) _ = _
    rw [eval₂_map,aeval_def,hom_eval₂]; congr 1; exact RingHom.ext_int _ _
  have H := h.map E; rw [comp,comp] at H
  have hf : π (aeval a f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show I ≤ I ⊔ J from le_sup_left) (Ideal.subset_span (by simp)))
  have hg : π (aeval a g) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show J ≤ I ⊔ J from le_sup_right) (Ideal.subset_span (by simp)))
  obtain ⟨u,v,H⟩ := H; rw [hf,hg,mul_zero,mul_zero,add_zero] at H
  apply (Ideal.eq_top_iff_one _).mpr; apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π 1=0; rw [map_one]; exact H.symm

end MetaMathlibExt
