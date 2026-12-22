/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Failure of ideal cancellation in a bivariate polynomial ring

## References

* F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
  Fall 2003, §7, p. 13.
-/

namespace MetaMathlibExt
open MvPolynomial Ideal

open scoped Pointwise in
private lemma prod_eq {R : Type*} [CommRing R] (a b : R) :
    Ideal.span {a,b} * Ideal.span {a^2,b^2} = Ideal.span {a,b} ^ 3 := by
  suffices h : ({a,b} : Set R) * {a^2,b^2} = ({a,b} * {a,b}) * {a,b} by
    rw [show Ideal.span {a,b}^3 = (Ideal.span {a,b} * span {a,b}) * span {a,b} by ring]
    simp only [span_mul_span,h]
  ext z; simp only [Set.mem_mul,Set.mem_insert_iff,Set.mem_singleton_iff,sq]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩; rcases hx with h|h <;> subst x <;> rcases hy with h|h <;> subst y <;>
      first | exact ⟨_,⟨a,Or.inl rfl,a,Or.inl rfl,rfl⟩,_,Or.inl rfl,by ring1⟩
            | exact ⟨_,⟨a,Or.inl rfl,a,Or.inl rfl,rfl⟩,_,Or.inr rfl,by ring1⟩
            | exact ⟨_,⟨b,Or.inr rfl,b,Or.inr rfl,rfl⟩,_,Or.inl rfl,by ring1⟩
            | exact ⟨_,⟨b,Or.inr rfl,b,Or.inr rfl,rfl⟩,_,Or.inr rfl,by ring1⟩
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz,rfl⟩
    rcases hx with h|h <;> subst x <;> rcases hy with h|h <;> subst y <;>
      rcases hz with h|h <;> subst z <;>
      first | exact ⟨a,Or.inl rfl,a*a,Or.inl rfl,by ring1⟩
            | exact ⟨b,Or.inr rfl,a*a,Or.inl rfl,by ring1⟩
            | exact ⟨a,Or.inl rfl,b*b,Or.inr rfl,by ring1⟩
            | exact ⟨b,Or.inr rfl,b*b,Or.inr rfl,by ring1⟩

/-- **Multiplication by the coordinate ideal need not cancel.**
In $R=\mathbb Z[X,Y]$ put $I=(X,Y)$ and $J=(X^2,Y^2)$. The monomial $XY$ belongs to $I^2$
but not to $J$. Thus $J$ is strictly contained in $I^2$, although $IJ=I^3$.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§7, discussion of cancellation on p. 13. -/
public theorem bivariate_ideal_noncancellation :
    let x : MvPolynomial (Fin 2) ℤ := X 0
    let y : MvPolynomial (Fin 2) ℤ := X 1
    let I := Ideal.span {x,y}
    let J := Ideal.span {x^2,y^2}
    x*y ∈ I^2 ∧ x*y ∉ J ∧ J < I^2 ∧ I*J=I^3 := by
  let x : MvPolynomial (Fin 2) ℤ := X 0; let y : MvPolynomial (Fin 2) ℤ := X 1
  let I := Ideal.span {x,y}; let J := Ideal.span {x^2,y^2}
  have hx : x ∈ I := subset_span (by simp)
  have hy : y ∈ I := subset_span (by simp)
  have hh : x*y ∈ I^2 := by rw [sq]; exact mul_mem_mul hx hy
  have hn : x*y ∉ J := by
    let s : Set (Fin 2 →₀ ℕ) := {Finsupp.single 0 2,Finsupp.single 1 2}
    have he : J = Ideal.span ((fun v ↦ monomial v (1:ℤ)) '' s) := by
      simp [J,s,x,y,X_pow_eq_monomial]
    rw [he,mem_ideal_span_monomial_image]; intro H
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 1+Finsupp.single 1 1
    have hm : m ∈ (x*y).support := by simp [m,x,y,X,support_monomial]
    obtain ⟨z,hz,hle⟩ := H m hm
    rcases hz with rfl | hz
    · have := Finsupp.single_le_iff.mp hle; norm_num [m,Finsupp.single_apply] at this
    · obtain rfl := Set.mem_singleton_iff.mp hz
      have := Finsupp.single_le_iff.mp hle; norm_num [m,Finsupp.single_apply] at this
  change _ ∧ _ ∧ J < I^2 ∧ _
  refine ⟨hh,hn,lt_of_le_of_ne ?_ (fun he ↦ hn (he.symm ▸ hh)),prod_eq x y⟩
  apply span_le.mpr; intro z hz; rw [sq]; rcases hz with rfl | hz
  · simpa [sq] using mul_mem_mul hx hx
  · obtain rfl := Set.mem_singleton_iff.mp hz; simpa [sq] using mul_mem_mul hy hy

end MetaMathlibExt
