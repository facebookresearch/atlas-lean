/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroup
public import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Compute concrete form classes of orders two and three

## References

* F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.3, Examples 2 and 4, p. 73, with Proposition 4.8, p. 64.
-/

namespace BinaryQuadraticForm.FormClass

open MetaMathlibExt

@[expose] public local instance instFactNeg15NotSquare : Fact (¬ IsSquare (-15 : ℤ)) :=
  ⟨by rintro ⟨x, hx⟩; nlinarith [sq_nonneg x]⟩

@[expose] public local instance instFactNeg15Disc :
    Fact ((-15 : ℤ) % 4 = 0 ∨ (-15 : ℤ) % 4 = 1) := ⟨by decide⟩

@[expose] public local instance instFactNeg23NotSquare : Fact (¬ IsSquare (-23 : ℤ)) :=
  ⟨by rintro ⟨x, hx⟩; nlinarith [sq_nonneg x]⟩

@[expose] public local instance instFactNeg23Disc :
    Fact ((-23 : ℤ) % 4 = 0 ∨ (-23 : ℤ) % 4 = 1) := ⟨by decide⟩

private theorem nonprincipal {D a b c : ℤ} [Fact (D % 4 = 0 ∨ D % 4 = 1)]
    {hd : discrim a b c = D} {hp : Int.gcd (Int.gcd a b : ℤ) c = 1}
    (hr : IsGaussReduced a b c) (h₁ : IsGaussReduced 1 (D % 2) ((D % 2 - D) / 4))
    (ha : a ≠ 1) : mk a b c hd hp ≠ 1 := by
  intro e
  rw [one_def] at e
  have h := GaussClassNumberTotient.eq_of_equiv_of_reduced (F := (a,b,c))
    (G := (1,D%2,(D%2-D)/4)) hr h₁ (mk_eq_mk_iff.mp e)
  exact ha (congrArg Prod.fst h)

/-- **Classes of orders two and three.** The class of $(2,1,2)$ at discriminant $-15$
has order two. At discriminant $-23$ the square of the class of $(2,1,3)$ is the class
of $(2,-1,3)$, and the original class has order three.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.3, Examples 2 and 4, p. 73, with Proposition 4.8, p. 64. -/
public theorem class_orders_neg15_neg23 :
    let A := mk (D := (-15)) 2 1 2 (by decide) (by decide)
    let B := mk (D := (-23)) 2 1 3 (by decide) (by decide)
    orderOf A = 2 ∧ B ^ 2 = mk (D := (-23)) 2 (-1) 3 (by decide) (by decide) ∧ orderOf B = 3 := by
  intro A B
  have hA : A ≠ 1 := nonprincipal (by norm_num [IsGaussReduced, discrim])
    (by norm_num [IsGaussReduced, discrim]) (by decide)
  have hB : B ≠ 1 := nonprincipal (by norm_num [IsGaussReduced, discrim])
    (by norm_num [IsGaussReduced, discrim]) (by decide)
  have h₂ : A ^ 2 = 1 := by
    have hm : A * A = mk (D := (-15)) 4 1 1 (by decide) (by decide) :=
      mk_mul_mk (D := -15) (a₁ := 2) (a₂ := 2) (b := 1) (j := 1)
        (c₁ := 2) (c₂ := 2) (hd₁ := by decide) (hp₁ := by decide)
        (hd₂ := by decide) (hp₂ := by decide) (hd := by decide) (hp := by decide) rfl rfl
    rw [pow_two, hm]
    change _ = mk (D := (-15)) 1 1 4 (by decide) (by decide)
    exact mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨0, -1, 1, 1, by decide, by decide⟩)
  have hsq : B ^ 2 = mk (D := (-23)) 2 (-1) 3 (by decide) (by decide) := by
    have he : B = mk (D := (-23)) 2 (-3) 4 (by decide) (by decide) :=
      mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨1, -1, 0, 1, by decide, by decide⟩)
    have hm : mk (D := (-23)) 2 (-3) 4 (by decide) (by decide) ^ 2 =
        mk (D := (-23)) 4 (-3) 2 (by decide) (by decide) := by
      rw [pow_two]
      exact mk_mul_mk (D := -23) (a₁ := 2) (a₂ := 2) (b := -3) (j := 2)
        (c₁ := 4) (c₂ := 4) (hd₁ := by decide) (hp₁ := by decide)
        (hd₂ := by decide) (hp₂ := by decide) (hd := by decide) (hp := by decide) rfl rfl
    rw [he, hm]
    exact mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨0, -1, 1, -1, by decide, by decide⟩)
  have hcube : B ^ 3 = 1 := by
    have h : B ^ 2 = B⁻¹ := hsq
    rw [pow_succ, h, inv_mul_cancel]
  exact ⟨orderOf_eq_prime h₂ hA, hsq, orderOf_eq_prime hcube hB⟩

end BinaryQuadraticForm.FormClass
