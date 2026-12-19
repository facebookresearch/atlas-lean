/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroup
import Mathlib.Tactic.Linarith

/-!
# Verify two class products of discriminant −164

## References

* F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.3, worked examples after Proposition 4.17, pp. 75–76.
-/

namespace BinaryQuadraticForm.FormClass

@[expose] public local instance instFactNeg164NotSquare : Fact (¬ IsSquare (-164 : ℤ)) :=
  ⟨by rintro ⟨x, hx⟩; nlinarith [sq_nonneg x]⟩

@[expose] public local instance instFactNeg164Disc :
    Fact ((-164 : ℤ) % 4 = 0 ∨ (-164 : ℤ) % 4 = 1) := ⟨by decide⟩

/-- **Two products at discriminant $-164$.** Composing the class of $(2,2,21)$ with
$(5,6,10)$ gives $(5,-6,10)$; composing it with $(6,2,7)$ gives $(3,2,14)$. The
second pair's original leading coefficients have a common factor.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.3, worked examples after Proposition 4.17, pp. 75–76. The unimodular alignments below are derived here. -/
public theorem class_products_neg164 :
    let A := mk (D := (-164)) 2 2 21 (by decide) (by decide)
    let B := mk (D := (-164)) 5 6 10 (by decide) (by decide)
    let C := mk (D := (-164)) 6 2 7 (by decide) (by decide)
    A * B = mk (D := (-164)) 5 (-6) 10 (by decide) (by decide) ∧
      A * C = mk (D := (-164)) 3 2 14 (by decide) (by decide) := by
  intro A B C
  constructor
  · have ha : A = mk (D := (-164)) 2 6 25 (by decide) (by decide) :=
      mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨1, 1, 0, 1, by decide, by decide⟩)
    have hp : mk (D := (-164)) 2 6 25 (by decide) (by decide) * B =
        mk (D := (-164)) 10 6 5 (by decide) (by decide) :=
      mk_mul_mk (D := -164) (a₁ := 2) (a₂ := 5) (b := 6) (j := 5)
        (hd₁ := by decide) (hp₁ := by decide) (hd₂ := by decide) (hp₂ := by decide)
        (hd := by decide) (hp := by decide) (c₁ := 25) (c₂ := 10) rfl rfl
    rw [ha, hp]
    exact mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨0, -1, 1, 0, by decide, by decide⟩)
  · have ha : A = mk (D := (-164)) 2 (-2) 21 (by decide) (by decide) :=
      mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨1, -1, 0, 1, by decide, by decide⟩)
    have hc : C = mk (D := (-164)) 7 (-2) 6 (by decide) (by decide) :=
      mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨0, -1, 1, 0, by decide, by decide⟩)
    have hp : mk (D := (-164)) 2 (-2) 21 (by decide) (by decide) *
        mk (D := (-164)) 7 (-2) 6 (by decide) (by decide) =
        mk (D := (-164)) 14 (-2) 3 (by decide) (by decide) :=
      mk_mul_mk (D := -164) (a₁ := 2) (a₂ := 7) (b := -2) (j := 3)
        (c₁ := 21) (c₂ := 6) (hd₁ := by decide) (hp₁ := by decide)
        (hd₂ := by decide) (hp₂ := by decide) (hd := by decide) (hp := by decide) rfl rfl
    rw [ha, hc, hp]
    exact mk_eq_mk_iff.mpr (properlyEquivalent_iff_exists.mpr ⟨0, -1, 1, 0, by decide, by decide⟩)

end BinaryQuadraticForm.FormClass
