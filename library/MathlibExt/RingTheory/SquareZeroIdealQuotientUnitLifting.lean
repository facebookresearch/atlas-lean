/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.NoncommRing

/-!
# Original quotient units lift through a native ideal with square-zero elements

Original inverse quotient representatives give two actual error
coefficients in the ideal. Their square-zero equations construct
original left and right inverse corrections, without commutativity or an expected inverse premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **An actual quotient unit lifts to an original unit through square-zero ideal elements.**
Fix an arbitrary ring \(R\) and an actual two-sided ideal \(I\).
All coefficients, inverse representatives and error terms are original
elements of \(R\); quotient maps are the native ideal quotient maps.

For original \(f\in R\), choose an original representative \(g\) of its quotient inverse.
The actual errors \(a=1-fg\), \(b=1-gf\) lie in \(I\); their proven squares are zero.
The original corrections \(g(1+a)\), \((1+b)g\) are right and left inverses of \(f\).

Source: derived here.
-/
theorem isUnit_of_quotient_isUnit_of_squareZeroElements
    (hI : ∀ a : R, a ∈ I → a * a = 0) (f : R)
    (hf : IsUnit (Ideal.Quotient.mk I f)) : IsUnit f := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (u.inv : R ⧸ I)
  have hfg : Ideal.Quotient.mk I (f * g) = 1 := by
    rw [map_mul, hg, ← hu]
    exact u.val_inv
  have hgf : Ideal.Quotient.mk I (g * f) = 1 := by
    rw [map_mul, hg, ← hu]
    exact u.inv_val
  let a : R := 1 - f * g
  let b : R := 1 - g * f
  have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change Ideal.Quotient.mk I (1 - f * g) = 0
    rw [map_sub, map_one, hfg, sub_self])
  have hb : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change Ideal.Quotient.mk I (1 - g * f) = 0
    rw [map_sub, map_one, hgf, sub_self])
  have haa : a * a = 0 := hI a ha
  have hbb : b * b = 0 := hI b hb
  let r : R := g * (1 + a)
  let l : R := (1 + b) * g
  have hr : f * r = 1 := by
    calc
      f * r = (1 - a) * (1 + a) := by dsimp [r, a]; noncomm_ring
      _ = 1 - a * a := by noncomm_ring
      _ = 1 := by rw [haa, sub_zero]
  have hl : l * f = 1 := by
    calc
      l * f = (1 + b) * (1 - b) := by dsimp [l, b]; noncomm_ring
      _ = 1 - b * b := by noncomm_ring
      _ = 1 := by rw [hbb, sub_zero]
  have hrl : r = l := by
    calc
      r = 1 * r := (one_mul r).symm
      _ = (l * f) * r := by rw [hl]
      _ = l * (f * r) := mul_assoc _ _ _
      _ = l := by rw [hr, mul_one]
  refine ⟨⟨f, r, hr, ?_⟩, rfl⟩
  rw [hrl]
  exact hl

/-- **Actual quotient-unit detection is equivalent to original-unit detection.**
Fix an arbitrary ring \(R\) and an actual two-sided ideal \(I\).
All coefficients, inverse representatives and error terms are original
elements of \(R\); quotient maps are the native ideal quotient maps.

For the displayed square-zero ideal-element condition, an original \(f\)
is a unit exactly when its actual native ideal quotient class is a unit.
The reverse direction uses the original inverse corrections above.

Source: derived here.
-/
theorem isUnit_iff_quotient_isUnit_of_squareZeroElements
    (hI : ∀ a : R, a ∈ I → a * a = 0) (f : R) :
    IsUnit f ↔ IsUnit (Ideal.Quotient.mk I f) := by
  constructor
  · intro h
    exact h.map (Ideal.Quotient.mk I).toMonoidHom
  · exact isUnit_of_quotient_isUnit_of_squareZeroElements I hI f

end MathlibExt.SquareZeroBoundary
