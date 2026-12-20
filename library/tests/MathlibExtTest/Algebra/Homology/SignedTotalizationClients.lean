/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.TotalComplexUpNat
public import MathlibExtTest.Algebra.Homology.SignedTotalizationFixture

/-!
# Actual Koszul signs and a mod-two projection on an integral square

The symmetry instance is negative on an odd/odd summand and positive on an axis. The
signed coordinate square has horizontal times two and vertical identity; the unsigned
formula is nonzero. The actual first-column cokernel projection reduces column-zero
representatives modulo two and kills the column-one summand.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.Algebra.Homology.SignedTotalizationFixture

namespace MathlibExtTest.Algebra.Homology.SignedTotalizationClients

abbrev σup (p q : ℕ) : ℤˣ :=
  ComplexShape.σ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) p q

example : σup 1 1 = -1 := by decide
example : σup 3 3 = -1 := by decide
example : σup 2 1 = 1 := by decide
example : σup 0 5 = 1 := by decide

abbrev εup (p q : ℕ) : ℤˣ :=
  ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q)
abbrev εdown (p q : ℕ) : ℤˣ :=
  ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p, q)

/-- Coordinate of the two actual total-differential routes through the square. -/
def squareUp (x : ℤ) : ℤ := εup 0 1 • (2 * x) + 2 * (εup 1 1 • x)
def squareDown (x : ℤ) : ℤ := εdown 0 1 • (2 * x) + 2 * (εdown 1 1 • x)

example : ∀ x : Fin 5, squareUp (x.val : ℤ) = 0 := by decide
example : ∀ x : Fin 5, squareDown (x.val : ℤ) = 0 := by decide
example : (2 : ℤ) * 1 + 2 * 1 ≠ 0 := by decide

example : σup 0 1 *
    ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, 1) =
      εup 1 0 * σup 1 1 := by decide
example : (1 : ℤˣ) *
    ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, 1) ≠
      εup 1 0 * (1 : ℤˣ) := by decide

example : (B.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl ≫ totalReduction.f 0)
    (1 : ℤ) = (1 : ZMod 2) := by
  rw [totalReduction_column_zero]
  rfl
example : (B.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫ totalReduction.f 1)
    (3 : ℤ) = (1 : ZMod 2) := by
  rw [totalReduction_column_zero]
  rfl
example : (B.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫ totalReduction.f 1)
    (1 : ℤ) = (0 : ZMod 2) := by
  rw [totalReduction_column_one]
  rfl

example : B.d 1 0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : column ⟶ column => f.f 0) h
  have hx := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) h0
  change (2 : ℤ) = 0 at hx
  exact (by decide : (2 : ℤ) ≠ 0) hx

end MathlibExtTest.Algebra.Homology.SignedTotalizationClients
