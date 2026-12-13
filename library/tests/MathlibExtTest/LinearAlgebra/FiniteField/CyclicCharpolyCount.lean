/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.CyclicCharpolyCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype

namespace Matrix

open Polynomial

private noncomputable abbrev count (K : Type*) [Field K] (n : ℕ) (f : K[X]) :=
  Nat.card {A : Matrix (Fin n) (Fin n) K // A.charpoly = f ∧
    ∃ v : Fin n → K, Function.Surjective (fun p : K[X] => (aeval A.toLin' p) v)}

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- In dimension one every monic linear polynomial occurs exactly once, even X.
example (a : ZMod 5) : count (ZMod 5) 1 (X - C a) = 1 := by
  let f : (ZMod 5)[X] := X - C a
  have e : AdjoinRoot f ≃ₐ[ZMod 5] ZMod 5 := Polynomial.quotientSpanXSubCAlgEquiv a
  have hu := Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv
  change count (ZMod 5) 1 f = 1
  rw [count, natCard_cyclic_charpoly _ _ _ (monic_X_sub_C a) (natDegree_X_sub_C a), hu,
    card_GL_field, Nat.card_units, Nat.card_eq_fintype_card (α := ZMod 5), ZMod.card]
  decide

-- For binary 2×2 matrices the polynomial X² requires trace and determinant zero. A Krylov
-- pair (v,Av) spans exactly when its two-column determinant is nonzero. Three matrices qualify;
-- in particular the zero matrix is not counted merely because it has characteristic polynomial X².
private def binaryCheck (b : Fin 4 → ZMod 2) : Bool :=
  decide (b 0 + b 3 = 0 ∧ b 0 * b 3 - b 1 * b 2 = 0 ∧ ∃ v : Fin 2 → ZMod 2,
    v 0 * (b 2 * v 0 + b 3 * v 1) - v 1 * (b 0 * v 0 + b 1 * v 1) ≠ 0)

example : (Finset.univ.filter fun b => binaryCheck b = true).card = 3 := by decide

-- In K[X]/(X²) over F₂ a residue a+bX is a unit iff a=1, so the denominator is 2.
example : (Finset.univ.filter fun x : Fin 2 → ZMod 2 => ∃ y : Fin 2 → ZMod 2,
    x 0 * y 0 = 1 ∧ x 0 * y 1 + x 1 * y 0 = 0).card = 2 := by decide

end Matrix
