/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.CooperNormalization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Tests for the normalization of Cooper's quantifier elimination

With coefficients `-2` and `3` of `x`, the modulus is `6`: the divisibility literal
with coefficient `-2` is multiplied by `3`, divisor included, the inequality with
coefficient `3` by `2`, both coefficients become `-1` and `1`, and `6 ∣ x` is
adjoined. A formula in which `x` does not occur has modulus `1` and keeps its
literals. A modulus that the coefficient's absolute value does not divide gives
neither `±m` nor an exact substitution.
-/

namespace CSLibExtTest.TheoryOfComputation.CooperNormalization

open Cslib.Logic.CooperWanted

variable {n : ℕ} (ks ks' : Fin n → ℤ)

-- `5 ∣ 1 - 2 * x + ⟨ks, ys⟩ ∧ 4 ≤ 3 * x + ⟨ks', ys⟩`.
abbrev φ : CooperFormula n :=
  .conj (.lit (.dvd 5 1 (-2) ks)) (.lit (.le 4 3 ks'))

example : (φ ks ks').xCoeffAbs = [2, 3] := by
  simp [CooperFormula.xCoeffAbs, CooperLiteral.coeff]

example : (φ ks ks').mult = 6 := by
  simp [CooperFormula.mult, CooperFormula.xCoeffAbs, CooperLiteral.coeff]
  decide

/-- The divisibility literal is multiplied by `3`, its divisor `5` included. -/
example : CooperLiteral.toMult 6 (.dvd 5 1 (-2) ks) =
    .dvd 15 3 (-6) (fun j => 3 * ks j) := by
  simp [CooperLiteral.toMult, CooperLiteral.scale, CooperLiteral.coeff]

example : CooperLiteral.normalize 6 (.dvd 5 1 (-2) ks) =
    .dvd 15 3 (-1) (fun j => 3 * ks j) := by
  simp [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.scale,
    CooperLiteral.substMult, CooperLiteral.coeff]

example : CooperLiteral.normalize 6 (.le 4 3 ks') =
    .le 8 1 (fun j => 2 * ks' j) := by
  simp [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.scale,
    CooperLiteral.substMult, CooperLiteral.coeff]

/-- The normalized coefficients are `-1` and `1`, and `6 ∣ x` is adjoined. -/
example : (φ ks ks').normalize =
    .conj
      (.conj (.lit (.dvd 15 3 (-1) (fun j => 3 * ks j)))
        (.lit (.le 8 1 (fun j => 2 * ks' j))))
      (.lit (.dvd 6 0 1 (fun _ => 0))) := by
  have hm : (φ ks ks').mult = 6 := by
    simp [CooperFormula.mult, CooperFormula.xCoeffAbs, CooperLiteral.coeff]
    decide
  simp only [CooperFormula.normalize, hm]
  simp [CooperFormula.mapLiterals, CooperLiteral.normalize, CooperLiteral.toMult,
    CooperLiteral.scale, CooperLiteral.substMult, CooperLiteral.coeff]

/-- The normalized inequality holds at `6 * x` exactly when the original holds at
`x`. -/
example (ys : Fin n → ℤ) (x : ℤ) :
    (CooperLiteral.normalize 6 (.le 4 3 ks')).eval ys (6 * x) ↔
      (CooperLiteral.le 4 3 ks').eval ys x := by
  have hlit : CooperLiteral.normalize 6 (.le 4 3 ks') = .le 8 1 (fun j => 2 * ks' j) := by
    simp [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.scale,
      CooperLiteral.substMult, CooperLiteral.coeff]
  have h : ∑ j, 2 * ks' j * ys j = 2 * ∑ j, ks' j * ys j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hlit, CooperLiteral.eval, h]
  omega

-- No coefficient of `x` is nonzero: the modulus is `1`.
abbrev ψ : CooperFormula n :=
  .conj (.lit (.le 4 0 ks)) (.lit (.ndvd 7 1 0 ks'))

example : (ψ ks ks').xCoeffAbs = [] := by
  simp [CooperFormula.xCoeffAbs, CooperLiteral.coeff]

example : (ψ ks ks').mult = 1 := by
  simp [CooperFormula.mult, CooperFormula.xCoeffAbs, CooperLiteral.coeff]

example : (ψ ks ks').normalize =
    .conj (ψ ks ks') (.lit (.dvd 1 0 1 (fun _ => 0))) := by
  have hm : (ψ ks ks').mult = 1 := by
    simp [CooperFormula.mult, CooperFormula.xCoeffAbs, CooperLiteral.coeff]
  simp only [CooperFormula.normalize, hm]
  simp [CooperFormula.mapLiterals, CooperLiteral.normalize, CooperLiteral.toMult,
    CooperLiteral.substMult, CooperLiteral.coeff]

example : (CooperFormula.tru : CooperFormula n).mult = 1 := by
  simp [CooperFormula.mult, CooperFormula.xCoeffAbs]

/-- With the modulus `3`, which `|2|` does not divide, the coefficient `2` stays `2`
and the substitution rounds it to `0`. -/
example : (CooperLiteral.toMult 3 (.le 1 2 ks)).coeff = 2 := by
  simp [CooperLiteral.toMult, CooperLiteral.scale, CooperLiteral.coeff]

example : (CooperLiteral.normalize 3 (.le 1 2 ks)).coeff = 0 := by
  simp [CooperLiteral.normalize, CooperLiteral.toMult, CooperLiteral.scale,
    CooperLiteral.substMult, CooperLiteral.coeff]

end CSLibExtTest.TheoryOfComputation.CooperNormalization
