/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Composition

/-! Regression tests for polynomial-time binary arithmetic on natural numbers. -/

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.BinaryNatArith

-- A lockstep scan: bitwise exclusive or, padding the shorter string with zeros.
example : zipScan (fun (_ : Unit) a b => ((), [xor (a.getD false) (b.getD false)]))
    (fun _ => []) () [true, false, true] [true, true] = [false, true, true] := rfl

example : Cslib.Complexity.PolynomialEncoding.ZipXor.splitDelim (MetaMathlibExt.BitstringEncoding.delimit [true, false] ++ [true]) =
    ([true, false], [true]) := rfl

example : IsPolyTime (List.reverse : List Bool → List Bool) := isPolyTime_reverse

example : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := isPolyTime_natAdd
example : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := isPolyTime_natSub
example : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := isPolyTime_natMul
example : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := isPolyTime_natDiv
example : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := isPolyTime_natMod
example : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := isPolyTime_natLe
example : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := isPolyTime_natLt
example : IsPolyTime (fun n : ℕ => decide (n = 0)) := isPolyTime_natEqZero

-- Composition of typed maps: the zero test of a sum.
example : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 + p.2 = 0)) :=
  isPolyTime_natAdd.comp isPolyTime_natEqZero

-- The raw form, used to compose with other raw-string constructions.
example : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (MetaMathlibExt.BitstringEncoding.bitEncode p) =
      MetaMathlibExt.BitstringEncoding.bitEncode (p.1 * p.2) :=
  natMul_raw
