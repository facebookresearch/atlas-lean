/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PolyTime

/-! Regression tests for the polynomial-time Pauli form of the Feynman–Kitaev Hamiltonian. -/

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm
open Cslib.Complexity.Classes.QMA.FeynmanKitaev.PolyTime
open Cslib.Complexity.Classes.QMA.LocalityReduction (PauliLetter)
open Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime (letterDecode decodeString decodeHam)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

-- Letter codes are the bit pairs $(x, z)$ of the letters.
example : letterDecode (true, false) = PauliLetter.X := rfl
example : letterDecode (true, true) = PauliLetter.Y := rfl
example : letterDecode (false, true) = PauliLetter.Z := rfl
example : decodeString [(3, (true, true)), (5, (false, true))] =
    [(3, PauliLetter.Y), (5, PauliLetter.Z)] := rfl

-- Scaling only multiplies the denominator; the empty sum is zero.
example : scaleEnc 2 (true, 3, 5) = (true, 3, 20) := rfl
example : sumEnc [] = zeroEnc := rfl
example : toRat (sumEnc [(false, 1, 2), (true, 1, 3)]) = 1 / 6 := by
  rw [toRat_sumEnc]
  norm_num [toRat]

-- Rows with a zero numerator are dropped, whatever the denominator.
example : termRow (true, 0, 7) [(1, (true, false))] = [] := rfl
example : termRow (true, 2, 7) [(1, (true, false))] = [((true, 2, 7), [(1, (true, false))])] := rfl

-- An encoding with nonzero denominator is zero exactly when its numerator is.
example : toRat (true, 0, 3) = 0 := (toRat_eq_zero_iff (by decide)).mpr rfl

-- A label string at a coordinate with label $(0, 0)$ is empty; otherwise it names the address.
example : letterEnc [4, 9] (![0, 1] : Fin 2 → ZMod 2) ![0, 1] 0 = [] := rfl
example : letterEnc [4, 9] (![0, 1] : Fin 2 → ZMod 2) ![0, 1] 1 = [(9, (true, true))] := rfl

-- The encoded expansion decodes to the Pauli expansion, literally.
example (x : List Bool) (m a : ℕ) (gs : List QGate) :
    decodeHam (fkPauliTermsEnc x m a gs) = fkPauliTerms x m a gs :=
  decodeHam_fkPauliTermsEnc x m a gs

-- Polynomial time with the ancilla count in unary, and polynomial output size.
example : IsPolyTime (fun p : List Bool × ℕ × List Bool × List QGate =>
    fkPauliTermsEnc p.1 p.2.1 p.2.2.1.length p.2.2.2) := isPolyTime_fkPauliTermsEnc
example : ∃ q : Polynomial ℕ, ∀ (x : List Bool) (m : ℕ) (u : List Bool) (gs : List QGate),
    (bitEncode (fkPauliTermsEnc x m u.length gs)).length ≤
      q.eval (bitEncode (x, m, u, gs)).length := length_fkPauliTermsEnc_le
