/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SubspaceListCorrection
import Mathlib.Data.Fin.VecNotation

/-! # Restriction-vote diagnostics

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.12(1)–(2), p. 276; these four-point votes and the deficient-rank target collision are tests devised here, not examples in the exercise.
-/

open Finset Coding.SubspaceList
private abbrev F := ZMod 2
private abbrev X := Fin 2 → F
private def basisCols (i : Fin 2) : X := Pi.single i 1
private def damaged (x : X) : F := if x = 0 then 1 else x 0

-- One global corruption; the same enumerated restriction label works for every x and z.
example : (labels basisCols).card = 4 ∧ (basisCols, ![1, 0]) ∈ labels basisCols ∧
    ∀ x z, decode damaged (basisCols, ![1, 0]) x z = x 0 := by decide

-- At exactly half the full restriction distance from zero, omitting a clean point can
-- leave two bad votes out of three, whereas omitting a bad point leaves only one.
example : (univ.filter fun x : X ↦ x 0 ≠ 0).card = 2 ∧
    (univ.filter fun x : X ↦ 1 - x 0 ≠ 0).card = 2 ∧
    candidate (fun x : X ↦ x 0) basisCols 0 0 = 1 ∧
    candidate (fun x : X ↦ 1 - x 0) basisCols 0 0 = 0 := by decide

-- On a zero map the single nonzero parameter queries x itself. In dimension one the
-- zero word and the identity word agree everywhere outside x=1 and have identical
-- restrictions to the image. Without the physical target query they are indistinguishable.
example : let x : Fin 1 → F := fun _ ↦ 1
    let V : Fin 1 → Fin 1 → F := 0
    x + eval V x = x ∧ (∀ u : Fin 1 → F, u ≠ x → u 0 = 0) ∧
    (∀ y : Fin 1 → F, eval V y 0 = 0) ∧
    candidate (fun _ ↦ 0) V 0 x = 0 ∧ candidate (fun u ↦ u 0) V 0 x = 1 := by decide
