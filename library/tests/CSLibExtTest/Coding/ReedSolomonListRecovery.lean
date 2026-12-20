/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedSolomonListRecovery
import Mathlib.Algebra.Field.ZMod

open Finset Polynomial Cslib.CodingTheory Cslib.CodingTheory.ReedSolomon

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F := ZMod 11
private def a (i : Fin 8) : F := i.val
private lemma ha : Function.Injective a := by decide +kernel

-- Exactly at the square-root boundary: eight coordinates, two entries per list,
-- affine polynomials, and four required agreements.
open scoped Classical in
example : IsListRecoverable
    (univ.filter (fun v : Fin 8 → F ↦ v ∈ code a 2)) (1 / 2) 2 (8 ^ 5) := by
  apply isListRecoverable_code ha <;> norm_num [Set.mem_Icc]

-- The two-element lists cannot be replaced by a single received word. Both constant
-- words match everywhere, whereas the identity polynomial agrees on only two coordinates.
private def hits (v : Fin 8 → F) := (univ.filter fun i ↦ v i ∈ ({0, 1} : Finset F)).card
example : hits (fun _ ↦ 0) = 8 ∧ hits (fun _ ↦ 1) = 8 ∧ hits a = 2 := by decide +kernel
