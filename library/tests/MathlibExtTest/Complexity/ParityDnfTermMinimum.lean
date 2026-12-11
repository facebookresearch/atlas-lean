/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityDnfTermMinimum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example :
    let T := (Finset (Fin 3) × BoolCube 3) × (Finset (Fin 0) × BoolCube 0)
    let good := fun D : Finset T => ∀ (x : BoolCube 3) (y : BoolCube 0),
      (∃ t∈D,(∀ i∈t.1.1,x i=t.1.2 i) ∧ ∀ j∈t.2.1,y j=t.2.2 j) ↔ cubeChi 3 univ x=1
    ∀ D,good D → 4 ≤ D.card := by
  intro T good D h
  exact (parity_dnf_term_minimum 2 0).2.2 ⟨D,h,rfl⟩
