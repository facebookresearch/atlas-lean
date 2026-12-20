/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CylinderCoverConjunctionGrowth
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (C : Type) [Finite C] :=
  cylinder_cover_conjunction_growth (k := 2) (fun x : Fin 2 → Bool => decide (∃ j, x j=true))
    (fun _ => false) (by simp) (fun i => ⟨fun j => decide (j=i),by simp,
      fun j h => by simp [h]⟩) C
