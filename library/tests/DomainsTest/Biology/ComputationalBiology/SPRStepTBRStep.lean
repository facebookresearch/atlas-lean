/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SPRStepTBRStep
import Mathlib.Data.Fin.VecNotation

/-! # Tests that an SPR move is a TBR move -/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}

-- One SPR move is a TBR sequence of length one, so the TBR distance is at most one.
private theorem reach_one (h : T.IsSPRStep T') : TBRReachIn 1 T T' :=
  ⟨![T, T'], rfl, ⟨.refl, fun _ => rfl⟩, fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact h.isTBRStep⟩

example (h : T.IsSPRStep T') : tbrDist T T' ≤ 1 := Nat.sInf_le (reach_one h)
