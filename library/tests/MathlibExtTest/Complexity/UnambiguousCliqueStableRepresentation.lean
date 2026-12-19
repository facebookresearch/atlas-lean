/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnambiguousCliqueStableRepresentation
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {X Y : Type*} (A : X → Bool) (B : Y → Bool) :=
  (unambiguous_clique_stable_representation (fun x y => A x && B y) 1).mp
    ⟨fun _ => {x | A x=true},fun _ => {y | B y=true},by simp,fun _ _ _ _ _ _ _ _ => Subsingleton.elim ..⟩
