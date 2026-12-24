/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.IdenticalCommunicatingMachines

/-! # Tests for undecidability of boundedness and finiteness of the reachability tree -/

open Cslib.Decidability (TM2Decidable)
open Cslib.CommunicatingFiniteStateMachines

example : ¬TM2Decidable (fun x : Machine × Configuration ↦
    (reachableConfigurations x.1 x.2).Finite) := by
  intro h
  exact not_tm2Decidable_boundedness_and_finiteReachabilityTree.1
    ⟨_, h, fun _ _ _ _ ↦ Iff.rfl⟩

example : ¬TM2Decidable (fun x : Machine × Configuration ↦
    (reachabilityTree x.1 x.2).Finite) := by
  intro h
  exact not_tm2Decidable_boundedness_and_finiteReachabilityTree.2.1
    ⟨_, h, fun _ _ _ _ ↦ Iff.rfl⟩

example : ¬TM2Decidable (fun M : Machine ↦ (reachableConfigurations M M.emptyStart).Finite) := by
  intro h
  exact not_tm2Decidable_boundedness_and_finiteReachabilityTree.2.2.1
    ⟨_, h, fun _ _ ↦ Iff.rfl⟩

example : ¬TM2Decidable (fun M : Machine ↦ (reachabilityTree M M.emptyStart).Finite) := by
  intro h
  exact not_tm2Decidable_boundedness_and_finiteReachabilityTree.2.2.2
    ⟨_, h, fun _ _ ↦ Iff.rfl⟩
