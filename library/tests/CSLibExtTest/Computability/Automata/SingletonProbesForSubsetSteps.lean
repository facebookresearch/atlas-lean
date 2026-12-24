/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SingletonProbesForSubsetSteps
public meta import CSLibExt.Computability.Automata.SingletonProbesForSubsetSteps

open SubsetProbes
example : ¬(∀ R S : Bool → Set Bool,
    (∀ U ∈ ({Set.univ} : Set (Set Bool)), (machine R).stepSet U ()=(machine S).stepSet U ()) →
      R=S) := by
  rw [identifies]; intro h; have he : ({false} : Set Bool)=Set.univ := h false
  have mem : true ∈ ({false} : Set Bool) := he ▸ Set.mem_univ true
  simp at mem
