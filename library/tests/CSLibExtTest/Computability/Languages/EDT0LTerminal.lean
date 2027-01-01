/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.EDT0L

/-!
# EDT0L control that rewrites a terminal

In the free-monoid definition the start can be a terminal even when a table changes it.
A one-state control accepts every number of flips, including zero.
-/

namespace Cslib.Language.EDT0L

open FreeMonoid

private def flipSystem : System Bool Bool Unit Unit where
  finiteAlphabet := inferInstance
  terminal := Function.Embedding.refl Bool
  start := false
  control := {
    finiteLabels := inferInstance
    finiteStates := inferInstance
    automaton := { step := fun _ _ => Set.univ, start := Set.univ, accept := Set.univ }
    label := fun _ => FreeMonoid.map Bool.not }
  terminal_output _ _ := by
    suffices ∀ u : FreeMonoid Bool, ∃ v : List Bool, ofList (v.map id) = u from this _
    exact fun u => ⟨u.toList, by rw [List.map_id, ofList_toList]⟩

example : IsEDT0L flipSystem.language := ⟨Bool, Unit, Unit, flipSystem, rfl⟩

example : [true] ∈ flipSystem.language := by
  refine ⟨[()], NFA.accepts_iff_exists_path.mpr ?_, rfl⟩
  exact ⟨(), trivial, (), trivial, ⟨.cons () () () () [] trivial (.nil ())⟩⟩

example : ¬ flipSystem.FixesTerminals := fun h => Bool.noConfusion (of_injective (h () false))

end Cslib.Language.EDT0L
