/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.PreferredExtensions

/-!
# Tests for preferred and stable extensions

In the framework where `true` attacks `false`, the set `{true}` is stable and therefore preferred;
every framework on two arguments has a preferred extension; and the fundamental lemma adds an
acceptable argument to the empty set. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.Planning.Argumentation

namespace CSLibExtTest.Planning.PreferredExtensions

/-- `true` attacks `false`. -/
def oneAttack : Digraph Bool := ⟨fun x y => x = true ∧ y = false⟩

/-- The set `{true}` is stable, hence preferred. -/
example : StableExtension oneAttack {true} ∧ PreferredExtension oneAttack {true} := by
  have h : StableExtension oneAttack {true} := by
    refine ⟨?_, fun a ha => ⟨true, rfl, ?_⟩⟩
    · rintro x rfl ⟨y, rfl, hy⟩
      simp [oneAttack] at hy
    · cases a
      · simp [oneAttack]
      · exact absurd rfl ha
  exact ⟨h, h.preferredExtension⟩

/-- Every framework on two arguments has a preferred extension. -/
example (G : Digraph Bool) : ∃ P, PreferredExtension G P := exists_preferredExtension G

/-- `true` is unattacked, so `{true}` is admissible by the fundamental lemma. -/
example : Admissible oneAttack (insert true ∅) := by
  have hacc : Acceptable oneAttack ∅ true := by
    intro b hb
    simp [oneAttack] at hb
  exact (admissible_insert_and_acceptable (admissible_empty _) hacc hacc).1

end CSLibExtTest.Planning.PreferredExtensions
