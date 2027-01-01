/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree.Amortized
meta import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree.PreferredPathMachine

/-! These tests specialize the uniform replay bound to empty forests and a weighted path. -/

namespace Cslib.Algorithms.Lean.LinkCutTree.SplayForest

private structure Word where
  letters : List Nat
  deriving DecidableEq

private instance wordMonoid : Monoid Word where
  one := ⟨[]⟩
  mul a b := ⟨a.letters ++ b.letters⟩
  one_mul a := by cases a; rfl
  mul_one a := congrArg Word.mk (List.append_nil a.letters)
  mul_assoc a b c := congrArg Word.mk (List.append_assoc a.letters b.letters c.letters)

private def ops : List (Call Word) :=
  [.makeTree, .makeTree, .makeTree, .link 1 0 ⟨[1]⟩, .link 2 1 ⟨[2]⟩, .pathAggregate 2,
   .cut 1, .findRoot 2, .pathAggregate 2]

private def expected : List (Answer Word) :=
  [.vertex 0, .vertex 1, .vertex 2, .done, .done, .aggregate ⟨[1, 2]⟩, .done, .vertex 1,
   .aggregate ⟨[2]⟩]

#guard (replay specStep {} ops).map (fun (s, out) => (s.count, out)) == some (3, expected)

private theorem pointer_observation :
    (replay step ({} : Heap Word) ops).map Prod.snd = some expected := by decide

example : ∃ C : Nat, ∀ s out, replay specStep {} ops = some (s, out) →
    out = expected ∧ ∃ h, replay step {} ops = some (h, out) ∧ Represents h s ∧
      h.work ≤ C * 9 * (1 + s.count.log2) := by
  obtain ⟨C, cost⟩ := logarithmic_amortized_cost
  refine ⟨C, ?_⟩
  intro s out legal
  obtain ⟨h, run, rep, bound⟩ := cost ops s out legal
  have result := pointer_observation
  rw [run] at result
  exact ⟨Option.some.inj result, h, run, rep, bound⟩

example {M : Type} [Monoid M] : ∃ h : Heap M,
    replay step {} [] = some (h, []) ∧ Represents h {} ∧ h.work = 0 := by
  obtain ⟨_, cost⟩ := logarithmic_amortized_cost
  obtain ⟨h, run, rep, bound⟩ := cost ([] : List (Call M)) {} [] rfl
  exact ⟨h, run, rep, Nat.eq_zero_of_le_zero (by simpa using bound)⟩

end Cslib.Algorithms.Lean.LinkCutTree.SplayForest
