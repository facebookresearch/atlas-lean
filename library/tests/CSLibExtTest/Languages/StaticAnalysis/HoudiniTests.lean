/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.Houdini
import Mathlib.Data.Finset.Card

/-! # Tests for inductiveness of a Houdini candidate conjunction -/

namespace Cslib.StaticAnalysis.Houdini.Tests

private abbrev Store := Bool × Bool
private def names : Finset Bool := {false, true}
private def first : names := ⟨false, by simp [names]⟩
private def second : names := ⟨true, by simp [names]⟩
private def both : Finset names := {first, second}

private def p (i : names) : Set Store := {s | (if i.val then s.2 else s.1) = true}
private def entry : Set Store := {(true, true)}
private def swap (s t : Store) : Prop := t = s.swap
private def secondTrue : Set Store := {s | s.2 = true}

private theorem mem_both (s : Store) :
    s ∈ candidateConjunction p both ↔ s.1 = true ∧ s.2 = true := by
  simp [candidateConjunction, both, first, second, p]

private theorem mem_first (s : Store) : s ∈ candidateConjunction p {first} ↔ s.1 = true := by
  simp [candidateConjunction, first, p]

private theorem mem_second (s : Store) : s ∈ candidateConjunction p {second} ↔ s.2 = true := by
  simp [candidateConjunction, second, p]

-- Swapping the variables preserves the whole conjunction but neither candidate alone.
example : IsInductiveConjunction p both entry Set.univ swap := by
  rw [isInductiveConjunction_iff]
  constructor
  · rintro s (hs : s = (true, true))
    subst s
    exact (mem_both _).2 ⟨rfl, rfl⟩
  · rintro s t ⟨hs, _, (hst : t = s.swap)⟩
    subst t
    obtain ⟨hx, hy⟩ := (mem_both _).1 hs
    exact (mem_both _).2 ⟨hy, hx⟩

example : ¬ IsInductiveConjunction p {first} entry Set.univ swap := by
  intro h
  have ht := ((isInductiveConjunction_iff ..).1 h).2 (true, false) (false, true)
    ⟨(mem_first _).2 rfl, Set.mem_univ _, rfl⟩
  exact Bool.noConfusion ((mem_first _).1 ht)

example : ¬ IsInductiveConjunction p {second} entry Set.univ swap := by
  intro h
  have ht := ((isInductiveConjunction_iff ..).1 h).2 (false, true) (true, false)
    ⟨(mem_second _).2 rfl, Set.mem_univ _, rfl⟩
  exact Bool.noConfusion ((mem_second _).1 ht)

-- The guard is evaluated at the source: it rules out the first singleton's counterexample.
example : IsInductiveConjunction p {first} entry secondTrue swap := by
  rw [isInductiveConjunction_iff]
  constructor
  · rintro s (hs : s = (true, true))
    subst s
    exact (mem_first _).2 rfl
  · rintro s t ⟨_, (hg : s.2 = true), (hst : t = s.swap)⟩
    subst t
    exact (mem_first _).2 hg

-- With no possible transition, a bad entry still refutes initiation.
example : ¬ IsInductiveConjunction p {first} Set.univ ∅ swap := by
  intro h
  have hs := ((isInductiveConjunction_iff ..).1 h).1 (false, true) (Set.mem_univ _)
  exact Bool.noConfusion ((mem_first _).1 hs)

example (I G : Set Store) (T : Store → Store → Prop) : IsInductiveConjunction p ∅ I G T := by
  simp [isInductiveConjunction_iff]

-- Two names remain distinct even with identical interpretations.
example : both.card = 2 := by decide

example (P : Set Store) : candidateConjunction (fun _ => P) both = P := by
  ext s
  simp [candidateConjunction, both]

end Cslib.StaticAnalysis.Houdini.Tests
