/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.DPLLT.Step

/-!
# Theory propagation, conflict and clause changes for ground equalities
-/

namespace Cslib.Algorithms.SAT.DPLLT.Tests

open FirstOrder Cslib.Logic.LegacyPL AbstractDPLL

private abbrev L := Language.empty[[ℕ]]

-- Index i names the atomic sentence cᵢ = cᵢ.
private def names : ℕ ↪ {φ : L.Sentence // φ.IsAtomic} where
  toFun i := ⟨_, .equal (Language.empty.con i).term (Language.empty.con i).term⟩
  inj' := by
    intro i j h
    have e := congrArg Subtype.val h
    injection e with _ eq
    injection eq with _ eq'
    exact Sum.inr.inj eq'

private def F : Finset CNFClause := {[(0, false)]}

private def positive : Trail := Trail.empty.push (0, true) false (by simp)

-- Only the negative literal occurs, but the empty trail entails the positive one.
private theorem propagate : Step ∅ names false (.active Trail.empty F) (.active positive F) := by
  apply Step.theoryPropagate (l := (0, true))
  · apply Language.Theory.models_sentence_iff.mpr
    intro N
    change N ⊨ (Language.empty.con 0).term.bdEqual (Language.empty.con 0).term
    exact Eq.refl _
  · exact ⟨[(0, false)], by simp [F], by simp [CNFClause.vars]⟩

example : Step ∅ names true (.active Trail.empty F) (.active positive F) :=
  propagate.toFull

-- Unit propagation can still use the negative sign on propositional grounds.
example : Step ∅ names false (.active Trail.empty F)
    (.active (Trail.empty.push (0, false) false (by simp)) F) :=
  .unitPropagate (c := [(0, false)]) (by simp [F]) (by simp) (by simp [Trail.Falsifies]) (by simp)

example : Step ∅ names false (.active Trail.empty F)
    (.active (Trail.empty.push (0, true) true (by simp)) F) :=
  .decide (by simp [F, CNFClause.vars]) (by simp)

-- The complement is now present and no decision has been made.
example : Step ∅ names false (.active positive F) .fail :=
  .fail (c := [(0, false)]) (by simp [F]) (by simp [Trail.Falsifies, positive])
    (by simp [positive])

private theorem reason (db : Finset CNFClause) : theoryWithClauses ∅ (Subtype.val ∘ names) db ⊨ᵇ
    clauseSentence (Subtype.val ∘ names) [(0, true)] := by
  apply Language.Theory.models_sentence_iff.mpr
  intro N
  apply (Language.Sentence.realize_sup N).mpr
  exact .inl (Eq.refl _)

-- Cutting before the decision permits reasserting the equality without a decision mark.
example : Step ∅ names false
    (.active (Trail.empty.push (0, true) true (by simp)) F) (.active positive F) := by
  exact .backjump (c := [(0, false)]) (K := Trail.empty) (d := (0, true)) (suffix := [])
    (l := (0, true)) rfl (by simp [F]) (by simp [Trail.Falsifies]) (reason F)
    (by simp) (by simp [Trail.Falsifies]) (by simp) (by simp)

-- The database is empty, so learning the valid equality uses the atom on the trail.
private def learned : Finset CNFClause := insert [(0, true)] ∅

private theorem learn : Step ∅ names true (.active positive ∅) (.active positive learned) :=
  .learn rfl (by simp [positive, CNFClause.vars]) (reason ∅)

example : Step ∅ names true (.active positive learned) (.active positive ∅) :=
  .forget rfl (reason ∅)

example (N : Type) [L.Structure N] [Nonempty N] :
    N ⊨ theoryWithClauses ∅ (Subtype.val ∘ names) ∅ ↔
      N ⊨ theoryWithClauses ∅ (Subtype.val ∘ names) learned :=
  learn.models_iff N

example : Step ∅ names true (.active positive F) (.active Trail.empty F) :=
  Step.of_abstractDPLL _ _ (.restart rfl)

#print axioms Cslib.Algorithms.SAT.DPLLT.Step.of_abstractDPLL
#print axioms Cslib.Algorithms.SAT.DPLLT.Step.models_iff

end Cslib.Algorithms.SAT.DPLLT.Tests
