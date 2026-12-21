/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.ExistentialAbstraction

/-! # Tests for existential abstraction of Kripke structures -/

namespace Cslib.KripkeStructure.ExistentialAbstractionTests

open CTLStar

-- Both states are initial and alternate forever. Only the second atom distinguishes them.
private def toggle : KripkeStructure Bool Bool where
  lts := ⟨fun s _ t => t = !s⟩
  initial := Set.univ
  label s a := a = false ∨ s = true

private def observed : Set Bool := {false}

private def p : observed := ⟨false, rfl⟩

private def collapsed := toggle.existsAbs observed (fun _ => ()) (fun _ => ⟨false, rfl⟩)

-- Neither concrete state has a self-loop; the abstract state does.
example : () ∈ collapsed.initial ∧ collapsed.lts.Tr () () () :=
  ⟨⟨false, trivial, rfl⟩, false, true, rfl, rfl, rfl⟩

example : ∀ s ∈ toggle.initial, StateSat toggle.lts (fun t (q : observed) => toggle.label t q.val)
    (.forall (.next (.state (.atom p)))) s := by
  refine toggle.existsAbs_preserves_actlStar observed (fun _ => ()) (fun _ => ⟨false, rfl⟩)
    (fun _ _ _ q => iff_of_true (.inl q.property) (.inl q.property)) _
    (.forall (.next (.state (.atom p)))) ?_
  intro a _ run _ _
  exact Or.inl rfl

-- Even the empty family of predicates suffices when the observed label is constant.
example (φ : StateFormula observed) (hφ : φ.IsUniversal) :
    let P : Bool → Fin 0 → Prop := fun _ _ => False
    let N := toggle.existsAbs observed (Set.rangeFactorization P) Set.rangeFactorization_surjective
    (∀ a ∈ N.initial, StateSat N.lts N.label φ a) →
      ∀ s ∈ toggle.initial, StateSat toggle.lts (fun t q => toggle.label t q.val) φ s :=
  toggle.predicateAbstraction_preserves_actlStar observed (n := 0) (fun _ _ => False)
    (fun _ _ _ q => iff_of_true (.inl q.property) (.inl q.property)) φ hφ

-- Observing both atoms breaks agreement, and hence validity transfer for a literal.
example :
    let AP : Set Bool := Set.univ
    let N := toggle.existsAbs AP (fun _ => ()) (fun _ => ⟨true, rfl⟩)
    ∃ φ : StateFormula AP, φ.IsUniversal ∧ (∀ a ∈ N.initial, StateSat N.lts N.label φ a) ∧
      ¬ ∀ s ∈ toggle.initial, StateSat toggle.lts (fun t q => toggle.label t q.val) φ s := by
  intro AP N
  obtain ⟨φ, _, hφ, valid, invalid⟩ := toggle.existsAbs_literal_counterexample AP
    (s := true) (t := false) trivial trivial ⟨true, trivial⟩ (.inr rfl)
    (by simp [toggle])
  exact ⟨φ, hφ, valid, invalid⟩

end Cslib.KripkeStructure.ExistentialAbstractionTests
