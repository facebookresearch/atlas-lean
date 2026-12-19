/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.HintikkaSet

/-! Hintikka sets for the propositional tableau rule table. -/

namespace Cslib.Logic.PL.Tableau

private abbrev P : Formula Bool := .atom false
private abbrev Q : Formula Bool := .atom true

-- The alpha and beta conditions, row by row of the classification of formulas.
example {H : Set (Formula Bool)} (h : IsHintikkaSet H) (F G : Formula Bool) :
    (F.and G ∈ H → F ∈ H ∧ G ∈ H) ∧
    ((F.or G).neg ∈ H → F.neg ∈ H ∧ G.neg ∈ H) ∧
    ((F.imp G).neg ∈ H → F ∈ H ∧ G.neg ∈ H) ∧
    ((F.and G).neg ∈ H → F.neg ∈ H ∨ G.neg ∈ H) ∧
    (F.or G ∈ H → F ∈ H ∨ G ∈ H) ∧
    (F.imp G ∈ H → F.neg ∈ H ∨ G ∈ H) := by
  refine ⟨fun hF => h.alpha _ _ _ hF ?_, fun hF => h.alpha _ _ _ hF ?_,
    fun hF => h.alpha _ _ _ hF ?_, fun hF => h.beta _ _ _ hF ?_, fun hF => h.beta _ _ _ hF ?_,
    fun hF => h.beta _ _ _ hF ?_⟩ <;>
  simp [propositionalTableau_rule_eq_some_iff]

-- The empty set is a Hintikka set.
example : IsHintikkaSet (∅ : Set (Formula Bool)) :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

-- Unlike the unary tableau rule for `¬⊥`, the conditions do not ask for `⊤` beside `¬⊥`.
example : IsHintikkaSet ({.neg .bot} : Set (Formula Bool)) ∧
    (.top : Formula Bool) ∉ ({.neg .bot} : Set (Formula Bool)) := by
  refine ⟨⟨by simp, by simp, by simp, by simp, ?_, ?_⟩, by simp⟩ <;>
  · intro F G₁ G₂ hF hr
    simp only [Set.mem_singleton_iff] at hF
    subst hF
    simp [propositionalTableau_rule_eq_some_iff] at hr

-- Sets that each break one of the first three conditions, and only it.
example : ¬ IsHintikkaSet ({P, .neg P} : Set (Formula Bool)) := fun h =>
  h.atom_neg_not_mem false (by simp) (by simp)

example : ¬ IsHintikkaSet ({.bot} : Set (Formula Bool)) := fun h => h.bot_not_mem (by simp)

example : ¬ IsHintikkaSet ({.neg .top} : Set (Formula Bool)) := fun h =>
  h.neg_top_not_mem (by simp)

example : ¬ IsHintikkaSet ({.neg (.neg P)} : Set (Formula Bool)) := fun h => by
  simpa using h.mem_of_neg_neg_mem P (by simp)

-- A double negation needs the formula it negates twice.
example : IsHintikkaSet ({.neg (.neg P), P} : Set (Formula Bool)) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;>
  · intro F G₁ G₂ hF hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl <;> simp [propositionalTableau_rule_eq_some_iff] at hr

-- A conjunction needs both conjuncts, a disjunction one disjunct.
example : IsHintikkaSet ({.and P Q, P, Q} : Set (Formula Bool)) := by
  refine ⟨by simp, by simp, by simp, by simp, fun F G₁ G₂ hF hr => ?_, fun F G₁ G₂ hF hr => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl <;> simp [propositionalTableau_rule_eq_some_iff] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl <;> simp [propositionalTableau_rule_eq_some_iff] at hr

example : ¬ IsHintikkaSet ({.and P Q, P} : Set (Formula Bool)) := fun h => by
  simpa using (h.alpha (.and P Q) P Q (by simp) (by simp [propositionalTableau_rule_eq_some_iff])).2

example : IsHintikkaSet ({.or P Q, Q} : Set (Formula Bool)) := by
  refine ⟨by simp, by simp, by simp, by simp, fun F G₁ G₂ hF hr => ?_, fun F G₁ G₂ hF hr => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl <;> simp [propositionalTableau_rule_eq_some_iff] at hr
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl <;> simp [propositionalTableau_rule_eq_some_iff] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp

example : ¬ IsHintikkaSet ({.or P Q} : Set (Formula Bool)) := fun h => by
  simpa using h.beta (.or P Q) P Q (by simp) (by simp [propositionalTableau_rule_eq_some_iff])

end Cslib.Logic.PL.Tableau
