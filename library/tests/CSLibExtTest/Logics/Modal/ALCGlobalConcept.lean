/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCGlobalConcept

/-!
# Tests for the global concept of an ALC TBox

Checks of `Cslib.Logic.Modal.ALC.globalConcept` and
`Cslib.Logic.Modal.ALC.Interpretation.modelsTBox_iff_globalConcept`:

* the global concept of the empty TBox is $\top$, of one inclusion $C \sqsubseteq D$ it is
  $\neg C \sqcup D$, and of two inclusions it is the conjunction of the two concepts, with no
  conjunct $\top$;
* in `model`, a two-element interpretation where the concept names are true at single elements,
  the extension of the global concept of $\{A \sqsubseteq B\}$ is not the whole domain and `model`
  does not model the axiom $\widehat C_T \doteq \top$;
* in `model`, the extension of the global concept of $\{A \sqsubseteq A\}$ is the whole domain;
* an interpretation models the axiom $C \doteq D$ exactly when $C$ and $D$ have the same
  extension.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC

namespace ALCGlobalConceptTest

/-- The global concept of the empty TBox is $\top$. -/
example : globalConcept ([] : TBox Bool Unit) = ⊤ := rfl

/-- The global concept of a single inclusion $C \sqsubseteq D$ is $\neg C \sqcup D$. -/
example (C D : Concept Bool Unit) : globalConcept [⟨C, D⟩] = C.not.or D := rfl

/-- The global concept of two inclusions is the conjunction of the two concepts
$\neg C_i \sqcup D_i$, with no conjunct $\top$. -/
example (C₁ D₁ C₂ D₂ : Concept Bool Unit) :
    globalConcept [⟨C₁, D₁⟩, ⟨C₂, D₂⟩] = (C₁.not.or D₁).and (C₂.not.or D₂) := rfl

/-- A two-element interpretation: the concept name `a` is true exactly at the element `a`, and the
single role relates nothing. -/
private def model : Interpretation.{0, 0, 0, 0} Bool Unit Empty where
  Domain := Bool
  nonempty_domain := ⟨false⟩
  modal := ⟨⟨fun _ _ _ ↦ False⟩, fun x a ↦ x = a⟩
  individual := Empty.elim

/-- In `model`, for the TBox $\{A \sqsubseteq B\}$ with `A = .atom true` and `B = .atom false`, the
extension of the global concept is not the whole domain, and `model` does not model the axiom
$\widehat C_T \doteq \top$. -/
example :
    let T : TBox Bool Unit := [⟨.atom true, .atom false⟩]
    (globalConcept T).denotation model.modal ≠ Set.univ ∧
      ¬ model.ModelsTBox (TBox.ofEquivalence (globalConcept T) ⊤) := by
  intro T
  -- The TBox fails at the element `true`, where `A` holds and `B` does not.
  have hT : ¬ model.ModelsTBox T := by
    intro h
    have := h ⟨.atom true, .atom false⟩ (by simp [T]) true rfl
    exact Bool.noConfusion this
  have h := model.modelsTBox_iff_globalConcept T
  exact ⟨fun hu => hT (h.1.2 hu), fun hm => hT (h.2.2 hm)⟩

/-- In `model`, the global concept of `{A ⊑ A}` for `A = .atom true` has the whole domain as its
extension. -/
example :
    (globalConcept ([⟨.atom true, .atom true⟩] : TBox Bool Unit)).denotation model.modal =
      Set.univ :=
  (model.modelsTBox_iff_globalConcept _).1.1 fun g hg x hx => by
    simp only [List.mem_singleton] at hg
    subst hg
    exact hx

/-- An interpretation models the terminological axiom $C \doteq D$ exactly when $C$ and $D$ have
the same extension. -/
example {ConceptName Role Individual : Type}
    (I : Interpretation.{0, 0, 0, 0} ConceptName Role Individual) (C D : Concept ConceptName Role) :
    I.ModelsTBox (TBox.ofEquivalence C D) ↔ C.denotation I.modal = D.denotation I.modal := by
  rw [← Proposition.equiv_iff_denotation_eq, Proposition.equiv_iff_forall_iff]
  simp only [Interpretation.ModelsTBox, TBox.ofEquivalence, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  exact ⟨fun ⟨h₁, h₂⟩ x => ⟨h₁ x, h₂ x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

end ALCGlobalConceptTest
