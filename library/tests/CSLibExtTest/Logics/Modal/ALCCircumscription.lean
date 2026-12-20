/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCCircumscription

/-!
# Tests for circumscribed ALC knowledge bases

No interpretation is preferred to itself, and without minimized names the circumscribed models
are exactly the models of the TBox and the ABox. With one concept name `A` and the TBox `A ⊑ A`,
minimizing `A` leaves it unsatisfiable, since emptying `A` in a model where it holds gives a
preferred model, while letting `A` vary keeps it satisfiable. Without role names a knowledge base
is concept-circumscribed, and a pattern that minimizes a role name is not role-fixing.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC Cslib.Logic.Modal.ALC.Circumscription

namespace ALCCircumscriptionTest

universe u v w d

-- Transporting an extension along a proof that a domain equals itself changes nothing.
private theorem transportedExtension_self {ConceptName : Type u} {Role : Type v}
    {Individual : Type w} (I : Interpretation.{u, v, w, d} ConceptName Role Individual)
    (h : I.Domain = I.Domain) (p : PredicateName ConceptName Role) :
    transportedExtension I I h p = extension I p := by
  ext x
  simp [transportedExtension]

-- No interpretation is preferred to itself: the preference needs a strict decrease.
example {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (K : KnowledgeBase ConceptName Role Individual)
    (I : Interpretation.{u, v, w, d} ConceptName Role Individual) :
    ¬ (circumscribedKnowledgeBase.{u, v, w, d} K).preferred I I := by
  rw [(circumscribedKnowledgeBase.{u, v, w, d} K).preferred_iff]
  rintro ⟨h, -, -, -, p, -, hlt, -⟩
  rw [transportedExtension_self] at hlt
  exact lt_irrefl _ hlt

-- Without minimized names, the circumscribed models are the models of the TBox and the ABox.
private theorem model_iff_of_minimized_empty {ConceptName : Type u} {Role : Type v}
    {Individual : Type w} (K : KnowledgeBase ConceptName Role Individual)
    (hM : K.pattern.minimized = ∅)
    (I : Interpretation.{u, v, w, d} ConceptName Role Individual) :
    (circumscribedKnowledgeBase.{u, v, w, d} K).model I ↔
      I.ModelsTBox K.tbox ∧ I.ModelsABox K.abox := by
  rw [(circumscribedKnowledgeBase.{u, v, w, d} K).model_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hT, hA⟩ => ⟨hT, hA, ?_⟩⟩
  rintro ⟨J, -, -, hJ⟩
  rw [(circumscribedKnowledgeBase.{u, v, w, d} K).preferred_iff] at hJ
  obtain ⟨-, -, -, -, p, hp, -⟩ := hJ
  rw [hM] at hp
  exact hp

-- The discrete order, in which no predicate name has priority over another.
private abbrev discrete (α : Type) : PartialOrder α where
  le := (· = ·)
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h

-- The TBox `A ⊑ A` over the single concept name `A = ()`; every interpretation satisfies it.
private def tbox : TBox Unit Empty := [⟨.atom (), .atom ()⟩]

private theorem modelsTBox (I : Interpretation.{0, 0, 0, 0} Unit Empty Empty) :
    I.ModelsTBox tbox := by
  intro g hg x hx
  simp only [tbox, List.mem_singleton] at hg
  subst hg
  exact hx

private theorem boxPredicates_tbox :
    boxPredicates tbox ([] : ABox Unit Empty Empty) = {Sum.inl ()} := by
  ext p
  simp [boxPredicates, tbox, conceptPredicates]

-- `A` is minimized.
private def minimizing : KnowledgeBase Unit Empty Empty where
  pattern :=
    { minimized := {Sum.inl ()}
      fixed := ∅
      varying := ∅
      minimized_fixed := Set.disjoint_empty _
      minimized_varying := Set.disjoint_empty _
      fixed_varying := Set.disjoint_empty _
      priority := discrete _ }
  tbox := tbox
  abox := []
  partition := by rw [boxPredicates_tbox, Set.union_empty, Set.union_empty]

-- `A` varies.
private def varying : KnowledgeBase Unit Empty Empty where
  pattern :=
    { minimized := ∅
      fixed := ∅
      varying := {Sum.inl ()}
      minimized_fixed := Set.empty_disjoint _
      minimized_varying := Set.empty_disjoint _
      fixed_varying := Set.empty_disjoint _
      priority := discrete _ }
  tbox := tbox
  abox := []
  partition := by rw [boxPredicates_tbox, Set.empty_union, Set.empty_union]

-- Minimizing `A` leaves it unsatisfiable: in a model where `A` holds at `x`, emptying `A` gives
-- a model of the TBox that is preferred.
example : ¬ (circumscribedKnowledgeBase.{0, 0, 0, 0} minimizing).satisfiable (.atom ()) := by
  rw [(circumscribedKnowledgeBase.{0, 0, 0, 0} minimizing).satisfiable_iff]
  rintro ⟨I, hI, x, hx⟩
  rw [(circumscribedKnowledgeBase.{0, 0, 0, 0} minimizing).model_iff] at hI
  apply hI.2.2
  let J : Interpretation.{0, 0, 0, 0} Unit Empty Empty :=
    { I with modal := ⟨I.modal.toFrame, fun _ _ => False⟩ }
  refine ⟨J, modelsTBox J, fun α hα => by simp [minimizing] at hα, ?_⟩
  rw [(circumscribedKnowledgeBase.{0, 0, 0, 0} minimizing).preferred_iff]
  have hJ : extension J (Sum.inl ()) = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h
  have hI' : transportedExtension J I rfl (Sum.inl ()) = extension I (Sum.inl ()) := rfl
  refine ⟨rfl, fun a => a.elim, fun p hp => hp.elim, ?_, ⟨Sum.inl (), rfl, ?_, ?_⟩⟩
  · rintro p rfl hp
    exact (hp (by rw [hJ]; exact Set.empty_subset _)).elim
  · rw [hJ, hI']
    exact Set.empty_ssubset.mpr ⟨x, hx⟩
  · rintro q rfl ⟨_, _, hlt⟩
    exact (hlt.2 hlt.1.symm).elim

-- The interpretation on one element at which `A` holds.
private def allA : Interpretation.{0, 0, 0, 0} Unit Empty Empty where
  Domain := Unit
  nonempty_domain := ⟨()⟩
  modal := ⟨⟨fun r => r.elim⟩, fun _ _ => True⟩
  individual := fun a => a.elim

-- Letting `A` vary keeps it satisfiable.
example : (circumscribedKnowledgeBase.{0, 0, 0, 0} varying).satisfiable (.atom ()) := by
  rw [(circumscribedKnowledgeBase.{0, 0, 0, 0} varying).satisfiable_iff]
  refine ⟨allA, ?_, (), trivial⟩
  rw [model_iff_of_minimized_empty varying rfl]
  exact ⟨modelsTBox allA, fun α hα => by simp [varying] at hα⟩

-- Without role names, every knowledge base is concept-circumscribed.
example (K : KnowledgeBase Unit Empty Empty) :
    (circumscribedKnowledgeBase.{0, 0, 0, 0} K).conceptCircumscribed :=
  (circumscribedKnowledgeBase.{0, 0, 0, 0} K).conceptCircumscribed_iff.mpr fun r => r.elim

-- A pattern that minimizes a role name is not role-fixing.
example {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (K : KnowledgeBase ConceptName Role Individual) (r : Role)
    (hr : Sum.inr r ∈ K.pattern.minimized) :
    ¬ (circumscribedKnowledgeBase.{u, v, w, d} K).roleFixing := fun h =>
  (circumscribedKnowledgeBase.{u, v, w, d} K).roleFixing_iff.mp h r hr

-- A concept-circumscribed pattern is role-fixing and role-minimizing.
example {ConceptName : Type u} {Role : Type v} {Individual : Type w}
    (K : KnowledgeBase ConceptName Role Individual)
    (h : (circumscribedKnowledgeBase.{u, v, w, d} K).conceptCircumscribed) :
    (circumscribedKnowledgeBase.{u, v, w, d} K).roleFixing ∧
      (circumscribedKnowledgeBase.{u, v, w, d} K).roleMinimizing := by
  have h' := (circumscribedKnowledgeBase.{u, v, w, d} K).conceptCircumscribed_iff.mp h
  exact ⟨(circumscribedKnowledgeBase.{u, v, w, d} K).roleFixing_iff.mpr
      fun r hr => h' r (Or.inl hr),
    (circumscribedKnowledgeBase.{u, v, w, d} K).roleMinimizing_iff.mpr
      fun r hr => h' r (Or.inr hr)⟩

end ALCCircumscriptionTest
