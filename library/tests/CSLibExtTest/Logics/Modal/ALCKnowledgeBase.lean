/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCKnowledgeBase
import Mathlib.Data.Fintype.EquivFin

/-!
The knowledge base used below has the ABox `{A₀(0), r₀(0, 1)}`, over names indexed by `ℕ`. The
examples check its individual names, a model that gives the names `0` and `1` distinct denotations,
and that identifying them satisfies both boxes but is no model.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC
open scoped Cslib.Logic

namespace ALCKnowledgeBaseTest

private def base (T : TBox ℕ ℕ) : KnowledgeBase ℕ ℕ ℕ where
  tbox := T
  abox := [.concept (.atom 0) 0, .role 0 0 1]
  exists_eq_atom_of_mem h := by
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨0, rfl⟩
    · simp at h

private theorem individuals_base (T : TBox ℕ ℕ) : (base T).individuals = {0, 1} := by
  ext a
  simp [KnowledgeBase.individuals, ABox.individuals, base, Assertion.individuals]

-- Two elements, all concept names true everywhere and all roles full; `f` interprets the names.
private def full (f : ℕ → Bool) : Interpretation.{0, 0, 0, 0} ℕ ℕ ℕ where
  Domain := Bool
  nonempty_domain := ⟨false⟩
  modal := ⟨⟨fun _ _ _ ↦ True⟩, fun _ _ ↦ True⟩
  individual := f

private theorem full_modelsABox (f : ℕ → Bool) : (full f).ModelsABox (base []).abox := by
  intro α hα
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl <;> trivial

-- The domain is finite, so the infinitely many names outside the ABox share denotations.
example : (full (· == 0)).ModelsKnowledgeBase (base []) := by
  refine ⟨?_, by simp [Interpretation.ModelsTBox, base], full_modelsABox _⟩
  rw [individuals_base]
  simp [Set.InjOn, full]

-- Identifying the names `0` and `1` satisfies both boxes but breaks the unique name assumption.
example : (full fun _ ↦ false).ModelsTBox (base []).tbox ∧
    (full fun _ ↦ false).ModelsABox (base []).abox ∧
    ¬ (full fun _ ↦ false).ModelsKnowledgeBase (base []) := by
  refine ⟨by simp [Interpretation.ModelsTBox, base], full_modelsABox _, fun h ↦ ?_⟩
  have hinj := h.1
  rw [individuals_base] at hinj
  exact absurd (@hinj 0 (by simp) 1 (by simp) rfl) Nat.zero_ne_one

-- Only the denotations of the names in the ABox matter.
example (K : KnowledgeBase ℕ ℕ ℕ) (I : Interpretation.{0, 0, 0, 0} ℕ ℕ ℕ) (f : ℕ → I.Domain)
    (hf : Set.EqOn I.individual f K.individuals) (h : I.ModelsKnowledgeBase K) :
    ({I with individual := f} : Interpretation.{0, 0, 0, 0} ℕ ℕ ℕ).ModelsKnowledgeBase K := by
  refine ⟨h.1.congr hf, h.2.1, fun α hα ↦ ?_⟩
  have hI := h.2.2 α hα
  cases α with
  | concept C a =>
    have ha : I.individual a = f a := hf ⟨_, hα, rfl⟩
    simpa [Assertion.Holds, ha] using hI
  | role r a b =>
    have ha : I.individual a = f a := hf ⟨_, hα, Or.inl rfl⟩
    have hb : I.individual b = f b := hf ⟨_, hα, Or.inr rfl⟩
    simpa [Assertion.Holds, ha, hb] using hI

example : KnowledgeBase.Consistent.{0, 0, 0, 0} (base []) := by
  refine ⟨full (· == 0), ?_, by simp [Interpretation.ModelsTBox, base], full_modelsABox _⟩
  rw [individuals_base]
  simp [Set.InjOn, full]

-- The TBox `{A₀ ⊑ ⊥}` contradicts the assertion `A₀(0)`.
example : ¬ KnowledgeBase.Consistent.{0, 0, 0, 0} (base [⟨.atom 0, .false⟩]) := by
  rintro ⟨I, _, hT, hA⟩
  exact hT ⟨.atom 0, .false⟩ (by simp [base]) _ (hA (.concept (.atom 0) 0) (by simp [base]))

-- An assertion of a compound concept is not allowed in the ABox of a knowledge base.
example : ¬ ∃ K : KnowledgeBase ℕ ℕ ℕ, K.abox = [.concept (.not (.atom 0)) 0] := by
  rintro ⟨K, hK⟩
  obtain ⟨_, hP⟩ := K.exists_eq_atom_of_mem (C := .not (.atom 0)) (a := 0) (by simp [hK])
  cases hP

example : (base [⟨.atom 0, .true⟩]).IsEL := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨.atom 0, .top⟩

example : ¬ (base [⟨.atom 0, .false⟩]).IsEL := by
  intro h
  cases (h ⟨.atom 0, .false⟩ (by simp [base])).2

end ALCKnowledgeBaseTest
