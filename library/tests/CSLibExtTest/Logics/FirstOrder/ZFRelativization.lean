/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ZFRelativization

open Cslib.Logic.FOL FirstOrder FirstOrder.Language

private def equalsParameter : Language.graph.Formula (Fin 1) :=
  ((Term.var (.inr 0)).bdEqual (Term.var (.inl 0)) : Language.graph.BoundedFormula (Fin 1) 1).ex

private def singletonClass (a : ZFSet.{0}) : RelativizationDomain :=
  .definableClass ((Term.var (.inr ())).equal (Term.var (.inl (0 : Fin 1)))) (fun _ ↦ a)

-- The witness must lie in the ZF set, but the free variable is assigned in the ambient universe.
example (w a : ZFSet.{0}) : (RelativizationDomain.set w).Holds equalsParameter (fun _ ↦ a) ↔
    a ∈ w := by
  change (¬ ∀ x : ZFSet, x ∈ w → x = a → False) ↔ a ∈ w
  simp

-- The class parameter is not captured by the existential or confused with the free variable.
example (a b : ZFSet.{0}) : (singletonClass a).Holds equalsParameter (fun _ ↦ b) ↔ a = b := by
  change (¬ ∀ x : ZFSet, x = a → x = b → False) ↔ a = b
  simp

example : (RelativizationDomain.set ({∅} : ZFSet.{0})).IsTransitiveModel ∅ := by
  refine ⟨⟨∅, ZFSet.mem_singleton.mpr rfl⟩, ?_, ?_⟩
  · intro y hy z hz
    rw [ZFSet.mem_singleton] at hy
    subst y
    exact (ZFSet.notMem_empty z hz).elim
  · intro _ h
    exact (Set.notMem_empty _ h).elim

example : ¬ (RelativizationDomain.set (∅ : ZFSet.{0})).IsTransitiveModel ∅ := by
  rintro ⟨⟨x, hx⟩, _⟩
  exact ZFSet.notMem_empty x hx

example : ¬ (singletonClass ({∅} : ZFSet.{0})).IsTransitiveModel ∅ := by
  intro h
  have h' := h.2.1 (x := ∅) (y := {∅}) (ZFSet.mem_singleton.mpr rfl) rfl
  change (∅ : ZFSet.{0}) = {∅} at h'
  have hm : (∅ : ZFSet.{0}) ∈ {∅} := ZFSet.mem_singleton.mpr rfl
  rw [← h'] at hm
  exact ZFSet.notMem_empty ∅ hm
