/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Menger.SetLinkage

/-! # Tests for Menger's theorem for two vertex sets -/

open SimpleGraph StatMech.Combinatorics

-- Without edges, the common vertices of the two sets are the only paths between them.
example {V : Type*} [Finite V] (A : Finset V) :
    Nonempty (MfmLinkage (⊥ : SimpleGraph V) A A A.card) := by
  refine mfm_exists_linkage fun S hS ↦ Finset.card_le_card fun v hv ↦ ?_
  obtain ⟨w, hw, hwS⟩ := hS v v hv hv .nil
  rw [Walk.support_nil, List.mem_singleton] at hw
  exact hw ▸ hwS

-- With weak duality, a largest linkage and a smallest separator have the same size.
example {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    ∃ n, Nonempty (MfmLinkage G A B n) ∧ (∀ m, Nonempty (MfmLinkage G A B m) → m ≤ n) ∧
      ∃ S, MfmIsABSeparator G A B S ∧ S.card = n := by
  classical
  have h : ∃ n, ∃ S, MfmIsABSeparator G A B S ∧ S.card = n :=
    ⟨_, A, fun a _ ha _ p ↦ ⟨a, p.start_mem_support, ha⟩, rfl⟩
  obtain ⟨S, hS, hn⟩ := Nat.find_spec h
  exact ⟨_, mfm_exists_linkage fun S hS ↦ Nat.find_min' h ⟨S, hS, rfl⟩,
    fun _ ⟨L⟩ ↦ hn ▸ mfm_card_le_separator L hS, S, hS, hn⟩
