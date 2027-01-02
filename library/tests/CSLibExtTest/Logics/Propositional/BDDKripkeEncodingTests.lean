/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.BDD.KripkeEncoding

/-!
# Tests for BDD encodings of Kripke structures

With bit-width $0$ the leaf `true` represents the set of all states. A representing diagram is
false on every assignment that encodes no state. A two-state structure whose transitions flip the
state, with one atomic proposition true in one state, has a BDD encoding with one current-state
and one next-state variable.
-/

open Cslib Cslib.Logic.LegacyPL

namespace CSLibExtTest.Logics.Propositional.BDDKripkeEncodingTests

-- With width `0`, every assignment encodes the only state, so the leaf `true` represents all
-- states.
example : BDD.RepresentsSet (S := Unit) (n := 0) (fun _ ↦ Fin.elim0) Fin.elim0 (.leaf true)
    Set.univ := by
  refine ⟨by simp [BDD.IsROBDD, BDD.OrderedFrom, BDD.Reduced], fun _ _ _ ↦ rfl, fun σ ↦ ?_⟩
  simp only [BDD.eval, Set.mem_univ, true_and, true_iff]
  exact ⟨(), funext fun i ↦ i.elim0⟩

-- A representing diagram is false on every assignment that encodes no state.
example {S : Type*} {n : ℕ} {enc : S → Fin n → Bool} {v : Fin n → ℕ} {B : BDD} {A : Set S}
    (h : B.RepresentsSet enc v A) {σ : ℕ → Bool} (hσ : ∀ s, (fun i ↦ σ (v i)) ≠ enc s) :
    B.eval σ = false := by
  cases hB : B.eval σ
  · rfl
  · obtain ⟨s, -, hs⟩ := (h.2.2 σ).1 hB
    exact absurd hs (hσ s)

/-- The two-state structure: each transition flips the state, and the one atomic proposition
holds in the state `true`. -/
private def flip : KripkeStructure Bool Unit where
  lts := { Tr := fun s _ t ↦ t = !s }
  initial := Set.univ
  label := fun s _ ↦ s = true

-- A BDD encoding of `flip` with the state as its own one-bit code, current-state variable `0` and
-- next-state variable `1`.
example : KripkeStructure.BDDEncoding flip (n := 1) (fun b _ ↦ b) (fun _ ↦ 0) (fun _ ↦ 1) where
  states := .leaf true
  states_represents := by
    refine ⟨by simp [BDD.IsROBDD, BDD.OrderedFrom, BDD.Reduced], fun _ _ _ ↦ rfl, fun σ ↦ ?_⟩
    simp only [BDD.eval, Set.mem_univ, true_and, true_iff]
    exact ⟨σ 0, rfl⟩
  trans := .node 0 (.node 1 (.leaf false) (.leaf true)) (.node 1 (.leaf true) (.leaf false))
  trans_isROBDD := by simp [BDD.IsROBDD, BDD.OrderedFrom, BDD.Reduced]
  trans_dependsOnly σ τ h := by simp [BDD.eval, (h 0).1, (h 0).2]
  trans_eval σ := by
    simp only [flip, funext_iff, forall_const]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp [BDD.eval, h0, h1]
  label _ := .node 0 (.leaf false) (.leaf true)
  label_represents _ := by
    refine ⟨by simp [BDD.IsROBDD, BDD.OrderedFrom, BDD.Reduced], fun σ τ h ↦ ?_, fun σ ↦ ?_⟩
    · simp [BDD.eval, h 0]
    · simp only [flip, Set.mem_ofPred_eq, funext_iff, forall_const]
      cases h0 : σ 0 <;> simp [BDD.eval, h0]

end CSLibExtTest.Logics.Propositional.BDDKripkeEncodingTests
