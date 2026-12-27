/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.DisjunctiveExistentialRules
import CSLibExt.ComputerScience.ConjunctiveQueryAnswers

/-! # Disjunctive dependencies and source rewritings -/

open Cslib.Databases Cslib.Databases.TgdEgdChase
open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.DisjunctiveExistentialRule

-- Specializing a classical consequence to a database with standard names gives a Boolean answer.
example (F : List Atom) (q : Query) (D : Cslib.Databases.ConjunctiveQueries.DB)
    (h : Entails F ∅ {q}) (hF : ∃ σ, Satisfies D ⟨[], F⟩ σ) : [] ∈ answers D q := by
  obtain ⟨σ, hσ⟩ := hF
  specialize h ℕ id (fun p => ↑(D p))
  simp only [Set.mem_singleton_iff, exists_eq_left] at h
  obtain ⟨hq, τ, hτ⟩ := h ⟨σ, hσ⟩ (by simp)
  exact mem_answers.mpr ⟨τ, hτ, by simp [hq]⟩

-- A witness for the head-only variable can differ from the body match. The shared variable
-- and the constant must keep their values across the implication.
example :
    let B : List Atom := [(0, [.var 0])]
    let H : List Atom := [(1, [.var 0, .var 1, .const 2])]
    let rule : DisjunctiveExistentialRule :=
      ⟨B, {H}, by simp [B], by simp, by simp [H], by simp⟩
    Entails [(0, [.const 3])] {rule} {⟨[], [(1, [.const 3, .var 1, .const 2])]⟩} := by
  intro B H rule α c D holds hF hR
  obtain ⟨σ, hσ⟩ := hF
  obtain ⟨K, hK, τ, hτ, hk⟩ := hR rule (by simp) (fun _ => c 3) (by
    intro a ha
    have : a = (0, [.var 0]) := List.mem_singleton.mp ha
    subst a
    exact hσ (0, [.const 3]) (by simp))
  have hKH : K = H := Finset.mem_singleton.mp hK
  subst K
  have ht : τ 0 = c 3 := hτ 0 (by simp [TGD.univVars, atomVars, rule, B, Term.vars])
  refine ⟨_, Set.mem_singleton _, rfl, τ, ?_⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  simpa [ht] using hk (1, [.var 0, .var 1, .const 2]) (by simp [H])

-- Sharing a head-only variable between distinct alternatives violates freshness.
example (r : DisjunctiveExistentialRule) (H K : List Atom) (hH : H ∈ r.heads)
    (hK : K ∈ r.heads) (z : ℕ) (hz : z ∈ (TGD.mk r.body H).exVars)
    (hz' : z ∈ (TGD.mk r.body K).exVars) : H = K := by
  by_contra h
  exact r.fresh H hH K hK h z hz hz'
