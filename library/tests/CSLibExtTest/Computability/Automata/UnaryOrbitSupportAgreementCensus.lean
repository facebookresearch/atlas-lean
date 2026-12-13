/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UnaryOrbitSupportAgreementCensus
public meta import CSLibExt.Computability.Automata.UnaryOrbitSupportAgreementCensus

import Mathlib.Tactic
open OrbitCensus
example : ¬see (fun x : Fin 3 => x) 1 2 := by
  rintro ⟨k,h⟩; change id^[k] (1:Fin 3)=2 at h; rw [Function.iterate_id] at h
  exact (by decide : (1:Fin 3)≠2) h
private def old : Fin 3 → Fin 3 := ![1,2,1]
private def other : Fin 3 → Fin 3 := ![2,2,1]
example : ∀ x y, see old x y ↔ see other x y := by
  apply (OrbitCensus.rows old other).mpr
  have cover (x : Fin 3) (lo : x≠0) (y : Fin 3) (m : see old x y) : see other x y := by
    obtain ⟨k,rfl⟩:=m; use k
    change other^[k] x = old^[k] x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      have alive : old^[k] x≠0 := by
        cases k with
        | zero => exact lo
        | succ k => rw [Function.iterate_succ_apply']; exact (by decide : ∀ i,old i≠0) _
      exact (by decide : ∀ i,i≠0 → other i=old i) _ alive
  constructor
  · intro x cy; have no (y : Fin 3) (h : y≠0) : ¬see old y 0 := by
      rintro ⟨k,t⟩; change old^[k] y = 0 at t; cases k with
      | zero => exact h t
      | succ k => rw [Function.iterate_succ_apply'] at t; exact (by decide : ∀ i,old i≠0) _ t
    have ne : x≠0 := by rintro rfl; exact no _ (by decide) cy
    exact ⟨⟨1,(by decide : ∀ i,i≠0 → old i=other i) x ne⟩,cover x ne⟩
  · intro x _; by_cases h : x=0
    · subst x; exact ⟨⟨1,rfl⟩,⟨1,rfl⟩⟩
    · rw [(by decide : ∀ i,i≠0 → other i=old i) x h]; exact ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩
