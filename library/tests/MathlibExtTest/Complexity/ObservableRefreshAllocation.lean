/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ObservableRefreshAllocation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (center : (𝔼 x,f x)=0) (p : Fin n → ℝ)
    (pos : ∀ i,0<p i) (mass : ∑ i,p i=1) :
    let B := (univ : Finset (Finset (Fin n))).erase ∅
    let hit := fun (q : Fin n → ℝ) (S : Finset (Fin n)) => ∑ i∈S,q i
    let V := fun q => ∑ S∈B,(boolFourierCoeff n f S)^2/hit q S
    let g := fun i => ∑ S∈B,if i∈S then (boolFourierCoeff n f S)^2/(hit p S)^2 else 0
    ∀ i j,g i≠g j → ∃ q : Fin n → ℝ,(∀ l,0<q l) ∧ (∑ l,q l)=1 ∧ V q<V p := by
  intro B hit V g i j bad; by_contra! none
  have best : ∀ q : Fin n → ℝ,((∀ l,0<q l) ∧ (∑ l,q l)=1) → V p≤V q :=
    fun q h => none q h.1 h.2
  exact bad (((observable_refresh_allocation f center p ⟨pos,mass⟩).2.1.mp best) i j)
