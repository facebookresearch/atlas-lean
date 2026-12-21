/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RAFRandomCatalysisBounds

/-! Tests distinguish mutual catalysis without loops from a single unsupported reaction. -/

open ElementaryCatalysis

example : HasRAF (fun e : Bool × Bool => e.1 != e.2) := by
  refine ⟨Set.univ, ⟨true, trivial⟩, fun v _ => ⟨!v, trivial, ?_⟩⟩
  cases v <;> rfl

example : ¬ HasRAF (fun e : Bool × Bool => !e.1 && e.2) := by
  rintro ⟨s, ⟨v, hv⟩, h⟩
  obtain ⟨u, hu, huv⟩ := h v hv
  obtain ⟨w, _, hwu⟩ := h u hu
  cases u <;> simp_all

example (p : unitInterval) : rafProbability 0 p = 0 := by
  have h : {ω : Fin 0 × Fin 0 → Bool | HasRAF ω} = ∅ := by
    ext ω
    constructor
    · rintro ⟨s, ⟨v, _⟩, _⟩
      exact Fin.elim0 v
    · intro hω
      exact hω.elim
  simp [rafProbability, h]

-- For one molecule the RAF event is precisely its single self-catalysis bit.
example (p : unitInterval) : rafProbability 1 p = p := by
  open MathlibExt.Probability.Combinatorics.RandomSubset in
  have hs : {ω : Fin 1 × Fin 1 → Bool | HasRAF ω} = containsEvent {(0, 0)} := by
    ext ω
    constructor
    · rintro ⟨s, ⟨v, hv⟩, h⟩ edge he
      obtain ⟨u, _, hu⟩ := h v hv
      have heq : edge = (u, v) := Subsingleton.elim _ _
      simpa only [heq] using hu
    · intro h
      refine ⟨Set.univ, ⟨0, trivial⟩, fun v _ => ⟨v, trivial, h (v, v) ?_⟩⟩
      exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  simp [rafProbability, hs,
    MathlibExt.Probability.Combinatorics.RandomSubset.randomSubsetLaw_real_containsEvent]
