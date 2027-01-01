/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.Lateral

/-! # Tests for asynchronous lateral inhibition -/

open Domains.Biology.SystemsBiology.Lateral Relation

-- Empty disjunctions give low Notch on every isolated vertex, also for the empty graph.
example (n : ℕ) (X : Bits n) : ReflTransGen (red ⊥) X Set.univ := by
  have h : fixed (⊥ : SimpleGraph (Fin n)) Set.univ := by simp [fixed, enabled]
  apply ((reachable ⊥).2.2.2.2.2.1 X _ h).mpr
  rintro C _ ⟨i, hi⟩ _
  exact ⟨i, hi, Set.mem_univ _⟩

private abbrev edge : SimpleGraph (Fin 2) := ⊤

private lemma singleton_fixed (i : Fin 2) : fixed edge {i} := by
  intro j
  constructor
  · rintro rfl k e hk
    exact e.ne (Set.mem_singleton_iff.mp hk).symm
  · intro h
    by_contra hn
    exact h i ((SimpleGraph.top_adj j i).mpr hn) rfl

-- A solitary initial low cell is an entire component and cannot be lost in the reduction.
example : ¬ ReflTransGen (red edge) {0} {1} := by
  intro h
  have hit := ((reachable edge).2.2.2.2.2.1 {0} {1} (singleton_fixed 1)).mp h
  obtain ⟨i, hi, hj⟩ := hit {0} (Set.Subset.refl _) ⟨0, rfl⟩ (fun _ _ _ hj _ => hj)
  exact (by decide : (0 : Fin 2) ≠ 1) ((Set.mem_singleton_iff.mp hi).symm.trans hj)

-- The full system can reach the opposite pattern before synchronizing Delta to Notch.
example : ReflTransGen (full edge) ({0}, Set.univ) ({1}, {1}) :=
  ((reachable edge).2.2.2.2.1 {1} (singleton_fixed 1)).2 _ _ (Or.inr (Or.inr (Or.inr rfl)))

-- With just one free cell, a prescribed low neighbor can be forced out of the cube.
example : ¬ closed (red edge) (cube {0} {1}) := by
  have inside : (Set.univ : Bits 2) ∈ cube {0} {1} := by
    intro i hi
    simp only [Set.mem_singleton_iff] at hi
    have : i = 0 := by omega
    simp [this]
  have step : red edge Set.univ {1} := by
    refine ⟨0, ?_, ?_, ?_⟩
    · intro i hi
      have : i = 1 := by omega
      simp [this]
    · simp [enabled, edge, SimpleGraph.top_adj]
    · intro h
      have : (0 : Fin 2) ∈ ({1} : Bits 2) := h.symm ▸ Set.mem_univ _
      exact (by decide : (0 : Fin 2) ≠ 1) this
  intro hc
  have h := hc _ inside _ step 0 (by decide)
  simp at h
