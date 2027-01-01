/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.DirectedFiltration
public import Mathlib.Data.Set.BooleanAlgebra
public meta import Lean.Elab.Tactic.Omega

/-!
# A finite-stage boundary and cycle filtration

The boundary family grows to the first four natural numbers, while the cycle
family decreases to the first nine. The limiting boundary remains strictly
smaller than the limiting cycle after both families have stabilized.
-/

@[expose] public section

namespace DirectedFiltrationFiniteSets

/-- The first four points enter one at a time. -/
def boundaries (n : ℕ) : Set ℕ := {x | x < 4 ∧ x ≤ n}

/-- The discarded tail shortens until exactly nine points remain. -/
def cycles (n : ℕ) : Set ℕ := {x | x < 9 + (9 - n)}

lemma boundaries_monotone : Monotone boundaries := by
  intro a b hab x hx
  exact ⟨hx.1, hx.2.trans hab⟩

lemma cycles_antitone : Antitone cycles := by
  intro a b hab x hx
  change x < 9 + (9 - a)
  change x < 9 + (9 - b) at hx
  omega

lemma boundary_le_cycle (n : ℕ) : boundaries n ⊆ cycles n := by
  intro x hx
  change x < 9 + (9 - n)
  change x < 4 ∧ x ≤ n at hx
  omega

lemma boundaries_stationary (n : ℕ) (hn : 9 ≤ n) : boundaries n = boundaries 9 := by
  ext x
  simp only [boundaries, Set.mem_ofPred_eq]
  omega

lemma cycles_stationary (n : ℕ) (hn : 9 ≤ n) : cycles n = cycles 9 := by
  ext x
  simp only [cycles, Set.mem_ofPred_eq]
  omega

lemma limiting_boundaries : (⨆ n, boundaries n) = {x | x < 4} := by
  calc
    (⨆ n, boundaries n) = boundaries 9 :=
      Order.DirectedFiltration.iSup_eq_of_stationary boundaries_monotone 9
        boundaries_stationary
    _ = {x | x < 4} := by
      ext x
      simp only [boundaries, Set.mem_ofPred_eq]
      omega

lemma limiting_cycles : (⨅ n, cycles n) = {x | x < 9} := by
  calc
    (⨅ n, cycles n) = cycles 9 :=
      Order.DirectedFiltration.iInf_eq_of_stationary cycles_antitone 9
        cycles_stationary
    _ = {x | x < 9} := by
      ext x
      simp only [cycles, Set.mem_ofPred_eq]

lemma limiting_containment : (⨆ n, boundaries n) ⊆ ⨅ n, cycles n :=
  Order.DirectedFiltration.iSup_le_iInf_of_monotone_antitone
    boundaries_monotone cycles_antitone boundary_le_cycle

lemma limiting_families_differ : (⨆ n, boundaries n) ≠ ⨅ n, cycles n := by
  intro h
  rw [limiting_boundaries, limiting_cycles] at h
  have hx : (6 : ℕ) ∈ ({x : ℕ | x < 9} : Set ℕ) := by decide
  rw [← h] at hx
  exact (by decide : ¬ (6 : ℕ) < 4) hx

end DirectedFiltrationFiniteSets
