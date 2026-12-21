/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.ThresholdActivation
import Mathlib.Basic.Real.Basic

open ThresholdActivation Finset

-- Only the edge false → true has positive weight. From the empty seed, zero threshold
-- activates false in the first round, and equality at weight three activates true in the next.
example :
    let F := step (fun u v : Bool => if u = false ∧ v = true then 3 else 0)
      (fun v => if v then 3 else 0 : Bool → ℕ)
    F ∅ = {false} ∧ F (F ∅) = univ ∧ lfpFin F = univ := by
  decide

-- The seed stays active even with no incoming weight, and the missing reverse edge matters.
example : step (fun u v : Bool => if u = false ∧ v = true then 3 else 0)
    (fun _ => 1 : Bool → ℕ) {true} = {true} := by decide

-- A fair schedule may wait past the synchronous bound before making its only activation.
example : IsFairSchedule (step (fun _ _ : Unit => 0) (fun _ => 0 : Unit → ℕ)) ∅
    (fun t => if t < 2 then ∅ else univ) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t
    match t with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr ⟨(), by decide, by decide, by decide⟩
    | t + 2 => left; simp
  · intro t v _
    exact ⟨t + 2, Nat.le_add_right _ _, by simp⟩

-- Waiting forever for an eligible vertex violates fairness.
example : ¬ IsFairSchedule (step (fun _ _ : Unit => 0) (fun _ => 0 : Unit → ℕ)) ∅
    (fun _ => ∅) := by
  intro h
  obtain ⟨_, _, hv⟩ := h.2.2 0 () fun _ _ => by simp [step]
  exact notMem_empty _ hv

-- The public theorem covers real weights and arbitrary thresholds.
example {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (θ : V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (seed : Finset V) (B : ℕ → Finset V)
    (hB : IsFairSchedule (step w θ) seed B) :
    ∃ t, ∀ s ≥ t, B s = (step w θ)^[Fintype.card V] seed := by
  obtain ⟨_, _, _, _, _, _, _, hsync, hasync⟩ := termination w θ hw seed
  rw [hsync _ le_rfl]
  exact hasync B hB
