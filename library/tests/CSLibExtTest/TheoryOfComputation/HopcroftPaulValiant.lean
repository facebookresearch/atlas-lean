/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.HopcroftPaulValiant

/-! # Tests for the Hopcroft–Paul–Valiant pebbling bound -/

set_option autoImplicit false

namespace Cslib.HopcroftPaulValiantWanted

private def forkPred {N : ℕ} (a b sink : Fin N) (v : Fin N) : Finset (Fin N) :=
  if v = sink then {a, b} else ∅

private theorem fork_edges_increase {N : ℕ} {a b sink u v : Fin N}
    (ha : a < sink) (hb : b < sink) (h : u ∈ forkPred a b sink v) : u < v := by
  by_cases hv : v = sink
  · subst v
    simp [forkPred] at h
    rcases h with rfl | rfl
    · exact ha
    · exact hb
  · simp [forkPred, hv] at h

-- The padding vertices are isolated. At any size beyond the threshold the sink needs both sources.
example :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ (N : ℕ) (hN : max 3 N₀ ≤ N),
        let a : Fin N := ⟨0, by omega⟩
        let b : Fin N := ⟨1, by omega⟩
        let sink : Fin N := ⟨2, by omega⟩
        ∃ (steps : ℕ) (config : Fin (steps + 1) → Finset (Fin N)),
          config 0 = ∅ ∧
          (∀ i : Fin steps, IsLegalMove (forkPred a b sink) (config i.castSucc) (config i.succ)) ∧
          (∃ i : Fin steps, a ∈ config i.castSucc ∧ b ∈ config i.castSucc ∧
            sink ∈ config i.succ) ∧
          ∀ i, ((config i).card : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) := by
  classical
  obtain ⟨C, hC, N₀, hN₀, h⟩ := hopcroft_paul_valiant 2
  refine ⟨C, hC, N₀, hN₀, fun N hN ↦ ?_⟩
  dsimp only
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  let sink : Fin N := ⟨2, by omega⟩
  have ha : a < sink := by
    change (0 : ℕ) < 2
    decide
  have hb : b < sink := by
    change (1 : ℕ) < 2
    decide
  have acyclic (v : Fin N) : ¬ Relation.TransGen (fun u w ↦ u ∈ forkPred a b sink w) v v := by
    have increasing {u w : Fin N}
        (hw : Relation.TransGen (fun x y ↦ x ∈ forkPred a b sink y) u w) : u < w := by
      induction hw with
      | single h => exact fork_edges_increase ha hb h
      | tail _ he ih => exact ih.trans (fork_edges_increase ha hb he)
    exact fun hw ↦ (lt_irrefl v) (increasing hw)
  have indegree (v : Fin N) : (forkPred a b sink v).card ≤ 2 := by
    by_cases hv : v = sink
    · simpa [forkPred, hv] using Finset.card_insert_le a ({b} : Finset (Fin N))
    · simp [forkPred, hv]
  obtain ⟨steps, config, h0, hm, ⟨j, hj⟩, hs⟩ :=
    h N (by omega) (forkPred a b sink) acyclic indegree sink
  refine ⟨steps, config, h0, hm, ?_, hs⟩
  let occurs (j : ℕ) : Prop := ∃ hj : j < steps + 1, sink ∈ config ⟨j, hj⟩
  have ex : ∃ j, occurs j := ⟨j.val, j.isLt, hj⟩
  obtain ⟨ht, hSink⟩ := Nat.find_spec ex
  have hnonzero : Nat.find ex ≠ 0 := by
    intro hz
    have hAtZero : (⟨Nat.find ex, ht⟩ : Fin (steps + 1)) = 0 := Fin.ext hz
    simp [hAtZero, h0] at hSink
  let i : Fin steps := ⟨Nat.find ex - 1, by omega⟩
  have hbefore : sink ∉ config i.castSucc := fun hpre ↦
    Nat.find_min ex (show i.val < Nat.find ex by dsimp [i]; omega) ⟨i.castSucc.isLt, hpre⟩
  have hafter : sink ∈ config i.succ := by
    have eh : i.succ = (⟨Nat.find ex, ht⟩ : Fin (steps + 1)) := Fin.ext (by
      change Nat.find ex - 1 + 1 = Nat.find ex
      omega)
    simpa only [eh] using hSink
  have hpred : forkPred a b sink sink ⊆ config i.castSucc := by
    rcases hm i with ⟨v, _, hp, hnext⟩ | ⟨v, _, hnext⟩
    · rw [hnext] at hafter
      have hv := (Finset.mem_insert.mp hafter).resolve_right hbefore
      subst v
      exact hp
    · rw [hnext] at hafter
      exact (hbefore (Finset.mem_of_mem_erase hafter)).elim
  have hap : a ∈ forkPred a b sink sink := by simp [forkPred]
  have hbp : b ∈ forkPred a b sink sink := by simp [forkPred]
  exact ⟨i, hpred hap, hpred hbp, hafter⟩

end Cslib.HopcroftPaulValiantWanted
