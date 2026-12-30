/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Rollout
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for rollout with a base heuristic

Two stages and two decisions `0, 1`, every decision admissible.

* A heuristic that is not sequentially improving: costs `G(0,0) = 0`, `G(0,1) = 2`,
  `G(1,0) = 1`, `G(1,1) = 3`, and completions `H() = (0,0)`, `H(0) = (0,1)`, `H(1) = (1,0)`.
  Rollout chooses `1` (completion cost `1` against `2`), then `0`, and ends at cost `1`, worse
  than the heuristic's solution of cost `0`. Fortified rollout keeps `(0,0)` and ends at cost `0`.
* The heuristic that always chooses `0` (a policy), with costs `G(0,0) = 1`, `G(0,1) = 2`,
  `G(1,0) = 0`, `G(1,1) = 3`: it is sequentially consistent, and rollout ends at cost `0`,
  strictly better than the heuristic's solution of cost `1`.
-/

open Cslib.Algorithms.Lean.Rollout

namespace CSLibExtTest.Algorithms.Lean.DynamicProgramming.Rollout

/-! ### A heuristic that is not sequentially improving -/

/-- The costs of the first example. -/
def G₁ (y : List (Fin 2)) : ℝ :=
  if y = [0, 1] then 2 else if y = [1, 0] then 1 else if y = [1, 1] then 3 else 0

/-- The completions of the first example. -/
def H₁ (y : List (Fin 2)) : List (Fin 2) :=
  if y = [] then [0, 0] else if y = [0] then [0, 1] else if y = [1] then [1, 0] else y

theorem H₁_completes (z : List (Fin 2)) (hz : z.length ≤ 2) : z <+: H₁ z ∧ (H₁ z).length = 2 := by
  rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, z⟩⟩⟩
  · simp [H₁]
  · fin_cases a <;> simp [H₁]
  · fin_cases a <;> fin_cases b <;> simp [H₁]
  · simp at hz

/-- The rollout sequence `(), (1), (1, 0)` of the first example. -/
def y₁ (k : ℕ) : List (Fin 2) := if k = 0 then [] else if k = 1 then [1] else [1, 0]

theorem y₁_rollout : ∀ k < 2, ∃ u ∈ (Finset.univ : Finset (Fin 2)), y₁ (k + 1) = y₁ k ++ [u] ∧
    ∀ v ∈ (Finset.univ : Finset (Fin 2)), G₁ (H₁ (y₁ k ++ [u])) ≤ G₁ (H₁ (y₁ k ++ [v])) := by
  intro k hk
  interval_cases k
  · refine ⟨1, Finset.mem_univ _, by simp [y₁], fun v _ => ?_⟩
    fin_cases v <;> norm_num [y₁, H₁, G₁]
  · refine ⟨0, Finset.mem_univ _, by simp [y₁], fun v _ => ?_⟩
    fin_cases v <;> norm_num [y₁, H₁, G₁]

/-- **Rollout can be worse than its heuristic.** The heuristic is not sequentially improving, and
the rollout solution costs `1` while the heuristic's solution costs `0`. -/
example : ¬ (∀ z : List (Fin 2), z.length < 2 →
      ∃ v ∈ (Finset.univ : Finset (Fin 2)), G₁ (H₁ (z ++ [v])) ≤ G₁ (H₁ z)) ∧
    G₁ (y₁ 2) = 1 ∧ G₁ (H₁ (y₁ 0)) = 0 := by
  refine ⟨fun h => ?_, by norm_num [y₁, G₁], by norm_num [y₁, H₁, G₁]⟩
  obtain ⟨v, -, hv⟩ := h [] (by simp)
  fin_cases v <;> norm_num [H₁, G₁] at hv

/-- The fortified rollout sequences of the first example: partial solutions `(), (0), (0, 0)`
and best solution `(0, 0)` throughout. -/
def yf (k : ℕ) : List (Fin 2) := if k = 0 then [] else if k = 1 then [0] else [0, 0]

/-- **Fortified rollout keeps the heuristic's solution.** By the second theorem the fortified
rollout solution costs at most `0`, the cost of the heuristic's solution. -/
example : G₁ (yf 2) ≤ G₁ (H₁ (yf 0)) ∧ G₁ (yf 2) = 0 := by
  have h := fortifiedRollout_cost_le 2 (fun _ => Finset.univ) G₁ H₁ H₁_completes yf
    (fun _ => [0, 0]) (by simp [yf]) (by simp [yf, H₁]) (fun k hk => by
      right
      interval_cases k
      · refine ⟨fun v _ => ?_, ⟨0, by simp [yf]⟩, by simp [yf], rfl⟩
        fin_cases v <;> norm_num [yf, H₁, G₁]
      · refine ⟨fun v _ => ?_, ⟨0, by simp [yf]⟩, by simp [yf], rfl⟩
        fin_cases v <;> norm_num [yf, H₁, G₁])
  exact ⟨h.2.2.2.1, by norm_num [yf, G₁]⟩

/-! ### A heuristic that follows a policy -/

/-- The costs of the second example. -/
def G₂ (y : List (Fin 2)) : ℝ :=
  if y = [0, 0] then 1 else if y = [0, 1] then 2 else if y = [1, 1] then 3 else 0

/-- The heuristic that completes a partial solution by choosing `0` until stage `2`. -/
def H₂ (y : List (Fin 2)) : List (Fin 2) :=
  (fun w => w ++ [(fun _ => (0 : Fin 2)) w])^[2 - y.length] y

/-- **Rollout strictly improves a heuristic that follows a policy.** The heuristic is sequentially
improving by the first theorem, so rollout costs at most `1`, the cost of the heuristic's
solution; the rollout solution `(1, 0)` costs `0`. -/
example : G₂ (y₁ 2) ≤ G₂ (H₂ (y₁ 0)) ∧ G₂ (y₁ 2) = 0 ∧ G₂ (H₂ (y₁ 0)) = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := rollout_cost_le.{0, 0} 2 (fun _ => (Finset.univ : Finset (Fin 2))) G₂ H₂
  obtain ⟨hH, hcons⟩ := h3 (fun _ => 0) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  have hSI := h2 hH hcons
  have hroll := h1 hH hSI y₁ (by simp [y₁]) (fun k hk => by
    interval_cases k
    · refine ⟨1, Finset.mem_univ _, by simp [y₁], fun v _ => ?_⟩
      fin_cases v <;> norm_num [y₁, H₂, G₂]
    · refine ⟨0, Finset.mem_univ _, by simp [y₁], fun v _ => ?_⟩
      fin_cases v <;> norm_num [y₁, H₂, G₂])
  exact ⟨hroll.2.2.1, by norm_num [y₁, G₂], by norm_num [y₁, H₂, G₂]⟩

end CSLibExtTest.Algorithms.Lean.DynamicProgramming.Rollout
