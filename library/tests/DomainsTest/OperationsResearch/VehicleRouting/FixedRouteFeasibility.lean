/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.VehicleRouting.FixedRouteFeasibility
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Domains.OperationsResearch.VehicleRouting

-- Departure at 1, earliest customer start at 5 (arrival at 3 and waiting), then return at 9.
private noncomputable def e : Fin 3 → ℝ := ![1, 5, 0]
private noncomputable def l : Fin 3 → ℝ := ![4, 6, 9]
private noncomputable def service : Fin 2 → ℝ := ![0, 2]
private noncomputable def travel : Fin 2 → ℝ := ![2, 2]

example : ∃ τ : Fin 3 → ℝ, (∀ k, τ k ∈ Set.Icc (e k) (l k)) ∧
    ∀ i : Fin 2, τ i.castSucc + service i + travel i ≤ τ i.succ := by
  refine ⟨![1, 5, 9], ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [e, l, Set.mem_Icc]
  · intro i
    fin_cases i <;> norm_num [service, travel, Fin.castSucc, Fin.succ]

-- A departure at 4 misses the formerly tight return deadline; reducing that deadline to 8
-- makes the route infeasible even for a departure at 1.
example : max (e 2) (max (e 1) (4 + service 0 + travel 0) + service 1 + travel 1) = 10 := by
  norm_num [e, service, travel, max_def]

example : ¬ ∃ τ : Fin 3 → ℝ, 5 ≤ τ 1 ∧ τ 2 ≤ 8 ∧
    τ (1 : Fin 2).castSucc + service 1 + travel 1 ≤ τ (1 : Fin 2).succ := by
  rintro ⟨τ, h₁, h₂, hleg⟩
  change τ 1 + service 1 + travel 1 ≤ τ 2 at hleg
  norm_num [service, travel] at hleg
  linarith

-- A route with no customers still has a travel leg and a return window.
example : ∃ τ : Fin 2 → ℝ, τ 0 ∈ Set.Icc (1 : ℝ) 1 ∧ τ 1 ∈ Set.Icc 3 3 ∧
    τ 0 + 2 ≤ τ 1 := by
  refine ⟨![1, 3], ?_, ?_, ?_⟩ <;> norm_num [Set.mem_Icc]

-- Demand (2,3) has total 5 and is carried by the load trace (5,3,0).
example : ∑ i : Fin 2, (![2, 3] : Fin 2 → ℝ) i = 5 := by
  norm_num [Fin.sum_univ_two]

example : ∃ load : Fin 3 → ℝ, load 0 = 5 ∧
    (∀ i : Fin 2, load i.succ = load i.castSucc - (![2, 3] : Fin 2 → ℝ) i) ∧
    ∀ k, load k ∈ Set.Icc 0 5 := by
  refine ⟨![5, 3, 0], rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.castSucc, Fin.succ]
  · intro k
    fin_cases k <;> norm_num [Set.mem_Icc]

-- Equal initial and final loads do not prevent a negative intermediate load.
example : 1 + Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) (Fin.last 2) = 1 ∧
    1 + Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) (1 : Fin 3) < 0 := by
  change 1 + Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) (1 : Fin 2).succ = 1 ∧
    1 + Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) (0 : Fin 2).succ < 0
  rw [Fin.partialSum_succ, Fin.partialSum_succ]
  change 1 + (Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) (0 : Fin 2).succ + 2) = 1 ∧
    1 + (Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) 0 + -2) < 0
  rw [Fin.partialSum_succ]
  change 1 + (Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) 0 + -2 + 2) = 1 ∧
    1 + (Fin.partialSum (![(-2 : ℝ), 2] : Fin 2 → ℝ) 0 + -2) < 0
  norm_num

-- Initial cargo can make the capacity trace valid despite the paired delivery coming first.
example : (∃ load : Fin 3 → ℝ, load 0 = 1 ∧
    (∀ i : Fin 2, load i.succ = load i.castSucc + (![(-1 : ℝ), 1] : Fin 2 → ℝ) i) ∧
    ∀ k, load k ∈ Set.Icc 0 1) ∧ ¬ (1 : Fin 2) < 0 := by
  refine ⟨⟨![1, 0, 1], rfl, ?_, ?_⟩, by decide⟩
  · intro i
    fin_cases i <;> norm_num [Fin.castSucc, Fin.succ]
  · intro k
    fin_cases k <;> norm_num [Set.mem_Icc]

-- Client: the bound at the return event is needed in the earliest-schedule test.
example : ∃ τ : Fin 3 → ℝ, (∀ k, τ k ∈ Set.Icc (e k) (l k)) ∧
    ∀ i : Fin 2, τ i.castSucc + service i + travel i ≤ τ i.succ := by
  have hw (k : Fin 3) : e k ≤ l k := by fin_cases k <;> norm_num [e, l]
  have hs (i : Fin 2) : 0 ≤ service i := by fin_cases i <;> norm_num [service]
  have ht (i : Fin 2) : 0 ≤ travel i := by fin_cases i <;> norm_num [travel]
  apply (fixed_route_feasibility e l ⟨service, rfl, hs⟩ ⟨travel, ht⟩ hw 5).2.1.mpr
  let step (i : Fin 2) (prev : ℝ) := max (e i.succ) (prev + service i + travel i)
  change ∀ i : Fin 2, Fin.induction (e 0) step i.succ ≤ l i.succ
  intro i
  fin_cases i
  · change Fin.induction (e 0) step (0 : Fin 2).succ ≤ l 1
    rw [Fin.induction_succ]
    change step 0 (e 0) ≤ l 1
    norm_num [step, e, l, service, travel, Fin.succ, max_def]
  · change Fin.induction (e 0) step (1 : Fin 2).succ ≤ l 2
    rw [Fin.induction_succ]
    change step 1 (Fin.induction (e 0) step (0 : Fin 2).succ) ≤ l 2
    rw [Fin.induction_succ]
    change step 1 (step 0 (e 0)) ≤ l 2
    norm_num [step, e, l, service, travel, Fin.succ, max_def]

-- Client: starting with load 1, delivering 1 at visit 0 before picking it up at visit 1 passes
-- the prefix test with capacity 1, although the delivery comes first.
example : ∀ k : Fin 3,
    1 + Fin.partialSum (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℝ) k ∈ Set.Icc 0 1 :=
  (fixed_route_feasibility (m := 2) (fun _ => 0) (fun _ => 0) ⟨fun _ => 0, rfl, fun _ => le_rfl⟩
    ⟨fun _ => 0, fun _ => le_rfl⟩ (fun _ => le_rfl) 1).2.2.2.2 1 0 1 (by decide) zero_le_one le_rfl

-- Starting empty, the same route is rejected: its load is `-1` after the delivery.
example : 0 + Fin.partialSum (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℝ) 1 = -1 := by
  change 0 + Fin.partialSum (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℝ) (0 : Fin 2).succ = -1
  rw [Fin.partialSum_succ]
  simp

end Domains.OperationsResearch.VehicleRouting
