/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AspirationDynamics
import Mathlib.Tactic.NormNum

/-!
# Tests for aspiration dynamics on a regular network

* Switching and relabelling profiles of three individuals.
* Payoffs on the complete graph on three vertices, a regular network of degree `2` for the
  three-player game: the number of co-players of type `A` picks the payoff entry.
* The transition matrix of two individuals with constant switching probability `1/4`: each
  individual switches with probability `1/8`, the profile stays with probability `3/4`, and the
  profile with both strategies switched is not reached in one step.
* The average abundance of `A`: `1` for the all-`A` profile, `1/2` for uniform weights on the two
  profiles of one individual, and `0` for every weight when `N = 0`, where the transition matrix is
  not stochastic, so the theorem's hypothesis `0 < N` is needed.
* The main theorem on the complete graph on three vertices, so its hypotheses can be met.
* With unequal payoff entries and `β ≠ 0` the abundance need not be `1/2`: for one individual with
  `a 0 = 1`, `b 0 = -1`, aspiration `0`, `β = 1` and decision function `1/4` on `x ≤ 0` and `3/4`
  on `x > 0`, the stationary distribution puts weight `3/4` on `A`.
-/

namespace DomainsTest.Biology.Ecology.AspirationDynamics

open Finset Matrix Domains.Biology.Ecology.AspirationDynamics

/-! ### Profiles -/

example : switchAt ![true, false, true] 1 = ![true, true, true] := by decide

example : switchAt ![true, false, true] 0 ≠ ![true, false, true] := by decide

example : relabel ![true, false, true] = ![false, true, false] := by decide

/-! ### Payoffs on the complete graph on three vertices -/

-- Payoff entries told apart by their values.
private def aEx (k : ℕ) : ℝ := k + 1

private def bEx (k : ℕ) : ℝ := k + 10

-- Individual `0` plays `A` with one neighbour of type `A`, so it receives `a 1`.
example : payoff (⊤ : SimpleGraph (Fin 3)) aEx bEx ![true, true, false] 0 = aEx 1 := by
  have : #{j ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset 0 | ![true, true, false] j = true} = 1 := by
    decide
  rw [payoff, this]
  simp

-- Individual `2` plays `B` with two neighbours of type `A`, so it receives `b 2`.
example : payoff (⊤ : SimpleGraph (Fin 3)) aEx bEx ![true, true, false] 2 = bEx 2 := by
  have : #{j ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset 2 | ![true, true, false] j = true} = 2 := by
    decide
  rw [payoff, this]
  simp

-- The complete graph on three vertices is regular of degree `3 - 1`.
private theorem top_isRegular : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree (3 - 1) := by
  simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 3)

/-! ### The transition matrix of two individuals -/

-- The decision function with constant value `1/4`.
private noncomputable def gQuarter : Fin 2 → ℝ → ℝ := fun _ _ => 1 / 4

example (π : (Fin 2 → Bool) → Fin 2 → ℝ) (e : Fin 2 → ℝ) (β : ℝ) (s : Fin 2 → Bool) :
    transitionMatrix π e gQuarter β s s = 3 / 4 := by
  rw [transitionMatrix_apply_self]
  simp [gQuarter]
  norm_num

example (π : (Fin 2 → Bool) → Fin 2 → ℝ) (e : Fin 2 → ℝ) (β : ℝ) (s : Fin 2 → Bool) (i : Fin 2) :
    transitionMatrix π e gQuarter β s (switchAt s i) = 1 / 8 := by
  rw [transitionMatrix_apply_switchAt]
  simp [gQuarter]
  norm_num

-- The profile with both strategies switched is two steps away.
example (π : (Fin 2 → Bool) → Fin 2 → ℝ) (e : Fin 2 → ℝ) (β : ℝ) (s : Fin 2 → Bool) :
    transitionMatrix π e gQuarter β s (relabel s) = 0 := by
  have h0 : relabel s ≠ switchAt s 0 := fun h => by
    have := congrFun h 1
    simp [switchAt_apply_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at this
  have h1 : relabel s ≠ switchAt s 1 := fun h => by
    have := congrFun h 0
    simp [switchAt_apply_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at this
  have h2 : relabel s ≠ s := fun h => by
    have := congrFun h 0
    simp at this
  simp [transitionMatrix, Fin.sum_univ_two, h0, h1, h2]

/-! ### The average abundance -/

-- Sums over the two profiles of one individual.
private theorem sum_fin_one (F : (Fin 1 → Bool) → ℝ) :
    ∑ s, F s = F (fun _ => true) + F (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

example : averageAbundance (fun s : Fin 1 → Bool => if s 0 then (1 : ℝ) else 0) = 1 := by
  simp [averageAbundance, sum_fin_one]

example : averageAbundance (fun _ : Fin 1 → Bool => (1 : ℝ) / 2) = 1 / 2 := by
  simp [averageAbundance, sum_fin_one]

-- With no individuals the average abundance is `0` for every weight.
example (κ : (Fin 0 → Bool) → ℝ) : averageAbundance κ = 0 := by
  simp [averageAbundance]

-- With no individuals the transition matrix is not stochastic: its rows sum to `0`.
example (π : (Fin 0 → Bool) → Fin 0 → ℝ) (e : Fin 0 → ℝ) (g : Fin 0 → ℝ → ℝ) (β : ℝ) :
    transitionMatrix π e g β ∉ rowStochastic ℝ (Fin 0 → Bool) := by
  intro h
  have := sum_row_of_mem_rowStochastic h (fun i => i.elim0)
  simp [transitionMatrix] at this

/-! ### The main theorem on the complete graph on three vertices -/

-- The decision function with constant value `1/2`.
private noncomputable def gHalf : Fin 3 → ℝ → ℝ := fun _ _ => 1 / 2

example (a b : ℕ → ℝ) (e : Fin 3 → ℝ) :
    ∃ κ : (Fin 3 → Bool) → ℝ, (∀ s, 0 ≤ κ s) ∧ ∑ s, κ s = 1 ∧
      κ ᵥ* transitionMatrix (payoff ⊤ a b) e gHalf 0 = κ ∧ averageAbundance κ = 1 / 2 := by
  have hg : ∀ i x, gHalf i x ∈ Set.Ioo 0 1 := fun _ _ => by norm_num [gHalf]
  obtain ⟨-, -, -, -, ⟨κ, ⟨hκ0, hκ1, hκP⟩, -⟩, habund⟩ :=
    averageAbundance_eq_half (by norm_num) ⊤ top_isRegular a b e gHalf hg 0
  exact ⟨κ, hκ0, hκ1, hκP, (habund κ hκ0 hκ1 hκP).1 rfl⟩

/-! ### Unequal payoffs: abundance `3/4` -/

-- The decision function `1/4` on `x ≤ 0` and `3/4` on `x > 0`.
private noncomputable def gStep : Fin 1 → ℝ → ℝ := fun _ x => if x ≤ 0 then 1 / 4 else 3 / 4

-- The weights `3/4` on `A` and `1/4` on `B`.
private noncomputable def κStep : (Fin 1 → Bool) → ℝ := fun s => if s 0 then 3 / 4 else 1 / 4

private theorem switchAt_true : switchAt (fun _ : Fin 1 => true) 0 = fun _ => false := by
  decide

private theorem switchAt_false : switchAt (fun _ : Fin 1 => false) 0 = fun _ => true := by
  decide

private theorem true_ne_false : (fun _ : Fin 1 => true) ≠ fun _ => false := by
  decide

-- The payoffs `a 0 = 1` and `b 0 = -1` of one individual, with no neighbours.
private theorem payoff_step (s : Fin 1 → Bool) :
    payoff (⊥ : SimpleGraph (Fin 1)) (fun _ => 1) (fun _ => -1) s 0 = if s 0 then 1 else -1 := by
  simp [payoff]

example : κStep ᵥ* transitionMatrix (payoff ⊥ (fun _ => 1) (fun _ => -1)) (fun _ => 0) gStep 1 =
    κStep := by
  funext t
  obtain ⟨b, rfl⟩ : ∃ b : Bool, (fun _ : Fin 1 => b) = t :=
    ⟨t 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
  simp only [vecMul, dotProduct, sum_fin_one]
  cases b <;>
    simp [transitionMatrix, κStep, gStep, payoff_step, switchAt_true, switchAt_false,
      true_ne_false, true_ne_false.symm] <;> norm_num

example : averageAbundance κStep = 3 / 4 := by
  simp [averageAbundance, sum_fin_one, κStep]

end DomainsTest.Biology.Ecology.AspirationDynamics
