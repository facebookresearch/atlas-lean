/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.AsymmetricGameEquilibria

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for internal equilibria of asymmetric multiplayer games

The fitness of a game whose payoffs are all $1$; a two-player anti-coordination game with the
single internal equilibrium $(\frac12, \frac12)$; a game in which strategy $0$ always earns more
and which has no internal equilibrium; an aggregated payoff difference of a three-player game
whose payoff depends on the order of the co-players; a configuration of zeros; a game with
constant payoffs, whose count is $0$; and the aggregated payoff differences of the
anti-coordination game.
-/

open Finset Domains.Biology.Dynamics.AsymmetricGameEquilibria
open MathlibExt.Biology.Dynamics.Replicator

namespace DomainsTest.Biology.Dynamics.AsymmetricGameEquilibria

/-- With every payoff equal to $1$, in a three-player game with two strategies the fitness of each
strategy is $(x_0 + x_1)^2$. -/
example (x : Fin 2 → ℝ) (i : Fin 2) :
    fitness (d := 3) (fun _ _ => 1) x i = (x 0 + x 1) ^ 2 := by
  simp only [fitness, one_mul]
  rw [← Fintype.prod_sum (fun (_ : Fin 2) (j : Fin 2) => x j)]
  simp [Fin.sum_univ_two, sq]

/-- A two-player anti-coordination game: meeting the other strategy pays $1$, meeting one's own
pays $0$. -/
private noncomputable def antiCoordination : Fin 2 → (Fin (2 - 1) → Fin 2) → ℝ :=
  fun i s => if s 0 = i then 0 else 1

-- A sum over the orderings of a single co-player of a two-strategy game.
private lemma sum_one_coplayer (g : (Fin 1 → Fin 2) → ℝ) : ∑ s, g s = g ![0] + g ![1] := by
  have e (a : Fin 2) : (Equiv.funUnique (Fin 1) (Fin 2)).symm a = ![a] := by
    funext j
    fin_cases j
    rfl
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two, e, e]

private lemma fitness_antiCoordination (x : Fin 2 → ℝ) :
    fitness antiCoordination x 0 = x 1 ∧ fitness antiCoordination x 1 = x 0 := by
  constructor <;> simp [fitness, antiCoordination, sum_one_coplayer]

/-- The anti-coordination game has exactly one internal equilibrium, $(\frac12, \frac12)$. -/
private lemma internalEquilibria_antiCoordination :
    internalEquilibria antiCoordination = {![1 / 2, 1 / 2]} := by
  ext x
  simp only [internalEquilibria, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hsum, hrest⟩
    have hpos : ∀ i, 0 < x i := fun i => (hx i).1
    rw [isRestPoint_iff hpos] at hrest
    obtain ⟨h0, h1⟩ := fitness_antiCoordination x
    have h01 : x 1 = x 0 := by rw [← h0, ← h1, hrest 0, hrest 1]
    rw [Fin.sum_univ_two] at hsum
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    have hpos : ∀ i, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> norm_num
    refine ⟨fun i => ⟨hpos i, by fin_cases i <;> norm_num⟩, by norm_num [Fin.sum_univ_two], ?_⟩
    rw [isRestPoint_iff hpos]
    obtain ⟨h0, h1⟩ := fitness_antiCoordination ![1 / 2, 1 / 2]
    have hmean : meanFitness (fitness antiCoordination) ![1 / 2, 1 / 2] = 1 / 2 := by
      rw [meanFitness, Fin.sum_univ_two, h0, h1]
      norm_num
    intro i
    rw [hmean]
    fin_cases i
    · exact h0.trans (by norm_num)
    · exact h1.trans (by norm_num)

example : internalEquilibria antiCoordination = {![1 / 2, 1 / 2]} :=
  internalEquilibria_antiCoordination

/-- The anti-coordination game has one internal equilibrium. -/
example : numInternalEquilibria antiCoordination = 1 := by
  rw [numInternalEquilibria, internalEquilibria_antiCoordination, Set.ncard_singleton]

/-- A two-player game in which strategy $0$ always earns $1$ and strategy $1$ earns $0$. -/
private noncomputable def dominant : Fin 2 → (Fin (2 - 1) → Fin 2) → ℝ :=
  fun i _ => if i = 0 then 1 else 0

/-- The game in which strategy $0$ always earns $1$ and strategy $1$ earns $0$ has no internal
equilibrium. -/
example : internalEquilibria dominant = ∅ := by
  have hfit (x : Fin 2 → ℝ) : fitness dominant x 0 = x 0 + x 1 ∧ fitness dominant x 1 = 0 := by
    constructor <;> simp [fitness, dominant, sum_one_coplayer]
  have hempty : internalEquilibria dominant = ∅ := by
    ext x
    simp only [internalEquilibria, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hsum, hrest⟩
    rw [isRestPoint_iff fun i => (hx i).1] at hrest
    obtain ⟨h0, h1⟩ := hfit x
    have h := hrest 0
    rw [meanFitness, Fin.sum_univ_two, h0, h1] at h
    rw [Fin.sum_univ_two] at hsum
    rw [hsum] at h
    have hx0 := (hx 0).2
    linarith
  exact hempty

/-- A three-player game whose payoff to strategy $0$ depends on the order of the co-players:
$1$ for each co-player of strategy $1$ in the first position and $2$ in the second; strategy $1$
earns $0$. -/
private noncomputable def ordered : Fin 2 → (Fin (3 - 1) → Fin 2) → ℝ :=
  fun i s => if i = 0 then ((s 0 : ℕ) + 2 * (s 1 : ℕ) : ℝ) else 0

/-- In the ordered game, $b_1 = 3$. -/
example : aggregatedDifference ordered 1 = 3 := by
  rw [aggregatedDifference, Finset.sum_filter, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  have c01 : #{j | (![0, 1] : Fin 2 → Fin 2) j = 0} = 1 := by decide
  have c10 : #{j | (![1, 0] : Fin 2 → Fin 2) j = 0} = 1 := by decide
  have c11 : #{j | (![1, 1] : Fin 2 → Fin 2) j = 0} = 0 := by decide
  simp [Fin.sum_univ_two, ordered, c01, c10, c11]
  norm_num

/-- A configuration with one positive zero $2$, one negative zero $-1$ and the conjugate pair
$e^{\pm i\pi/2} = \pm i$. -/
example : zeroConfiguration ![2] ![-1] ![1] ![Real.pi / 2] = ![2, -1, Complex.I, -Complex.I] := by
  funext j
  fin_cases j <;> simp [zeroConfiguration, Fin.append, Fin.addCases, Complex.exp_neg]

/-- The three-player game in which both strategies always earn $1$ has `numInternalEquilibria`
equal to $0$. -/
example : numInternalEquilibria (d := 3) (n := 2) (fun _ _ => (1 : ℝ)) = 0 := by
  rw [numInternalEquilibria_eq_ncard (by norm_num)]
  have h : {y : ℝ | 0 < y ∧ ∑ k ∈ range 3,
      aggregatedDifference (d := 3) (fun _ _ => (1 : ℝ)) k * y ^ k = 0} = Set.Ioi 0 := by
    ext y
    simp [aggregatedDifference]
  rw [h]
  exact (Set.Ioi_infinite 0).ncard

/-- In the anti-coordination game, $b_0 = 1$ and $b_1 = -1$. -/
example :
    aggregatedDifference antiCoordination 0 = 1 ∧ aggregatedDifference antiCoordination 1 = -1 := by
  constructor <;> simp [aggregatedDifference, antiCoordination, Finset.sum_filter, sum_one_coplayer]

end DomainsTest.Biology.Dynamics.AsymmetricGameEquilibria
