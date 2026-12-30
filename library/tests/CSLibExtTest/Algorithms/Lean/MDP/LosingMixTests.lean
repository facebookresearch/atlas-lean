/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LosingMix
import Mathlib.Tactic.NormNum

/-!
# Two losing policies whose random mixture wins: tests

The examples check the statements of `CSLibExt.Algorithms.Lean.MDP.LosingMix` on numbers.

* For $\varepsilon = 1/200$: average rewards per step $-1/100$ (always A), $-73443/8446300$
  (always B) and $223/14200$ (A or B with probability $1/2$ each at every step), from every state.
* For $\varepsilon = 1/200$: the deterministic stationary policy that plays A at the residue $0$ and
  B at the residues $1$ and $2$ has average reward $2902797/9230300$, more than the mixture.
* For $\varepsilon = 0$: always B has average reward $0$, and the mixture $18/709$.
* One game that always wins: the closed-form stationary law is uniform and the average reward per
  step is $1$.

Every hypothesis of the theorems used is proved.
-/

@[expose] public section

open Filter Topology
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.LosingMix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy

namespace CSLibExtTest.Algorithms.Lean.MDP.LosingMix

/-! ### Exact average rewards for `ε = 1/200` -/

/-- For $\varepsilon = 1/200$, from every state, the average reward per step is $-1/100$ for the
stationary policy that always plays A, $-73443/8446300$ for the one that always plays B, and
$223/14200$ for the one that plays A or B with probability $1/2$ each at every step. -/
example (s₀ : Fin 3) :
    Tendsto (stepMean (coinGame (games (1 / 200))) (ofDet fun _ => false) s₀) atTop
      (𝓝 (-1 / 100)) ∧
    Tendsto (stepMean (coinGame (games (1 / 200))) (ofDet fun _ => true) s₀) atTop
      (𝓝 (-73443 / 8446300)) ∧
    Tendsto (stepMean (coinGame (games (1 / 200)))
      (mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true)) s₀)
      atTop (𝓝 (223 / 14200)) := by
  obtain ⟨tA, -, tB, -, tC, -⟩ := losing_mix (ε := 1 / 200) (by norm_num) (by norm_num) s₀
  refine ⟨?_, ?_, ?_⟩
  · convert tA using 2
    norm_num
  · convert tB using 2
    norm_num [cycleDrift]
  · convert tC using 2
    norm_num [cycleDrift]

/-- For $\varepsilon = 1/200$, the deterministic stationary policy that plays A at the residue $0$
and B at the residues $1$ and $2$ has average reward $2902797/9230300$ from every state, more than
the $223/14200$ of the mixture. -/
example (s₀ : Fin 3) :
    Tendsto (stepMean (coinGame (games (1 / 200))) (ofDet fun s => decide (s ≠ 0)) s₀) atTop
      (𝓝 (2902797 / 9230300)) ∧ (223 / 14200 : ℝ) < 2902797 / 9230300 := by
  have hp : ∀ a s, 0 ≤ games (1 / 200) a s ∧ games (1 / 200) a s ≤ 1 := by
    intro a s
    cases a
    · simp only [games]; norm_num
    · simp only [games]; split_ifs <;> norm_num
  have t := (average_reward_coinGame hp (ofDet fun s => decide (s ≠ 0))).2.2.2 s₀
  have hw : winProb (games (1 / 200)) (ofDet fun s => decide (s ≠ 0)) =
      fun s => if s = 0 then 99 / 200 else 149 / 200 := by
    funext s
    by_cases h : s = 0 <;> simp [winProb, ofDet_prob, games, h] <;> norm_num
  rw [hw] at t
  refine ⟨?_, by norm_num⟩
  convert t using 2
  norm_num [cycleDrift]

/-! ### The fair case `ε = 0` -/

/-- For $\varepsilon = 0$, game B is fair: the stationary policy that always plays B has average
reward $0$ from every state, while the policy that plays A or B with probability $1/2$ each at
every step has average reward $18/709$. -/
example (s₀ : Fin 3) :
    Tendsto (stepMean (coinGame (games 0)) (ofDet fun _ => true) s₀) atTop (𝓝 0) ∧
    Tendsto (stepMean (coinGame (games 0))
      (mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true)) s₀)
      atTop (𝓝 (18 / 709)) := by
  have hp : ∀ a s, 0 ≤ games 0 a s ∧ games 0 a s ≤ 1 := by
    intro a s
    cases a
    · simp only [games]; norm_num
    · simp only [games]; split_ifs <;> norm_num
  have tB := (average_reward_coinGame hp (ofDet fun _ => true)).2.2.2 s₀
  have tC := (average_reward_coinGame hp
    (mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true))).2.2.2 s₀
  have hB : winProb (games 0) (ofDet fun _ => true) =
      fun s => if s = 0 then 1 / 10 else 3 / 4 := by
    funext s
    by_cases h : s = 0 <;> simp [winProb, ofDet_prob, games, h]
  have hC : winProb (games 0)
      (mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true)) =
      fun s => if s = 0 then 3 / 10 else 5 / 8 := by
    funext s
    rw [winProb, Fintype.sum_bool, mix_prob, mix_prob, ofDet_prob, ofDet_prob, ofDet_prob,
      ofDet_prob]
    by_cases h : s = 0 <;> simp [games, h] <;> norm_num
  rw [hB] at tB
  rw [hC] at tC
  refine ⟨?_, ?_⟩
  · convert tB using 2
    norm_num [cycleDrift]
  · convert tC using 2
    norm_num [cycleDrift]

/-! ### One game that always wins -/

/-- With one game that always wins, the closed-form stationary law is uniform and the average reward
per step is $1$ from every state. -/
example (s₀ : Fin 3) :
    cycleLaw (winProb (fun (_ : Unit) _ => (1 : ℝ)) (ofDet fun _ => ())) = (fun _ => 1 / 3) ∧
    Tendsto (stepMean (coinGame fun (_ : Unit) _ => (1 : ℝ)) (ofDet fun _ => ()) s₀) atTop
      (𝓝 1) := by
  have hp : ∀ (a : Unit) (s : Fin 3), 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := fun _ _ => by norm_num
  have t := (average_reward_coinGame hp (ofDet fun _ => ())).2.2.2 s₀
  have hw : winProb (fun (_ : Unit) _ => (1 : ℝ)) (ofDet fun _ => ()) = fun _ => 1 := by
    funext s
    simp [winProb, ofDet_prob]
  rw [hw] at t ⊢
  refine ⟨?_, ?_⟩
  · funext s
    norm_num [cycleLaw]
  · convert t using 2
    norm_num [cycleDrift]

end CSLibExtTest.Algorithms.Lean.MDP.LosingMix
