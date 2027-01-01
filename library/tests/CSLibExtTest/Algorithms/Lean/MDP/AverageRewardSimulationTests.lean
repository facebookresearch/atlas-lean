/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AverageRewardSimulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The simulation lemma for the average reward: tests

The examples check the statements of `CSLibExt.Algorithms.Lean.MDP.AverageRewardSimulation` on
numbers.

* With $a = 1/1000$: a change of $1/1000$ of one probability makes state $0$ absorbing and moves
  the mean reward from $1/2$ to $1$; the rows differ by $1/500$ in $\ell^1$.
* With $a = 1/1000$: raising the probability of leaving state $1$ from $a$ to $2a$ moves the mean
  reward from $1/2$ to $2/3$.
* The bound of `abs_gain_sub_le` is attained in the example: both sides are $1/2$.
* With $a = 1/4$ and $k = 1$, the bound of `span_le_of_rows` is attained: span $2$.
* Two decision processes with one action: the bound of `optimalGain_sub_le` is $1/2 \le 1/2$.

Every hypothesis of the theorems used is proved.
-/

@[expose] public section

open Filter Topology Matrix Finset
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.AverageRewardSimulation

namespace CSLibExtTest.Algorithms.Lean.MDP.AverageRewardSimulation

/-! ### The example with `a = 1/1000` -/

/-- With $a = 1/1000$, a change of $1/1000$ of one probability makes state $0$ absorbing and moves
the mean reward from $1/2$ to $1$, from every start; the rows differ by $1/500$ in $\ell^1$. -/
example (s₀ : Fin 2) :
    Tendsto (chainMean (switchChain (1 / 1000)) ![1, 0] s₀) atTop (𝓝 (1 / 2)) ∧
    Tendsto (chainMean (stopChain (1 / 1000)) ![1, 0] s₀) atTop (𝓝 1) ∧
    rowGap (switchChain (1 / 1000)) (stopChain (1 / 1000)) = 1 / 500 := by
  obtain ⟨t1, t2, t3, -, -⟩ := switch_stop_example (a := 1 / 1000) (by norm_num) (by norm_num) s₀
  exact ⟨t1, t2, by rw [t3]; norm_num⟩

/-! ### Raising one probability from `a` to `2a` -/

/-- With $a = 1/1000$, raising the probability of leaving state $1$ from $a$ to $2a$ moves the mean
reward from $1/2$ to $2/3$, from every start: $(2/3, 1/3)$ is the only stationary law. -/
example (s₀ : Fin 2) :
    Tendsto (chainMean !![1 - 1 / 1000, 1 / 1000; 2 / 1000, 1 - 2 / 1000] ![1, 0] s₀) atTop
      (𝓝 (2 / 3)) := by
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![1 - 1 / 1000, 1 / 1000; 2 / 1000, 1 - 2 / 1000] with hPdef
  have hP : P ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [hPdef]
    · fin_cases i <;> norm_num [hPdef, Fin.sum_univ_two]
  have huniq : ∀ w : Fin 2 → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 → w ᵥ* P = w →
      w = ![2 / 3, 1 / 3] := by
    intro w _ hw hfix
    have e : w 0 * (1 - 1 / 1000) + w 1 * (2 / 1000) = w 0 := by
      simpa [vecMul, dotProduct, Fin.sum_univ_two, hPdef] using congrFun hfix 0
    rw [Fin.sum_univ_two] at hw
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  have h := MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow
    hP huniq (v₀ := Pi.single s₀ 1) (by simp) ![1, 0]
  have hval : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![2 / 3, 1 / 3] = 2 / 3 := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hval] at h
  refine h.congr fun n => ?_
  simp only [chainMean]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm, ← dotProduct_mulVec]
  simp

/-! ### The bounds are attained -/

/-- With $a = 1/1000$, the bound $|\pi' \cdot r' - g| \le$ `rewardGap` $+$ `span h`$/2 \cdot$
`rowGap` for the switching chain, its solution $h = (250, -250)$ of the Poisson equation with
$g = 1/2$, and the stationary law $(1, 0)$ of the chain with state $0$ absorbing, has both sides
equal to $1/2$. -/
example :
    |(![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] - 1 / 2| = 1 / 2 ∧
    rewardGap (![1, 0] : Fin 2 → ℝ) ![1, 0] +
      span ![1 / (4 * (1 / 1000)), -(1 / (4 * (1 / 1000)))] / 2 *
        rowGap (switchChain (1 / 1000)) (stopChain (1 / 1000)) = 1 / 2 := by
  obtain ⟨-, -, -, -, h5⟩ :=
    switch_stop_example (a := 1 / 1000) (by norm_num) (by norm_num) 0
  have hr : rewardGap (![1, 0] : Fin 2 → ℝ) ![1, 0] = 0 := by simp [rewardGap]
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
  rw [hr, zero_add, h5]

/-- With $a = 1/4$ and $k = 1$, the two rows of the switching chain are within $1/2$ in total
variation, so `span_le_of_rows` gives span at most $2$ for the solution $h = (1, -1)$ of the
Poisson equation with $g = 1/2$ and $r = (1, 0)$; its span is $2$. -/
example : span (![1, -1] : Fin 2 → ℝ) ≤ (1 : ℕ) * span (![1, 0] : Fin 2 → ℝ) / (1 - 1 / 2) ∧
    span (![1, -1] : Fin 2 → ℝ) = 2 := by
  have hP : switchChain (1 / 4) ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [switchChain, symmetricSwitch]
    · fin_cases i <;> norm_num [switchChain, symmetricSwitch, Fin.sum_univ_two]
  have hrows : ∀ s s' : Fin 2,
      (∑ y, |(switchChain (1 / 4) ^ 1) s y - (switchChain (1 / 4) ^ 1) s' y|) / 2 ≤ 1 / 2 := by
    intro s s'
    fin_cases s <;> fin_cases s' <;> norm_num [switchChain, symmetricSwitch, Fin.sum_univ_two]
  have hpois : ∀ s, 1 / 2 + (![1, -1] : Fin 2 → ℝ) s =
      (![1, 0] : Fin 2 → ℝ) s + (switchChain (1 / 4) *ᵥ ![1, -1]) s := by
    intro s
    fin_cases s <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, switchChain, symmetricSwitch]
  refine ⟨span_le_of_rows hP (by norm_num) hrows hpois, ?_⟩
  have hs : univ.sup' univ_nonempty (![1, -1] : Fin 2 → ℝ) = 1 := by
    refine le_antisymm (sup'_le _ _ fun s _ => ?_) (le_sup'_of_le _ (mem_univ 0) (by simp))
    fin_cases s <;> norm_num
  have hi : univ.inf' univ_nonempty (![1, -1] : Fin 2 → ℝ) = -1 := by
    refine le_antisymm (inf'_le_of_le _ (mem_univ 1) (by simp)) (le_inf' _ _ fun s _ => ?_)
    fin_cases s <;> norm_num
  rw [span, Fintype.oscillation, hs, hi]
  norm_num

/-! ### Two decision processes -/

/-- The decision process with one action whose transitions are those of a chain with two states. -/
private def chainMDP (P : Matrix (Fin 2) (Fin 2) ℝ) : MDP (Fin 2) Unit ℝ where
  reward s _ := ![1, 0] s
  prob s _ s' := P s s'

/-- With $a = 1/4$, the processes with one action whose chains are the switching chain and the chain
with state $0$ absorbing have the solutions $\rho = 1/2$, $v = (1, -1)$ and $\rho' = 1$, $v' = (0,
-4)$ of their Bellman optimality equations; the bound $\rho' - \rho \le$ `mdpRewardGap` $+$ `span
v`$/2 \cdot$ `mdpProbGap` of `optimalGain_sub_le` is $1/2 \le 1/2$. -/
example : (1 : ℝ) - 1 / 2 ≤ mdpRewardGap (chainMDP (switchChain (1 / 4)))
      (chainMDP (stopChain (1 / 4))) +
    span (![1, -1] : Fin 2 → ℝ) / 2 *
      mdpProbGap (chainMDP (switchChain (1 / 4))) (chainMDP (stopChain (1 / 4))) ∧
    mdpRewardGap (chainMDP (switchChain (1 / 4))) (chainMDP (stopChain (1 / 4))) +
    span (![1, -1] : Fin 2 → ℝ) / 2 *
      mdpProbGap (chainMDP (switchChain (1 / 4))) (chainMDP (stopChain (1 / 4))) = 1 / 2 := by
  have hst : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, P ∈ rowStochastic ℝ (Fin 2) →
      (chainMDP P).Stochastic := by
    intro P hP
    rw [mem_rowStochastic_iff_sum] at hP
    exact ⟨fun s _ s' => hP.1 s s', fun s _ => hP.2 s⟩
  have hsw : switchChain (1 / 4) ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [switchChain, symmetricSwitch]
    · fin_cases i <;> norm_num [switchChain, symmetricSwitch, Fin.sum_univ_two]
  have hso : stopChain (1 / 4) ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [stopChain]
    · fin_cases i <;> norm_num [stopChain, Fin.sum_univ_two]
  have hv : IsACOE (chainMDP (switchChain (1 / 4))) (1 / 2) ![1, -1] := by
    intro s
    fin_cases s <;>
      norm_num [bellman, qValue, chainMDP, switchChain, symmetricSwitch, Fin.sum_univ_two]
  have hv' : IsACOE (chainMDP (stopChain (1 / 4))) 1 ![0, -4] := by
    intro s
    fin_cases s <;> norm_num [bellman, qValue, chainMDP, stopChain, Fin.sum_univ_two]
  have h := (optimalGain_sub_le (hst _ hsw) (hst _ hso) hv hv').1
  refine ⟨h, ?_⟩
  have hr : mdpRewardGap (chainMDP (switchChain (1 / 4))) (chainMDP (stopChain (1 / 4))) = 0 := by
    simp [mdpRewardGap, chainMDP]
  have hp : mdpProbGap (chainMDP (switchChain (1 / 4))) (chainMDP (stopChain (1 / 4))) = 1 / 2 := by
    refine le_antisymm (sup'_le _ _ fun p _ => ?_) (le_sup'_of_le _ (mem_univ (0, ())) ?_)
    · obtain ⟨s, u⟩ := p
      fin_cases s <;> norm_num [chainMDP, switchChain, symmetricSwitch, stopChain, Fin.sum_univ_two]
    · norm_num [chainMDP, switchChain, symmetricSwitch, stopChain, Fin.sum_univ_two]
  have hs : span (![1, -1] : Fin 2 → ℝ) = 2 := by
    have h1 : univ.sup' univ_nonempty (![1, -1] : Fin 2 → ℝ) = 1 := by
      refine le_antisymm (sup'_le _ _ fun s _ => ?_) (le_sup'_of_le _ (mem_univ 0) (by simp))
      fin_cases s <;> norm_num
    have h2 : univ.inf' univ_nonempty (![1, -1] : Fin 2 → ℝ) = -1 := by
      refine le_antisymm (inf'_le_of_le _ (mem_univ 1) (by simp)) (le_inf' _ _ fun s _ => ?_)
      fin_cases s <;> norm_num
    rw [span, Fintype.oscillation, h1, h2]
    norm_num
  rw [hr, hp, hs]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.AverageRewardSimulation
