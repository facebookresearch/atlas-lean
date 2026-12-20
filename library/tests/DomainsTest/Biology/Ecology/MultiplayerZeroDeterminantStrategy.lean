/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for zero-determinant strategies in multiplayer social dilemmas

A feasible extortionate strategy of the three-player public goods game and the guarantee it
gives; proportional Tit-for-Tat for three players; and, for two players, the reduction of the
multiplayer condition to the Press–Dyson condition `p̃ = α S_X + β S_Y + γ 1` of
`zeroDeterminant_linear_relation`.
-/

open Finset Filter Topology Matrix
open Domains.Biology.Ecology.IteratedMultiplayerDilemma
open Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore

/- The strategy `p_{C,j} = (j + 1) / 6`, `p_{D,j} = j / 6` of the three-player public goods game
with `c = 1` and `r = 2`. -/
private noncomputable def testExtortioner (S : Bool) (j : ℕ) : ℝ :=
  if S then ((j : ℝ) + 1) / 6 else (j : ℝ) / 6

-- Its entries are probabilities.
private theorem testExtortioner_mem (S : Bool) (j : ℕ) (hj : j < 3) :
    testExtortioner S j ∈ Set.Icc (0 : ℝ) 1 := by
  interval_cases j <;> cases S <;> norm_num [testExtortioner]

-- It is the zero-determinant strategy with baseline `0`, slope `1/2` and convergence factor `1`.
private theorem testExtortioner_isZeroDeterminant :
    IsZeroDeterminant 3 (publicGoodsA 3 2 1) (publicGoodsB 3 2 1) testExtortioner 0 (1 / 2) 1 := by
  refine ⟨testExtortioner_mem, one_ne_zero, fun j hj => ?_⟩
  interval_cases j <;> norm_num [testExtortioner, publicGoodsA, publicGoodsB]

-- The feasibility conditions hold for these parameters: `0 ≤ l ≤ r c - c` and `s ≥ -1/2`.
example : -1 / ((3 : ℕ) - 1 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    ((1 / 2 : ℝ) < 1 → publicGoodsB 3 2 1 0 ≤ 0 ∧ (0 : ℝ) ≤ publicGoodsA 3 2 1 (3 - 1)) :=
  testExtortioner_isZeroDeterminant.slope_mem_and_baseline_mem (by norm_num)
    (isSocialDilemma_publicGoods (by norm_num) (by norm_num) (by norm_num))

-- In the same game, no zero-determinant strategy has slope `2`.
example (l : ℝ) :
    ¬∃ p φ, IsZeroDeterminant 3 (publicGoodsA 3 2 1) (publicGoodsB 3 2 1) p l 2 φ := by
  rw [exists_isZeroDeterminant_iff (by norm_num)
    (isSocialDilemma_publicGoods (by norm_num) (by norm_num) (by norm_num))]
  norm_num

-- Whatever the two co-players do, a player using it from the second round on earns at least
-- their average long-run payoff.
example (σ : Fin 3 → Strategy 3)
    (hσ : σ 0 = memoryOne 0 testExtortioner 0 testExtortioner_isZeroDeterminant.1
      ⟨le_refl 0, zero_le_one⟩)
    (π : Fin 3 → ℝ)
    (hπ : ∀ k, Tendsto (fun N => meanPayoff (publicGoodsA 3 2 1) (publicGoodsB 3 2 1) σ N k)
      atTop (𝓝 (π k))) :
    (∑ k ∈ univ.erase 0, π k) / ((3 : ℕ) - 1 : ℝ) ≤ π 0 := by
  have hm : IsMemoryOne 0 testExtortioner (σ 0) := by
    rw [hσ]
    exact isMemoryOne_memoryOne _ _ _ _ _
  exact ((zeroDeterminant_payoff_relations (by norm_num : 2 ≤ 3)).2.2.2 2 1 one_pos
    one_lt_two).2.2.2.1
    testExtortioner (1 / 2) 1 testExtortioner_isZeroDeterminant (by norm_num) (by norm_num) 0 σ
    hm π hπ

-- Three players who all use it, and all start by defecting, each earn the baseline `0` in the
-- long run.
example (k : Fin 3) :
    Tendsto (fun N => meanPayoff (publicGoodsA 3 2 1) (publicGoodsB 3 2 1)
      (fun m => memoryOne m testExtortioner 0 testExtortioner_isZeroDeterminant.1
        ⟨le_refl 0, zero_le_one⟩) N k) atTop (𝓝 0) :=
  testExtortioner_isZeroDeterminant.tendsto_meanPayoff_memoryOne (by norm_num) (by norm_num) _ k

-- The rate of the enforced relation with this strategy is `1 / N`.
example (σ : Fin 3 → Strategy 3) (hσ : IsMemoryOne 0 testExtortioner (σ 0)) (N : ℕ)
    (hN : 0 < N) :
    |(∑ k ∈ univ.erase 0, meanPayoff (publicGoodsA 3 2 1) (publicGoodsB 3 2 1) σ N k) /
        ((3 : ℕ) - 1 : ℝ) -
      (1 / 2 * meanPayoff (publicGoodsA 3 2 1) (publicGoodsB 3 2 1) σ N 0 + (1 - 1 / 2) * 0)| ≤
      1 / (|(1 : ℝ)| * N) :=
  testExtortioner_isZeroDeterminant.abs_coplayer_sub_le (by norm_num) σ hσ hN

/- Proportional Tit-for-Tat for three players: cooperation probabilities `0, 1/2, 1` after `0, 1, 2`
cooperating co-players, whatever the player's own last move. -/
private noncomputable def testPTFT (_ : Bool) (j : ℕ) : ℝ := (j : ℝ) / 2

-- With `c = 1` it is the zero-determinant strategy with slope `1` and convergence factor `1`, for
-- every baseline and every multiplication factor.
example (r l : ℝ) :
    IsZeroDeterminant 3 (publicGoodsA 3 r 1) (publicGoodsB 3 r 1) testPTFT l 1 1 := by
  have h := isZeroDeterminant_proportionalTitForTat (n := 3) (r := r) (c := 1) (by norm_num)
    one_ne_zero l
  have hp : (fun (_ : Bool) (j : ℕ) => (j : ℝ) / ((3 : ℕ) - 1 : ℝ)) = testPTFT := by
    funext S j
    norm_num [testPTFT]
  rw [hp, div_one] at h
  exact h

-- For two players with `a 1 = R`, `a 0 = S`, `b 1 = T` and `b 0 = P`, a multiplayer
-- zero-determinant strategy, read in the order `CC, CD, DC, DD`, satisfies the Press–Dyson
-- condition `p̃ = φ s S_X - φ S_Y + φ (1 - s) l 1`.
private theorem test_pTilde_eq {R S T P l s φ : ℝ} {p : Bool → ℕ → ℝ}
    (hp : IsZeroDeterminant 2 (fun j => if j = 0 then S else R)
      (fun j => if j = 0 then P else T) p l s φ) :
    pTilde ![p true 1, p true 0, p false 1, p false 0] =
      fun i => φ * s * payoffX R S T P i + -φ * payoffY R S T P i + φ * (1 - s) * l := by
  obtain ⟨-, -, h⟩ := hp
  obtain ⟨h0C, h0D⟩ := h 0 (by norm_num)
  obtain ⟨h1C, h1D⟩ := h 1 (by norm_num)
  norm_num at h0C h0D h1C h1D
  funext i
  fin_cases i
  · simp only [pTilde, payoffX, payoffY]
    norm_num
    rw [h1C]
    ring
  · simp only [pTilde, payoffX, payoffY]
    norm_num
    rw [h0C]
    ring
  · simp only [pTilde, payoffX, payoffY]
    norm_num
    rw [h1D]
    ring
  · simp only [pTilde, payoffX, payoffY]
    norm_num
    rw [h0D]
    ring

-- So, with the Press–Dyson relation for stationary distributions, a two-player zero-determinant
-- strategy enforces `s_Y = s s_X + (1 - s) l` against every memory-one `q`.
example {R S T P l s φ : ℝ} {p : Bool → ℕ → ℝ}
    (hp : IsZeroDeterminant 2 (fun j => if j = 0 then S else R) (fun j => if j = 0 then P else T)
      p l s φ)
    {q v : Fin 4 → ℝ} (hq : IsStrategy q)
    (hv : IsStationary (markovMatrix ![p true 1, p true 0, p false 1, p false 0] q) v) :
    v ⬝ᵥ payoffY R S T P = s * (v ⬝ᵥ payoffX R S T P) + (1 - s) * l := by
  have hfeas : IsStrategy ![p true 1, p true 0, p false 1, p false 0] := by
    intro k
    fin_cases k
    exacts [hp.1 true 1 (by norm_num), hp.1 true 0 (by norm_num), hp.1 false 1 (by norm_num),
      hp.1 false 0 (by norm_num)]
  have h := zeroDeterminant_linear_relation hfeas (test_pTilde_eq hp) hq hv
  have hφ := hp.2.1
  have h' : φ * (v ⬝ᵥ payoffY R S T P - (s * (v ⬝ᵥ payoffX R S T P) + (1 - s) * l)) = 0 := by
    linear_combination -h
  have := (mul_eq_zero.1 h').resolve_left hφ
  linarith
