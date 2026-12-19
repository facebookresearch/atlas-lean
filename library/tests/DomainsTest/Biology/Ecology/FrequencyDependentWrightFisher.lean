/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FrequencyDependentWrightFisher
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Moran-type bounds in the frequency-dependent Wright–Fisher game

* Non-vacuity: the game with payoffs `a = b = 3`, `c = d = 1` and `w = 1 / 2`, where `A` strictly
  dominates, satisfies the standing assumption, so the conclusions of
  `moranTypeBounds_frequencyDependentWrightFisher` apply to it: for example
  `liminf_N p_N(1) > 0`, the sandwich at the state `1` for `N = N₀`, and `∂p_{N₀}(1)/∂w > 0`.
* At `w = 0` both fitnesses are `1` and the standing assumption fails.
* For two individuals, `p_2(1) = ξ² / (ξ² + (1 - ξ)²)` with `ξ = ξ_2(1)`, and
  `absorption_frequencyDependentWrightFisher` gives `p_2(0) = 0` and `p_2(2) = 1`.
* The derivative clause at a fixed `N`, with no standing assumption
  (`parameterDerivatives_frequencyDependentWrightFisher`): for `N = 2` and
  `(a, b, c, d, w) = (4, 2, 3, 1, 1 / 4)`, `∂p_2(1)/∂b > 0` and `∂p_2(1)/∂c < 0`.
* A boundary probe for the derivative in `w`: for `N = 2` and `(a, b, c, d) = (4, 2, 3, 1)`, a
  point of the domain `a > c > 0`, `b > d > 0` where `c > b`, so that `g_2(1) > f_2(1)`, the
  parameter is `ξ_2(1) = 5 / 11` at `w = 1 / 4` and `3 / 7` at `w = 1 / 2`, and the fixation
  probability falls from `25 / 61` to `9 / 25`. So on that domain the sign of `∂p_N(i)/∂w` needs
  a condition such as `g_N < f_N` at the interior states, which
  `parameterDerivatives_frequencyDependentWrightFisher` shows to be sufficient; it is not
  necessary.
-/

namespace DomainsTest.Biology.Ecology.FrequencyDependentWrightFisher

open Filter Real
open Domains.Biology.Ecology.FrequencyDependentWrightFisher
open Domains.Biology.Ecology.MoranGameGraphShapes (fitA fitB)
open MathlibExt.Probability

-- Non-vacuity of the standing assumption.
theorem strongSelection_3311 : ∃ N₀ α γ, StrongSelection 3 3 1 1 (1 / 2) N₀ α γ :=
  moranTypeBounds_frequencyDependentWrightFisher.2.2.1 3 3 1 1 (1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

-- A conclusion for that game: a single `A` individual invades with positive probability in large
-- populations.
example : 0 < liminf (fun N => fixationProb N 3 3 1 1 (1 / 2) (Fin.ofNat (N + 1) 1)) atTop := by
  obtain ⟨N₀, α, γ, h⟩ := strongSelection_3311
  exact (moranTypeBounds_frequencyDependentWrightFisher.2.2.2.1 3 3 1 1 (1 / 2) N₀ α γ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h).2.2.1 1 le_rfl

-- The sandwich for that game at the state `1` of a population of size `N₀`.
example : ∃ (N₀ : ℕ) (α γ : ℝ) (h : 2 ≤ N₀),
    (1 - exp (-2 * (1 - γ)) ^ 1) / (1 - exp (-2 * (1 - γ)) ^ N₀) ≤
        fixationProb N₀ 3 3 1 1 (1 / 2) ⟨1, by omega⟩ ∧
      fixationProb N₀ 3 3 1 1 (1 / 2) ⟨1, by omega⟩ ≤
        (1 - exp (-2 * (1 - α) / α) ^ 1) / (1 - exp (-2 * (1 - α) / α) ^ N₀) := by
  obtain ⟨N₀, α, γ, h⟩ := strongSelection_3311
  exact ⟨N₀, α, γ, h.1, (moranTypeBounds_frequencyDependentWrightFisher.2.2.2.1 3 3 1 1 (1 / 2)
    N₀ α γ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h).1 N₀ le_rfl ⟨1, by have := h.1; omega⟩ le_rfl (by have := h.1; simp; omega)⟩

-- The derivative in `w` for that game is positive at the state `1` of a population of size `N₀`,
-- where the standing assumption holds.
example : ∃ (N₀ : ℕ) (h : 2 ≤ N₀), ∃ D,
    HasDerivAt (fun x => fixationProb N₀ 3 3 1 1 x ⟨1, by omega⟩) D (1 / 2) ∧ 0 < D := by
  obtain ⟨N₀, α, γ, h⟩ := strongSelection_3311
  obtain ⟨-, -, -, -, D, hD, hpos⟩ := moranTypeBounds_frequencyDependentWrightFisher.2.2.2.2 N₀ 3
    3 1 1 (1 / 2) h.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨1, by have := h.1; omega⟩ le_rfl (by have := h.1; simp; omega)
  exact ⟨N₀, h.1, D, hD, hpos N₀ α γ h le_rfl⟩

-- At `w = 0`.
example (N : ℕ) (a b c d : ℝ) (i : ℕ) : fitA N a b 0 i = 1 ∧ fitB N c d 0 i = 1 :=
  moranTypeBounds_frequencyDependentWrightFisher.1 N a b c d i

example (N₀ : ℕ) (α γ : ℝ) : ¬ StrongSelection 3 3 1 1 0 N₀ α γ :=
  moranTypeBounds_frequencyDependentWrightFisher.2.1 3 3 1 1 N₀ α γ

-- For two individuals the fixation probability from `1` solves
-- `p = (1 - ξ)² · 0 + 2 ξ (1 - ξ) p + ξ² · 1`.
private theorem fixationProb_two_one {a b c d w : ℝ}
    (habs : BinomialChain.IsAbsorbing 2 fun j => xi 2 a b c d w j) :
    fixationProb 2 a b c d w 1 =
      xi 2 a b c d w 1 ^ 2 / (xi 2 a b c d w 1 ^ 2 + (1 - xi 2 a b c d w 1) ^ 2) := by
  have hx := habs.interior 1 (by simp) (by simp)
  set x := xi 2 a b c d w 1 with hxdef
  have hden : 0 < x ^ 2 + (1 - x) ^ 2 := by nlinarith [hx.1, hx.2]
  have hP := BinomialChain.matrix_mem_rowStochastic habs.mem_Icc
  have habsB : ∀ s ∈ ({0, 2} : Set (Fin 3)),
      BinomialChain.matrix 2 (fun j => xi 2 a b c d w j) s s = 1 := by
    rintro s (rfl | rfl)
    · exact BinomialChain.matrix_zero_zero habs.zero
    · exact BinomialChain.matrix_last_last habs.last
  have hreach : ∀ y ∉ ({0, 2} : Set (Fin 3)), ∃ n, ∃ s ∈ ({0, 2} : Set (Fin 3)),
      0 < (BinomialChain.matrix 2 (fun j => xi 2 a b c d w j) ^ n) y s := by
    intro y hy
    have hy1 : y = 1 := by
      fin_cases y <;> simp_all
    subst hy1
    exact ⟨1, 2, by simp, by
      rw [pow_one]
      exact BinomialChain.matrix_pos habs (by simp) (by simp) 2⟩
  have key := Matrix.limUnder_pow_apply_eq_of_harmonic hP habsB hreach (z := 2) (by simp)
    (φ := ![0, x ^ 2 / (x ^ 2 + (1 - x) ^ 2), 1]) (fun y hy => ?_) (by simp)
    (fun s hs hs2 => ?_) 1
  · simpa [fixationProb, BinomialChain.fixationProb] using key
  · have hy1 : y = 1 := by
      fin_cases y <;> simp_all
    subst hy1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [BinomialChain.matrix_apply]
    norm_num
    rw [← hxdef]
    field_simp
    ring
  · rcases hs with rfl | rfl
    · simp
    · exact absurd rfl hs2

private theorem absorbing_4231 {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    BinomialChain.IsAbsorbing 2 fun j => xi 2 4 2 3 1 w j :=
  (absorption_frequencyDependentWrightFisher (N := 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hw0 hw1).1

-- The absorbing states: `p_2(0) = 0` and `p_2(2) = 1`.
example : fixationProb 2 4 2 3 1 (1 / 4) 0 = 0 ∧ fixationProb 2 4 2 3 1 (1 / 4) 2 = 1 :=
  let h := absorption_frequencyDependentWrightFisher (N := 2) (a := 4) (b := 2) (c := 3) (d := 1)
    (w := 1 / 4) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩

-- The derivative clause at `N = 2`, without the standing assumption: the signs in `b` and `c`.
example : (∃ D, HasDerivAt (fun x => fixationProb 2 4 x 3 1 (1 / 4) 1) D 2 ∧ 0 < D) ∧
    ∃ D, HasDerivAt (fun x => fixationProb 2 4 2 x 1 (1 / 4) 1) D 3 ∧ D < 0 := by
  obtain ⟨-, hb, hc, -, -⟩ := parameterDerivatives_frequencyDependentWrightFisher (N := 2)
    (a := 4) (b := 2) (c := 3) (d := 1) (w := 1 / 4) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by simp) (by simp)
  exact ⟨hb, hc⟩

example : xi 2 4 2 3 1 (1 / 4) 1 = 5 / 11 := by norm_num [xi, fitA, fitB]

example : xi 2 4 2 3 1 (1 / 2) 1 = 3 / 7 := by norm_num [xi, fitA, fitB]

-- The fixation probability falls as `w` rises from `1 / 4` to `1 / 2`.
example : fixationProb 2 4 2 3 1 (1 / 2) 1 < fixationProb 2 4 2 3 1 (1 / 4) 1 := by
  rw [fixationProb_two_one (absorbing_4231 (by norm_num) (by norm_num)),
    fixationProb_two_one (absorbing_4231 (by norm_num) (by norm_num))]
  norm_num [xi, fitA, fitB]

end DomainsTest.Biology.Ecology.FrequencyDependentWrightFisher
