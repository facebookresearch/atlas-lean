/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LogitAsymmetricPennies
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.GameTheory.TwoByTwo
import Mathlib.Tactic

/-! # Tests for the logit equilibrium of asymmetric matching pennies

The examples write the row player's logit response as the softmax of the two average payoffs divided
by the temperature; check that $(1/2, 1/2)$ satisfies the two equations for $x = 1$; give the bounds
for $x = 3$ and $x = 0$; compare the equilibria for $x = 2$ and $x = 3$ at temperature $1$; and
derive the Nash equilibrium $(1/2, 1/(1 + c))$ of the game with payoff $c > 0$ from the
classification of $2 \times 2$ games. The examples for $x = 3$ and $x = 0$ assume
$\beta_1, \beta_2 > 0$ and the two equilibrium equations, the comparison assumes the equations at
$x = 2$ and at $x = 3$, and the last example assumes $c > 0$; every other hypothesis is proved. -/

open Real
open MathlibExt.GameTheory.LogitAsymmetricPennies

namespace MathlibExtTest.GameTheory.LogitAsymmetricPennies

/-- The row player's logit response is the softmax probability of Top, whose average payoff is
$x q$, against Bottom, whose average payoff is $1 - q$, each divided by the temperature. -/
example (x q β₁ : ℝ) :
    softmax ![(1 - q) / β₁, x * q / β₁] 1 = sigmoid (((x + 1) * q - 1) / β₁) := by
  rw [softmax_pair]
  congr 1
  ring

/-- For $x = 1$ the pair $(1/2, 1/2)$ satisfies both equations at every pair of temperatures. -/
example (β₁ β₂ : ℝ) : (1 / 2 : ℝ) = sigmoid (((1 + 1) * (1 / 2) - 1) / β₁) ∧
    (1 / 2 : ℝ) = sigmoid ((1 - 2 * (1 / 2)) / β₂) := by
  norm_num [sigmoid_zero]

/-- For $x = 3$ the row player plays Top with probability above $1/2$, and the column player
plays Left with probability between $1/4$ and $1/2$. -/
example {β₁ β₂ p q : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂)
    (hp : p = sigmoid (((3 + 1) * q - 1) / β₁)) (hq : q = sigmoid ((1 - 2 * p) / β₂)) :
    1 / 2 < p ∧ 1 / 4 < q ∧ q < 1 / 2 := by
  have := ((logitEquilibrium_bounds h1 h2 hp hq).1 (by norm_num))
  norm_num at this
  exact this

/-- For $x = 0$, when the row player earns nothing at (Top, Left), it plays Top with probability
below $1/2$, and the column player plays Left with probability above $1/2$. -/
example {β₁ β₂ p q : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂)
    (hp : p = sigmoid (((0 + 1) * q - 1) / β₁)) (hq : q = sigmoid ((1 - 2 * p) / β₂)) :
    p < 1 / 2 ∧ 1 / 2 < q :=
  let h := (logitEquilibrium_bounds h1 h2 hp hq).2.1 (by norm_num) (by norm_num)
  ⟨h.1, h.2.1⟩

/-- At temperature $1$ for both players, the logit equilibrium for $x = 3$ has a larger probability
of Top and a smaller probability of Left than the one for $x = 2$. -/
example {p q p' q' : ℝ}
    (hp : p = sigmoid (((2 + 1) * q - 1) / 1)) (hq : q = sigmoid ((1 - 2 * p) / 1))
    (hp' : p' = sigmoid (((3 + 1) * q' - 1) / 1)) (hq' : q' = sigmoid ((1 - 2 * p') / 1)) :
    p < p' ∧ q' < q :=
  logitEquilibrium_strictMono (by norm_num) (by norm_num) one_pos one_pos hp hq hp' hq'

/-- For a payoff $c > 0$ at (Top, Left), the only Nash equilibrium plays Top with probability
$1/2$ and Left with probability $1/(1 + c)$. -/
example {c : ℝ} (hc : 0 < c) (s t : Convexity.StdSimplex ℝ (Fin 2)) :
    MathlibExt.GameTheory.LemkeHowsonWanted.IsBimatrixNash ![![c, 0], ![0, 1]] ![![0, 1], ![1, 0]]
      s t ↔ s.weights 0 = 1 / 2 ∧ t.weights 0 = 1 / (1 + c) := by
  have hne : (-1 - c : ℝ) ≠ 0 := by linarith
  have e : (-1 : ℝ) / (-1 - c) = 1 / (1 + c) := by
    rw [div_eq_div_iff hne (by linarith)]
    ring
  rw [MathlibExt.GameTheory.TwoByTwo.isBimatrixNash_iff_of_crossing]
  · simp only [MathlibExt.GameTheory.TwoByTwo.rowGap, MathlibExt.GameTheory.TwoByTwo.colGap]
    norm_num
    rw [e]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h, -⟩)
      · exact ⟨h1, h2.trans (one_div _)⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2.trans (one_div _).symm⟩
  · simp [MathlibExt.GameTheory.TwoByTwo.rowGap]
    linarith
  · simp [MathlibExt.GameTheory.TwoByTwo.colGap]

end MathlibExtTest.GameTheory.LogitAsymmetricPennies
