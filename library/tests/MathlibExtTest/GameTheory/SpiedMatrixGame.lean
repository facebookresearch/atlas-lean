/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpiedMatrixGame
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! # Tests for the matrix game with a spy

The examples work out the game with rows $(4, -2)$ and $(-1, 1)$: the threshold
$\pi^\ast = 5/6$, the guarantee of $x^\ast = 1/4$ at $\pi = 1/2$, and the best strategies at
$\pi = 1/2$, $\pi = 9/10$ and $\pi = 5/6$; matching pennies, with the threshold $\pi^\ast = 1$, the
guarantee $-\pi$ of the even mixture and its being the best strategy for $\pi < 1$; and the
guarantee of a pure row. The example on the best strategy in matching pennies assumes $\pi < 1$
and that $x$ is a best strategy, and the example on a pure row assumes $0 \le \pi \le 1$; every
other hypothesis is proved. -/

open Matrix Convexity
open MathlibExt.GameTheory.SpiedMatrixGame

namespace MathlibExtTest.GameTheory.SpiedMatrixGame

-- The mixed strategy with weights `1/4` and `3/4`.
private noncomputable def quarter : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![1 / 4, 3 / 4] (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

private lemma quarter_zero : quarter.weights 0 = 1 / 4 := by
  simp [quarter, StdSimplex.ofWeights_weights]

/-- With rows $(4, -2)$ and $(-1, 1)$, whose values are $v = 1/4$, $w = -1$ and $m^\ast = -5/4$, the
quotient $(v - w)/(v - m^\ast)$ is $5/6$. -/
example : ((1 / 4 : ℝ) - -1) / (1 / 4 - -5 / 4) = 5 / 6 := by norm_num

/-- With rows $(4, -2)$ and $(-1, 1)$ and $\pi = 1/2$, the strategy $x^\ast = 1/4$ guarantees
$-1/2$, and no strategy guarantees more. -/
example : spiedGuarantee !![4, -2; -1, 1] (1 / 2) quarter = -1 / 2 ∧
    ∀ x, spiedGuarantee !![4, -2; -1, 1] (1 / 2) x ≤ -1 / 2 := by
  have := spiedGuarantee_two_le (a := 4) (b := -2) (c := -1) (d := 1) (xs := 1 / 4) (v := 1 / 4)
    (ms := -5 / 4) (w := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (1 / 2)
  obtain ⟨-, -, -, -, -, hU, hX, -⟩ := this
  refine ⟨?_, fun x => ?_⟩
  · rw [hX quarter quarter_zero]
    norm_num
  · have := hU x
    norm_num at this
    linarith

/-- With rows $(4, -2)$ and $(-1, 1)$ and $\pi = 1/2 < 5/6$, every best strategy is $x^\ast$; with
$\pi = 9/10 > 5/6$, every best strategy is the pure second row. -/
example :
    (∀ x, spiedGuarantee !![4, -2; -1, 1] (1 / 2) x = -1 / 2 → x.weights 0 = 1 / 4) ∧
    (∀ x, spiedGuarantee !![4, -2; -1, 1] (9 / 10) x = -1 → x.weights 0 = 0) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := (spiedGuarantee_two_regimes (a := 4) (b := -2) (c := -1) (d := 1) (xs := 1 / 4)
      (v := 1 / 4) (ms := -5 / 4) (w := -1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 2)).1
      (by norm_num) x (by rw [hx]; norm_num)
    exact this
  · have := (spiedGuarantee_two_regimes (a := 4) (b := -2) (c := -1) (d := 1) (xs := 1 / 4)
      (v := 1 / 4) (ms := -5 / 4) (w := -1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (9 / 10)).2.1
      (by norm_num) (by norm_num) x (by rw [hx]; norm_num)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · norm_num at h
    · exact h

/-- With rows $(4, -2)$ and $(-1, 1)$ and $\pi = 5/6$, the strategy $x^\ast$ and the pure second
row both guarantee $-1$, and so does every mixture between them. -/
example : ∀ x : StdSimplex ℝ (Fin 2), x.weights 0 ≤ 1 / 4 →
    spiedGuarantee !![4, -2; -1, 1] (5 / 6) x = -1 := by
  have := (spiedGuarantee_two_regimes (a := 4) (b := -2) (c := -1) (d := 1) (xs := 1 / 4)
      (v := 1 / 4) (ms := -5 / 4) (w := -1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (5 / 6)).2.2
    (by norm_num)
  intro x hx
  exact this.2 (by norm_num) x hx

-- The even mixture.
private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

/-- In matching pennies, with rows $(1, -1)$ and $(-1, 1)$, whose values are $v = 0$ and
$m^\ast = w = -1$, the quotient $(v - w)/(v - m^\ast)$ is $1$, and the even mixture guarantees
$-\pi$. -/
example (π : ℝ) : ((0 : ℝ) - -1) / (0 - -1) = 1 ∧
    spiedGuarantee !![1, -1; -1, 1] π half = -π := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨-, -, -, -, -, -, hX, -⟩ := spiedGuarantee_two_le (a := 1) (b := -1) (c := -1)
    (d := 1) (xs := 1 / 2) (v := 0) (ms := -1) (w := -1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) π
  rw [hX half (by simp [half, StdSimplex.ofWeights_weights])]
  ring

/-- In matching pennies, for every $\pi < 1$ every best strategy is the even mixture. -/
example (π : ℝ) (hπ : π < 1) (x : StdSimplex ℝ (Fin 2))
    (hx : spiedGuarantee !![1, -1; -1, 1] π x = max ((1 - π) * 0 + π * -1) (-1)) :
    x.weights 0 = 1 / 2 := by
  have := (spiedGuarantee_two_regimes (a := 1) (b := -1) (c := -1) (d := 1) (xs := 1 / 2)
    (v := 0) (ms := -1) (w := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) π).1 (by norm_num; exact hπ) x hx
  exact this

/-- A pure row guarantees its minimum, whatever the chance of being seen: the first row of
$(4, -2)$ and $(-1, 1)$ guarantees $-2$. -/
example (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    spiedGuarantee !![4, -2; -1, 1] π (StdSimplex.single 0) = -2 := by
  rw [(spiedGuarantee_le !![4, -2; -1, 1] h0 h1).2 0]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq (by simp)
  · exact Finset.le_inf' _ _ fun j _ => by fin_cases j <;> norm_num

end MathlibExtTest.GameTheory.SpiedMatrixGame
