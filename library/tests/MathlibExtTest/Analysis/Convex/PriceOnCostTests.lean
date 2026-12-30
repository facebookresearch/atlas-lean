/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.PriceOnCost
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for a price on the cost and a budget

With costs $(100, 200, 400)$ and rewards $(1/2, 11/20, 4/5)$, the second option is the best single
option for the budget $200$ but is best at no price $\mu \ge 0$; the largest reward of a mixture of
cost at most $200$ is $3/5$, reached by the mixture with the weights $2/3$ and $1/3$ on the first
and the third option, which are both best at the price $\mu = 1/1000$; and at the price $\mu = 0$ no
mixture of cost at most $400$ earns more than $4/5$. Further cases: one option; two options of equal
cost; two equal options; the budget equal to the smallest cost; negative rewards at the prices $0$
and $3$; three options on one line, all best at the same price; and two options of equal reward and
different costs, both best at the price $0$.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Convex.PriceOnCost

open Finset Matrix MathlibExt.Probability.FiniteDist MathlibExt.Analysis.Convex.PriceOnCost

/-- The costs `100, 200, 400`. -/
def cost3 : Fin 3 → ℝ := ![100, 200, 400]

/-- The rewards `1/2, 11/20, 4/5`. -/
noncomputable def reward3 : Fin 3 → ℝ := ![1 / 2, 11 / 20, 4 / 5]

/-- The mixture `2/3, 0, 1/3` of the first and the third option. -/
noncomputable def mix3 : Fin 3 → ℝ := ![2 / 3, 0, 1 / 3]

/-- The mixture `2/3, 0, 1/3` is a law. -/
theorem isDist_mix3 : IsDist mix3 := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [mix3]
  · simp [mix3, Fin.sum_univ_three]
    norm_num

/-- The mixture `2/3, 0, 1/3` costs `200` and earns `3/5`. -/
theorem mix3_dot : mix3 ⬝ᵥ cost3 = 200 ∧ mix3 ⬝ᵥ reward3 = 3 / 5 := by
  constructor <;> simp [mix3, cost3, reward3, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- With costs `(100, 200, 400)` and rewards `(1/2, 11/20, 4/5)`, the second option is the best
single option for the budget `200`, but it is best at no price `μ ≥ 0`: the mixture `2/3, 1/3` of
the first and the third option costs `200` and earns `3/5`. -/
example : (∀ j, cost3 j ≤ 200 → reward3 j ≤ reward3 1) ∧
    ¬ ∃ μ, 0 ≤ μ ∧ IsBestAt cost3 reward3 μ 1 := by
  refine ⟨fun j hj => ?_, fun h => ?_⟩
  · fin_cases j <;> norm_num [cost3, reward3] at *
  · have h1 := ((exists_isBestAt_iff cost3 reward3 1).1.1 h) mix3 isDist_mix3
      (by rw [mix3_dot.1]; norm_num [cost3])
    rw [mix3_dot.2] at h1
    norm_num [reward3] at h1

/-- On the same options the largest reward of a mixture of cost at most `200` is `3/5`, reached by
the first and the third option, both best at the price `μ = 1/1000`. -/
example : IsGreatest {v | ∃ w, IsDist w ∧ w ⬝ᵥ cost3 ≤ 200 ∧ w ⬝ᵥ reward3 = v} (3 / 5) ∧
    IsBestAt cost3 reward3 (1 / 1000) 0 ∧ IsBestAt cost3 reward3 (1 / 1000) 2 := by
  have h0 : IsBestAt cost3 reward3 (1 / 1000) 0 := fun j => by
    fin_cases j <;> norm_num [cost3, reward3]
  have h2 : IsBestAt cost3 reward3 (1 / 1000) 2 := fun j => by
    fin_cases j <;> norm_num [cost3, reward3]
  refine ⟨⟨⟨mix3, isDist_mix3, mix3_dot.1.le, mix3_dot.2⟩, ?_⟩, h0, h2⟩
  rintro v ⟨w, hw, hwc, rfl⟩
  have h := (reward_le_priceValue cost3 reward3 (μ := 1 / 1000) (by norm_num)).1 200 w hw hwc
  have hsup : (univ.sup' univ_nonempty fun j => reward3 j - 1 / 1000 * cost3 j) = 2 / 5 :=
    le_antisymm (sup'_le _ _ fun j _ => by fin_cases j <;> norm_num [cost3, reward3])
      (by
        have := le_sup' (fun j => reward3 j - 1 / 1000 * cost3 j) (mem_univ 0)
        norm_num [cost3, reward3] at this
        exact this)
  rw [priceValue, hsup] at h
  linarith

/-- With one option, that option is best at every price. -/
example (c r : Fin 1 → ℝ) (μ : ℝ) : IsBestAt c r μ 0 := fun j => by
  rw [Subsingleton.elim j 0]

/-- Two options of equal cost: the one with the larger reward is best at every price, the other at
none. -/
example (μ : ℝ) : IsBestAt ![1, 1] ![0, 1] μ 1 ∧ ¬ IsBestAt ![(1 : ℝ), 1] ![0, 1] μ 0 := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · fin_cases j <;> norm_num
  · have := h 1
    norm_num at this

/-- Two equal options are both best at every price. -/
example (μ a b : ℝ) : IsBestAt ![a, a] ![b, b] μ 0 ∧ IsBestAt ![a, a] ![b, b] μ 1 :=
  ⟨fun j => by fin_cases j <;> simp, fun j => by fin_cases j <;> simp⟩

/-- At the budget `B = min c = 1`, with costs `(1, 2)` and rewards `(0, 1)`, the best mixture has
reward `0`: the first option is best at the price `μ = 1`. -/
example : IsGreatest {v | ∃ w, IsDist w ∧ w ⬝ᵥ ![(1 : ℝ), 2] ≤ 1 ∧ w ⬝ᵥ ![(0 : ℝ), 1] = v} 0 := by
  have h0 : IsBestAt ![(1 : ℝ), 2] ![0, 1] 1 0 := fun j => by fin_cases j <;> norm_num
  refine ⟨⟨Pi.single 0 1, ⟨fun j => ?_, by simp⟩, by simp, by simp⟩, ?_⟩
  · fin_cases j <;> simp
  · rintro v ⟨w, hw, hwc, rfl⟩
    have := ((reward_le_priceValue ![(1 : ℝ), 2] ![0, 1] zero_le_one).2 0 h0).1 w hw
      (by simpa using hwc)
    simpa using this

/-- Negative rewards: with costs `(1, 2)` and rewards `(-3, -1)`, the second option is best at the
price `0` and the first at the price `3`, which costs less and earns less. -/
example : IsBestAt ![(1 : ℝ), 2] ![-3, -1] 0 1 ∧ IsBestAt ![(1 : ℝ), 2] ![-3, -1] 3 0 ∧
    (![(1 : ℝ), 2] 0 ≤ ![(1 : ℝ), 2] 1 ∧ ![(-3 : ℝ), -1] 0 ≤ ![(-3 : ℝ), -1] 1) := by
  have h1 : IsBestAt ![(1 : ℝ), 2] ![-3, -1] 0 1 := fun j => by fin_cases j <;> norm_num
  have h0 : IsBestAt ![(1 : ℝ), 2] ![-3, -1] 3 0 := fun j => by fin_cases j <;> norm_num
  obtain ⟨hc, hr⟩ := cost_le_of_isBestAt _ _ (by norm_num : (0 : ℝ) < 3) h1 h0
  exact ⟨h1, h0, hc, hr le_rfl⟩

/-- At the price `μ = 0` the best option is the one with the largest reward, whatever its cost:
with costs `(100, 200, 400)` and rewards `(1/2, 11/20, 4/5)`, no mixture of cost at most `400`
earns more than `4/5`. -/
example : ∀ w, IsDist w → w ⬝ᵥ cost3 ≤ cost3 2 → w ⬝ᵥ reward3 ≤ reward3 2 := by
  have h : IsBestAt cost3 reward3 0 2 := fun j => by fin_cases j <;> norm_num [reward3]
  exact ((reward_le_priceValue cost3 reward3 le_rfl).2 2 h).1

/-- Three options on one line, with costs `(0, 1, 2)` and rewards `(0, 1, 2)`: all three are best at
the price `μ = 1`. -/
example : ∀ i, IsBestAt ![(0 : ℝ), 1, 2] ![0, 1, 2] 1 i := fun i j => by
  fin_cases i <;> fin_cases j <;> norm_num

/-- At the price `μ = 0` two options of equal reward and costs `1` and `2` are both best, so the
conclusion `c j ≤ c i` needs two different prices. -/
example : IsBestAt ![(1 : ℝ), 2] ![1, 1] 0 0 ∧ IsBestAt ![(1 : ℝ), 2] ![1, 1] 0 1 ∧
    ¬ (![(1 : ℝ), 2] 1 ≤ ![(1 : ℝ), 2] 0) :=
  ⟨fun j => by fin_cases j <;> norm_num, fun j => by fin_cases j <;> norm_num, by norm_num⟩

end MathlibExtTest.Analysis.Convex.PriceOnCost
