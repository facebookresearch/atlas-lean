/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StochasticChoice.LuceChoiceAxiom
import Mathlib.Tactic

/-!
# Tests for Luce's choice axiom

* Three options of values $3$, $2$ and $1$: the share rule is a random choice rule and a Luce
  rule, so it satisfies the choice axiom; the first option is chosen with probability $1/2$ from
  all three, $3/5$ from the first two, and one of the first two with probability $5/6$ from all
  three.
* The same rule has the odds $3/2$ of the first option against the second in every menu.
* On `Fin 3`, choosing the largest option chooses the third from all three with probability $1$,
  and it is no Luce rule.

The rules are explicit, so every hypothesis of the theorems is proved; no hypothesis is assumed.
-/

namespace DomainsTest.Economics.StochasticChoice.LuceChoiceAxiom

open Domains.Economics.StochasticChoice Finset

-- The values of three options.
private def v : Fin 3 → ℝ := ![3, 2, 1]

private theorem v_pos (s : Fin 3) : 0 < v s := by
  fin_cases s <;> norm_num [v]

-- The share rule of these values: the value of `B ∩ A` over the value of `A`.
private noncomputable def share (B A : Finset (Fin 3)) : ℝ :=
  (∑ s ∈ B ∩ A, v s) / ∑ s ∈ A, v s

-- The share rule is a random choice rule.
private theorem share_isRandomChoiceRule : IsRandomChoiceRule share := by
  have hV : ∀ A : Finset (Fin 3), A.Nonempty → 0 < ∑ s ∈ A, v s := fun A hA =>
    sum_pos (fun s _ => v_pos s) hA
  refine ⟨fun B A hA => ?_, fun B A hA => ?_, fun B C A hA hBC => ?_, fun A hA => ?_⟩
  · exact div_nonneg (sum_nonneg fun s _ => (v_pos s).le) (hV A hA).le
  · rw [share, div_le_one (hV A hA)]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun s _ _ => (v_pos s).le
  · rw [share, share, share, union_inter_distrib_right,
      sum_union (disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left hBC)), add_div]
  · rw [share, inter_self, div_self (hV A hA).ne']

-- The share rule is a Luce rule with the values `v`.
private theorem share_isLuceRule : IsLuceRule share :=
  ⟨v, v_pos, fun A s hs => by rw [share, singleton_inter_of_mem hs, sum_singleton]⟩

-- The share rule satisfies the choice axiom.
example : SatisfiesChoiceAxiom share :=
  (satisfiesChoiceAxiom_of_isLuceRule share_isRandomChoiceRule share_isLuceRule).1

-- The first option is chosen with probability `1/2` from all three, `3/5` from the first two, and
-- one of the first two with probability `5/6` from all three, and `1/2 = (3/5)(5/6)`.
example : share {0} univ = 1 / 2 ∧ share {0} {0, 1} = 3 / 5 ∧ share {0, 1} univ = 5 / 6 ∧
    share {0} univ = share {0} {0, 1} * share {0, 1} univ := by
  have h := (satisfiesChoiceAxiom_of_isLuceRule share_isRandomChoiceRule share_isLuceRule).1
    {0, 1} univ (subset_univ _) 0 (by decide)
  refine ⟨?_, ?_, ?_, h⟩ <;> simp [share, v, Fin.sum_univ_three] <;> norm_num

-- The odds of the first option against the second are `3/2` in every menu that contains both.
example (A : Finset (Fin 3)) (h0 : 0 ∈ A) (h1 : 1 ∈ A) : share {0} A / share {1} A = 3 / 2 := by
  have hpos := (satisfiesChoiceAxiom_of_isLuceRule share_isRandomChoiceRule share_isLuceRule).2
  have h := ((satisfiesChoiceAxiom_iff_ratio share_isRandomChoiceRule hpos).1
    (satisfiesChoiceAxiom_of_isLuceRule share_isRandomChoiceRule share_isLuceRule).1) A 0 1 h0 h1
  rw [h]
  simp [share, v]
  norm_num

-- On `Fin 3`, choosing the largest option chooses the third option from all three.
example : chooseMax {2} (univ : Finset (Fin 3)) = 1 := by
  simp [chooseMax]
  decide

-- On `Fin 3`, choosing the largest option satisfies the choice axiom and is no Luce rule.
example : SatisfiesChoiceAxiom (chooseMax (S := Fin 3)) ∧ ¬ IsLuceRule (chooseMax (S := Fin 3)) :=
  (chooseMax_not_isLuceRule (s := (0 : Fin 3)) (t := 1) (by decide)).2

end DomainsTest.Economics.StochasticChoice.LuceChoiceAxiom
