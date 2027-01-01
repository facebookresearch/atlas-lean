/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.CheckedTreeSearch
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for checked tree search

The verdicts are built as independent Bernoulli verdicts on the product space, so that every
hypothesis of the statements is proved.

* Two choices, two steps, wrong partial solutions accepted with probability $1/4$ and right ones
  with probability one: the mean counts at levels $0$, $1$ and $2$ are $1$, $5/4$ and $11/8$, and
  the mean total is at most $9/2$.
* Ten choices, wrong partial solutions accepted with probability $1/20$: the mean count at each
  level is at most $19/10$, whatever the acceptance probability of right ones.
* Ten choices, wrong partial solutions accepted with probability $1/5$ and right ones with
  probability one: the mean count is $(9/5)\, 2^d - 4/5$ at level $d \le H$, and at least $(9/5)\,
  2^{H - 1}$ at level $H$ for $H \ge 1$.
* Two choices, wrong partial solutions accepted with probability $1/2$ and right ones with
  probability one: the mean total with $H$ steps is $(H + 1) + H (H + 1)/4$.
* When right partial solutions are accepted with probability one, so is the solution.
-/

open Finset MeasureTheory ProbabilityTheory unitInterval
open Cslib.MachineLearning.VerifiableRewards.CheckedTreeSearch

namespace CSLibExtTest.MachineLearning.VerifiableRewards.CheckedTreeSearch

variable {H b : ℕ}

/-- The acceptance probability of a nonempty partial solution: `s` if it is right, `q` if not. -/
noncomputable def accept (g : Fin H → Fin b) (s q : I) (x : Prefix H b) : I :=
  if IsRight g x then s else q

/-- The law of independent verdicts with these acceptance probabilities. -/
noncomputable def law (g : Fin H → Fin b) (s q : I) : Measure (Prefix H b → Bool) :=
  Measure.pi fun x => bernoulliMeasure true false (accept g s q x)

/-- The verdicts are measurable. -/
theorem law_measurable (x : Prefix H b) : Measurable fun ω : Prefix H b → Bool => ω x :=
  measurable_pi_apply x

/-- The verdicts are independent. -/
theorem law_indep (g : Fin H → Fin b) (s q : I) :
    iIndepFun (fun (x : Prefix H b) (ω : Prefix H b → Bool) => ω x) (law g s q) :=
  iIndepFun_pi (X := fun _ v => v) fun _ => aemeasurable_id

/-- A right partial solution is accepted with probability `s`, a wrong one with probability `q`. -/
theorem law_marg (g : Fin H → Fin b) (s q : I) (x : Prefix H b) :
    (law g s q).real {ω | ω x = true} = if IsRight g x then (s : ℝ) else q := by
  have hmap : (law g s q).map (Function.eval x) = bernoulliMeasure true false (accept g s q x) := by
    rw [law, Measure.pi_map_eval]
    simp
  have e : (law g s q).real {ω | ω x = true} =
      ((law g s q).map (Function.eval x)).real {true} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton _)]
    rfl
  rw [e, hmap, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl
    (by simp)]
  unfold accept
  split_ifs <;> rfl

/-- The probability `1/4`. -/
noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

/-- **Two choices and two steps.** With wrong partial solutions accepted with probability `1/4` and
right ones with probability one, the mean counts at levels `0`, `1` and `2` are `1`, `5/4` and
`11/8`, and the mean total is at most `9/2`. -/
theorem two_choices (g : Fin 2 → Fin 2) :
    ∫ ω, (keptCount (fun x ω => ω x) (by norm_num : 0 ≤ 2) ω : ℝ) ∂law g 1 quarter = 1 ∧
    ∫ ω, (keptCount (fun x ω => ω x) (by norm_num : 1 ≤ 2) ω : ℝ) ∂law g 1 quarter = 5 / 4 ∧
    ∫ ω, (keptCount (fun x ω => ω x) (le_refl 2) ω : ℝ) ∂law g 1 quarter = 11 / 8 ∧
    ∫ ω, (totalCount (fun x ω => ω x) ω : ℝ) ∂law g 1 quarter ≤ 9 / 2 := by
  have h := fun d (hd : d ≤ 2) => (mean_keptCount (law_measurable (H := 2) (b := 2))
    (law_indep g 1 quarter) (law_marg g 1 quarter) hd).2 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h 0 (by norm_num)]
    simp
  · rw [h 1 (by norm_num)]
    simp [quarter]
    norm_num
  · rw [h 2 le_rfl]
    simp [quarter, sum_range_succ]
    norm_num
  · have h2 := (mean_count_le_of_lt (law_measurable (H := 2) (b := 2)) (law_indep g 1 quarter)
      (law_marg g 1 quarter) (by norm_num) (by simp [quarter]) (by simp [quarter]; norm_num)).2
    refine h2.trans (le_of_eq ?_)
    simp [quarter]
    norm_num

/-- The probability `1/20`. -/
noncomputable def oneIn20 : I := ⟨1 / 20, by norm_num, by norm_num⟩

/-- **Ten choices, wrong partial solutions accepted with probability `1/20`.** At most `19/10` kept
partial solutions with each number of steps in the mean, whatever the acceptance probability of
right ones. -/
theorem ten_choices_few (g : Fin H → Fin 10) (s : I) (d : ℕ) (hd : d ≤ H) :
    ∫ ω, (keptCount (fun x ω => ω x) hd ω : ℝ) ∂law g s oneIn20 ≤ 19 / 10 := by
  have h := (mean_count_le_of_lt (law_measurable (H := H) (b := 10)) (law_indep g s oneIn20)
    (law_marg g s oneIn20) (by norm_num) (by simp [oneIn20]) (by simp [oneIn20]; norm_num)).1 d hd
  refine h.trans (le_of_eq ?_)
  simp [oneIn20]
  norm_num

/-- The probability `1/5`. -/
noncomputable def oneIn5 : I := ⟨1 / 5, by norm_num, by norm_num⟩

/-- **Ten choices, wrong partial solutions accepted with probability `1/5`.** With right ones
accepted with probability one, the mean count at level `d` is `(9/5) 2^d - 4/5`, and for `H ≥ 1` the
mean count at level `H` is at least `(9/5) 2^(H - 1)`. -/
theorem ten_choices_many (g : Fin H → Fin 10) (d : ℕ) (hd : d ≤ H) :
    ∫ ω, (keptCount (fun x ω => ω x) hd ω : ℝ) ∂law g 1 oneIn5 = 9 / 5 * 2 ^ d - 4 / 5 ∧
      (1 ≤ H → 9 / 5 * 2 ^ (H - 1) ≤ ∫ ω, (keptCount (fun x ω => ω x) le_rfl ω : ℝ)
        ∂law g 1 oneIn5) := by
  refine ⟨?_, fun hH => ?_⟩
  · rw [(mean_keptCount (law_measurable (H := H) (b := 10)) (law_indep g 1 oneIn5)
      (law_marg g 1 oneIn5) hd).2 rfl]
    have hq : ((oneIn5 : I) : ℝ) = 1 / 5 := rfl
    rw [hq, show ((10 : ℕ) : ℝ) * (1 / 5) = 2 by norm_num, geom_sum_eq (by norm_num)]
    push_cast
    ring
  · have h := (le_mean_count (law_measurable (H := H) (b := 10)) (law_indep g 1 oneIn5)
      (law_marg g 1 oneIn5) hH).1
    have hq : ((oneIn5 : I) : ℝ) = 1 / 5 := rfl
    rw [hq, show ((10 : ℕ) : ℝ) * (1 / 5) = 2 by norm_num] at h
    refine le_of_eq_of_le ?_ h
    push_cast
    ring

/-- The probability `1/2`. -/
noncomputable def oneHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **Two choices, wrong partial solutions accepted half of the time.** With right ones accepted
with probability one, the mean number of kept partial solutions with at most `H` steps is `(H + 1) +
H (H + 1) / 4`. -/
theorem two_choices_half (g : Fin H → Fin 2) :
    ∫ ω, (totalCount (fun x ω => ω x) ω : ℝ) ∂law g 1 oneHalf = (H + 1) + H * (H + 1) / 4 := by
  have h := (mean_count_eq_of_eq (law_measurable (H := H) (b := 2)) (law_indep g 1 oneHalf)
    (law_marg g 1 oneHalf) (by simp [oneHalf])).2
  rw [h]
  push_cast
  ring

/-- **The solution is kept with probability one if each right partial solution is accepted with
probability one.** -/
theorem solution_kept (g : Fin H → Fin b) (q : I) :
    (law g 1 q).real {ω | ∀ j, ω (prefixOf le_rfl g j) = true} = 1 := by
  have h := (right_solution_kept (law_indep g 1 q) (law_marg g 1 q)).1
  rw [h]
  simp

end CSLibExtTest.MachineLearning.VerifiableRewards.CheckedTreeSearch
