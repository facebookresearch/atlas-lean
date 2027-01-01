/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NormalizedGroups

/-!
# Tests for normalized groups

* Two answers per group: the mean update is the gradient of $p$; three answers: $\sqrt2$ times it;
  one answer: no update.
* Four answers at $p = 1/2$: the factor is $(3 + 2\sqrt3)/4$, between $3/2$ and $\sqrt3$, and the
  two upper bounds coincide there.
* Two answers, the first right, with probabilities $(1/4, 3/4)$: two answers per group move the
  logits by $(3/16, -3/16)$ on average, three answers by $\sqrt2$ times this.
* The same policy with its own standard deviation $\sqrt3/4$: one answer per group moves the logit
  of the right answer by $\sqrt3/4$ on average.
* For a probability law, the advantage with the policy's own standard deviation is the population
  advantage of the policy with the constant $0$.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.NormalizedGroups Finset MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.GroupRelativeAdvantage (normalizer populationAdvantage)

namespace NormalizedGroupsTests

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### Two and three answers per group -/

-- With two answers per group the mean update is the gradient of `p`.
example {π : Y → ℝ} (hπ1 : ∑ y, π y = 1) (G : Finset Y) :
    meanUpdate π G 2 = fun k => π k * ((if k ∈ G then 1 else 0) - ∑ y ∈ G, π y) := by
  rw [(meanUpdate_eq hπ1 G 2).1, normalizedGain_bounds.2.2.1]
  simp

-- With three answers per group it is `√2` times the gradient of `p`.
example {π : Y → ℝ} (hπ1 : ∑ y, π y = 1) (G : Finset Y) :
    meanUpdate π G 3 = fun k => √2 * (π k * ((if k ∈ G then 1 else 0) - ∑ y ∈ G, π y)) := by
  rw [(meanUpdate_eq hπ1 G 3).1, normalizedGain_bounds.2.2.2.1]

-- A group of one answer gives no update.
example {π : Y → ℝ} (hπ1 : ∑ y, π y = 1) (G : Finset Y) : meanUpdate π G 1 = 0 := by
  rw [(meanUpdate_eq hπ1 G 1).1]
  funext k
  simp [normalizedGain, show (Ioo 0 1 : Finset ℕ) = ∅ by decide]

/-! ### Four answers at `p = 1/2` -/

-- For four answers and `p = 1/2` the factor is `(3 + 2√3)/4`, between `3/2` and `√3`, and the two
-- upper bounds coincide.
example : normalizedGain 4 (1 / 2) = (3 + 2 * √3) / 4 ∧
    3 / 2 ≤ normalizedGain 4 (1 / 2) ∧ normalizedGain 4 (1 / 2) ≤ √3 ∧
    √(((4 : ℕ) - 1 : ℝ) / (4 : ℕ)) / √(1 / 2 * (1 - 1 / 2)) = √3 := by
  have hval : normalizedGain 4 (1 / 2) = (3 + 2 * √3) / 4 := by
    simp only [normalizedGain, show (Ioo 0 4 : Finset ℕ) = {1, 2, 3} by decide]
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show ((Nat.choose 4 2 : ℕ) : ℝ) = 6 by norm_num [Nat.choose]]
    ring
  obtain ⟨h1, -⟩ := normalizedGain_bounds.1 4 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, h2⟩ := normalizedGain_bounds.1 4 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨hval, by norm_num at h1; linarith, by norm_num at h2; exact h2, ?_⟩
  rw [show ((4 : ℕ) - 1 : ℝ) / (4 : ℕ) = 3 / 4 by norm_num, show (1 / 2 * (1 - 1 / 2) : ℝ) = 1 / 4
    by norm_num, ← Real.sqrt_div' _ (by norm_num)]
  norm_num

/-! ### A policy with two answers -/

-- Two answers, the first right with probability `1/4`: two answers per group move the logits by
-- `(3/16, -3/16)` on average, three answers by `√2` times this.
example : meanUpdate ![1 / 4, 3 / 4] {0} 2 = ![3 / 16, -3 / 16] ∧
    meanUpdate ![1 / 4, 3 / 4] {0} 3 = fun k => √2 * ![3 / 16, -3 / 16] k := by
  have hπ1 : ∑ y, (![1 / 4, 3 / 4] : Fin 2 → ℝ) y = 1 := by simp [Fin.sum_univ_two]; norm_num
  rw [(meanUpdate_eq hπ1 {0} 2).1, (meanUpdate_eq hπ1 {0} 3).1, normalizedGain_bounds.2.2.1,
    normalizedGain_bounds.2.2.2.1]
  constructor <;> funext k <;> fin_cases k <;> simp <;> norm_num

-- With the policy's own standard deviation `√(3/16) = √3/4`, one answer per group moves the logit
-- of the right answer by `√3/4` on average.
example : ∑ y : Fin 1 → Fin 2, (∏ i, (![1 / 4, 3 / 4] : Fin 2 → ℝ) (y i)) * (1 / (1 : ℕ) * ∑ i,
      ((if y i ∈ ({0} : Finset (Fin 2)) then 1 else 0) - ∑ y ∈ ({0} : Finset (Fin 2)),
        (![1 / 4, 3 / 4] : Fin 2 → ℝ) y) /
        √((∑ y ∈ ({0} : Finset (Fin 2)), (![1 / 4, 3 / 4] : Fin 2 → ℝ) y) *
          (1 - ∑ y ∈ ({0} : Finset (Fin 2)), (![1 / 4, 3 / 4] : Fin 2 → ℝ) y)) *
        ((if y i = 0 then 1 else 0) - (![1 / 4, 3 / 4] : Fin 2 → ℝ) 0)) = √3 / 4 := by
  have hπ1 : ∑ y, (![1 / 4, 3 / 4] : Fin 2 → ℝ) y = 1 := by simp [Fin.sum_univ_two]; norm_num
  rw [(arcsin_objective {0}).2.1 _ hπ1 1 le_rfl 0]
  simp only [sum_singleton, Matrix.cons_val_zero, mem_singleton, ↓reduceIte]
  rw [show (1 / 4 * (1 - 1 / 4) : ℝ) = 3 / 16 by norm_num, Real.sqrt_div' _ (by norm_num),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : 0 < √(3 : ℝ) := by positivity
  have h3' := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  field_simp
  nlinarith [h3']

/-! ### The policy's own standard deviation -/

-- For a probability law and marks in `{0, 1}`, the population advantage with the constant `0` is
-- `(r - p) / √(p (1 - p))`.
example [MeasurableSpace Y] [DiscreteMeasurableSpace Y] (π : PMF Y) (G : Finset Y) (y : Y) :
    populationAdvantage (fun _ : Unit => π.toMeasure) (fun _ z => if z ∈ G then (1 : ℝ) else 0) 0 ()
        y = ((if y ∈ G then 1 else 0) - ∑ z ∈ G, (π z).toReal) /
      √((∑ z ∈ G, (π z).toReal) * (1 - ∑ z ∈ G, (π z).toReal)) := by
  set r : Y → ℝ := fun z => if z ∈ G then 1 else 0 with hr
  have hint : ∀ f : Y → ℝ, ∫ z, f z ∂π.toMeasure = ∑ z, (π z).toReal * f z := fun f => by
    simp [PMF.integral_eq_sum]
  have hE : ∫ z, r z ∂π.toMeasure = ∑ z ∈ G, (π z).toReal := by
    rw [hint]
    simp [hr]
  have hsq : ∫ z, r z ^ 2 ∂π.toMeasure = ∑ z ∈ G, (π z).toReal := by
    rw [hint]
    simp [hr]
  have hV : variance r π.toMeasure =
      (∑ z ∈ G, (π z).toReal) * (1 - ∑ z ∈ G, (π z).toReal) := by
    rw [variance_eq_sub (MemLp.of_discrete)]
    simp only [Pi.pow_apply, hsq, hE]
    ring
  rw [populationAdvantage, normalizer, hE, hV, add_zero]

end NormalizedGroupsTests
