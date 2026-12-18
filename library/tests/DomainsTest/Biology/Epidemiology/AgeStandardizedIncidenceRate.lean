/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStandardizedIncidenceRate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regressions for the direct age-standardized incidence rate -/

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.AgeStandardizedIncidenceRate.Tests

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Demography.LifeTable
open scoped NNReal

/-! ### Two age groups with independent Poisson counts

The standard weights are `w = (1 / 2, 1 / 2)`. The study population has person-years
`Y = (10, 20)` and true rates `r = (1, 2)`, so the counts are independent with laws `Po(10)`
and `Po(40)`: they are the coordinates of `ℕ²` under the product of these laws. Then
`E[ASR] = 1 / 2 * 1 + 1 / 2 * 2 = 3 / 2` and
`Var(ASR) = 1 / 4 * 1 / 10 + 1 / 4 * 2 / 20 = 1 / 20`. -/

private noncomputable def w : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private noncomputable def Y : Fin 2 → ℝ≥0 := ![10, 20]

private noncomputable def r : Fin 2 → ℝ≥0 := ![1, 2]

private noncomputable def P : Measure (Fin 2 → ℕ) :=
  Measure.pi fun i => poissonMeasure (r i * Y i)

private instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

private def d : Fin 2 → (Fin 2 → ℕ) → ℕ := fun i ω => ω i

private theorem hw : ∀ i, 0 ≤ w i := by
  intro i
  fin_cases i <;> norm_num [w]

private theorem hw1 : ∑ i, w i = 1 := by
  norm_num [w, Fin.sum_univ_two]

private theorem hY : ∀ i, 0 < Y i := by
  intro i
  fin_cases i <;> norm_num [Y]

private theorem hind : iIndepFun d P :=
  iIndepFun_pi (X := fun _ (n : ℕ) => n) fun _ => measurable_id.aemeasurable

private theorem hd : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y i)) P :=
  fun i => (measurePreserving_eval (fun i => poissonMeasure (r i * Y i)) i).hasLaw

-- With weights summing to `1`, the standardized rate is the weighted sum of the age-specific rates:
-- `3` cases in the first group and `8` in the second give `1 / 2 * 3 / 10 + 1 / 2 * 8 / 20`.
example : directlyStandardizedRate w (fun i => (d i ![3, 8] : ℝ) / Y i) = 7 / 20 := by
  rw [(directlyStandardizedRate_poisson hw hw1 hY hind hd).1]
  norm_num [w, d, Y, Fin.sum_univ_two]

-- The expected ASR is `∑ i, w i * r i = 3 / 2`, the crude rate of the standard population under
-- the rates `r`.
example : ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) ∂P = 3 / 2 := by
  rw [(directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.1]
  norm_num [w, r, Fin.sum_univ_two]

example : crudeRate w (fun i => (r i : ℝ)) = 3 / 2 := by
  rw [(directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.2.1]
  norm_num [w, r, Fin.sum_univ_two]

-- The ASR is square-integrable and the plug-in variance estimator integrable.
example : MemLp (fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i)) 2 P :=
  (directlyStandardizedRate_poisson hw hw1 hY hind hd).2.1

example : Integrable (fun ω => ∑ i, w i ^ 2 * (d i ω : ℝ) / (Y i : ℝ) ^ 2) P :=
  (directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.2.2.2.1

-- The variance of the ASR is `1 / 20`, and so is the expectation of the plug-in estimator.
example : Var[fun ω => directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i); P] = 1 / 20 := by
  rw [(directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.2.2.1]
  norm_num [w, r, Y, Fin.sum_univ_two]

example : ∫ ω, ∑ i, w i ^ 2 * (d i ω : ℝ) / (Y i : ℝ) ^ 2 ∂P = 1 / 20 := by
  rw [(directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.2.2.2.2.1,
    (directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.2.2.1]
  norm_num [w, r, Y, Fin.sum_univ_two]

/-! ### A second population with another age structure

The second population has the same rates `r` but person-years `Y' = (30, 5)`: if the first age
group is the younger one, it is the younger population. Its counts are the coordinates of `ℕ²`
under the product of `Po(30)` and `Po(10)`. Its expected ASR is still `3 / 2`, while the crude
rates of the two populations at their expected counts, `(1 * 10 + 2 * 20) / 30 = 5 / 3` and
`(1 * 30 + 2 * 5) / 35 = 8 / 7`, differ. With the rates `r'' = (2, 2) ≥ r` and the person-years
`Y'`, the expected ASR is `2 ≥ 3 / 2`. -/

private noncomputable def Y' : Fin 2 → ℝ≥0 := ![30, 5]

private noncomputable def P' : Measure (Fin 2 → ℕ) :=
  Measure.pi fun i => poissonMeasure (r i * Y' i)

private instance : IsProbabilityMeasure P' := by
  unfold P'
  infer_instance

private theorem hY' : ∀ i, 0 < Y' i := by
  intro i
  fin_cases i <;> norm_num [Y']

private theorem hd' : ∀ i, HasLaw (d i) (poissonMeasure (r i * Y' i)) P' :=
  fun i => (measurePreserving_eval (fun i => poissonMeasure (r i * Y' i)) i).hasLaw

example : ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y' i) ∂P' =
    ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) ∂P :=
  ((directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.2.2.2.2.2 P' Y' r d hY' hd').1 rfl

example : crudeRate (fun i => (Y i : ℝ)) (fun i => (r i : ℝ)) = 5 / 3 := by
  norm_num [crudeRate_eq_sum_mul_div, Y, r, Fin.sum_univ_two]

example : crudeRate (fun i => (Y' i : ℝ)) (fun i => (r i : ℝ)) = 8 / 7 := by
  norm_num [crudeRate_eq_sum_mul_div, Y', r, Fin.sum_univ_two]

private noncomputable def r'' : Fin 2 → ℝ≥0 := ![2, 2]

private noncomputable def P'' : Measure (Fin 2 → ℕ) :=
  Measure.pi fun i => poissonMeasure (r'' i * Y' i)

private instance : IsProbabilityMeasure P'' := by
  unfold P''
  infer_instance

private theorem hd'' : ∀ i, HasLaw (d i) (poissonMeasure (r'' i * Y' i)) P'' :=
  fun i => (measurePreserving_eval (fun i => poissonMeasure (r'' i * Y' i)) i).hasLaw

private theorem hr'' : ∀ i, r i ≤ r'' i := by
  intro i
  fin_cases i <;> norm_num [r, r'']

example : ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y i) ∂P ≤
    ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y' i) ∂P'' :=
  ((directlyStandardizedRate_poisson hw hw1 hY hind hd).2.2.2.2.2.2.2 P'' Y' r'' d hY' hd'').2 hr''

private theorem hind'' : iIndepFun d P'' :=
  iIndepFun_pi (X := fun _ (n : ℕ) => n) fun _ => measurable_id.aemeasurable

example : ∫ ω, directlyStandardizedRate w (fun i => (d i ω : ℝ) / Y' i) ∂P'' = 2 := by
  rw [(directlyStandardizedRate_poisson hw hw1 hY' hind'' hd'').2.2.1]
  norm_num [w, r'', Fin.sum_univ_two]

end Domains.Biology.Epidemiology.AgeStandardizedIncidenceRate.Tests
