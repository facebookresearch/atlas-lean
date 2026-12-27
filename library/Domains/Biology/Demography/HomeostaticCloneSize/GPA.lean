/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.HomeostaticCloneSize.Model
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two-type Markovian approximations and the critical renewing law -/

open Finset MeasureTheory Set
open MathlibExt.Probability.LinearBirthDeath

@[expose] public section

namespace Domains.Biology.Demography.HomeostaticCloneSize

/-- The two-type process: renewing mothers divide with the three probabilities `rr`,
`1−rr−cc`, `cc`, or switch to the committed type; committed cells divide symmetrically or die.

Source: Parigini and Greulich, [eLife 9:e56532, equations (10) and (12)](https://doi.org/10.7554/eLife.56532). -/
structure TwoType where
  /-- Renewing division rate. -/
  renewRate : ℝ
  /-- Committed division rate. -/
  commitRate : ℝ
  /-- Committed loss rate. -/
  lossRate : ℝ
  /-- Probability of two renewing daughters of a renewing mother. -/
  rr : ℝ
  /-- Probability of two committed daughters of a renewing mother. -/
  cc : ℝ
  /-- Direct transition from renewing to committed. -/
  switch : ℝ

/-- The specialization of (3)–(5) to the two types, with index zero renewing and one
committed. The mixed outcome is stored in the `(0,1)` order.

Source: Parigini and Greulich, [eLife 9:e56532, equation (12)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def TwoType.toRates (P : TwoType) : Rates (Fin 2) where
  divide i := if i = 0 then P.renewRate else P.commitRate
  offspring i j k := if i = 0 then
    if j = 0 then if k = 0 then P.rr else 1 - P.rr - P.cc
    else if k = 0 then 0 else P.cc
    else if j = 1 ∧ k = 1 then 1 else 0
  move i j := if i = 0 ∧ j = 1 then P.switch else 0
  loss i := if i = 1 then P.lossRate else 0

/-- The GIA0 specialization in units of the committed loss rate. There is exactly one
renewing daughter per renewing division and no direct switch to the committed type.

Source: Parigini and Greulich, [eLife 9:e56532, equation (10) and Appendix 1, equations (14) and (20)](https://doi.org/10.7554/eLife.56532). -/
def giaModel (p q : ℝ) : TwoType := ⟨p, q, 1, 0, 0, 0⟩

/-- The equal gain and loss rates of the renewing count, together with genuinely positive
renewing turnover and a subcritical committed compartment. Positive renewing turnover
excludes the invariant-asymmetry boundary of the model.

Source: Parigini and Greulich, [eLife 9:e56532, equations (12)–(13)](https://doi.org/10.7554/eLife.56532). -/
structure IsBalancedGPA (P : TwoType) : Prop where
  /-- The specialized rates and probabilities are admissible. -/
  admissible : Admissible P.toRates
  /-- The committed compartment is subcritical. -/
  subcritical : P.commitRate < P.lossRate
  /-- Births and losses of renewing cells balance. -/
  balance : P.renewRate * P.rr = P.renewRate * P.cc + P.switch
  /-- There is a genuine critical renewing birth/death process, not a constant count. -/
  active : 0 < P.renewRate * P.rr

/-- At the renewing marginal, the committed PGF argument is one, so the backward field
is the scalar critical birth–death field `β(z−1)²` with `β = λ₁ r₁`.

Source: Parigini and Greulich, [eLife 9:e56532, equations (12)–(13)](https://doi.org/10.7554/eLife.56532).

The scalar field is derived here by expanding the three division outcomes. -/
theorem renewing_pgfField (P : TwoType)
    (hbal : P.renewRate * P.rr = P.renewRate * P.cc + P.switch) (z : ℝ) :
    pgfField P.toRates ![z, 1] 0 = (P.renewRate * P.rr) * (z - 1) ^ 2 := by
  simp [pgfField, TwoType.toRates, Fin.sum_univ_two]
  linear_combination (z - 1) * hbal

/-- With the committed PGF argument one, the committed backward field is zero, since
committed cells cannot generate renewing descendants.

Source: Parigini and Greulich, [eLife 9:e56532, equations (12)–(13)](https://doi.org/10.7554/eLife.56532).

This projection of the generating function is derived here from the two-type rates. -/
theorem committed_pgfField_one (P : TwoType) (z : ℝ) :
    pgfField P.toRates ![z, 1] 1 = 0 := by
  simp [pgfField, TwoType.toRates, Fin.sum_univ_two]

/-- The exact mean in the critical renewing birth–death process, conditional on a positive
renewing count, is `1 + βt`, from an initial singleton. This conditions on renewing cells,
not on survival of the entire two-type clone at finite time.

Source: Parigini and Greulich, [eLife 9:e56532, discussion of equation (13)](https://doi.org/10.7554/eLife.56532).

The exact finite-time expression is derived here from the existing balanced birth–death
transition law; the quoted source gives its leading asymptotic term. -/
theorem critical_conditionedSize (β t : ℝ) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    conditionedSize β β t 1 = 1 + β * t := by
  have hp : 0 < 1 + β * t := by positivity
  rw [conditionedSize, transitionProb_one_zero_balanced]
  simp only [Nat.cast_one, sub_self, zero_mul, Real.exp_zero, mul_one]
  have hd : 1 - β * t / (1 + β * t) = (1 + β * t)⁻¹ := by
    field_simp [hp.ne']
    ring
  rw [hd, one_div, inv_inv]

/-- The exact critical renewing mass conditional on a positive renewing count. At finite
time it is a geometric mass function on positive integers, not an exponential density.

Source: Parigini and Greulich, [eLife 9:e56532, discussion of equation (13)](https://doi.org/10.7554/eLife.56532).

The finite-time formula is derived here from the existing balanced birth–death transition law. -/
theorem critical_conditional_mass (β t : ℝ) (hβ : 0 ≤ β) (ht : 0 ≤ t) (k : ℕ) :
    transitionProb β β t 1 (k + 1) / (1 - transitionProb β β t 1 0) =
      (β * t / (1 + β * t)) ^ k / (1 + β * t) := by
  have hp : 0 < 1 + β * t := by positivity
  rw [transitionProb_one_zero_balanced, transitionProb_one_succ_balanced β t hp.ne']
  have hd : 1 - β * t / (1 + β * t) = (1 + β * t)⁻¹ := by
    field_simp [hp.ne']
    ring
  rw [hd, pow_add, div_pow]
  field_simp [hp.ne']

/-- The total number of cells in a clone.

Source: Parigini and Greulich, [eLife 9:e56532, Numerical simulation of random cell fate models](https://doi.org/10.7554/eLife.56532). -/
def totalCount {ι : Type*} [Fintype ι] (x : ι → ℕ) : ℕ := ∑ i, x i

/-- Setting all type arguments to `z` gives Atlas's one-variable PGF of the total clone count.

Source: Parigini and Greulich, [eLife 9:e56532, Numerical simulation of random cell fate models](https://doi.org/10.7554/eLife.56532), for the total count.

The diagonal generating-function identity is derived here by adding the exponents. -/
theorem jointPGF_totalCount {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℕ)) (z : ℝ) :
    jointPGF μ (fun _ => z) = MathlibExt.Probability.pgf totalCount μ z := by
  simp only [jointPGF, MathlibExt.Probability.pgf_def, Finset.prod_pow_eq_pow_sum, totalCount]

/-- Mean total clone size among surviving clones (`totalCount > 0`). The formula is
interpreted as a conditional mean when the original mean is finite and the denominator
is positive.

Source: Parigini and Greulich, [eLife 9:e56532, Numerical simulation of random cell fate models](https://doi.org/10.7554/eLife.56532). -/
noncomputable def survivingMean {ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℕ)]
    (μ : Measure (ι → ℕ)) : ℝ :=
  (∫ x, (totalCount x : ℝ) ∂μ) / μ.real {x | 0 < totalCount x}

/-- For a probability law with measurable total count, positive survival probability, and
integrable total count, this is the CDF of total clone size divided by the mean of surviving
clones, conditional on positive total size. In general the expression uses Mathlib's totalized
real integrals, set masses, and division.

Source: Parigini and Greulich, [eLife 9:e56532, after equation (13) and Figure 3](https://doi.org/10.7554/eLife.56532). -/
noncomputable def survivingScaledCDF {ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℕ)]
    (μ : Measure (ι → ℕ)) (x : ℝ) : ℝ :=
  μ.real {y | 0 < totalCount y ∧ (totalCount y : ℝ) / survivingMean μ ≤ x} /
    μ.real {y | 0 < totalCount y}

end Domains.Biology.Demography.HomeostaticCloneSize
