/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.HalfPowerPolynomial
import Mathlib.Tactic.NormNum

/-!
# Tests of the half-power polynomial over the fields of orders five and seven

The counts include zero among the nonroots. Over the field of order five we also
identify the roots and check distinct polynomial values at zero and at a nonsquare.
-/

public section

open FiniteField
open scoped ENNReal

namespace MathlibExtTest.HalfPowerPolynomial

/-- **Primality of five.** The modulus $5$ is prime. -/
local instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Primality of seven.** The modulus $7$ is prime. -/
local instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "M₅" => halfPowerPolynomial (ZMod 5)
local notation "M₇" => halfPowerPolynomial (ZMod 7)

/-- **Values modulo five.** The roots are $1,4$, while $M_1(0)=-1$ and $M_1(2)=-2$. -/
theorem values_five : {a : ZMod 5 | (M₅).eval a = 0} = {1, 4} ∧
    (M₅).eval 0 = -1 ∧ (M₅).eval 2 = -2 := by
  obtain ⟨hroots, _, _, hzero, hns, _⟩ := halfPowerPolynomial_root_distribution
    (F := ZMod 5) (by rw [ZMod.card]; exact ⟨2, rfl⟩)
  refine ⟨hroots.trans ?_, hzero, hns 2 ?_⟩
  · ext a
    change (a ≠ 0 ∧ ∃ b : ZMod 5, a = b * b) ↔ a = 1 ∨ a = 4
    decide +revert
  · change ¬∃ b : ZMod 5, 2 = b * b
    decide

/-- **Counts and probabilities modulo five.** The two roots and three nonroots occur with
probabilities $2/5$ and $3/5$, respectively. -/
theorem distribution_five :
    {a : ZMod 5 | (M₅).eval a = 0}.ncard = 2 ∧ {a : ZMod 5 | (M₅).eval a ≠ 0}.ncard = 3 ∧
    (PMF.uniformFintype (ZMod 5)).toOuterMeasure {a | (M₅).eval a = 0} = (2 : ℝ≥0∞) / 5 ∧
    (PMF.uniformFintype (ZMod 5)).toOuterMeasure {a | (M₅).eval a ≠ 0} = (3 : ℝ≥0∞) / 5 := by
  obtain ⟨_, hr, hn, _, _, _, pr, pn⟩ := halfPowerPolynomial_root_distribution
    (F := ZMod 5) (by rw [ZMod.card]; exact ⟨2, rfl⟩)
  have hsub : (5 : ℝ≥0∞) - 1 = 4 := by
    simpa only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one] using (ENNReal.natCast_sub 5 1).symm
  rw [hr, hn, pr, pn, ZMod.card]
  norm_num [hsub, ENNReal.div_eq_div_iff]

/-- **Counts and probabilities modulo seven.** The three roots and four nonroots occur with
probabilities $3/7$ and $4/7$, respectively. -/
theorem distribution_seven :
    {a : ZMod 7 | (M₇).eval a = 0}.ncard = 3 ∧ {a : ZMod 7 | (M₇).eval a ≠ 0}.ncard = 4 ∧
    (PMF.uniformFintype (ZMod 7)).toOuterMeasure {a | (M₇).eval a = 0} = (3 : ℝ≥0∞) / 7 ∧
    (PMF.uniformFintype (ZMod 7)).toOuterMeasure {a | (M₇).eval a ≠ 0} = (4 : ℝ≥0∞) / 7 := by
  obtain ⟨_, hr, hn, _, _, _, pr, pn⟩ := halfPowerPolynomial_root_distribution
    (F := ZMod 7) (by rw [ZMod.card]; exact ⟨3, rfl⟩)
  have hsub : (7 : ℝ≥0∞) - 1 = 6 := by
    simpa only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one] using (ENNReal.natCast_sub 7 1).symm
  rw [hr, hn, pr, pn, ZMod.card]
  norm_num [hsub, ENNReal.div_eq_div_iff]

end MathlibExtTest.HalfPowerPolynomial
