/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.CumulativeEmissions

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cumulative-emissions corollary tests

`DomainsTest.Economics.CumulativeEmissions.normalized_prices_and_growth` uses
`MathlibExt.Economics.CumulativeEmissionsWanted.cumulativeEmissions_firstOrderConditions`
with production `f(k) = 2k`, elasticity two, unit climate and cost parameters,
unit discount and depreciation, and zero population and productivity growth.
At the interior time one of `(0, 2)`, it derives prices normalized by the positive
capital multiplier, recovers the warming price from the cumulative-emissions
costate, and expresses consumption growth in terms of the output exponential.
The paths retain positivity, differentiability, state equations, and Hamiltonian
first-order conditions as hypotheses; no existence assertion is made.

## Main results

`DomainsTest.Economics.CumulativeEmissions.normalized_prices_and_growth` exercises
both multiplier formulas, both environmental costate equations, and the Euler
identity on a fixed nonempty interval with a positive production function.

## References

S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in
search of general principles", Journal of Environmental Economics and Management
96:108–129, 2019, https://doi.org/10.1016/j.jeem.2019.04.003; Section 2
(equations (2)–(10)), and Section 3, the current-value Hamiltonian and the
necessary conditions (12)–(15).
-/

public section

namespace DomainsTest.Economics.CumulativeEmissions

open MathlibExt.Economics.CumulativeEmissionsWanted

/-- `DomainsTest.Economics.CumulativeEmissions.normalized_prices_and_growth`
derives normalized emissions and warming prices and consumption growth at time
one for the specified linear production model on `(0, 2)`. -/
theorem normalized_prices_and_growth
    (chat E S T khat lamS lamT lamK : ℝ → ℝ)
    (hcpos : ∀ t ∈ Set.Ioo (0 : ℝ) 2, 0 < chat t)
    (hkpos : ∀ t ∈ Set.Ioo (0 : ℝ) 2, 0 < khat t)
    (hchat : DifferentiableOn ℝ chat (Set.Ioo 0 2))
    (hE : DifferentiableOn ℝ E (Set.Ioo 0 2))
    (hS : DifferentiableOn ℝ S (Set.Ioo 0 2))
    (hT : DifferentiableOn ℝ T (Set.Ioo 0 2))
    (hkhat : DifferentiableOn ℝ khat (Set.Ioo 0 2))
    (hlamS : DifferentiableOn ℝ lamS (Set.Ioo 0 2))
    (hlamT : DifferentiableOn ℝ lamT (Set.Ioo 0 2))
    (hlamK : DifferentiableOn ℝ lamK (Set.Ioo 0 2))
    (hSeq : ∀ t ∈ Set.Ioo (0 : ℝ) 2, deriv S t = E t)
    (hTeq : ∀ t ∈ Set.Ioo (0 : ℝ) 2, deriv T t = S t - T t)
    (hkEq : ∀ t ∈ Set.Ioo (0 : ℝ) 2, deriv khat t =
      outputPerWorker (fun k => 2 * k) 1 1 1 (khat t) (E t) (T t) - chat t - khat t)
    (hfoc : SatisfiesFirstOrderConditions (fun k => 2 * k) 1 1 1 1 1 0 0 1 2 1 0 2
      chat E S T khat lamS lamT lamK) :
    lamS 1 / lamK 1 = outputPerWorker (fun k => 2 * k) 1 1 1 (khat 1) (E 1) (T 1)
      * (1 - E 1) ∧
    lamT 1 = lamS 1 - deriv lamS 1 ∧
    (2 * lamT 1 - deriv lamT 1) / lamK 1 =
      outputPerWorker (fun k => 2 * k) 1 1 1 (khat 1) (E 1) (T 1) * T 1 ∧
    deriv chat 1 / chat 1 = Real.exp (-(1 / 2) * T 1 ^ 2 + E 1 - (1 / 2) * E 1 ^ 2)
      - 1 := by
  have hf : DifferentiableOn ℝ (fun k : ℝ => 2 * k) (Set.Ioi 0) :=
    (differentiable_id.const_mul 2).differentiableOn
  have hfpos : ∀ k ∈ Set.Ioi (0 : ℝ), 0 < 2 * k := by
    intro k hk
    exact mul_pos (by norm_num) hk
  have h := cumulativeEmissions_firstOrderConditions 1 1 1 1 1 0 0 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun k => 2 * k) hf hfpos 0 2 (by norm_num)
    (by norm_num) chat E S T khat lamS lamT lamK hcpos hkpos hchat hE hS hT hkhat
    hlamS hlamT hlamK hSeq (by simpa only [one_mul] using hTeq)
    (by simpa only [add_zero, one_mul] using hkEq) hfoc 1 (by norm_num)
  obtain ⟨⟨hK, hSprice⟩, hSderiv, hTderiv, hgrowth⟩ := h
  simp only [effectiveDiscount, sub_zero, mul_zero, add_zero,
    one_mul] at hSprice hSderiv hTderiv hgrowth
  have hn : lamK 1 ≠ 0 := by
    rw [hK]
    exact (Real.rpow_pos_of_pos (hcpos 1 (by norm_num)) (-2)).ne'
  have hq : deriv (fun k => outputPerWorker (fun x => 2 * x) 1 1 1 k (E 1) (T 1))
      (khat 1) = 2 * Real.exp (-(1 / 2) * T 1 ^ 2 + E 1 - (1 / 2) * E 1 ^ 2) := by
    simpa only [outputPerWorker, one_mul, mul_one, id_eq] using
      (((hasDerivAt_id (khat 1)).const_mul 2).mul_const
        (Real.exp (-(1 / 2) * T 1 ^ 2 + E 1 - (1 / 2) * E 1 ^ 2))).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (div_eq_iff hn).2
    rw [hSprice, hK]
    ring
  · linarith
  · apply (div_eq_iff hn).2
    rw [hTderiv, hK]
    ring
  · rw [hq] at hgrowth
    linarith

end DomainsTest.Economics.CumulativeEmissions
