/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.TwoSiteModificationQuartics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete two-site modification quartic roots

`DomainsTest.Biology.Dynamics.TwoSiteModificationQuartics.unitMechanisms` has one complex per
mechanism. `DomainsTest.Biology.Dynamics.TwoSiteModificationQuartics.unit_admissible` checks
admissibility for nonnegative product inputs, and
`DomainsTest.Biology.Dynamics.TwoSiteModificationQuartics.concrete_case` applies the reduction
at free-enzyme fractions `(1/2, 1/2)` and positive totals. Four examples independently include
and exclude the two optional product inputs, checking roots, positive steady states, vanishing
binding parameters, and exact degree four.

`DomainsTest.Biology.Dynamics.TwoSiteModificationQuartics.mixedInputs` has two reachable
complexes per mechanism: one receives only product input and the other only substrate input.
Its example checks that reconstruction remains positive when an individual substrate-input
coefficient is zero.

Source: K.-M. Nam, B. M. Gyori, S. V. Amethyst, D. J. Bates, J. Gunawardena,
"Robustness and parameter geography in post-translational modification systems",
PLoS Computational Biology 16(5) (2020), e1007573, Results, "Steady-state polynomial equations"
(Eqs. 2–10), "The strongly irreversible case", and Materials and methods, "Derivation of Eq 10".
https://doi.org/10.1371/journal.pcbi.1007573
-/

namespace DomainsTest.Biology.Dynamics.TwoSiteModificationQuartics

open WantedExt.Biology.TwoSiteModificationQuarticsWanted

private def unitMechanisms (b0 b1 : ℝ) : Mechanisms (fun _ => 1) where
  a := fun _ _ => 1
  b := fun r _ => ![b0, b1, b0, b1] r
  c := fun _ => 1
  d := fun _ => 0

private theorem unit_admissible (b0 b1 : ℝ) (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) :
    IsAdmissible (unitMechanisms b0 b1) := by
  constructor
  · intro r j
    fin_cases r
    · exact ⟨zero_le_one, h0, add_pos_of_pos_of_nonneg zero_lt_one h0⟩
    · exact ⟨zero_le_one, h1, add_pos_of_pos_of_nonneg zero_lt_one h1⟩
    · exact ⟨zero_le_one, h0, add_pos_of_pos_of_nonneg zero_lt_one h0⟩
    · exact ⟨zero_le_one, h1, add_pos_of_pos_of_nonneg zero_lt_one h1⟩
  · intro r
    norm_num [kappaForward, unitMechanisms, Fin.sum_univ_one]

private theorem concrete_case (b0 b1 Stot : ℝ) (h0 : 0 ≤ b0) (h1 : 0 ≤ b1)
    (hS : 0 < Stot)
    (hq : value (quartic (parameters (unitMechanisms b0 b1) 1 1 Stot) 0) (1 / 2) (1 / 2) = 0 ∧
      value (quartic (parameters (unitMechanisms b0 b1) 1 1 Stot) 1) (1 / 2) (1 / 2) = 0) :
    let m := unitMechanisms b0 b1
    let p := parameters m 1 1 Stot
    ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ positiveRoots p ∧
      reconstruct m 1 1 Stot (1 / 2) (1 / 2) ∈ positiveSteadyStates m 1 1 Stot ∧
      (p.epsilon 2 = 0 ↔ b1 = 0) ∧ (p.phi 0 = 0 ↔ b0 = 0) ∧
      ∀ i, (quartic p i).totalDegree = 4 := by
  obtain ⟨_, _, he, hf, hd, _, _, hr, _, _⟩ :=
    steadyStates_equiv_quartic_roots (unitMechanisms b0 b1) (unit_admissible b0 b1 h0 h1)
      1 1 Stot zero_lt_one zero_lt_one hS
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, hq⟩,
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 hq,
    ?_, ?_, hd⟩
  · simpa [StronglyIrreversible, unitMechanisms] using he
  · simpa [StronglyIrreversible, unitMechanisms] using hf

example :
    ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ positiveRoots (parameters (unitMechanisms 0 0) 1 1 (5 / 2)) ∧
    reconstruct (unitMechanisms 0 0) 1 1 (5 / 2) (1 / 2) (1 / 2) ∈
      positiveSteadyStates (unitMechanisms 0 0) 1 1 (5 / 2) ∧
    (parameters (unitMechanisms 0 0) 1 1 (5 / 2)).epsilon 2 = 0 ∧
    (parameters (unitMechanisms 0 0) 1 1 (5 / 2)).phi 0 = 0 ∧
    ∀ i, (quartic (parameters (unitMechanisms 0 0) 1 1 (5 / 2)) i).totalDegree = 4 := by
  have h := concrete_case 0 0 (5 / 2) (by norm_num) (by norm_num) (by norm_num) (by
    norm_num [value, quartic, denominator, bindingNumerator, substrateNumerator, parameters,
      unitMechanisms, kappaForward, kappaReverse, Fin.sum_univ_one, Fin.sum_univ_three])
  simpa only [eq_self, iff_true] using h

example :
    ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ positiveRoots (parameters (unitMechanisms 1 0) 1 1 2) ∧
    reconstruct (unitMechanisms 1 0) 1 1 2 (1 / 2) (1 / 2) ∈
      positiveSteadyStates (unitMechanisms 1 0) 1 1 2 ∧
    (parameters (unitMechanisms 1 0) 1 1 2).epsilon 2 = 0 ∧
    (parameters (unitMechanisms 1 0) 1 1 2).phi 0 ≠ 0 ∧
    ∀ i, (quartic (parameters (unitMechanisms 1 0) 1 1 2) i).totalDegree = 4 := by
  have h := concrete_case 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by
    norm_num [value, quartic, denominator, bindingNumerator, substrateNumerator, parameters,
      unitMechanisms, kappaForward, kappaReverse, Fin.sum_univ_one, Fin.sum_univ_three])
  simpa only [eq_self, iff_true, one_ne_zero, iff_false] using h

example :
    ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ positiveRoots (parameters (unitMechanisms 0 1) 1 1 2) ∧
    reconstruct (unitMechanisms 0 1) 1 1 2 (1 / 2) (1 / 2) ∈
      positiveSteadyStates (unitMechanisms 0 1) 1 1 2 ∧
    (parameters (unitMechanisms 0 1) 1 1 2).epsilon 2 ≠ 0 ∧
    (parameters (unitMechanisms 0 1) 1 1 2).phi 0 = 0 ∧
    ∀ i, (quartic (parameters (unitMechanisms 0 1) 1 1 2) i).totalDegree = 4 := by
  have h := concrete_case 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by
    norm_num [value, quartic, denominator, bindingNumerator, substrateNumerator, parameters,
      unitMechanisms, kappaForward, kappaReverse, Fin.sum_univ_one, Fin.sum_univ_three])
  simpa only [eq_self, iff_true, one_ne_zero, iff_false] using h

example :
    ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ positiveRoots (parameters (unitMechanisms 1 1) 1 1 (7 / 4)) ∧
    reconstruct (unitMechanisms 1 1) 1 1 (7 / 4) (1 / 2) (1 / 2) ∈
      positiveSteadyStates (unitMechanisms 1 1) 1 1 (7 / 4) ∧
    (parameters (unitMechanisms 1 1) 1 1 (7 / 4)).epsilon 2 ≠ 0 ∧
    (parameters (unitMechanisms 1 1) 1 1 (7 / 4)).phi 0 ≠ 0 ∧
    ∀ i, (quartic (parameters (unitMechanisms 1 1) 1 1 (7 / 4)) i).totalDegree = 4 := by
  have h := concrete_case 1 1 (7 / 4) (by norm_num) (by norm_num) (by norm_num) (by
    norm_num [value, quartic, denominator, bindingNumerator, substrateNumerator, parameters,
      unitMechanisms, kappaForward, kappaReverse, Fin.sum_univ_one, Fin.sum_univ_three])
  simpa only [one_ne_zero, iff_false] using h

private def mixedInputs : Mechanisms (fun _ => 2) where
  a := fun _ j => ![0, 2] j
  b := fun _ j => ![1, 0] j
  c := fun _ => 1
  d := fun _ => 0

example :
    IsPositive (reconstruct mixedInputs 1 1 (3 / 2) (1 / 2) (1 / 2)) ∧
    IsSteady mixedInputs (reconstruct mixedInputs 1 1 (3 / 2) (1 / 2) (1 / 2)) ∧
    HasTotals (reconstruct mixedInputs 1 1 (3 / 2) (1 / 2) (1 / 2)) 1 1 (3 / 2) := by
  have hm : IsAdmissible mixedInputs := by
    constructor
    · intro r j
      fin_cases j <;> norm_num [mixedInputs]
    · intro r
      norm_num [kappaForward, mixedInputs, Fin.sum_univ_two]
  obtain ⟨_, _, _, _, _, _, _, hr, _, _⟩ :=
    steadyStates_equiv_quartic_roots mixedInputs hm 1 1 (3 / 2)
      zero_lt_one zero_lt_one (by norm_num)
  apply (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [value, quartic, denominator, bindingNumerator, substrateNumerator, parameters,
    mixedInputs, kappaForward, kappaReverse, Fin.sum_univ_two, Fin.sum_univ_three]

end DomainsTest.Biology.Dynamics.TwoSiteModificationQuartics
