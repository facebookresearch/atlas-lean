/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.FutileCycleSteadyStates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for positive steady states of the futile cycle

The one-site example has a positive steady state and attains the bound of one.
The two-site examples have all rates and concentrations positive and exercise equal and
unequal enzyme totals. Their witnesses are checked directly against the mass-action field
and conservation equations before applying the cardinality theorem.

Sources: L. Wang, E. D. Sontag, "On the number of steady states in a multiple futile cycle",
J. Math. Biol. 57 (2008) 29–52, Section 3, Eqs. (1)–(2), and Section 4.2, Theorem 3
(arXiv:0704.0036).
-/

namespace DomainsTest.Biology.Biophysics.FutileCycleSteadyStates

open WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

private def rates (n : ℕ) : Rates n where
  kon := fun _ => 2
  koff := fun _ => 1
  kcat := fun _ => 1
  lon := fun _ => 2
  loff := fun _ => 1
  lcat := fun _ => 1

private def oneSite : State 1 where
  s := ![1, 1]
  c := ![1]
  d := ![1]
  e := 1
  f := 1

private def unequalTotals : State 2 where
  s := ![1, 2, 4]
  c := ![2, 4]
  d := ![2, 4]
  e := 2
  f := 1

private def equalTotals : State 2 where
  s := ![1, 1, 1]
  c := ![1, 1]
  d := ![1, 1]
  e := 1
  f := 1

private theorem oneSite_mem : oneSite ∈ positiveSteadyStates (rates 1) 2 2 4 := by
  norm_num [positiveSteadyStates, State.IsPositive, State.IsSteady, State.HasTotals,
    State.ds, State.dc, State.dd, State.de, State.df, rates, oneSite,
    Fin.forall_fin_succ, Fin.sum_univ_one, Fin.sum_univ_two]
  change (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i) + 1 + 1 = 4
  norm_num [Fin.sum_univ_two]

private theorem unequalTotals_mem : unequalTotals ∈ positiveSteadyStates (rates 2) 8 7 19 := by
  norm_num [positiveSteadyStates, State.IsPositive, State.IsSteady, State.HasTotals,
    State.ds, State.dc, State.dd, State.de, State.df, rates, unequalTotals,
    Fin.forall_fin_succ, Fin.sum_univ_two, Fin.sum_univ_three]
  change (∑ i : Fin 3, (![1, 2, 4] : Fin 3 → ℝ) i) + 6 + 6 = 19
  norm_num [Fin.sum_univ_three]

private theorem equalTotals_mem : equalTotals ∈ positiveSteadyStates (rates 2) 3 3 7 := by
  norm_num [positiveSteadyStates, State.IsPositive, State.IsSteady, State.HasTotals,
    State.ds, State.dc, State.dd, State.de, State.df, rates, equalTotals,
    Fin.forall_fin_succ, Fin.sum_univ_two, Fin.sum_univ_three]
  change (∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) i) + 2 + 2 = 7
  norm_num [Fin.sum_univ_three]

example : (positiveSteadyStates (rates 1) 2 2 4).encard = 1 := by
  apply le_antisymm
  · simpa using encard_positiveSteadyStates_le (by norm_num) (rates 1)
      (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
      (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
      (Etot := 2) (Ftot := 2) (Stot := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact Set.one_le_encard_iff_nonempty.mpr ⟨oneSite, oneSite_mem⟩

example : 1 ≤ (positiveSteadyStates (rates 2) 8 7 19).encard ∧
    (positiveSteadyStates (rates 2) 8 7 19).encard ≤ 3 := by
  refine ⟨Set.one_le_encard_iff_nonempty.mpr ⟨unequalTotals, unequalTotals_mem⟩, ?_⟩
  simpa using encard_positiveSteadyStates_le (by norm_num) (rates 2)
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
    (Etot := 8) (Ftot := 7) (Stot := 19) (by norm_num) (by norm_num) (by norm_num)

example : 1 ≤ (positiveSteadyStates (rates 2) 3 3 7).encard ∧
    (positiveSteadyStates (rates 2) 3 3 7).encard ≤ 3 := by
  refine ⟨Set.one_le_encard_iff_nonempty.mpr ⟨equalTotals, equalTotals_mem⟩, ?_⟩
  simpa using encard_positiveSteadyStates_le (by norm_num) (rates 2)
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
    (Etot := 3) (Ftot := 3) (Stot := 7) (by norm_num) (by norm_num) (by norm_num)

example : (positiveSteadyStates (rates 2) 8 7 19).Finite := by
  apply Set.finite_of_encard_le_coe
  exact encard_positiveSteadyStates_le (by norm_num) (rates 2)
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates])
    (Etot := 8) (Ftot := 7) (Stot := 19) (by norm_num) (by norm_num) (by norm_num)

end DomainsTest.Biology.Biophysics.FutileCycleSteadyStates
