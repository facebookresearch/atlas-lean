/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.TournamentCircularTriadEGF
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Tests for the exponential generating function of tournaments with `d` circular triads

* At `d = 0` the only partition is empty, so `G_0 = (1 - x)⁻¹`, and comparing
  coefficients counts the transitive tournaments: `g_0(n) = n!`.
* At `d = 1` the only partition is `1`, so `G_1 = (1 - x)⁻² A_1`.
-/

open PowerSeries MathlibExt.GraphTheory.TournamentScoreSequenceWanted

example :
    PowerSeries.mk (fun n => (tournamentCount n 0 : ℚ) / n.factorial) =
      (1 - X)⁻¹ := by
  rw [tournament_egf]
  simp

example :
    PowerSeries.mk (fun n => (tournamentCount n 1 : ℚ) / n.factorial) =
      (1 - X)⁻¹ ^ 2 * atomicGenerator 1 := by
  rw [tournament_egf]
  simp

/-- There are `n!` tournaments on `n` labelled players without circular triads. -/
example (n : ℕ) : (tournamentCount n 0 : ℚ) = n.factorial := by
  have hinv : (1 - X : PowerSeries ℚ)⁻¹ = PowerSeries.mk 1 :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2
      (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)).symm
  have h := congrArg (PowerSeries.coeff n) (tournament_egf 0)
  simp only [coeff_mk, Fintype.sum_unique, Nat.Partition.partition_zero_parts,
    Multiset.card_zero, Nat.factorial_zero, Nat.cast_one, Multiset.toFinset_zero,
    Finset.prod_empty, div_one, one_smul, add_zero, pow_one, Multiset.map_zero,
    Multiset.prod_zero, mul_one, hinv, Pi.one_apply] at h
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp at h
  exact h

#print axioms tournament_egf
