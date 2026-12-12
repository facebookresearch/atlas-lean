/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MaximalWasserstein
import Mathlib.Tactic.NormNum

/-!
# Tests for the maximal Wasserstein metric

* Two deterministic return tables on the states `true` and `false` and one action, whose returns
  differ by `1` and `2`: the maximal metric is `2`, the larger gap, not the sum `3` of the gaps
  (negative control), and it is attained at `false`.
* With no state, the metric is `0`, whatever the exponent and the laws.
* At the exponent `0` the hypothesis `0 < p` of `maximalWasserstein_self` is needed: there the
  metric of a return-distribution function to itself is `1` (negative control).
* On the states `ℕ`, the hypothesis `[Finite S]` of `maximalWasserstein_lt_top` is needed: the
  tables `0` and `n ↦ n` have finite moments, but their maximal metric is `∞` (negative control).
* The metric axioms and the finiteness on finite moments, instantiated on the tables.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.MaximalWasserstein

open Cslib.Algorithms.Lean.MarkovDecision MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
  MeasureTheory
open scoped ENNReal

/-- Returns `0` at both states. -/
noncomputable def zeroTable : ReturnDistribution Bool Unit :=
  ReturnDistribution.deterministic fun _ _ => 0

/-- Returns `1` at `true` and `2` at `false`. -/
noncomputable def gapTable : ReturnDistribution Bool Unit :=
  ReturnDistribution.deterministic fun s _ => if s then 1 else 2

theorem wasserstein_tables {p : ℝ} (hp : 0 < p) (s : Bool) :
    wasserstein p (zeroTable s ()) (gapTable s ()) = if s then 1 else 2 := by
  simp only [zeroTable, gapTable, ReturnDistribution.deterministic, wasserstein_dirac hp,
    edist_dist]
  cases s <;> norm_num

theorem maximalWasserstein_tables {p : ℝ} (hp : 0 < p) :
    ReturnDistribution.maximalWasserstein p zeroTable gapTable = 2 := by
  apply le_antisymm
  · refine iSup₂_le fun s a ↦ ?_
    rw [wasserstein_tables hp]
    cases s <;> norm_num
  · calc (2 : ℝ≥0∞) = wasserstein p (zeroTable false ()) (gapTable false ()) := by
          rw [wasserstein_tables hp]; rfl
      _ ≤ _ := ReturnDistribution.wasserstein_le_maximalWasserstein p _ _ false ()

/-- Negative control: the maximal metric is the larger gap, not the sum of the gaps. -/
example : ReturnDistribution.maximalWasserstein 1 zeroTable gapTable ≠
    wasserstein 1 (zeroTable true ()) (gapTable true ()) +
      wasserstein 1 (zeroTable false ()) (gapTable false ()) := by
  rw [maximalWasserstein_tables one_pos, wasserstein_tables one_pos,
    wasserstein_tables one_pos]
  norm_num

/-- The maximum is attained at the state `false`, and only there. -/
example (p : ℝ) (hp : 0 < p) : ∀ s a, wasserstein p (zeroTable s a) (gapTable s a) =
    ReturnDistribution.maximalWasserstein p zeroTable gapTable → s = false := by
  intro s a h
  rw [maximalWasserstein_tables hp, wasserstein_tables hp] at h
  cases s <;> simp_all

example (p : ℝ) : ∃ s a, wasserstein p (zeroTable s a) (gapTable s a) =
    ReturnDistribution.maximalWasserstein p zeroTable gapTable :=
  ReturnDistribution.exists_wasserstein_eq_maximalWasserstein p zeroTable gapTable

/-- With no state, the metric is `0`, whatever the exponent and the laws. -/
example (p : ℝ) (η μ : ReturnDistribution Empty Unit) :
    ReturnDistribution.maximalWasserstein p η μ = 0 := by
  simp [ReturnDistribution.maximalWasserstein]

/-- Negative control: at the exponent `0`, a return-distribution function is at metric `1` from
itself, so `maximalWasserstein_self` needs `0 < p`. -/
example : ReturnDistribution.maximalWasserstein 0 zeroTable zeroTable = 1 := by
  simp [ReturnDistribution.maximalWasserstein, wasserstein]

-- The metric axioms on the tables.
example : ReturnDistribution.maximalWasserstein 2 gapTable gapTable = 0 :=
  ReturnDistribution.maximalWasserstein_self two_pos gapTable

example : ReturnDistribution.maximalWasserstein 1 gapTable zeroTable = 2 := by
  rw [ReturnDistribution.maximalWasserstein_comm, maximalWasserstein_tables one_pos]

example (η : ReturnDistribution Bool Unit) :
    ReturnDistribution.maximalWasserstein 1 zeroTable gapTable ≤
      ReturnDistribution.maximalWasserstein 1 zeroTable η +
        ReturnDistribution.maximalWasserstein 1 η gapTable :=
  ReturnDistribution.maximalWasserstein_triangle le_rfl _ _ _

example : zeroTable ≠ gapTable := fun h ↦ by
  have := maximalWasserstein_tables (p := 1) one_pos
  rw [h, ReturnDistribution.maximalWasserstein_self one_pos] at this
  norm_num at this

example (η : ReturnDistribution Bool Unit)
    (h : ReturnDistribution.maximalWasserstein 3 η gapTable = 0) : η = gapTable :=
  ReturnDistribution.eq_of_maximalWasserstein_eq_zero (by norm_num) h

-- Deterministic tables have finite moments, so their maximal metric is finite.
example (r r' : Bool → Unit → ℝ) :
    ReturnDistribution.maximalWasserstein 2 (ReturnDistribution.deterministic r)
      (ReturnDistribution.deterministic r') < ⊤ :=
  ReturnDistribution.maximalWasserstein_lt_top (by norm_num)
    (ReturnDistribution.hasFiniteMoment_deterministic r (by norm_num) ENNReal.ofReal_lt_top)
    (ReturnDistribution.hasFiniteMoment_deterministic r' (by norm_num) ENNReal.ofReal_lt_top)

/-- The table `0` on the states `ℕ`. -/
noncomputable def zeroNat : ReturnDistribution ℕ Unit :=
  ReturnDistribution.deterministic fun _ _ => 0

/-- The table `n ↦ n` on the states `ℕ`. -/
noncomputable def idNat : ReturnDistribution ℕ Unit :=
  ReturnDistribution.deterministic fun n _ => (n : ℝ)

-- Both tables have finite moments of every finite order at least one.
example {q : ℝ≥0∞} (hq : 1 ≤ q) (hqfin : q < ⊤) :
    zeroNat.HasFiniteMoment q ∧ idNat.HasFiniteMoment q :=
  ⟨ReturnDistribution.hasFiniteMoment_deterministic _ hq hqfin,
    ReturnDistribution.hasFiniteMoment_deterministic _ hq hqfin⟩

/-- Negative control: with infinitely many states, the maximal metric between tables with finite
moments can be `∞`, so `maximalWasserstein_lt_top` needs `[Finite S]`. -/
example : ReturnDistribution.maximalWasserstein 1 zeroNat idNat = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn
    _ = wasserstein 1 (zeroNat n ()) (idNat n ()) := by
        simp [zeroNat, idNat, ReturnDistribution.deterministic, wasserstein_dirac one_pos,
          edist_dist]
    _ ≤ _ := ReturnDistribution.wasserstein_le_maximalWasserstein 1 _ _ n ()

end CSLibExtTest.Algorithms.Lean.MDP.MaximalWasserstein
