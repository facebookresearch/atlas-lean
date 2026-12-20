/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ConstrainedMLCisMR

/-! # Five-variant support and mean probes -/

open StatisticalGenetics.CisMR

example : (fiveAlternative 1).invalid.card < fiveTruth.invalid.card := by
  rw [(five_alternative_fit (by decide : 0 < 1)).1, five_plurality.1]
  decide

example : (fiveAlternative 100).exposure 4 = 1 / 1000 ∧
    (fiveAlternative 100).outcome 4 = 1 / 10 := by
  rw [(five_alternative_fit (by decide : 0 < 100)).2]
  norm_num [fiveAlternative, fiveTruth, Parameter.outcome]

open Filter MeasureTheory
open scoped Topology

-- With no invalid variants there are no smaller supports to separate. The penalty still has
-- to control every larger support, even though they can approach the truth.
example (p : Parameter 5) (hp : p.invalid = ∅) :
    Tendsto (fun n : ℕ ↦ (sampleLaw p (fiveCovariance n) (fiveCovariance n)).real
      {z | ∀ A : Finset (Fin 5), A ≠ ∅ →
        supportBIC n (fiveCovariance n) (fiveCovariance n) z ∅ <
          supportBIC n (fiveCovariance n) (fiveCovariance n) z A}) atTop (𝓝 1) := by
  have h := support_selection_of_uniform_separation p fiveCovariance fiveCovariance Set.univ
    (Set.mem_univ _) (fun n hn ↦ ⟨(five_covariance_bounds hn).1, (five_covariance_bounds hn).1⟩)
    (by
      refine ⟨1, zero_lt_one, fun n _ q _ hne hc ↦ ?_⟩
      rw [hp, Finset.card_empty] at hc
      exact (hne ((Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)).trans hp.symm)).elim)
  simpa [hp] using h
