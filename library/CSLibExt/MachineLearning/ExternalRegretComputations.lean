/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret

/-!
# Computing bounds on external regret

For a nonempty finite action type, a bound on external regret over any finite horizon is
exactly a bound on the play-weighted loss minus the cumulative loss of each fixed action.
The weights and losses may be arbitrary real numbers.
-/

public section

namespace MathlibExt.GameTheory.Regret

/-- **External regret bound from pure comparators.** For a nonempty finite action type and any
finite horizon, external regret is at most `R` if and only if the play-weighted cumulative loss
exceeds each fixed action's cumulative loss by at most `R`. No simplex or sign assumptions
are needed. -/
theorem externalRegret_le_iff_forall_comparator_gap_le {K : Type*} [Fintype K] [Nonempty K]
    {T : ℕ} (play loss : Fin T → K → ℝ) (R : ℝ) :
    externalRegret play loss ≤ R ↔
      ∀ a, (∑ t, ∑ b, play t b * loss t b) - (∑ t, loss t a) ≤ R := by
  rw [externalRegret, sub_le_comm, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies, expectedLoss, cumulativeLoss]
  exact forall_congr' fun _ => sub_le_comm

end MathlibExt.GameTheory.Regret
