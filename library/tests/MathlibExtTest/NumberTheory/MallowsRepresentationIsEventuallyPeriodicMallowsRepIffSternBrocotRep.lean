/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationIsEventuallyPeriodicMallowsRepIffSternBrocotRep
import MathlibExt.NumberTheory.ContinuedFractions.SternBrocot

/-! # Periodicity tests for the Mallows and Stern–Brocot representations -/

namespace MathlibExtTest.NumberTheory
namespace MallowsRepresentationIsEventuallyPeriodicMallowsRepIffSternBrocotRep

open MetaMathlibExt

-- If two consecutive Mallows letters determine the next, their pairs form a finite orbit.
example (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hi : Irrational α)
    (next : MallowsLetter → MallowsLetter → MallowsLetter)
    (h : ∀ n, mallowsRep α (n + 2) = next (mallowsRep α n) (mallowsRep α (n + 1))) :
    IsEventuallyPeriodic (sternBrocotRep α) := by
  apply (isEventuallyPeriodic_mallowsRep_iff_sternBrocotRep α hα hi).mp
  let pair (n : ℕ) := (mallowsRep α n, mallowsRep α (n + 1))
  have hp := IsEventuallyPeriodic.of_finite_orbit
    (fun q : MallowsLetter × MallowsLetter => (q.2, next q.1 q.2)) pair
    (fun n => Prod.ext rfl (h n))
  obtain ⟨p, N, hpos, hperiod⟩ := hp
  exact ⟨p, N, hpos, fun n hn => congrArg Prod.fst (hperiod n hn)⟩

-- The continued fraction [0; 1, 1, …] gives alternating Stern–Brocot letters.
example (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hi : Irrational α)
    (ha : ∀ k, (GenContFract.of α).partDens.get? k = some 1) :
    IsEventuallyPeriodic (mallowsRep α) := by
  apply (isEventuallyPeriodic_mallowsRep_iff_sternBrocotRep α hα hi).mpr
  have blocks := (sternBrocotRep_tendsto_and_contFract α hα hi (fun _ => 1)
    (by simpa using ha)).2
  have letter (j : ℕ) : sternBrocotRep α j = if Even (j + 1) then .L else .R :=
    blocks j (j + 1) (by simp) (by simp)
  exact IsEventuallyPeriodic.of_periodic (p := 2) (by decide) fun n => by
    rw [letter, letter]
    simp [Nat.even_add]

end MallowsRepresentationIsEventuallyPeriodicMallowsRepIffSternBrocotRep
end MathlibExtTest.NumberTheory
