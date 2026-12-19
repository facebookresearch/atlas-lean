/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Flow utility in terms of a summary statistic

For a summary statistic `f (θ, a)` of type and hidden action, the domain of pairs `(θ, y)` with
`y = f (θ, a)` for some admissible `a`, a chosen action producing `y`, and the flow utility
`u (θ, a, x)` rewritten in terms of `(θ, y, x)`. This is the setting of Lemma 2 of Eső and
Szentes, "Dynamic contracting: an irrelevance theorem", Theoretical Economics 12(1) (2017).
-/

@[expose] public section

namespace Domains.Economics.SummaryStatistic

/-- The summary-statistic domain `D`: pairs `(θ, y)` with `θ ∈ Θ` and
`y = f (θ, a)` for some `a ∈ A`. -/
def summarySet (f : ℝ → ℝ → ℝ) (Θ A : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Θ ∧ ∃ a ∈ A, f p.1 a = p.2}

open Classical in
/-- **Summary action.** For `(θ, y)` with `f θ a = y` for some `a ∈ A`, one such `a`, chosen
with `Classical.choose`; `0` otherwise. -/
noncomputable def summaryAction (f : ℝ → ℝ → ℝ) (A : Set ℝ) (θ y : ℝ) : ℝ :=
  if h : ∃ a ∈ A, f θ a = y then Classical.choose h else 0

/-- **Flow utility in terms of the summary statistic.** `w (θ, y, x) = u (θ, a, x)` with
`a = summaryAction f A θ y`, the action that `summaryAction` chooses. -/
noncomputable def flowUtility (u : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (A : Set ℝ) (θ y x : ℝ) : ℝ :=
  u θ (summaryAction f A θ y) x

end Domains.Economics.SummaryStatistic
