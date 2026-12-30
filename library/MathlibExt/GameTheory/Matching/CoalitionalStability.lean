/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.Matching.CollegeAdmissions

/-!
# Coalitional stability in one-to-many matching

We use `CollegeAdmissions.Assignment W F M.quota` for a matching in a firm-worker market `M`.
A worker's assignment is an optional firm, and `CollegeAdmissions.mem_roster` identifies the
workers on a firm's roster with those assigned to it. Quotas constrain assignments and
proposed rosters, not the domain of a firm's utility or its responsiveness laws.

## References

* [Ce Liu, *Stability in repeated matching markets* (§2.1, stage game)
  (not read; unverified)][liu2023stability], as cited on the ATLAS page *One-to-many matching
  with coalitional stability*.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching

open CollegeAdmissions RuralHospitals

/-- A finite market of firms `F` and workers `W`. Workers strictly rank the firms and remaining
unmatched. Each firm has a positive quota and assigns distinct real utilities to distinct sets
of workers. For any background set, comparing two possible additions is the same as comparing
their singletons, and adding a worker improves the set exactly when the singleton beats the
empty set. These comparisons concern workers outside the background set.

Source: [Ce Liu, *Stability in repeated matching markets* (§2.1, stage game)
(not read; unverified)][liu2023stability]. -/
structure FirmWorkerMarket (F W : Type*) [Finite F] [Fintype W] [DecidableEq W] where
  /-- Maximum roster size for each firm. -/
  quota : F → ℕ
  /-- Each firm has at least one place. -/
  quota_pos : ∀ f, 0 < quota f
  /-- Workers' strict orders, with `none` for being unmatched and the preferred option first. -/
  workerPrefs : MPrefsSingle W F
  /-- A firm's utility on all sets of workers, including the empty set. -/
  utility : F → Finset W → ℝ
  /-- No firm is indifferent between distinct rosters. -/
  utility_injective : ∀ f, Function.Injective (utility f)
  /-- The common colleagues do not affect the comparison between two hires. -/
  swap_iff : ∀ f (s : Finset W) w w', w ∉ s → w' ∉ s →
    (utility f (insert w' s) > utility f (insert w s) ↔ utility f {w'} > utility f {w})
  /-- The common colleagues do not affect whether a hire is an improvement. -/
  add_iff : ∀ f (s : Finset W) w, w ∉ s →
    (utility f (insert w s) > utility f s ↔ utility f {w} > utility f ∅)

namespace FirmWorkerMarket

variable {F W : Type*} [Finite F] [Fintype W] [DecidableEq W]
  (M : FirmWorkerMarket F W) (m : Assignment W F M.quota)

/-- The payoff to firm `f` at matching `m` is its utility for the workers assigned to it.

Source: [Ce Liu, *Stability in repeated matching markets* (§2.1, stage game)
(not read; unverified)][liu2023stability]. -/
noncomputable def payoff (f : F) : ℝ := M.utility f (roster m.assign f)

/-- A deviation to roster `s` is feasible if it fits the firm's quota and each newcomer strictly
prefers the firm to their current assignment. Neither retained nor dismissed workers need agree.

Source: [Ce Liu, *Stability in repeated matching markets* (§2.1, stage game)
(not read; unverified)][liu2023stability]. -/
def IsFeasibleDeviation (f : F) (s : Finset W) : Prop :=
  s.card ≤ M.quota f ∧
    ∀ w ∈ s \ roster m.assign f, (M.workerPrefs w).lt (some f) (m.assign w)

/-- A deviation to `s` is profitable if the firm strictly improves on its current payoff.

Source: [Ce Liu, *Stability in repeated matching markets* (§2.1, stage game)
(not read; unverified)][liu2023stability]. -/
def IsProfitableDeviation (f : F) (s : Finset W) : Prop :=
  M.utility f s > M.payoff m f

/-- A matching is coalitionally stable if no worker strictly prefers being unmatched to their
assignment and no firm can profitably deviate with a feasible roster, even the empty roster.

Source: [Ce Liu, *Stability in repeated matching markets* (§2.1, stage game)
(not read; unverified)][liu2023stability]. -/
def IsStable : Prop :=
  (∀ w, ¬ (M.workerPrefs w).lt none (m.assign w)) ∧
    ∀ f s, ¬ (M.IsFeasibleDeviation m f s ∧ M.IsProfitableDeviation m f s)

end FirmWorkerMarket

end MathlibExt.GameTheory.Matching
