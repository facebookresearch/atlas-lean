/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceComparisonShared
public import Mathlib.Order.Lattice.Nat

/-! # Longest exact matches with shifts

Model shared by the upper tail bound and the almost-sure limit statements.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted

open MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The letters `X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree. -/
def MatchAt (X Y : ℕ → α) (i j m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → X (i + k) = Y (j + k)

/-- The **longest exact match with shifts** `M_n`: the largest `m` such that the letters
`X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree for some `i, j` with `i + m ≤ n` and
`j + m ≤ n` (equation (2)). -/
noncomputable def longestMatch (X Y : ℕ → α) (n : ℕ) : ℕ :=
  sSup {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m}

/-- **Match probability.** `p = P(X₁ = Y₁)`: `P.real` of the set of outcomes at which the first
letters agree. When the first letters are measurable and the alphabet is countable with measurable
singletons, that set is an event, and under a probability measure this is its probability, as in
the theorems below (`IIDLetters` makes the letters measurable). Otherwise the set need not be
measurable, and `P.real` of a set that is not measurable is its outer measure, not the probability
of an event. -/
noncomputable def matchProb (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) : ℝ :=
  P.real {ω | Z (Sum.inl 1) ω = Z (Sum.inr 1) ω}

/-- The longest match with shifts between the first `n` letters of `X` and `Y` at the outcome
`ω`. -/
noncomputable def M (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℕ :=
  longestMatch (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) n

end WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted
