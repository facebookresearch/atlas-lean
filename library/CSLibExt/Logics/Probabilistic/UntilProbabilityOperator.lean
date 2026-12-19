/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ProbabilisticMuCalculus
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain

/-!
# The until probability operator on a Markov chain

The one-step update for `A` until `B` acts on functions from states to the unit interval.
We use `Degree` so that values and transition probabilities share the same ambient type
`ℝ≥0∞`. The order homomorphism uses the PMF expectation, which needs no branching bound.
`DTMC.untilOperator_apply` writes the update as an indicator formula with a finite sum
when every state has finitely many successors of positive probability.

## References

* [I. Tkachev and A. Abate, *Characterization and computation of infinite-horizon
  specifications over Markov processes* (authors' copy, §2.1, p. 3 and §3.1, pp. 6–7,
  (3.2)–(3.3))][tkachev2014characterization].
-/

@[expose] public section

namespace Cslib.Probabilistic.DTMC

open Cslib.Modal.ProbabilisticMuCalculus
open scoped ENNReal

variable {S AP : Type*} [Countable S] (D : DTMC S AP) (A B : Set S)

open Classical in
/-- **Until probability operator.** On a countable chain, this monotone map on pointwise
ordered functions `S → [0,1]` returns one on `B`, the transition expectation on `A \ B`,
and zero elsewhere. The countable-state specialization, closure in the unit interval and
monotonicity are derived here using the order homomorphism `expectation`.

Source: [I. Tkachev and A. Abate, *Characterization and computation of infinite-horizon
specifications over Markov processes* (authors' copy, §2.1, p. 3 and §3.1, pp. 6–7,
(3.2)–(3.3))][tkachev2014characterization]. -/
noncomputable def untilOperator : (S → Degree) →o (S → Degree) :=
  OrderHom.pi fun s ↦
    if s ∈ B then OrderHom.const _ ⊤
    else if s ∈ A then expectation (D.transition s) else OrderHom.const _ ⊥

variable (f : S → Degree) {s : S}

/-- At a target state the update is one, even when the state also lies in `A` (derived here). -/
theorem untilOperator_of_mem (hs : s ∈ B) : D.untilOperator A B f s = ⊤ := by
  simp [untilOperator, hs]

/-- Outside `A ∪ B` the update is zero for every input (derived here). -/
theorem untilOperator_of_notMem_union (hs : s ∉ A ∪ B) : D.untilOperator A B f s = ⊥ := by
  rw [Set.mem_union, not_or] at hs
  simp [untilOperator, hs.1, hs.2]

/-- In `A \ B` the update averages the input against the transition row (derived here). -/
theorem untilOperator_of_mem_sdiff (hs : s ∈ A \ B) :
    D.untilOperator A B f s = expectation (D.transition s) f := by
  simp [untilOperator, hs.1, hs.2]

/-- **Finite-successor formula.** For a countable chain with finite support in every row,
the update at `s` is the indicator of `B` plus the indicator of `A \ B` times the sum of
`P(s,t) f(t)` over precisely the `t` with `0 < P(s,t)` (`PMF.apply_pos_iff`). This finite-sum
specialization is derived here.

Source: [I. Tkachev and A. Abate, *Characterization and computation of infinite-horizon
specifications over Markov processes* (authors' copy, §3.1, pp. 6–7,
(3.2)–(3.3))][tkachev2014characterization]. -/
theorem untilOperator_apply (hfin : ∀ s, (D.transition s).support.Finite) (s : S) :
    (D.untilOperator A B f s : ℝ≥0∞) = B.indicator 1 s + (A \ B).indicator 1 s *
      ∑ t ∈ (hfin s).toFinset, D.transition s t * (f t : ℝ≥0∞) := by
  by_cases hB : s ∈ B
  · rw [D.untilOperator_of_mem A B f hB]
    simp [hB]
  by_cases hA : s ∈ A
  · have hs : s ∈ A \ B := ⟨hA, hB⟩
    rw [D.untilOperator_of_mem_sdiff A B f hs, Set.indicator_of_notMem hB,
      Set.indicator_of_mem hs, Pi.one_apply, one_mul, zero_add]
    apply tsum_eq_sum
    intro t ht
    have ht' : t ∉ (D.transition s).support := mt (hfin s).mem_toFinset.mpr ht
    rw [((D.transition s).apply_eq_zero_iff t).mpr ht', zero_mul]
  · rw [D.untilOperator_of_notMem_union A B f (by simp [hA, hB])]
    simp [hA, hB]

end Cslib.Probabilistic.DTMC
