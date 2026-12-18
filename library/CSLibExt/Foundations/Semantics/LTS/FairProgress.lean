/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.Fairness

/-!
# Progress under weak fairness by a variant function

A weakly fair infinite execution makes progress towards a goal `Q` when, from a time `t` on and
while `Q` has not happened, an invariant `P` holds, `P` keeps an action class enabled, and a
natural-number variant never increases and decreases at every step taken by the class: then `Q`
happens at some time `n ≥ t` (`OmegaExecution.WeaklyFair.exists_of_variant`). The invariant, the
goal and the variant are indexed by time, so they may refer to the whole execution.

## Main results

* `OmegaExecution.WeaklyFair.exists_of_variant`: progress by a variant function.
-/

@[expose] public section

namespace Cslib.LTS.OmegaExecution

variable {State Label : Type*} {lts : LTS State Label} {states : ωSequence State}
  {labels : ωSequence Label}

/-- **Progress under weak fairness by a variant function.**
Let an infinite execution be weakly fair for an action class. Let $P$ and $Q$ be predicates on
natural-number time indices, and let $\mu:\mathbb{N}\to\mathbb{N}$ be a variant. Suppose $P(t)$
holds. Whenever $n\ge t$ and $P(n)$ holds, the class is enabled at time $n$, and either
$Q(n+1)$ holds or $P(n+1)$ holds with $\mu(n+1)\le\mu(n)$, strictly if the label of step $n$
belongs to the class. Then $Q(n)$ holds for some $n\ge t$.

Source: derived here. -/
theorem WeaklyFair.exists_of_variant {execution : lts.OmegaExecution states labels}
    {actions : Set Label} (hfair : execution.WeaklyFair actions) {P Q : ℕ → Prop} {μ : ℕ → ℕ}
    {t : ℕ} (hP : P t) (henabled : ∀ n ≥ t, P n → lts.ActionClassEnabled actions (states n))
    (hstep : ∀ n ≥ t, P n → Q (n + 1) ∨
      (P (n + 1) ∧ μ (n + 1) ≤ μ n ∧ (labels n ∈ actions → μ (n + 1) < μ n))) :
    ∃ n ≥ t, Q n := by
  by_contra hno
  push Not at hno
  -- the invariant holds from `t` on
  have hPall : ∀ n ≥ t, P n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hP
    | succ n hn ih =>
      rcases hstep n hn ih with hq | ⟨hp, -, -⟩
      · exact absurd hq (hno (n + 1) (by omega))
      · exact hp
  have hstep' : ∀ n ≥ t, μ (n + 1) ≤ μ n ∧ (labels n ∈ actions → μ (n + 1) < μ n) := by
    intro n hn
    rcases hstep n hn (hPall n hn) with hq | ⟨-, h⟩
    · exact absurd hq (hno (n + 1) (by omega))
    · exact h
  -- the variant never increases
  have hanti : ∀ n ≥ t, ∀ n' ≥ n, μ n' ≤ μ n := by
    intro n hn n' hn'
    induction n', hn' using Nat.le_induction with
    | base => exact le_rfl
    | succ n' hn' ih => exact (hstep' n' (by omega)).1.trans ih
  -- the class acts at arbitrarily late times
  have hinf : ∀ cutoff, ∃ n ≥ cutoff, labels n ∈ actions :=
    hfair ⟨t, fun n hn => henabled n hn (hPall n hn)⟩
  -- so the variant decreases without bound
  have hdec : ∀ k : ℕ, ∃ n ≥ t, μ n + k ≤ μ t := by
    intro k
    induction k with
    | zero => exact ⟨t, le_rfl, by omega⟩
    | succ k ih =>
      obtain ⟨n, hn, hk⟩ := ih
      obtain ⟨n', hn', hlab⟩ := hinf n
      have h1 := (hstep' n' (by omega)).2 hlab
      have h2 := hanti n hn n' hn'
      exact ⟨n' + 1, by omega, by omega⟩
  obtain ⟨n, -, hn⟩ := hdec (μ t + 1)
  omega

end Cslib.LTS.OmegaExecution
