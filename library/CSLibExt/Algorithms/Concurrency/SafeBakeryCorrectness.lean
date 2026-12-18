/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Concurrency.SafeBakery

/-!
# Lamport's bakery over safe registers: first come, first served and starvation freedom

The bakery algorithm of L. Lamport, *A New Solution of Dijkstra's Concurrent Programming
Problem*, Comm. ACM 17(8), 1974, 453–455, stays correct when its registers are only safe and its
processes may fail and recover (`safeBakery_correctness`): it guarantees mutual exclusion, it is
first come, first served unless the waiting process fails, and, under weak fairness with
finitely many failures, every trying process that does not fail enters its critical section. The
model and the proofs are in `CSLibExt.Algorithms.Concurrency.SafeBakery`.

## Main results

* `safeBakery_correctness`: mutual exclusion, first come, first served, and starvation freedom.

## References

* L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8),
  1974, 453–455: the failure model and first come, first served (p. 454), Assertions 1–3 and the
  paragraph after them (pp. 454–455).
-/

@[expose] public section

namespace Cslib.Algorithms.Concurrency.SafeBakery

variable {N : ℕ}

/-- **Lamport's bakery over safe registers: first-come-first-served and starvation freedom.**
Consider Lamport's bakery algorithm for `N` processes whose registers `choosing[i]` and
`number[i]` are safe, so that a read overlapping a write of the same register returns any value,
and whose processes may fail and recover.

1. *Mutual exclusion:* in every reachable state, two processes in their critical sections are the
   same process.
2. *First come, first served:* in a finite execution from the initial state, let process `i` wait
   in its loop L2–L3 at time `t₁`, having completed its doorway, and let process `k` be in its
   noncritical section at a time `t₂ ≥ t₁`, so that `k` starts its next doorway later. If `k` is
   in its critical section at a time `t₃ ≥ t₂`, then `i` is in its critical section, or has
   failed, at some time in `(t₁, t₃]`.
3. *Starvation freedom:* in an infinite execution from the initial state that is weakly fair for
   the steps of each process other than leaving its noncritical section and failing, and that has
   finitely many failures, every process that is trying at some time and does not fail afterwards
   is in its critical section at some later time.

Source's version: in 2, Lamport guarantees that a processor that has executed its loop-free
block of code enters its critical section before any processor which later requests service; a
processor that fails first leaves the bakery without entering it, so 2 allows that case.

Source's version: in 3, Lamport assumes a bounded number of failures, proves that some processor
in the bakery eventually enters its critical section (Assertion 3), and concludes with first
come, first served that an individual processor cannot be blocked unless the entire system is
deadlocked.

Source: L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM
17(8), 1974, 453–455: p. 454 (the failure model and first come, first served), Assertions 1–3
and the paragraph after them (pp. 454–455). -/
theorem safeBakery_correctness :
    (∀ s : SafeBakeryState N, safeBakeryLTS.CanReach safeBakeryInit s →
      ∀ i k, s.pc i = .cs → s.pc k = .cs → i = k) ∧
    (∀ (states : ℕ → SafeBakeryState N) (labels : ℕ → SafeBakeryLabel N) (T : ℕ),
      states 0 = safeBakeryInit →
      (∀ n < T, safeBakeryLTS.Tr (states n) (labels n) (states (n + 1))) →
      ∀ (i k : Fin N) (t₁ t₂ t₃ : ℕ), t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ T →
        Waiting ((states t₁).pc i) → (states t₂).pc k = .ncs → (states t₃).pc k = .cs →
        ∃ t, t₁ < t ∧ t ≤ t₃ ∧ ((states t).pc i = .cs ∨ (states t).pc i = .crashed)) ∧
    (∀ (states : ωSequence (SafeBakeryState N)) (labels : ωSequence (SafeBakeryLabel N))
      (hex : safeBakeryLTS.OmegaExecution states labels), states 0 = safeBakeryInit →
      (∀ k, hex.WeaklyFair {ℓ | ℓ = .step k}) → {n | ∃ k, labels n = .fail k}.Finite →
      ∀ (i : Fin N) (t : ℕ), IsTrying ((states t).pc i) → (∀ n ≥ t, labels n ≠ .fail i) →
        ∃ n ≥ t, (states n).pc i = .cs) :=
  ⟨fun _ hs _ _ hi hk => safeBakery_mutualExclusion hs hi hk,
    fun _ _ _ h0 hsteps _ _ _ _ _ h12 h23 h3T hw hk hcs =>
      safeBakery_firstComeFirstServed h0 hsteps h12 h23 h3T hw hk hcs,
    fun _ _ hex h0 hfair hfin _ _ htry hnf =>
      safeBakery_starvationFree hex h0 hfair hfin htry hnf⟩

end Cslib.Algorithms.Concurrency.SafeBakery
