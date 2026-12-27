/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.ProcessWorkingSet

/-!
# Interval decomposition of working sets

At an interior split, only the earlier half-open window includes the split time.
The two sets of pages can still overlap, since a page can be referenced in both windows.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.Paging

open scoped NNReal

/-- **Interval decomposition of working sets.** For any page type and trace, let `refs s` be
the pages referenced at process time $s$. Times and widths are nonnegative reals. In this
half-open variant, $W(t,\tau)$ collects the pages referenced in $(t-\tau,t]$, with $t-\tau$
computed in the reals. Its size $\omega(t,\tau)$ counts distinct pages, with value $\infty$
for an infinite set.

1. If $\tau \le t$, then $W(t,2\tau) = W(t,\tau) \cup W(t-\tau,\tau)$ and
   $\omega(t,2\tau) \le \omega(t,\tau) + \omega(t-\tau,\tau)$.
2. For $0 \le \alpha \le \tau$, the shifted window satisfies
   $W(t+\alpha,\tau) = W(t+\alpha,\alpha) \cup W(t,\tau-\alpha)$.
3. At width zero, $\omega(t,0)=0$. For $\tau \le \tau'$, both
   $W(t,\tau) \subseteq W(t,\tau')$ and $\omega(t,\tau) \le \omega(t,\tau')$ hold.

Source: [P. J. Denning, *The working set model for program behavior*, Communications of the ACM
11(5), 1968 (§3, P1, equations (3)–(4), and P2,
equation (6))][denning1968working] (not read; unverified). -/
theorem_wanted workingSet_interval_decomposition {Page : Type*} (refs : ℝ≥0 → Set Page)
    (t τ : ℝ≥0) :
    (τ ≤ t →
      workingSet refs t (2 * τ) = workingSet refs t τ ∪ workingSet refs (t - τ) τ ∧
      workingSetSize refs t (2 * τ) ≤ workingSetSize refs t τ + workingSetSize refs (t - τ) τ) ∧
    (∀ α : ℝ≥0, α ≤ τ →
      workingSet refs (t + α) τ = workingSet refs (t + α) α ∪ workingSet refs t (τ - α)) ∧
    workingSetSize refs t 0 = 0 ∧
    ∀ τ' : ℝ≥0, τ ≤ τ' →
      workingSet refs t τ ⊆ workingSet refs t τ' ∧
      workingSetSize refs t τ ≤ workingSetSize refs t τ'

end Cslib.Algorithms.Lean.Online.Paging
