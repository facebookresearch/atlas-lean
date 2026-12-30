/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyOptimality
import CSLibExt.Algorithms.Lean.MDP.BlackwellOptimality

/-!
# Blackwell optimality against history-dependent policies

`HistoryPolicy.exists_blackwell_optimal_policy` compares the deterministic stationary policy of
`exists_blackwell_optimal_policy`, which attains the optimal value for every discount factor
sufficiently close to one from below, with all randomized policies that can use the full history.
-/

public section

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace HistoryPolicy

universe u

/-- **Blackwell optimality against history-dependent policies.** In a Markov decision process
with finitely many states, a finite nonempty action set available in every state, real rewards
and nonnegative transition probabilities summing to one for each state and action, there are a
deterministic stationary policy $\pi$ and $0 \le \gamma_0 < 1$ such that for every
$\gamma \in (\gamma_0,1)$ and every initial state, playing $\pi$ gives at least the discounted
value of any randomized history-dependent policy, even allowing arbitrary action restrictions on
the competing policy. The discounted value is the sum over $t \ge 0$ of $\gamma^t$ times the
expected reward at stage $t$.

Source: derived here. -/
theorem exists_blackwell_optimal_policy {S A : Type u} [instS : Fintype S] [instA : Fintype A]
    [decS : DecidableEq S] [hA : Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) :
    ∃ (π : S → A) (γ₀ : ℝ), γ₀ ∈ Set.Ico 0 1 ∧ ∀ γ ∈ Set.Ioo γ₀ 1,
      ∀ (available : S → Set A) (σ : HistoryPolicy available) (s : S),
        discountedValue M hM σ s γ ≤ discountedValue M hM (ofStationary π) s γ := by
  obtain ⟨π, γ₀, h₀, h₁, hπ⟩ := MarkovDecision.exists_blackwell_optimal_policy hM
  refine ⟨π, γ₀, ⟨h₀, h₁⟩, ?_⟩
  intro γ hγ available σ s
  have hγ0 := h₀.trans hγ.1.le
  rw [discountedValue_ofStationary M hM s hγ0 hγ.2, hπ γ hγ.1 hγ.2]
  exact discountedValue_le_optimalValue M hM σ s hγ0 hγ.2

end HistoryPolicy

end Cslib.Algorithms.Lean.MarkovDecision
