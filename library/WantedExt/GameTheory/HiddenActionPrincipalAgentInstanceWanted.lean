/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.HiddenActionPrincipalAgent

@[expose] public section

namespace WantedExt.GameTheory.HiddenActionPrincipalAgentInstanceWanted

open Domains.Economics.HiddenAction MetaMathlibExt.HiddenAction

/-- **Hidden-action principal-agent instance and contract.** For $n + 1$ actions and $m$
outcomes, the predicate holds of a finite hidden-action model together with a contract, a
response rule, a principal-payoff function and an optimal-contract predicate exactly when the
instance has ordered costs with a zero-cost first action and nonnegative rewards: with actions
numbered $1, \dots, n+1$ and outcomes $1, \dots, m$, costs satisfy
$0 = c_1 \le c_2 \le \dots \le c_{n+1}$ and rewards satisfy $r_j \ge 0$ for every outcome $j$.
Each action carries a probability distribution over outcomes, so every row of outcome
probabilities is nonnegative and sums to one. The contract is an outcome-dependent payment
vector $t$ with $t_j \ge 0$ for every outcome (limited liability). With $R_i$ the expected
reward of action $i$ and $T_i(t)$ its expected payment under $t$, the agent's expected utility
is $T_i(t) - c_i$ and the principal's is $R_i - T_i(t)$.

The response rule resolves every contract to an agent best response, breaking ties in favour
of the principal, with participation at outside utility zero and no rejection. The
principal-payoff function is the expected reward minus the expected payment evaluated at the
agent's best response, and the optimal-contract predicate holds exactly of the contracts
maximizing it over all limited-liability contracts. No existence of an optimal contract is
asserted.

Source: P. Dütting, T. Roughgarden and I. Talgam-Cohen, "Simple versus Optimal Contracts",
EC 2019, §2 (p. 6), arXiv:1808.03713v3. -/
public def_wanted hiddenActionPrincipalAgentInstance (n m : ℕ) :
    { P : Model (Fin (n + 1)) (Fin m) × Contract (Fin m) ×
        (Contract (Fin m) → Fin (n + 1)) × (Contract (Fin m) → ℝ) ×
        (Contract (Fin m) → Prop) → Prop //
      ∀ M t response U Opt, P (M, t, response, U, Opt) ↔
        (Monotone M.cost ∧ M.cost 0 = 0 ∧ (∀ o, 0 ≤ M.reward o) ∧
          (∀ s, IsResponse M s (some (response s))) ∧
          U = principalUtility M response ∧
          ∀ s, Opt s ↔ IsOptimalContract M response s) }

end WantedExt.GameTheory.HiddenActionPrincipalAgentInstanceWanted
