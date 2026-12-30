/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP

/-!
# Value difference of a policy in two episodic MDPs as a sum of Bellman errors

For one deterministic Markov policy in two tabular episodic Markov decision processes, the
difference of its expected initial values is the expected sum of the one-step Bellman errors
along the states that the policy visits in the second process.
-/

public section

namespace Cslib.Algorithms.Lean.MarkovDecision.CountableEpisodicMDP

/-- **Value difference of a policy in two episodic MDPs as a sum of Bellman errors.** Let `M` and
`N` be stationary episodic Markov decision processes on the same finite nonempty sets of states
and actions, with the same positive horizon `H`, let `ρ` be a distribution of initial states and
let `π` be a deterministic Markov policy, with the stages numbered `0, …, H - 1`. For a stage
`i < H` and a state `s`, the Bellman error of `M` against `N` is the difference of the stage-`i`
Bellman operators of `π` in `M` and in `N`, both applied to the value `V^M_{i+1}` of `π` in `M`
at the next stage, at `s`:
`r^M_i(s, π_i(s)) + ∑_y P^M_i(y | s, π_i(s)) V^M_{i+1}(y)` minus
`r^N_i(s, π_i(s)) + ∑_y P^N_i(y | s, π_i(s)) V^M_{i+1}(y)`. Then
`∑_s ρ(s) (V^M_0(s) - V^N_0(s))` equals the expectation, over the states `(X_0, …, X_H)` that
`π` generates in `N` from `X_0 ∼ ρ`, of the sum over the stages `i < H` of the Bellman errors at
`X_i`.

The hypotheses `_hH`, `_hM` and `_hN` keep the setting of the source: a positive horizon, and
rewards and transition probabilities that do not depend on the stage. Stage `i` here is stage
`i + 1` of the source.

Source: the ATLAS roadmap page *Finite-horizon value difference as a sum of Bellman errors*, for
this formulation; I. Osband, D. Russo and B. Van Roy, *(More) Efficient Reinforcement Learning via
Posterior Sampling*, arXiv:1306.0940v5 (2013), §2 (the value functions, p. 3), §5 (Lemma 2 and
equation (5), p. 5) and §5.1 (equation (6) and the argument after it, p. 6); published at
NeurIPS 2013 (not read; unverified). -/
theorem_wanted sum_initial_value_sub_eq_expected_bellman_errors {S A : Type*} [Fintype S]
    [Nonempty S] [Fintype A] [Nonempty A] {H : ℕ} (_hH : 0 < H)
    (M N : CountableEpisodicMDP S A H) (_hM : M.IsStationary) (_hN : N.IsStationary)
    (ρ : PMF S) (π : Fin H → S → A) :
    ∑ s, (ρ s).toReal * (M.value π 0 s - N.value π 0 s) =
      ∑ ω, ((ρ.bind fun x ↦ N.trajectoryLaw π H 0 (zero_add H) x) ω).toReal *
        ∑ i : Fin H,
          ((M.reward i (ω i.castSucc) (π i (ω i.castSucc)) +
              ∑ y, (M.trans i (ω i.castSucc) (π i (ω i.castSucc)) y).toReal *
                M.value π i.succ y) -
            (N.reward i (ω i.castSucc) (π i (ω i.castSucc)) +
              ∑ y, (N.trans i (ω i.castSucc) (π i (ω i.castSucc)) y).toReal *
                M.value π i.succ y))

end Cslib.Algorithms.Lean.MarkovDecision.CountableEpisodicMDP
