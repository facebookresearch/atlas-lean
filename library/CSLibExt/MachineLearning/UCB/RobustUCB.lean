/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import MathlibExt.Probability.Statistics.RobustConfidenceBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

/-!
# The Robust UCB policy

Robust UCB (S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail*, read in
arXiv:1209.1727v1, Figure 1)
plays, at time `t`, an arm maximizing the index
`B_{i,s,t} = μ̂_{i,s,t} + v^{1/(1+ε)} (c log t² / s)^{ε/(1+ε)}` at `s = T_i(t - 1)`, with
`B_{i,0,t} = +∞`, where `T_i(t - 1)` is the number of times arm `i` was played in the first
`t - 1` rounds and `μ̂_{i,s,t}` the estimate `μ̂(s, t⁻²)` of a mean estimator from the first `s`
rewards of arm `i`.

## Main definitions

* `robustUCBIndex est ε c v h i`: the index of arm `i` after the history `h`, in `EReal`; its
  samples are the rewards of arm `i` read off `h` (`Bandit.nthReward`).
* `FollowsRobustUCB est ε c v π`: in every round, the policy `π` puts mass `1` on the arms of
  largest index.

## Conventions

Arms and rounds are counted from `0`, as in `Bandit.History`: after a history of `t` rounds, the
policy chooses the arm of round `t + 1`, which is the source's time `t + 1`. The source does not say
how ties are broken, so `FollowsRobustUCB` allows any law on the arms of largest index.
-/

@[expose] public section

open MeasureTheory Cslib.MachineLearning.Bandit MathlibExt.Probability.Statistics

namespace Cslib.MachineLearning.RobustUCB

variable {k : ℕ}

/-- **Robust UCB index.** Let `k ≥ 1`, let `ε`, `c` and `v` be real numbers and let `μ̂` be a mean
estimator (`MeanEstimator`): a family of measurable functions `μ̂(s, δ) : ℝ^s → ℝ` for `s ≥ 1`
and `δ ∈ (0, 1)`. Consider a history `(a_1, x_1, …, a_{t-1}, x_{t-1})` of `t - 1` rounds of a
`k`-armed bandit, `t ≥ 1`, let `s = T_i(t - 1)` be the pull count (`pullCount`) of arm `i` in it
and, when `s ≥ 1`, let `X_{i,m}`, for `1 ≤ m ≤ s`, be the reward of the `m`-th round of the
history in which arm `i` is played (`nthReward`), and let
`μ̂_{i,s,t} = μ̂(s, t⁻²)(X_{i,1}, …, X_{i,s})`; as `s ≤ t - 1`, `t ≥ 2` and `t⁻² ∈ (0, 1)`. The
Robust UCB index of arm `i` is the element `B_{i,s,t}` of `ℝ ∪ {+∞}` given by `B_{i,0,t} = +∞`
and, for `s ≥ 1`,
`B_{i,s,t} = μ̂_{i,s,t} + v^{1/(1+ε)} (c log t² / s)^{ε/(1+ε)}`,
where `1/(1+ε) = ε/(1+ε) = 0` for `ε = -1`, `log` is the real logarithm and `y^a` the real power.

The source takes `ε ∈ (0, 1]`, `c > 0` and `v > 0`, a special case, for which `1 + ε > 0`,
`c log t² / s > 0` and `v > 0`, so that both powers are powers of positive numbers.

In Lean, applied to the history `h : History k t` of the first `t` rounds, `robustUCBIndex est ε c v
h i` is the index `B_{i,T_i(t),t+1}` of the arm `i` for the round `t + 1`: the source's time `t` is
the Lean `t + 1`, so its `t⁻²` and `log t²` are `(t + 1)⁻²` and `log ((t + 1)²)`. The arms are
`Fin k`, the source's arm `i` being `i - 1`, and `X_{i,m+1}` is `nthReward i h m` for `m < s`. The
index is valued in `EReal`, `⊤` being `+∞`; the sample size `s` and the level `t⁻²` enter `μ̂` as
an element of `ℕ+` and of `Set.Ioo 0 1`; `log` is `Real.log`, `y^a` is `Real.rpow` and `1/0 = 0` is
Lean's convention.

Source: [S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail*, IEEE Transactions on
Information Theory 59(11) (2013)][bubeck2013heavy] (not read; unverified); read in
arXiv:1209.1727v1, Section 2, Assumption 1 and the definition of `T_i(t)`, p. 3, and Figure 1, p. 4
(the estimate `μ̂_{i,s,t}` and the index `B_{i,s,t}`). -/
noncomputable def robustUCBIndex (est : MeanEstimator) (ε c v : ℝ) {t : ℕ} (h : History k t)
    (i : Fin k) : EReal :=
  if h0 : pullCount i h = 0 then ⊤
  else
    ((est.estimate ⟨pullCount i h, Nat.pos_of_ne_zero h0⟩
        ⟨(((t : ℝ) + 1) ^ 2)⁻¹, by
          have ht : (1 : ℝ) ≤ t := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0).trans (pullCount_le i h)
          have h1 : (1 : ℝ) < ((t : ℝ) + 1) ^ 2 := by nlinarith
          exact ⟨by positivity, inv_lt_one_of_one_lt₀ h1⟩⟩
        (fun m ↦ nthReward i h m) +
      v ^ (1 / (1 + ε)) * (c * Real.log (((t : ℝ) + 1) ^ 2) / pullCount i h) ^ (ε / (1 + ε)) :
        ℝ) : EReal)

/-- **Policies following Robust UCB.** Let `k ≥ 1`, let `ε`, `c` and `v` be real numbers and let
`μ̂` be a mean estimator (`MeanEstimator`). A policy (`Policy`) `π = (π_t)_{t ≥ 1}` for `k` arms
follows Robust UCB with parameters `ε`, `c`, `v` and `μ̂` if, for every round `t ≥ 1` and every
history `h` of `t - 1` rounds, the probability measure `π_t(· | h)` on the arms puts mass `1` on
the set of arms `i` at which the Robust UCB index `B_{i,T_i(t-1),t}` (`robustUCBIndex`) is
largest, where `T_i(t - 1)` is the pull count of arm `i` in `h`. The source draws at time `t` an
arm maximizing this index and does not say how ties are broken, so the definition allows any law
on the arms of largest index.

The source takes `ε ∈ (0, 1]`, `c > 0` and `v > 0`, a special case.

In Lean, rounds are counted from `0`: `π.kernel t` maps a history `h` of `t` rounds to the source's
`π_{t+1}(· | h)`, and the condition asks that it give mass `1` to the set of arms `i` with
`robustUCBIndex est ε c v h j ≤ robustUCBIndex est ε c v h i` for every arm `j`.

Source: [S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail*, IEEE Transactions on
Information Theory 59(11) (2013)][bubeck2013heavy] (not read; unverified); read in
arXiv:1209.1727v1, Section 2, Assumption 1 and the definition of `T_i(t)`, p. 3, and Figure 1, p. 4
(the Robust UCB policy). -/
def FollowsRobustUCB (est : MeanEstimator) (ε c v : ℝ) (π : Policy k) : Prop :=
  ∀ (t : ℕ) (h : History k t),
    π.kernel t h {i | ∀ j, robustUCBIndex est ε c v h j ≤ robustUCBIndex est ε c v h i} = 1

end Cslib.MachineLearning.RobustUCB
