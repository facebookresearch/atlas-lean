/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import MathlibExt.GameTheory.Regret

/-!
# Swap regret with bandit feedback

We use the bandit action law on a loss table and evaluate swap regret on the point masses
at the sampled actions, not on the distributions used to draw them.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.Adversarial

open MathlibExt.GameTheory.Regret

/-- **Swap regret under bandit feedback with nearly linear rounds.** There is an absolute
constant $C > 0$ such that for $N \ge 1$ actions, $0 < \varepsilon < 1$ and any positive
integer horizon $T \ge N (\log(N)/\varepsilon)^{C/\varepsilon}$, some randomized policy
has expected normalized swap regret at most $\varepsilon$ against every loss table in
$[0,1]^{T \times N}$ fixed before play. The logarithm is natural.

The policy sees only its past actions and their losses. For each realized sequence of actions,
subtract the minimum total loss over all fixed remappings of those actions from the total loss
incurred, then divide by $T$. The expectation is taken after this minimization. With one action
the only remapping is the identity.

Source: [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From External to Swap Regret
2.0: An Efficient Reduction for Large Action Spaces* (arXiv:2310.19786v4, §3.5, pp. 23–24,
Theorem 3.12 and Algorithm 4)][dagan2025swapv4]. Losses here are one minus the rewards there.
The conference version is STOC 2024, pp. 1216–1222 (not read; unverified). -/
theorem_wanted exists_policy_expected_swapRegret_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), ε ∈ Set.Ioo 0 1 →
      ∀ T : ℕ, 0 < T → (N : ℝ) * (Real.log N / ε) ^ (C / ε) ≤ (T : ℝ) →
        ∃ π : Policy N, ∀ loss : Fin T → Fin N → ℝ, (∀ t i, loss t i ∈ Set.Icc 0 1) →
          (actionLaw π loss).expect (fun a ↦
            swapRegret (fun t ↦ Pi.single (a t) 1) loss / (T : ℝ)) ≤ ε

end Cslib.MachineLearning.Bandit.Adversarial
