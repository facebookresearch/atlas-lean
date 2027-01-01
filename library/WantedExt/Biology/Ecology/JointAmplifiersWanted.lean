/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.AmplifierInitialization
public import Domains.Biology.Ecology.DeathBirthWeakSelection

/-!
# Joint amplification under Birth-death and death-Birth updating

The two processes use the same weighted graph. The death-Birth rule here chooses the vacancy
uniformly and selects the parent by fitness, unlike the death-weighted `BdDbMoran.dbMatrix`.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.JointAmplifiers

open Filter Finset
open Domains.Biology.Ecology
open AmplifierInitialization (completeWeights uniformFixation)
open BdDbMoran (bdMatrix fixationProbFrom)
open DeathBirthWeakSelection (completeFixation)
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation)

-- Positive entries are the edges; a zero entry denotes an absent edge.
def IsNetwork {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0) ∧
    (SimpleGraph.fromRel fun i j => 0 < W i j).Connected

-- From one mutant, the possible changes are to two mutants or none. Condition on a change.
noncomputable def firstIncrease {N : ℕ} (P : Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ)
    (u : Fin N) : ℝ :=
  let up := ∑ T : Finset (Fin N) with T.card = 2, P {u} T
  up / (up + P {u} ∅)

-- Compare the Bd and dB values, in that order, with their complete-graph benchmarks.
def TradeOff (bd dB bdK dBK : ℝ) : Prop :=
  bd < bdK ∨ dB < dBK ∨ (bd = bdK ∧ dB = dBK)

/-- **Trade-offs and joint amplifiers under Bd and dB updating.** Svoboda et al. state the
following comparisons on connected loopless undirected graphs with $N \ge 2$ vertices and
positive edge weights. Residents have fitness $1$ and mutants fitness $r \ge 1$. In Bd, a parent
chosen proportionally to fitness replaces a neighbour chosen proportionally to edge weight. In dB,
a uniformly chosen vertex dies and a neighbour replaces it with probability proportional to the
product of fitness and edge weight.

For a single mutant placed uniformly on the unit-weight complete graph $K_N$, the two fixation
probabilities are $1/N$ at neutrality. For $r > 1$ they are $(1-r^{-1})/(1-r^{-N})$ under Bd and
$\frac{N-1}{N}(1-r^{-1})/(1-r^{-(N-1)})$ under dB.

* Starting at any vertex, at $r=1$ at least one fixation probability is strictly below its
  complete-graph value, or both equal their respective complete-graph values.
* For any starting vertex and $r \ge 1$ the same alternatives hold for the probabilities that the
  first change in mutant count is an increase. These are the one-step probabilities of reaching
  two mutants conditional on reaching either two or zero, compared at the same vertex of $K_N$.
* There is one family of such graphs $A_N$ for $N \ge 2$ such that, for each fixed $1<r<1.2$,
  for all sufficiently large $N$ (depending on $r$), a uniformly placed single mutant has strictly
  higher fixation probability on $A_N$ than on $K_N$ under both rules.

Source: [J. Svoboda, S. Joshi, J. Tkadlec and K. Chatterjee, *Amplifiers of selection for the
Moran process with both Birth-death and death-Birth updating* (Eq. (1), Theorems 1–3 and S1
Appendix, Section 4 for the dependence on $r$)][svoboda2024amplifiers] (not read; unverified). -/
public theorem_wanted tradeOffs_and_jointAmplifiers :
    (∀ N : ℕ, 2 ≤ N →
      let K := completeWeights N
      uniformFixation K 1 = 1 / N ∧ DeathBirthMoran.fixationProb K 1 = 1 / N ∧
      (∀ r : ℝ, 1 < r → uniformFixation K r = moranFixation r N ∧
        DeathBirthMoran.fixationProb K r = completeFixation N r) ∧
      ∀ W : Matrix (Fin N) (Fin N) ℝ, IsNetwork W → ∀ u : Fin N,
        TradeOff (fixationProbFrom (bdMatrix W 1) {u}) (DeathBirthMoran.fixationProbFrom W 1 {u})
          (uniformFixation K 1) (DeathBirthMoran.fixationProb K 1) ∧
        ∀ r : ℝ, 1 ≤ r →
          TradeOff (firstIncrease (bdMatrix W r) u)
            (firstIncrease (DeathBirthMoran.transitionMatrix W r) u)
            (firstIncrease (bdMatrix K r) u)
            (firstIncrease (DeathBirthMoran.transitionMatrix K r) u)) ∧
    ∃ A : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ,
      (∀ N, 2 ≤ N → IsNetwork (A N)) ∧
      ∀ r : ℝ, 1 < r → r < 1.2 → ∀ᶠ N : ℕ in atTop,
        uniformFixation (completeWeights N) r < uniformFixation (A N) r ∧
        DeathBirthMoran.fixationProb (completeWeights N) r < DeathBirthMoran.fixationProb (A N) r

end WantedExt.Biology.Ecology.JointAmplifiers
