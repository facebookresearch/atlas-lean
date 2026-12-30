/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Domains.Economics.RobustMoralHazardTeams

/-!
# Interest alignment in robust team contracts

Bounds on the profit and surplus guarantees of contracts under which two agents can rank
output distributions in opposite orders.
-/

namespace WantedExt.Economics.RobustMoralHazardTeamsWanted

universe u

/-- In the finite team model of `robustMoralHazardInTeams`, let $w$ fail to align the agents'
interests. Write $V$ and $S$ for the profit and surplus guarantees over extensions of the
known technology, with action sets in the same universe as the known actions.

1. The contract paying every agent zero at every output guarantees at least as much profit
   as $w$. If $w$ is budget balanced, every budget-balanced contract that aligns the agents'
   interests guarantees at least as much surplus as $w$.
2. Suppose that at each known action profile, either every output has positive probability,
   the designated worst output occurs with certainty, or positive expected output value implies
   that some agent incurs a positive cost. Then $V(w) \le 0$ and $S(w) \le 0$, without any
   budget-balance requirement.

Source: [T. Dai and J. Toikka, *Robust Incentives for Teams*
(Theorems 3.1 and 3.2)][dai2022robust] (not read; unverified). -/
theorem_wanted contractsMustAlignInterests {I Y : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype Y] {acts₀ : I → Type u} [∀ i, Fintype (acts₀ i)]
    [∀ i, Nonempty (acts₀ i)] (out : TeamOutputs Y) (known : KnownTechnology I Y acts₀)
    (w : TeamContract I Y) (hw : ¬ (AlignsAgentsInterests I Y out).1 w) :
    let V := fun x : TeamContract I Y => profitGuarantee.{_, _, u, u} out x known
    let S := fun x : TeamContract I Y => surplusGuarantee.{_, _, u, u} out x known
    let zeroContract : TeamContract I Y := ⟨fun _ _ => 0, fun _ _ => le_rfl⟩
    V w ≤ V zeroContract ∧
      (BudgetBalanced out w → ∀ w' : TeamContract I Y, BudgetBalanced out w' →
        (AlignsAgentsInterests I Y out).1 w' → S w ≤ S w') ∧
      ((∀ a : ∀ i, acts₀ i,
          ((∀ y, 0 < (known.dist a).weights y) ∨
            known.dist a = Convexity.StdSimplex.single out.worst) ∨
          (0 < ∑ y, (known.dist a).weights y * out.value y → ∃ i, 0 < known.cost i (a i))) →
        V w ≤ 0 ∧ S w ≤ 0)

end WantedExt.Economics.RobustMoralHazardTeamsWanted
