/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.PickingSequence

/-!
# The weighted picking sequence protocol

Agents with positive weights `w i` pick indivisible goods one at a time. At each step, an agent
`i` with the least ratio `tᵢ / w i`, where `tᵢ` is the number of goods `i` has picked so far,
picks a good she values most among those still available; ties between agents are broken by a
fixed order of the agents. A run of the protocol is a chronological enumeration `pick` of the
goods together with the agent `who t` who picks at each step `t`. The counts `tᵢ` are
`PickingSequence.prefixCount who t i`.

## Main definitions

* `IsWeightedPickingSequence v w pick who`: the pickers `who` and the picks `pick` are a run of
  the weighted picking sequence protocol for the valuations `v` and the weights `w`.
* `pickingAllocation pick who`: the allocation that gives each good to the agent who picks it.

## References

* [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in Indivisible
  Item Allocation* (§3.2, Algorithm 1)][chakraborty2021weighted]
-/

public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} {m : ℕ}

/-- **Weighted picking sequence.** Let the agents carry a linear order, valuations
$v_i(g) \in \mathbb{R}$ of the goods $g$ and positive weights $w_i$ (the definition accepts any
real weights, with Lean's division, where $t / 0 = 0$). A chronological enumeration `pick` of the
goods, where `pick t` is the good picked at step `t`, together with the agent `who t` who picks at
each step `t`, is a run of the weighted picking sequence protocol when, at every step `t`:

* the picker `who t` has the least ratio $t_i / w_i$ among all agents $i$, where $t_i$ is the
  number of steps before `t` at which $i$ picks (`PickingSequence.prefixCount who t i`), and she
  comes first in the order of the agents among the agents with the least ratio; and
* the good `pick t` is one the picker values most among the goods still available at step `t`,
  the goods `pick u` with `u ≥ t`; ties between goods may be broken in any way.

The order of the agents breaks the ties between agents in a fixed way; the source orders them by
their indices.

Source: [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in
Indivisible Item Allocation* (§3.2, Algorithm 1)][chakraborty2021weighted]. -/
def IsWeightedPickingSequence [LinearOrder ι] (v : ι → γ → ℝ) (w : ι → ℝ) (pick : Fin m ≃ γ)
    (who : Fin m → ι) : Prop :=
  (∀ t : Fin m, ∀ j : ι,
    (PickingSequence.prefixCount who t (who t) : ℝ) / w (who t) <
        (PickingSequence.prefixCount who t j : ℝ) / w j ∨
      ((PickingSequence.prefixCount who t (who t) : ℝ) / w (who t) =
          (PickingSequence.prefixCount who t j : ℝ) / w j ∧
        who t ≤ j)) ∧
  ∀ t u : Fin m, t ≤ u → v (who t) (pick u) ≤ v (who t) (pick t)

/-- **Allocation of a picking sequence.** For a chronological enumeration `pick` of the goods and
the pickers `who`, the allocation that gives each good `g` to the agent `who (pick.symm g)` who
picks it.

Source: [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in
Indivisible Item Allocation* (§3.2, Algorithm 1: the bundles $A_i$)][chakraborty2021weighted]. -/
def pickingAllocation (pick : Fin m ≃ γ) (who : Fin m → ι) (g : γ) : ι :=
  who (pick.symm g)

/-- The pickers `who` and the picks `pick` are a run of the weighted picking sequence protocol
exactly when every picker has the least ratio of earlier picks to weight, comes first in the
order among the agents with that ratio, and picks a good she values most among those still
available.

Source: derived here. -/
theorem isWeightedPickingSequence_iff [LinearOrder ι] (v : ι → γ → ℝ) (w : ι → ℝ)
    (pick : Fin m ≃ γ) (who : Fin m → ι) :
    IsWeightedPickingSequence v w pick who ↔
      (∀ t : Fin m, ∀ j : ι,
        (PickingSequence.prefixCount who t (who t) : ℝ) / w (who t) <
            (PickingSequence.prefixCount who t j : ℝ) / w j ∨
          ((PickingSequence.prefixCount who t (who t) : ℝ) / w (who t) =
              (PickingSequence.prefixCount who t j : ℝ) / w j ∧
            who t ≤ j)) ∧
      ∀ t u : Fin m, t ≤ u → v (who t) (pick u) ≤ v (who t) (pick t) := by
  rw [IsWeightedPickingSequence]

/-- The allocation of a picking sequence gives the good `g` to the agent `who (pick.symm g)`.

Source: derived here. -/
theorem pickingAllocation_apply (pick : Fin m ≃ γ) (who : Fin m → ι) (g : γ) :
    pickingAllocation pick who g = who (pick.symm g) := by
  rw [pickingAllocation]

end MathlibExt.GameTheory.FairDivision.Indivisible
