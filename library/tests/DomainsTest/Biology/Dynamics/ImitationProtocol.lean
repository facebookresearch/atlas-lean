/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ImitationProtocol
import Mathlib.Tactic

/-! # Tests for imitation of better strategies

The examples take two strategies with the shares $(1/4, 3/4)$ and the payoffs $(2, 1)$: pairwise
proportional imitation raises the share of the first strategy at the rate $3/16$, the replicator
value $x_1 (p_1 - x_1 p_1 - x_2 p_2)$, and imitate-if-better at the rate $3/16$ too, $x_1 x_2$.
With the payoffs $(3, 1)$ the first rate doubles to $3/8$ and the second stays $3/16$. At the pure
state $(1, 0)$ with the payoffs $(0, 1)$ both mean dynamics vanish, although the second strategy
earns more. Every hypothesis is proved. -/

open Finset MathlibExt.GameTheory.EvolutionaryDynamicsModel
open Domains.Biology.Dynamics.ImitationProtocol

namespace DomainsTest.Biology.Dynamics.ImitationProtocol

/-- With the shares $(1/4, 3/4)$ and the payoffs $(2, 1)$, proportional imitation raises the share
of the first strategy at the rate $3/16$, and with the payoffs $(3, 1)$ at the rate $3/8$. -/
example : meanDynamic proportionalImitation ![1 / 4, 3 / 4] ![2, 1] 0 = 3 / 16 ∧
    meanDynamic proportionalImitation ![1 / 4, 3 / 4] ![3, 1] 0 = 3 / 8 := by
  constructor
  · rw [meanDynamic_proportionalImitation (by simp [Fin.sum_univ_two]; norm_num)]
    simp [Domains.Biology.Dynamics.ReplicatorField.field,
      MathlibExt.Biology.Dynamics.Replicator.meanFitness, Fin.sum_univ_two]
    norm_num
  · rw [meanDynamic_proportionalImitation (by simp [Fin.sum_univ_two]; norm_num)]
    simp [Domains.Biology.Dynamics.ReplicatorField.field,
      MathlibExt.Biology.Dynamics.Replicator.meanFitness, Fin.sum_univ_two]
    norm_num

/-- With the shares $(1/4, 3/4)$, imitate-if-better raises the share of the first strategy at the
rate $3/16$ both for the payoffs $(2, 1)$ and for the payoffs $(3, 1)$: only the order counts. -/
example : meanDynamic imitateIfBetter ![1 / 4, 3 / 4] ![2, 1] 0 = 3 / 16 ∧
    meanDynamic imitateIfBetter ![1 / 4, 3 / 4] ![3, 1] 0 = 3 / 16 := by
  constructor <;>
  · rw [meanDynamic_imitateIfBetter, sum_filter, sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

/-- At the pure state $(1, 0)$ with the payoffs $(0, 1)$, both mean dynamics vanish, although the
second strategy earns more. -/
example : meanDynamic proportionalImitation ![1, 0] ![0, 1] = 0 ∧
    meanDynamic imitateIfBetter ![1, 0] ![0, 1] = 0 := by
  constructor <;>
  · ext i
    rw [meanDynamic_eq]
    fin_cases i <;> simp [proportionalImitation, imitateIfBetter, Fin.sum_univ_two]

end DomainsTest.Biology.Dynamics.ImitationProtocol
