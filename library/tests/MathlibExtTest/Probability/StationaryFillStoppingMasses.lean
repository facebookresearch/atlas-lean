/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryFillStoppingMasses
import Mathlib.Tactic

/-! # Optimal stationary stopping by mass filling

Sources: Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §6.4 (Remark 6.8, Lemma 6.12) and §6.7 (Proposition 6.21 and its proof; Exercise 6.4 for monotonicity), after Aldous and Diaconis (1987) (not read; unverified). The Lean states the mass-level form for a general initial law. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and Lemma 2.51, pp. 35–37. -/

open MathlibExt.Probability.StationaryFillStoppingMasses Finset
open MathlibExt.Probability.AlternatingPhaseStationaryLaws (send)
namespace StationaryFillStoppingMassesTest
-- From the point mass at false the first step gives masses (3/4,1/4). The largest
-- uniform sublaw has mass one half, leaving the residual (1/2,0), not the uniform law.
private def start (i : Bool) : ℝ := if i then 0 else 1
private noncomputable def P (i j : Bool) : ℝ := if i=j then 3/4 else 1/4
private noncomputable def π (_ : Bool) : ℝ := 1/2
example : filled π (send P start) = 1/2 := by
  apply le_antisymm
  · exact (inf'_le _ (mem_univ true)).trans (by norm_num [send,P,start,π,Fintype.sum_bool])
  · apply le_inf'; intro i _; cases i <;> norm_num [send,P,start,π,Fintype.sum_bool]
example : ¬ (∀ j, (3/4 : ℝ)*π j ≤ send P start j) := by
  intro h; have z := h true; norm_num [send,P,start,π,Fintype.sum_bool] at z
end StationaryFillStoppingMassesTest
