/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WelfareGame
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.WelfareGame

open MathlibExt.GameTheory Convexity
open WelfareGame LemkeHowsonWanted TwoByTwo CorrelatedEquilibrium NoRegretDynamics

private noncomputable def mix (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : StdSimplex ℝ (Fin 2) :=
  firstProbEquiv.symm ⟨p, hp⟩

-- Exhibit real simplex strategies, not just two necessary indifference equations.
example : IsBimatrixNash (fun i j => (table i j).1) (fun i j => (table i j).2)
    (mix (1 / 2) (by constructor <;> norm_num)) (mix (1 / 5) (by constructor <;> norm_num)) := by
  simp [nash_iff, mix]

-- The sign changes with the realized recommendation: aid costs the agency when the applicant
-- is idle, but withholding it costs the agency when the applicant tries.
example : switchGain cost 0 0 1 ![0, 1] = 1 ∧ switchGain cost 0 0 1 ![0, 0] = -4 ∧
    switchGain cost 1 0 1 ![0, 0] = 1 := by
  norm_num [switchGain, cost, table, Function.update]

private noncomputable def productLaw (s : Fin 2 → Fin 2) : ℝ :=
  (1 / 2) * (if s 1 = 0 then 1 / 5 else 4 / 5)

example : IsCorrelatedEq cost productLaw 0 := by
  norm_num [correlated_iff, productLaw]

-- This normalized nonnegative law has the correct marginals but omits (no aid, try).
-- On receiving a try recommendation the applicant would rather idle.
private noncomputable def sameMarginals (s : Fin 2 → Fin 2) : ℝ :=
  ![![1 / 5, 3 / 10], ![0, 1 / 2]] (s 0) (s 1)

example : IsDistribution sameMarginals ∧
    sameMarginals ![0, 0] + sameMarginals ![0, 1] = 1 / 2 ∧
    sameMarginals ![0, 0] + sameMarginals ![1, 0] = 1 / 5 ∧
    ¬ IsCorrelatedEq cost sameMarginals 0 := by
  refine ⟨⟨fun s => ?_, ?_⟩, by norm_num [sameMarginals], by norm_num [sameMarginals], ?_⟩
  · unfold sameMarginals; generalize s 0 = i; generalize s 1 = j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, piFinTwoEquiv_symm_apply, sameMarginals]
  · intro h
    have contra := (correlated_iff_obedience _).mp h |>.2.2.2.1
    norm_num [sameMarginals] at contra

end MathlibExtTest.GameTheory.WelfareGame
