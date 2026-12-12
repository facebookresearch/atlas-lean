/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AwarenessSISThreshold

/-!
# Tests for the awareness SIS threshold

Two equally probable degree classes have contact awareness `ψ(k) = 1 / (k + 1)`,
local awareness `1/2` and global awareness `1/3`. Their threshold is `12/5`.
The tests cover equilibrium, transmission below and above this threshold, strict increase
in local awareness, and the classical threshold `3/5` when contact and local awareness vanish.

Source: Q. Wu, X. Fu, M. Small, X.-J. Xu, "The impact of awareness on epidemic spreading
in networks", Chaos 22 (2012) 013101, Section II (admission rate, Eq. 2; mean-field
equations, Eq. 9) and Section III (Lemma 1, Jacobian `J₀`, threshold Eq. 11),
https://doi.org/10.1063/1.3673573.
-/

namespace DomainsTest.Biology.Epidemiology.AwarenessSISThreshold

open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted

private noncomputable def distribution (_ : Fin 2) : ℝ := 1 / 2

private noncomputable def contact (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private lemma model : AwarenessSIS 2 distribution contact (1 / 2) (1 / 3) where
  n_pos := by norm_num
  P_nonneg _ := by norm_num [distribution]
  P_sum := by norm_num [distribution, Fin.sum_univ_two]
  psi_pos k := by unfold contact; positivity
  psi_antitone := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  alpha_mem := by norm_num
  beta_mem := by norm_num

private lemma denominator_pos :
    (1 / 2 : ℝ) * degPsiMoment 2 distribution contact < degSqPsiMoment 2 distribution contact := by
  norm_num [degPsiMoment, degSqPsiMoment, distribution, contact, Fin.sum_univ_two]

example : meanDegree 2 distribution = 3 / 2 ∧
    degPsiMoment 2 distribution contact = 7 / 12 ∧
    degSqPsiMoment 2 distribution contact = 11 / 12 ∧
    threshold 2 distribution contact (1 / 2) = 12 / 5 := by
  norm_num [meanDegree, degPsiMoment, degSqPsiMoment, threshold,
    distribution, contact, Fin.sum_univ_two]

example : awarenessField 2 distribution contact (1 / 2) (1 / 3) 3 0 = 0 :=
  (epidemic_threshold 2 distribution contact (1 / 2) (1 / 3) 3 model
    (by norm_num) denominator_pos).1

example : LocallyAsymptoticallyStable
    (awarenessField 2 distribution contact (1 / 2) (1 / 3) 2) (stateSpace 2) 0 := by
  apply (epidemic_threshold 2 distribution contact (1 / 2) (1 / 3) 2 model
    (by norm_num) denominator_pos).2.1
  norm_num [threshold, meanDegree, degPsiMoment, degSqPsiMoment,
    distribution, contact, Fin.sum_univ_two]

example : Unstable
    (awarenessField 2 distribution contact (1 / 2) (1 / 3) 3) (stateSpace 2) 0 := by
  apply (epidemic_threshold 2 distribution contact (1 / 2) (1 / 3) 3 model
    (by norm_num) denominator_pos).2.2.1
  norm_num [threshold, meanDegree, degPsiMoment, degSqPsiMoment,
    distribution, contact, Fin.sum_univ_two]

example : threshold 2 distribution contact (1 / 4) < threshold 2 distribution contact (3 / 4) := by
  apply (epidemic_threshold 2 distribution contact (1 / 2) (1 / 3) 2 model
    (by norm_num) denominator_pos).2.2.2.1
  · norm_num [degPsiMoment, degSqPsiMoment, distribution, contact, Fin.sum_univ_two]
  · norm_num [degPsiMoment, degSqPsiMoment, distribution, contact, Fin.sum_univ_two]
  · norm_num

example : threshold 2 distribution (fun _ => 1) 0 = 3 / 5 := by
  rw [(epidemic_threshold 2 distribution contact (1 / 2) (1 / 3) 2 model
    (by norm_num) denominator_pos).2.2.2.2]
  norm_num [meanDegree, distribution, Fin.sum_univ_two]

end DomainsTest.Biology.Epidemiology.AwarenessSISThreshold
