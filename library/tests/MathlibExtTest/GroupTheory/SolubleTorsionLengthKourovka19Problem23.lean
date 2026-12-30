/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolubleTorsionLengthKourovka19Problem23

/-! # Tests for the finitely presented soluble group with torsion length greater than two -/

open MathlibExt.GroupTheory.SolubleTorsionLengthKourovka19Problem23Wanted

-- The witness has a nonidentity element of finite order in its second torsion quotient.
example : ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧
    ∃ (_ : (torsionSeries G 2).Normal) (x : G ⧸ torsionSeries G 2),
      x ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  obtain ⟨G, hG, hfp, hsol, g, hg, n, hn, hpow⟩ :=
    existsFinitelyPresentedSolubleTorsionLengthGtTwo_holds
  have hnormal : (torsionSeries G 2).Normal := by
    unfold torsionSeries
    infer_instance
  let q := QuotientGroup.mk' (torsionSeries G 2)
  refine ⟨G, hG, hfp, hsol, hnormal, q g, ?_, n, hn, ?_⟩
  · exact fun h => hg ((QuotientGroup.eq_one_iff g).mp h)
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (g ^ n)).mpr hpow
