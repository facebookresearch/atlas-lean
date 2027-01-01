/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.XiDisc

/-! # Finite disk sums at the centered argument one half under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) :
    ∃ (R : ℕ → ℝ) (S : ℕ → Finset Ordinate),
      (∀ t : Ordinate, ∀ᶠ n in Filter.atTop, t ∈ S n) ∧
      Filter.Tendsto (fun n => ∑ t ∈ S n, diskTerm (R n) (1 / 2) t)
        Filter.atTop (nhds (logDeriv centeredXi (1 / 2)).re) := by
  obtain ⟨R, S, hr, hs, h⟩ := exists_disk_sums rh
  refine ⟨R, S, fun t => ?_, by simpa using h (1 / 2) (by norm_num)⟩
  filter_upwards [hr.eventually (Filter.eventually_gt_atTop t.val)] with n hn
  exact (hs n t).mpr hn

end MetaMathlibExt.Robin
