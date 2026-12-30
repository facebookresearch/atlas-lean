/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.EpsilonSubdifferentialNonempty
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# An ε-subgradient at the corner of the absolute value function

Apply the existence theorem to $x \mapsto |x|$ at zero for every positive tolerance.
-/

namespace MathlibExtTest.Analysis.Convex.EpsilonSubdifferentialNonempty

open _root_.MathlibExt.Analysis.Convex.EpsilonSubdifferential

/-- **Existence of $\varepsilon$-subgradients of a lower semicontinuous convex function.**
The absolute value function has an $\varepsilon$-subgradient at zero for every $\varepsilon>0$. -/
public theorem abs_at_zero {ε : ℝ} (hε : 0 < ε) :
    (epsilonSubdifferential (fun x : ℝ => ((|x| : ℝ) : EReal)) 0 ε).Nonempty := by
  refine epsilonSubdifferential_nonempty ?_ ?_ ?_ ?_ ?_ hε
  · simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff, Real.norm_eq_abs] using
      (convexOn_univ_norm (E := ℝ)).convex_epigraph
  · exact (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  · exact ⟨0, EReal.coe_ne_top _⟩
  · exact fun x => EReal.coe_ne_bot |x|
  · exact EReal.coe_lt_top _

-- Testing at zero itself rules out a negative tolerance, irrespective of the slope.
example {ε : ℝ} (hε : ε < 0) :
    epsilonSubdifferential (fun x : ℝ => ((|x| : ℝ) : EReal)) 0 ε = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro L hL
  have hzero := hL.2.2 0
  simp only [sub_self, map_zero, abs_zero, EReal.coe_zero, zero_sub, add_zero] at hzero
  have hreal : -ε ≤ 0 := by exact_mod_cast hzero
  exact hε.not_ge (neg_nonpos.mp hreal)

end MathlibExtTest.Analysis.Convex.EpsilonSubdifferentialNonempty
