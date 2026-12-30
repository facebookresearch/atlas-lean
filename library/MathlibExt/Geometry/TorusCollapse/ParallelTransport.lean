/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Geodesic
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

/-!
# Parallel fields with a prescribed terminal value

Along a fixed smooth curve the equation is linear. Suppose the curve is
defined on $\mathbb{R}$ in a real Banach space with a smooth symmetric
positive definite metric and smooth symmetric compatible connection
coefficients. For any prescribed vector at time $1$, we restrict the
global solution of this continuous linear system to $[0,1]$.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Along any smooth curve in a real Banach space with a smooth metric,
each terminal vector extends to a smooth field parallel on the unit interval. -/
public theorem SmoothMetric.parallel_terminal (G : SmoothMetric V) {X : ℝ → V}
    (hx : ContDiff ℝ ∞ X) (v : V) : ∃ P, ContDiff ℝ ∞ P ∧ P 1 = v ∧ G.Parallel X P := by
  let A := fun t => -G.gamma (X t) (deriv X t)
  have ha : ContDiff ℝ ∞ A :=
    ((G.smooth_gamma.comp hx).clm_apply (contDiff_infty_iff_deriv.mp hx).2).neg
  obtain ⟨p, hp, hd⟩ :=
    (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap A 1 v ha.continuous).exists
  let F := fun z : ℝ × V => ((1 : ℝ), A z.1 z.2)
  have hf : ContDiff ℝ ∞ F :=
    contDiff_const.prodMk ((ha.comp contDiff_fst).clm_apply contDiff_snd)
  have he (t : ℝ) (_ : t ∈ I) :
      HasDerivWithinAt (fun s => (s, p s)) (F (t, p t)) I t :=
    (hasDerivAt_id' t).hasDerivWithinAt.prodMk (hd t).hasDerivWithinAt
  obtain ⟨w, hw, hwe, hw'⟩ := extend_solution hf he
  refine ⟨fun t => (w t).2, hw.snd,
    (congrArg Prod.snd (hwe (Set.right_mem_Icc.mpr zero_le_one))).trans hp,
    fun t ht => ?_⟩
  have h : HasDerivAt (fun t => (w t).2) (A (w t).1 (w t).2) t := (hw' t ht).snd
  change HasDerivAt (fun t => (w t).2) (A t (w t).2) t
  rw [hwe ht] at h ⊢
  exact h

end MathlibExt.Geometry.TorusCollapse
