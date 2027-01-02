/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic

/-!
# Symmetric second differences of analytic functions

For a function `f : 𝕜 → E` analytic at `x`, the symmetric second difference
`f (x + t) + f (x - t) - 2 f x` is `O(t ^ 2)` as `t → 0`: the constant and linear terms of the
power series cancel.

## Main results

* `AnalyticAt.isBigO_symmetricSecondDifference`: the symmetric second difference of an analytic
  function is `O(t ^ 2)` at `0`.
-/

@[expose] public section

open Asymptotics
open scoped Topology

/-- The degree-`< 2` partial sums of a formal multilinear series whose constant term is `f x`,
evaluated at `y` and `-y`, add up to `2 f x`. This applies in particular to a power series of `f`
at `x`. -/
private lemma HasFPowerSeriesAt.partialSum_two_add_neg {𝕜 E : Type*} [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    {p : FormalMultilinearSeries 𝕜 𝕜 E} (h0 : ∀ v, p 0 v = f x) (y : 𝕜) :
    p.partialSum 2 y + p.partialSum 2 (-y) = (2 : 𝕜) • f x := by
  have hneg : p 1 (fun _ => -y) = -p 1 (fun _ => y) := by
    have : (fun _ : Fin 1 => -y) = fun i => (fun _ : Fin 1 => (-1 : 𝕜)) i • (fun _ => y) i := by
      ext; simp
    rw [this, ContinuousMultilinearMap.map_smul_univ]
    simp
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, h0, hneg]
  rw [two_smul]
  abel

/-- **Symmetric second differences of analytic functions.** If $f$ is analytic at $x$, then its
symmetric second difference $f(x + t) + f(x - t) - 2 f(x)$ is $O(t^2)$ as $t \to 0$. -/
theorem AnalyticAt.isBigO_symmetricSecondDifference {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) :
    (fun t : 𝕜 => f (x + t) + f (x - t) - (2 : 𝕜) • f x) =O[𝓝 0] fun t => t ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  have h₁ := hp.isBigO_sub_partialSum_pow 2
  have h₂ : (fun y : 𝕜 => f (x + -y) - p.partialSum 2 (-y)) =O[𝓝 0] fun y => ‖y‖ ^ 2 := by
    simpa [Function.comp_def] using h₁.comp_tendsto (continuous_neg.tendsto' 0 0 neg_zero)
  have hnorm : (fun t : 𝕜 => ‖t‖ ^ 2) =O[𝓝 0] fun t => t ^ 2 :=
    (isBigO_norm_left.mpr (isBigO_refl _ _)).congr_left fun t => norm_pow t 2
  have h := (h₁.add h₂).trans hnorm
  refine h.congr_left fun t => ?_
  rw [← HasFPowerSeriesAt.partialSum_two_add_neg (fun v => hp.coeff_zero v) t,
    sub_eq_add_neg x t]
  abel
