/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.Antigenicity
import Mathlib.Tactic.NormNum

/-! A bounded saturation function with a corner in the positive half-line. -/

open Set Filter Topology

namespace DomainsTest.Biology.Epidemiology.Antigenicity

open Domains.Biology.Epidemiology.Antigenicity

/-- On nonnegative inputs the response is `min x 1`. -/
@[expose] public def response (x : ℝ) := min (max x (-1)) 1

/-- The hypotheses permit a response that is not differentiable at one. -/
public theorem response_saturating : Saturating response where
  concave := by
    refine ((concaveOn_id (convex_Ici (𝕜 := ℝ) (0 : ℝ))).inf
      (concaveOn_const 1 (convex_Ici 0))).congr ?_
    intro x hx
    change min x 1 = min (max x (-1)) 1
    rw [max_eq_left (neg_one_lt_zero.le.trans hx)]
  zero := by norm_num [response]
  slope := by
    refine (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_one_lt_zero (R := ℝ)) zero_lt_one] with x hx
    exact (congrArg (fun t : ℝ => min t 1) (max_eq_left hx.1.le)).trans (min_eq_left hx.2.le)
  limit := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (min_eq_right (hx.trans (le_max_left x (-1)))).symm
  bounded := by
    refine ⟨1, fun x _ => abs_le.mpr ⟨le_min (le_max_right _ _) ?_, min_le_right _ _⟩⟩
    norm_num

/-- The clipped response is nonexpansive across the corner. -/
example (x y : ℝ) : dist (response (max x 0)) (response (max y 0)) ≤ dist x y := by
  simpa only [NNReal.coe_one, one_mul] using response_saturating.lipschitz_clipped.dist_le_mul x y

end DomainsTest.Biology.Epidemiology.Antigenicity
