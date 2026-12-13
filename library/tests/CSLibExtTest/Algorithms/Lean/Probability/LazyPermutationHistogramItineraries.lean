/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.LazyPermutationHistogramItineraries
public meta import CSLibExt.Algorithms.Lean.Probability.LazyPermutationHistogramItineraries

import Mathlib.Tactic
open LazyRoute
#guard hist (Equiv.swap (0:Fin 2) 1) (1/3) (fun j => if j=0 then 1 else 0) 1 1 == 1/3
-- The initial histogram ties sites 1 and 2; their one-step predecessor masses distinguish them.
private def route : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
private def start (i : Fin 3) : ℚ := if i=0 then 1 else 0
example (g : Equiv.Perm (Fin 3)) (h : ∀ n≤2,hist route (1/3) start n=hist g (1/3) start n) :
    g=route := by
  have sep : ∀ x y : Fin 3,(∀ j≤1,start ((route^[j]) x)=start ((route^[j]) y)) → x=y := by
    intro x y same; have a := same 0 (by decide); have b := same 1 (by decide)
    revert a b; decide +revert
  have nz : hist route (1/3) start 1 0≠start 0 := by
    norm_num [hist,start,route,Equiv.swap_apply_def]
  exact ((snapshots route (1/3) (by norm_num) start ⟨0,nz⟩ 1).2.mpr sep) g h
