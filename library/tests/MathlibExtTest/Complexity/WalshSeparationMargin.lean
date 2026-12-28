/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshSeparationMargin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (B : Finset (Finset (Fin n))) (f : BoolCube n → Bool) :
    let E := EuclideanSpace ℝ B
    let F := fun x : BoolCube n =>
      (WithLp.toLp 2 (fun S : B => cubeVal (f x)*cubeChi n S x) : E)
    (0:E) ∈ convexHull ℝ (Set.range F) → ∀ w : E, ‖w‖≤1 → ∀ a : ℝ,0<a →
      ∃ x,inner ℝ w (F x)<a := by
  intro E F zero w nw a pos; by_contra! all
  obtain ⟨_,_,_,_,iff⟩ := walsh_separation_margin B f
  exact (iff.mp ⟨a,pos,w,nw,all⟩) zero
