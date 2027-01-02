/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityConditionedBitCovariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) (e : Bool) :
    let w := fun (v : ℝ) (s : Bool) => (1+v*cubeVal s)/2
    let p := fun u v : Bool => w a u*w b v*(if cubeVal u*cubeVal v=cubeVal e then 1 else 0)
    let J := fun u v => p u v/(∑ i,∑ j,p i j)
    ¬ ∀ u v,J u v=(∑ j,J u j)*(∑ i,J i v) := by
  intro w p J
  have h := (parity_conditioned_bit_covariance (n := 0) (fun _ => 0) a b e (by simp) ha hb).2.2.2
  simpa [w,p,J,cubeChi,Fintype.sum_unique] using (mt h.mp (by simp))
