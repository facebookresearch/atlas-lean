/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshDeletedSiteRegression
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (z : BoolCube n) (B : Finset (Finset (Fin n)))
    (proper : B≠univ) (hit : (∑ S∈B,boolFourierCoeff n f S*cubeChi n S z)=f z) :
    let P := fun (h : BoolCube n → ℝ) x => ∑ S∈B,boolFourierCoeff n h S*cubeChi n S x
    let b := (P f z-f z)/(1-(B.card:ℝ)/(2:ℝ)^n)
    P (fun x => f x+b*(if x=z then 1 else 0)) z=f z := by
  intro P b; have e := (walsh_deleted_site_regression f z B proper).2.2.1
  change _-f z=b at e
  have zero : b=0 := by simp [b,P,hit]
  exact sub_eq_zero.mp (e.trans zero)
