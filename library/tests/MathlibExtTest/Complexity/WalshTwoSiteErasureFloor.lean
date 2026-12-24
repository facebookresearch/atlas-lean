/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshTwoSiteErasureFloor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (B : Finset (Finset (Fin n))) (non : B.Nonempty) (x y : BoolCube n) (ne : x≠y) :
    let A := B.filter (fun S => cubeChi n S x=cubeChi n S y)
    let H := B.filter (fun S => cubeChi n S x≠cubeChi n S y)
    (2:ℝ)^n=2*(max A.card H.card:ℝ) → ∃ c : Finset (Fin n) → ℝ,0<(∑ S∈B,(c S)^2) ∧
      (∑ z∈(univ.erase x).erase y,(∑ S∈B,c S*cubeChi n S z)^2)=0 := by
  intro A H eq; obtain ⟨_,_,c,nc,_,keep⟩ := walsh_two_site_erasure_floor B non x y ne
  change _=((2:ℝ)^n-2*(max A.card H.card:ℝ))*_ at keep
  exact ⟨c,nc,by simpa only [eq,sub_self,zero_mul] using keep⟩
