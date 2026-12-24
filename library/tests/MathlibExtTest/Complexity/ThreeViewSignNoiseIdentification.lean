/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeViewSignNoiseIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open BooleanCube

example (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) :
    let K := fun (r : ℝ) (h x : Bool) => (1+r*cubeVal h*cubeVal x)/2
    let P := fun (r s t : ℝ) (x y z : Bool) => (∑ h : Bool,K r h x*K s h y*K t h z)/2
    P (-a) (-b) (-c)=P a b c := by
  exact ((three_view_sign_noise_identification a b c ha hb hc na nb nc).2.2.2 _ _ _).mpr
    (Or.inr ⟨rfl,rfl,rfl⟩)
