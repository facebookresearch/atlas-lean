/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedExtremeModePairInverse
import Mathlib.Tactic

open InformationTheory

-- A higher cut that strictly increases both cumulative masses while keeping them below one
-- cannot preserve the explicit one-cut twins.
example {q Q : ℝ} (hq : 2/5<q) (hQ : 3/5<Q) (uq : q<1) (uQ : Q<1) :
    let read := fun x z : ℝ =>
      let lo := x^2; let hi := 1-(1-x)^2; let w := (1+z)/2
      (w*hi+(1-w)*lo,w*hi^2+(1-w)*lo^2)
    read q (5/12) ≠ read Q (-(5/12)) := by
  have h := @shared_extreme_mode_pair_inverse (2/5) q (3/5) Q (5/12) (-(5/12))
    (by norm_num) hq uq (by norm_num) hQ uQ (by norm_num) (by norm_num)
  dsimp only; intro eq
  have bad := (h.1.mp ⟨h.2,eq⟩).1
  norm_num at bad
