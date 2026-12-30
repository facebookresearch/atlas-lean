/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DihedralFrobeniusClassesOfTypeTwoTwo

open MetaMathlibExt NumberField

example {K : Type*} [Field K] [NumberField K] (w : K) (W : w ^ 2 = -1) (r s : K ≃ₐ[ℚ] K)
    (R : r w = w) (S : s w = -w) : ¬IsConj (r^2) (r*s) :=
  (the_half_turn_and_odd_reflections_are_not_galois_conjugate w W r s R S).1
