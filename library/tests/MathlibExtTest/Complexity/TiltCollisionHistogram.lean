/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TiltCollisionHistogram
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b : Fin 3 → ℕ) (ha : 0 < a 0) (hb : 0 < b 0)
    (same : ∀ x∈Set.Ioo (0:ℝ) 1,
      (∑ i,(a i:ℝ)*(x^i.val/(∑ k,(a k:ℝ)*x^k.val))^2)=
        ∑ i,(b i:ℝ)*(x^i.val/(∑ k,(b k:ℝ)*x^k.val))^2) : a 2=b 2 := by
  exact congrFun ((tilt_collision_histogram 2 a b ha hb).mp same) 2

example (x : ℝ) (hx : 0 < x) :
    ((x/(x+x^2))^2+(x^2/(x+x^2))^2)=(1/(1+x))^2+(x/(1+x))^2 := by
  field_simp [show x+x^2≠0 by positivity,show 1+x≠0 by positivity]
