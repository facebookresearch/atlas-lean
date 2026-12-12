/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricStrictOrderInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset

example (v : Fin 3 → ℝ) (pv : ∀ i,0<v i) :
    let p : Fin 3 → ℝ := ![1,2,4]; let W := fun (r : Fin 3 → ℝ) i j => r i*(r j)^2/(1+r i+r j)
    let Z := fun r => ∑ i,∑ j∈univ.erase i,W r i j
    (∀ i j,i≠j → W p i j/Z p=W v i j/Z v) → v=![1,2,4] := by
  intro p W Z data
  rcases (geometric_strict_order_inverse p v (by intro i; fin_cases i <;> norm_num [p]) pv).2.mp data with eq|⟨flat,_⟩
  · exact eq.symm
  · have bad := flat 0 1; norm_num [p] at bad
