/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedVolumeSignRounding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (A : Finset (BoolCube n)) (x y : BoolCube n)
    (inside : x∈A) (outside : y∉A) (better : f x<f y) :
    let J := fun (B : Finset (BoolCube n)) => 𝔼 z,(f z-(if z∈B then 1 else -1))^2
    ¬ ∀ B : Finset (BoolCube n),B.card=A.card → J A ≤ J B := by
  intro J h; have hk : A.card ≤ 2^n := by simpa using A.card_le_univ
  have e := (fixed_volume_sign_rounding f A.card hk).2.2 A rfl
  exact better.not_ge (e.mp ⟨rfl,h⟩ x inside y outside)
