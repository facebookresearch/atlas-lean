/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeRestartedStationaryLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p b : BoolCube n → ℝ) (hp : ∀ x, 0 ≤ p x) (hb : ∀ x, 0 ≤ b x)
    (mp : (𝔼 x, p x) = 1) (mb : (𝔼 x, b x) = 1) (a : ℝ) (ha : 0 < a) (cap : a ≤ 1)
    (f g : BoolCube n → ℝ) (hf : (fun x => a*b x+(1-a)*boolConv p f x) = f)
    (hg : (fun x => a*b x+(1-a)*boolConv p g x) = g) : f = g := by
  obtain ⟨h,_,_,_,unique,_,_⟩ := cube_restarted_stationary_law p b hp mp hb mb a ha cap
  exact ((unique f).mp hf).trans ((unique g).mp hg).symm
