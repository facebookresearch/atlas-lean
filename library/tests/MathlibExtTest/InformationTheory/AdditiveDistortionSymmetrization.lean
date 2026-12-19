/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdditiveDistortionSymmetrization

open InformationTheory Finset Real

-- The identity channel has many zero cells; a deterministic source is also permitted.
example {X : Type*} [Fintype X] [AddCommGroup X] [DecidableEq X] := by
  let W := fun x y : X => if y=x then (1:ℝ) else 0
  let p := fun x : X => if x=0 then (1:ℝ) else 0
  have h := additive_distortion_symmetrization W (by intro x y; dsimp [W]; positivity)
    (by intro x; simp [W])
  exact h.2 p (by intro x; dsimp [p]; positivity) (by simp [p])
