/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PausedParitySpeedInterlacing
import Mathlib.Tactic

-- Enumerate paused/paused, exactly one paused and active/active pairs
-- with their actual stationary memory weights. Each detector uses its
-- own degree-zero to degree-one change as its scale.
example :
    let raw := fun (r u s : ℚ) (n : ℕ) => u*(s+(1-s)*u)+
      2*u*(1-s)*(1-u)*r^n+(1-u)*(s+(1-s)*(1-u))*(r^n)^2
    let drop := fun (r u s : ℚ) (n : ℕ) =>
      (raw r u s n-raw r u s (n+1))/(raw r u s 0-raw r u s 1)
    let slow := drop (1/2) (113/121) (8/113); let fast := drop (2/3) (34/61) (27/34)
    slow 1=fast 1 ∧ slow 2=fast 2 ∧ slow 3<fast 3 := by norm_num
