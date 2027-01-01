/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnboundedNoiseClock
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

open Filter
open scoped Topology

example (p : ℕ → ℝ) (nn : ∀ j,0≤p j) (sum : HasSum p 1) :
    Tendsto (fun d : ℕ => ∑' j : ℕ,p j*((1/2:ℝ)^d)^j) atTop (𝓝 (p 0)) := by
  have h := (unbounded_noise_clock (1/2) (by norm_num)).2.1 p ⟨nn,sum⟩ 0
  simpa using h
