/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureGridIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (u z v : ℝ) (vu : 0 < v) (w t : ℝ) (pos : w ≠ 0)
    (samples : ∀ j : ℕ, j < 2 → w*exp (-((j:ℝ)-u)^2/(2*v)) = t*exp (-((j:ℝ)-z)^2/(2*v))) :
    u = z := by
  classical
  have eq := (gaussian_mixture_grid_identification (m := 0) (fun _ => 0)
    (fun i => Fin.elim0 i) 0 1 v one_ne_zero vu 0 0).2 {u} {z} (fun _ => w) (fun _ => t)
      1 (by simp) (by simp) (by simpa using samples) u
  by_contra ne; simp [ne,pos] at eq
