/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SubcubeLeafSpectralNorm
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (f : BoolCube n → ℝ) (v : BoolCube n) (A : Finset (Fin n))
    (h : ∀ x, f x = if ∀ i ∈ A, x i = v i then 1 else 0) :
    (∑ S, |boolFourierCoeff n f S|) ≤ 1 := by
  have le := subcube_leaf_spectral_norm (R := Unit) f (fun _ => univ) (fun _ _ => 1)
    (fun _ _ _ => A) (fun _ _ _ => v) (fun _ _ _ => 1) (fun _ _ _ => by norm_num)
    (fun _ _ x => by simpa using h x)
  simpa using le.1
