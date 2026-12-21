/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomWalshBandApproximation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty) (hM : F.card < 2^n)
    (t : ℝ) (ht : 0 < t)
    (small : 2*(2:ℝ)^n * Real.exp (-t^2/(2*((2:ℝ)^n/F.card-1))) < 1) :
    ∃ z : BoolCube n → Bool, ∀ x, |((2:ℝ)^n/F.card) *
      (∑ S ∈ F, boolFourierCoeff n (fun y => cubeVal (z y)) S * cubeChi n S x) - cubeVal (z x)| < t := by
  classical
  by_contra! all
  have h := random_walsh_band_approximation F hF hM t ht
  simp only [all,ite_true,Fintype.expect_const] at h
  exact small.not_ge h
