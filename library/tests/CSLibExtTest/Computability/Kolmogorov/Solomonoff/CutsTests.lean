/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff.Cuts

open Cslib.Solomonoff

open Cslib.Decidability Encodable

example (f : List Bool → ℝ) :
    strictCut f (Nat.pair (encode [true]) (encode ((0, 3, 1) : ℕ × ℕ × ℕ))) ↔
      -(3 : ℝ) / 2 < f [true] := by
  rw [strictCut_pair]
  norm_num

example (U : Machine Bool) : LowerSemicomputable (prior U) := prior_sigma U

example (U : Machine Bool) : LimitComputable (prior U) :=
  sigma_pi_subset_delta_succ (Or.inl (prior_sigma U))

example (f : List Bool → ℝ) (hf : UniformlyComputable f) :
    TM2Recognizable (upperCut f) :=
  upperCut_recognizable hf
