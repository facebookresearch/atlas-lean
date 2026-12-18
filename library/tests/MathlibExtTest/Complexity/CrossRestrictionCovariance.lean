/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CrossRestrictionCovariance
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {A : Type*} [Fintype A] (u : A → ℝ) (hu : ∑ i, u i = 1) (f g : A → Bool → ℝ) :=
  cross_restriction_covariance u (fun b : Bool => if b then (1/3:ℝ) else 2/3) hu f g
