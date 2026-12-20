/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MeanSquareInnerProductRank
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open BooleanCube
example (n : ℕ) := mean_square_inner_product_rank n (⊥ : Submodule ℝ (EuclideanSpace ℝ (BoolCube n)))
