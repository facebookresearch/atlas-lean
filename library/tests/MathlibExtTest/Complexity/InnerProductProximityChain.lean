/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InnerProductProximityChain
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity.ParityTesting Finset
open scoped BigOperators

example (x y : Fin 3 → ZMod 2) (valid : (∑ j, x j*y j) = 1) :=
  (inner_product_proximity_chain (n := 3)).1 x y valid
