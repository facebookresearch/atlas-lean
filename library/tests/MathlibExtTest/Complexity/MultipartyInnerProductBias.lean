/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MultipartyInnerProductBias
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open BooleanCube
example (L : Fin 4 → (Fin 4 → BoolCube 5) → Bool)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → L i x = L i y) :=
  multiparty_inner_product_bias 5 3 L h
