/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WideGateSearchProtocol
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {V G : Type*} (root : G) (label : G → V) (isAnd : ℕ → G → Bool)
    (child : ℕ → G → Fin 4 → G) :=
  wide_gate_search_protocol 4 2 3 (by decide) (by decide) root label isAnd child
