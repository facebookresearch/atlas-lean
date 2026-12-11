/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PolarizedCoalitions
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : Bool → Fin 2 → Fin 3 → Bool) := (polarized_coalitions f).2 true
example (f : Bool → Fin 2 → Fin 0 → Bool) := (polarized_coalitions f).2 false
