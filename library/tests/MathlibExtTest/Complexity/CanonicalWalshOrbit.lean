/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CanonicalWalshOrbit
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := canonical_walsh_orbit (n := 2) (⊤ : Subgroup (Equiv.Perm (BoolCube 2)))
