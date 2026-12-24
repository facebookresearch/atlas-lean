/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExactMajoritySpectrum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (S : Finset (Fin 8)) (hs : S.card=3) :=
  (majority_coeff_with_distinguished_voter 4 S).2 (by rw [hs]; decide)
