/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FordCircleTangency
import Mathlib.Tactic.NormNum

open Farey

example : dist (fordCenter 0) (fordCenter 1) = fordRadius 0 + fordRadius 1 :=
  (ford_separation_tangency (x := 0) (y := 1) (by norm_num)).2.mpr (by decide +kernel)

#print axioms ford_separation_tangency
#print axioms ford_tangent_iff_farey
