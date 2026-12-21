/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyNextTerm

open Farey

example {x y z : ℚ} (h : IsFareyNeighbor 7 x y) (h' : IsFareyNeighbor 7 y z)
    (hb : x.den = 3) (hd : y.den = 7) : z.den = 4 := by
  simpa [hb, hd] using (next_term h h').1

#print axioms next_term
