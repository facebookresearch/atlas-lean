/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Ports

/-!
# Distinct port slots and both tilt axes
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

example (b : ℕ) (x r a c : Z) :
    (ports b ⟨x, r, .corner a c⟩).map Port.slot = [0, 1, 2] := rfl

example : tilt 2 ⟨1, (3, -2), (0, 0), -1⟩ = (0, 341) := by decide

example : tilt 2 ⟨2, (0, -5), (1, 3), 1⟩ = (-204, 0) := by decide

example (n : ℤ) (p : Port) : delta n (0, 0) p = mul (n ^ 70) (tilt n p) := rfl
