/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.LargeBoxes

open Finset Real MathlibExt.NumberTheory.PrimeClosure

example (r : ℚ) {N : ℕ} (hn : 0 < N) {Y P M X : ℝ} (hx : 1 ≤ X)
    (hp : X ≤ P) (hm : X ≤ M) (hq : X ≤ r.den) (hu : r.den * X ≤ N)
    (hb : P * M ≤ 2 * N) {S T : Finset ℕ} (hs : Side Y P S) (ht : Side Y M T) :
    ‖pairSum (S ×ˢ T) (r : ℝ)‖ ≤ 8 * log (2 * N) * N / √X :=
  box_large hn (by simp) hx hp hm hq hu hb hs ht
