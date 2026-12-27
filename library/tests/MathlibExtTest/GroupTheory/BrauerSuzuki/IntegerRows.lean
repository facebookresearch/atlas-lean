/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BrauerSuzuki.IntegerRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin

-- The triples meet in two places with opposite relative signs. The matrix satisfies
-- the integral equations, but no three rational vectors can realize the moments.
private def x : Fin 5 → ℤ := ![0, 1, 1, 1, 0]
private def p : Fin 5 → ℤ := ![0, 1, -1, 0, 1]
private def M : Fin 5 → Fin 5 → ℤ :=
  ![![0, 1, 1, 1, 0], ![1, -1, 0, 0, 0], ![1, 0, 1, 0, 0],
    ![1, 0, 0, 0, -1], ![0, 0, 0, -1, 0]]

example (d s w : Fin 5 → ℚ)
    (hint : ∀ i, ∃ a b : ℤ, d i = (a : ℚ) ∧ s i = (b : ℚ))
    (hds : ∀ i, i ≠ 0 → d i ≠ s i) (hdw : ∀ i, d i * w i = s i ^ 2)
    (hdist : ∀ i j, x i ≠ 0 → x j ≠ 0 → i ≠ j → s i / d i ≠ s j / d j)
    (hunit : d 0 = 1 ∧ s 0 = 1 ∧ w 0 = 1)
    (hxd : ∑ i, (x i : ℚ) * d i = 2) (hxs : ∑ i, (x i : ℚ) * s i = -2)
    (hxw : ∑ i, (x i : ℚ) * w i = 2)
    (hpd : ∑ i, (p i : ℚ) * d i = -1) (hps : ∑ i, (p i : ℚ) * s i = -1)
    (hpw : ∑ i, (p i : ℚ) * w i = -1)
    (hmd : ∀ i, ∑ j, (M i j : ℚ) * d j = 2 * d i)
    (hms : ∀ i, ∑ j, (M i j : ℚ) * s j = -2 * s i)
    (hmw : ∀ i, ∑ j, (M i j : ℚ) * w j = 2 * w i) : False := by
  refine BrauerSuzuki.no_signed_matrix 0 x p M d s w rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hint hds hdw hdist hunit hxd hxs hxw hpd hps hpw hmd hms hmw
  all_goals decide
