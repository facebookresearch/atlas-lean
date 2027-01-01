/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderDiagonal
import Mathlib.Tactic.LinearCombination

/-!
# Tests for diagonal sums of families of power series

The diagonal sum of the constant family `1` is the geometric series, and the one of the powers of a
series `r` is the inverse of `1 - y * r`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderDiagonal

open PowerSeries MetaMathlibExt WeakAscentProfile

example : diag X (fun _ => 1) * (1 - X) = 1 := by
  have h := diag_succ (dvd_refl X) fun _ => 1
  linear_combination h

example (r y : ℚ⟦X⟧) (hy : X ∣ y) : diag y (fun k => r ^ k) * (1 - y * r) = 1 := by
  have h := diag_succ hy fun k => r ^ k
  have h' : diag y (fun k => r ^ (k + 1)) = r * diag y fun k => r ^ k := by
    rw [← diag_mul hy]
    congr 1
    funext k
    exact pow_succ' r k
  rw [h', pow_zero] at h
  linear_combination h

example : diag X (fun k => if k = 3 then 1 else 0) = X ^ 3 := by
  rw [diag_succ dvd_rfl, diag_succ dvd_rfl, diag_succ dvd_rfl, diag_succ dvd_rfl]
  have h : diag X (fun k => if k + 1 + 1 + 1 + 1 = 3 then (1 : ℚ⟦X⟧) else 0) = 0 := by
    ext n; simp [diag]
  rw [h]
  simp [pow_succ, mul_assoc]

-- The generating function of the powers of two.
example : gf (fun n => 2 ^ n) * (1 - 2 * X) = 1 := by
  have h := gf_eq (a := fun n => 2 ^ n) (b := fun n => 2 ^ n + 2 ^ n) rfl fun n => by
    simp [pow_succ, Nat.mul_two]
  rw [gf_add] at h
  linear_combination h

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderDiagonal
