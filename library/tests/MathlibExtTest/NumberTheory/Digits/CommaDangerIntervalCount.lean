/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaDangerIntervalCount

open MetaMathlibExt Relation

open Classical in
example (m : ℕ) (hm : 3 ≤ m) :
    ((Finset.Ico (2 ^ m - 2 ^ 2) (2 ^ m)).filter fun v =>
      ∀ t, ReflTransGen (IsCommaSucc 2) v t → t < 2 ^ m).card = 0 := by
  have h := commaDangerInterval_card_not_reach 2 m (by decide) hm
  rw [show ((Finset.Icc 1 2 ×ˢ Finset.range 3).filter fun p =>
    p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ 2).card = 1 by decide] at h
  omega

open Classical in
example (m : ℕ) (hm : 3 ≤ m) :
    ((Finset.Ico (3 ^ m - 3 ^ 2) (3 ^ m)).filter fun v =>
      ∀ t, ReflTransGen (IsCommaSucc 3) v t → t < 3 ^ m).card = 1 := by
  have h := commaDangerInterval_card_not_reach 3 m (by decide) hm
  rw [show ((Finset.Icc 1 3 ×ˢ Finset.range 4).filter fun p =>
    p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ 3).card = 2 by decide] at h
  omega

-- The three differences for base nine are T(9) − T(8), T(5) − T(3), and T(4) − T(1).
open Classical in
example (m : ℕ) (hm : 3 ≤ m) :
    ((Finset.Ico (9 ^ m - 9 ^ 2) (9 ^ m)).filter fun v =>
      ∀ t, ReflTransGen (IsCommaSucc 9) v t → t < 9 ^ m).card =
    ((Finset.Ico (8 ^ m - 8 ^ 2) (8 ^ m)).filter fun v =>
      ∀ t, ReflTransGen (IsCommaSucc 8) v t → t < 8 ^ m).card + 3 := by
  have h9 := commaDangerInterval_card_not_reach 9 m (by decide) hm
  have h8 := commaDangerInterval_card_not_reach 8 m (by decide) hm
  rw [show ((Finset.Icc 1 9 ×ˢ Finset.range 10).filter fun p =>
    p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ 9).card = 12 by decide] at h9
  rw [show ((Finset.Icc 1 8 ×ˢ Finset.range 9).filter fun p =>
    p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ 8).card = 9 by decide] at h8
  omega
