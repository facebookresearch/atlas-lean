/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.DescentStep

/-!
# Correcting minus one at a strict change requires a denominator
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {t u U : ℕ} (hU : Adequate (100 * t) U) (hu : 1 ≤ u) (ht : u < 100 * t)
    (h : modulus (height t U) (u + 1) ≠ modulus (height t U) u) :
    ∃ n, Pool t (height t U) (u + 1) n := by
  obtain ⟨s, hs, hd, _⟩ := correction hU hu ht (-1)
  obtain ⟨p, hp, _, _, hq, _⟩ := modulus_change (ht.trans_le (le_height t hU.1)) h
  rcases s.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · rw [hq, Finset.sum_empty, sub_zero, dvd_neg] at hd
    exact (hp.not_dvd_one (by exact_mod_cast hd)).elim
  · exact ⟨n, (hs n hn).1⟩
