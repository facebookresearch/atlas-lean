/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Grouping

open MetaMathlibExt.ZetaTwelfthMoment Finset

-- A shift greater than the cutoff has no retained nonzero multiples.
example (f : ℤ → ℂ) {M h : ℕ} (hm : M < h) : multiples M h f = 0 := by
  apply sum_eq_zero
  intro m hmem
  obtain ⟨hmem, hdiv⟩ := mem_filter.mp hmem
  obtain ⟨hn, hM⟩ := mem_modes.mp hmem
  exact (hm.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv).trans hM)).elim
