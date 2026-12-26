/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.PrescribedFirst

/-!
# The start and upper cutoff survive completion
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {t : ℕ} (ht : 10000 ≤ t) :
    ∃ s : Finset ℕ, t ∈ s ∧ (∀ n ∈ s, t ≤ n ∧ n ≤ height t (100 * t + 1)) ∧
      ∑ n ∈ s, (1 : ℚ) / n = 1 :=
  from_adequate ht (adequate_initial _)

open Filter

example : ∀ᶠ t : ℕ in atTop, ∃ s : Finset ℕ, t ∈ s ∧
    (∀ n ∈ s, t ≤ n) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1 := by
  filter_upwards [prescribed_first] with t ht
  obtain ⟨s, hs, hh, he⟩ := ht
  exact ⟨s, hs, fun n hn => (hh n hn).1, he⟩
