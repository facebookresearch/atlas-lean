/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.GapChoices
import Mathlib.Tactic

/-!
# Choices with small and medium gaps
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

-- Two steps of the same size, starting with numbers in ten buckets of length two.
example : ∃ l ≤ 80, ∃ d, 0 < d ∧ d ≤ 2 ∧
    ∀ j ≤ 2, ∃ s ⊆ Finset.range 20, ∑ i ∈ s, i = l + d * j :=
  progression (H := 10) (D := 2) (m := 2) (by decide)
    (fun _ hx ↦ Finset.mem_range.mp hx) (by simp)

-- Gaps may exceed the initial width by one.
example {S A : Finset ℕ} (h : Cover A 0 4) (hne : Disjoint A S)
    (hs : ∀ x ∈ S, x < 20) (hc : 14 ≤ S.card) :
    ∃ l ≤ 60, Cover (A ∪ S) l 10 :=
  h.widen (H := 4) (D := 5) (d := 2) (k := 3) hne (by decide)
    (by decide) (by decide) hs hc

end MathlibExt.NumberTheory.AbundantPseudoperfect
