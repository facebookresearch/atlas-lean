/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.RichSupports

/-!
# Retaining a prescribed number of hits in a single rich set
-/

open MathlibExt.NumberTheory.SquarefullSums

open Filter Finset

open Classical in
example {p : ℕ} (k : ℕ) (S : Set ℕ) (hS : Rich S) (hs : ∀ q ∈ S, Split p q) :
    ∀ᶠ T in atTop, ∃ F : Finset (Finset ℕ), splitMass p T / 2 ≤ ∑ U ∈ F, weight U ∧
      ∀ U ∈ F, k ≤ #{q ∈ U | q ∈ S} := by
  classical
  filter_upwards [retained_supports (p := p) k {S}
    (by simpa using And.intro hS hs)] with T hT
  obtain ⟨F, hF, h⟩ := hT
  exact ⟨F, hF, fun U hu => (h U hu).2.2 S (mem_singleton_self _)⟩
