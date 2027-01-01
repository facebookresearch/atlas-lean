/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.CyclotomicSeparation

open MathlibExt.NumberTheory.SmoothNumberGaps

-- Different tests may concern the same integer.
example (B : ℕ) :
    ∃ (n : Bool → ℕ) (K : Type) (_ : Field K) (_ : NumberField K),
      n false ≠ n true ∧ ∀ i, B < n i ∧ NoPowerMultiple K 2 (n i) := by
  obtain ⟨n, K, _, _, hn, h⟩ :=
    cyclotomic_obstructions (fun _ : Bool => 2) (by decide) B
  exact ⟨n, K, inferInstance, inferInstance, hn.ne (by decide),
    fun i => ⟨(h i).2.1, (h i).2.2.2⟩⟩
