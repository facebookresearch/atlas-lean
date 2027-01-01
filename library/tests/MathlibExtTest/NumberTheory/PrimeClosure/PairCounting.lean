/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.PairCounting

open MathlibExt.NumberTheory.PrimeClosure
open MathlibExt.Combinatorics.Additive.RelativeSzemeredi
open MathlibExt.Combinatorics.Additive.DenseModel

example {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∃ δ > 0, ∀ {N : ℕ} [NeZero N], N.Coprime 2 →
    ∀ ν f g : ZMod N → ℝ, IsArithLinearFormsPseudorandom (m := 1) ν η →
    (∀ x, 0 ≤ f x ∧ f x ≤ ν x) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
    arithCutNorm 1 (f - g) ≤ δ →
    ∀ B, pairs g g B ≤ pairs f f B + ε * (N : ℝ) ^ 2 := by
  obtain ⟨η, hη, δ, hδ, h⟩ := compare_pairs he
  refine ⟨η, hη, δ, hδ, ?_⟩
  intro N _ hn ν f g hp hf hg hc B
  linarith [(abs_le.mp (h hn ν f f g g hp hf hf hg hg hc hc B)).1]
