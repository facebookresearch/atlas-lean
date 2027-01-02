/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Padic

open MathlibExt.GroupTheory.LinearGroupFreePair Polynomial

example : CompactSubfields (PadicAlgCl 2) := compact_padic 2

example (s : Multiset ℚ_[2]) (h : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ‖((s.map (fun z ↦ X - C z)).prod).coeff 1‖ ≤ 1 :=
  coeff_norm_le _ h 1

example (q : ℚ) (h : ¬ IsIntegral ℤ q) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ σ : ℚ →+* PadicAlgCl p, 1 < ‖σ q‖ :=
  padic_embedding (IsIntegral.of_finite ℚ q).isAlgebraic h
