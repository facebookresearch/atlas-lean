/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdirectQuotientNilpotencyClass

/-! # A subdirect quotient with a nontrivial third lower central subgroup -/

open MathlibExt.GroupTheory.SubdirectQuotientNilpotencyClassKourovka7Problem8Wanted

example : ∃ (n : ℕ) (Gi : Fin n → Type) (_ : ∀ i, Group (Gi i))
    (G H : Subgroup ((i : Fin n) → Gi i)) (_ : H ≤ G) (_ : (H.subgroupOf G).Normal),
    (∀ i, Function.Surjective fun h : H => h.val i) ∧
      (⊤ : Subgroup (G ⧸ H.subgroupOf G)).lowerCentralSeries 2 ≠ ⊥ := by
  obtain ⟨n, Gi, g, G, H, h, hn, -, hH, hnil, hc⟩ := subdirectQuotientClassUnbounded_holds 3
  refine ⟨n, Gi, g, G, H, h, hn, hH, fun hbot => ?_⟩
  have := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  omega
