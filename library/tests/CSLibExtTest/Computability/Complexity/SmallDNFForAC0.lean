/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SmallDNFForAC0

open Cslib.Complexity.Classes Cslib.Circuits Cslib.Logic.LegacyPL.ResK

-- With no gates, depth bound one and s = n, the base of the zeroth power vanishes.
example : ∃ μ : ℝ, ∃ F : DNF, 1 ≤ μ ∧ (∀ t ∈ F, ∀ l ∈ t, l.1 < 1) ∧
    ∀ a : ℕ → Bool, F.Satisfies a ↔ a 0 = true := by
  obtain ⟨_, _, levels⟩ := exists_small_dnf_for_ac0
  obtain ⟨_, h⟩ := levels 1 le_rfl
  let C : Circuit acSignature 1 1 := Circuit.wiring acSignature id
  obtain ⟨μ, F, hm, hl, he, _⟩ := h 1 le_rfl C (by change 0 ≤ 1; decide) (fun j => Fin.elim0 j)
  exact ⟨μ, F, by simpa using hm, hl, he⟩
