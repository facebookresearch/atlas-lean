/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem590RamseyOmegaOmegaHolds
import Mathlib.Tactic.NormNum

/-!
# A consequence of Chang's partition relation

Color precisely the edges crossing the first `ω` vertices blue. The blue graph is bipartite,
so the theorem must return a red clique of full order type.
-/

open Cardinal Ordinal MathlibExt.Combinatorics.ErdosProblem590Wanted

namespace MathlibExtTest.Combinatorics.ErdosProblem590RamseyOmegaOmegaHolds

private abbrev V := (ω ^ ω : Ordinal.{0}).ToType

private noncomputable def side (x : V) : Bool := decide (x.toOrd < ω)

private noncomputable def blue : SimpleGraph V where
  Adj x y := side x ≠ side y
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

example : ∃ s : Set V, blueᶜ.IsClique s ∧ typeLT s = ω ^ ω := by
  rcases ramseyOmegaOmega_holds blueᶜ blue isCompl_compl.symm with h | ⟨s, hs, hc⟩
  · exact h
  · have hle : #s ≤ 2 := by
      rw [← Cardinal.mk_bool]
      apply Cardinal.mk_le_of_injective (f := fun x : s ↦ side x.val)
      intro x y he
      apply Subtype.ext
      by_contra hne
      exact hs x.property y.property hne he
    rw [hc] at hle
    norm_num at hle

end MathlibExtTest.Combinatorics.ErdosProblem590RamseyOmegaOmegaHolds
