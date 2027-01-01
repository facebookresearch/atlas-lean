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
# Consequences of the partition relations on `ω ^ ω`

Color precisely the edges crossing the first `ω` vertices blue. The blue graph is bipartite,
so the theorem must return a red clique of full order type.

Color precisely the edges between different classes of a partition into `k` classes blue. The
blue graph has no clique of `k + 1` vertices, so one class contains a set of full order type.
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

private def cross {k : ℕ} (c : V → Fin k) : SimpleGraph V where
  Adj x y := c x ≠ c y
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

example {k : ℕ} (c : V → Fin k) :
    ∃ s : Set V, (∀ x ∈ s, ∀ y ∈ s, c x = c y) ∧ typeLT s = ω ^ ω := by
  rcases ramseyFiniteCardinal_holds (k + 1) (cross c)ᶜ (cross c) isCompl_compl.symm with
    ⟨s, hs, ht⟩ | ⟨s, hs, hc⟩
  · refine ⟨s, fun x hx y hy ↦ ?_, ht⟩
    by_contra hne
    exact (hs hx hy fun h ↦ hne (congrArg c h)).2 hne
  · have hle : #s ≤ k := by
      rw [← Cardinal.mk_fin]
      apply Cardinal.mk_le_of_injective (f := fun x : s ↦ c x.val)
      intro x y he
      apply Subtype.ext
      by_contra hne
      exact hs x.property y.property hne he
    rw [hc, Nat.cast_le] at hle
    exact absurd hle (Nat.not_succ_le_self k)

end MathlibExtTest.Combinatorics.ErdosProblem590RamseyOmegaOmegaHolds
