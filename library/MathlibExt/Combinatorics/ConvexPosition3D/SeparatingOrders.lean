/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Antichain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.Order.Dilworth

/-!
# Antichains in a finite family of orders

Dilworth chain covers assign a tuple of chain labels to every point. If some order separates
each pair by incomparability, no two points have the same tuple.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open MathlibExt.Combinatorics.Order.DilworthWanted

/-- **Antichain bound for separating orders.** Let $m$ partial orders on a finite set $A$ make
each pair of distinct elements incomparable in at least one order. If $|A|>k^m$, an antichain
in at least one of these orders has more than $k$ elements. -/
public theorem exists_large_antichain_of_separating_orders {A I : Type*} [Fintype A] [Fintype I]
    (o : I → PartialOrder A) (k : ℕ) (hcard : k ^ Fintype.card I < Fintype.card A)
    (hsep : ∀ x y : A, x ≠ y → ∃ i, ¬ (o i).le x y ∧ ¬ (o i).le y x) :
    ∃ i, ∃ S : Finset A, IsAntichain (o i).le (S : Set A) ∧ k < S.card := by
  classical
  by_contra! h
  have cover (i : I) : ∃ C : Finset (Finset A), @IsChainCoverFin A (o i) C ∧ C.card ≤ k := by
    obtain ⟨B, hB, hwidth⟩ := @exists_isAntichain_card_eq_maxAntichainSize A _ (o i)
    obtain ⟨C, hC, hmin⟩ := @exists_isChainCoverFin_card_eq_minChainCoverSize A _ (o i)
    refine ⟨C, hC, ?_⟩
    rw [hmin, ← @dilworth_decomposition A _ (o i), ← hwidth]
    exact h i B hB
  choose C hC hsize using cover
  have label (i : I) (x : A) : ∃ t : C i, x ∈ t.val := by
    obtain ⟨t, hmem, hx⟩ := (hC i).2 x
    exact ⟨⟨t, hmem⟩, hx⟩
  choose index hindex using label
  let emb (i : I) : C i ↪ Fin k := (Fintype.equivFin (C i)).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hsize i))
  let code (x : A) (i : I) := emb i (index i x)
  have hinj : Function.Injective code := by
    intro x y heq
    by_contra hne
    obtain ⟨i, hxy, hyx⟩ := hsep x y hne
    have he : index i x = index i y := (emb i).injective (congrFun heq i)
    have hmem : x ∈ (index i y).val := he ▸ hindex i x
    exact (hC i).1 _ (index i y).property hmem (hindex i y) hne |>.elim hxy hyx
  exact hcard.not_ge (by simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hinj)

end MathlibExt.Combinatorics.ConvexPosition3D
