/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Regular
import MathlibExt.SetTheory.Cardinal.Cofinality.StationarySplit

open Cardinal Function Order Set

private abbrev OmegaOne := (succ (ℵ₀ : Cardinal.{0})).ord.ToType

-- The successor theorem supplies an entire ω₁-indexed family at the smallest infinite input.
private theorem exists_omegaOne_stationary_family : ∃ s : OmegaOne → Set OmegaOne,
    (∀ a, IsStationary (s a)) ∧ Pairwise (Disjoint on s) := by
  have hcof : Order.cof OmegaOne = succ (ℵ₀ : Cardinal.{0}) :=
    (Ordinal.cof_toType _).trans (Cardinal.isRegular_succ le_rfl).cof_ord
  have hlt : ℵ₀ < Order.cof OmegaOne := by
    rw [hcof]
    exact lt_succ _
  have hbound (c : OmegaOne) : #(Iio c) ≤ #ℕ := by
    rw [mk_nat, ← lt_succ_iff]
    simpa [OmegaOne] using Cardinal.mk_Iio_lt c (by simp [OmegaOne])
  let e (c : OmegaOne) : Iio c ↪ ℕ := ((Cardinal.le_def _ _).mp (hbound c)).some
  haveI : Nonempty OmegaOne :=
    Ordinal.nonempty_toType_iff.mpr
      (ne_of_gt (Cardinal.ord_pos.mpr
        (lt_of_lt_of_le Cardinal.aleph0_pos (le_succ _))))
  haveI : IsRegularCardinalOrder OmegaOne :=
    ⟨by rw [Ordinal.type_toType, hcof]⟩
  haveI : NoMaxOrder OmegaOne :=
    Cardinal.noMaxOrder ((le_succ ℵ₀) : ℵ₀ ≤ succ ℵ₀)
  exact exists_pairwise_disjoint_isStationary_of_Iio_embedding hlt.ne'
    (by rw [mk_nat]; exact hlt) e

-- Use ℕ as the common target of the initial-segment embeddings, and extract disjoint pieces
-- which both meet a prescribed open tail.
private theorem exists_disjoint_stationary_sets_meeting_tail (z : OmegaOne) :
    ∃ s t : Set OmegaOne, IsStationary s ∧ IsStationary t ∧ Disjoint s t ∧
      (s ∩ Ioi z).Nonempty ∧ (t ∩ Ioi z).Nonempty := by
  classical
  have hcof : Order.cof OmegaOne = succ (ℵ₀ : Cardinal.{0}) :=
    (Ordinal.cof_toType _).trans (Cardinal.isRegular_succ le_rfl).cof_ord
  let : IsRegularCardinalOrder OmegaOne :=
    ⟨by rw [Ordinal.type_toType, hcof]⟩
  let : NoMaxOrder OmegaOne := Cardinal.noMaxOrder ((le_succ ℵ₀) : ℵ₀ ≤ succ ℵ₀)
  let : Nonempty OmegaOne := ⟨z⟩
  have hbound (c : OmegaOne) : #(Iio c) ≤ #ℕ := by
    rw [mk_nat, ← lt_succ_iff]
    simpa [OmegaOne] using Cardinal.mk_Iio_lt c (by simp [OmegaOne])
  let e (c : OmegaOne) : Iio c ↪ ℕ := ((Cardinal.le_def _ _).mp (hbound c)).some
  have hlt : ℵ₀ < Order.cof OmegaOne := by
    rw [hcof]
    exact lt_succ _
  obtain ⟨s, hs, hd⟩ :=
    exists_pairwise_disjoint_isStationary_of_Iio_embedding hlt.ne'
      (by rw [mk_nat]; exact hlt) e
  obtain ⟨b, hb⟩ := exists_gt z
  exact ⟨s z, s b, hs z, hs b, hd hb.ne, hs z (isClub_Ioi z), hs b (isClub_Ioi z)⟩

-- At countable cofinality every stationary subset of ℕ is itself club.
-- In particular even two disjoint stationary subsets are impossible.
private theorem no_disjoint_stationary_sets_nat : Order.cof ℕ = ℵ₀ ∧
    ¬ ∃ s t : Set ℕ, IsStationary s ∧ IsStationary t ∧ Disjoint s t := by
  refine ⟨Order.cof_nat, ?_⟩
  rintro ⟨s, t, hs, ht, hd⟩
  have htClub : IsClub t := by
    refine ⟨?_, ht.isCofinal⟩
    intro u hut hu _ x hx
    exact hut (hx.csSup_eq hu ▸ Nat.sSup_mem hu hx.bddAbove)
  obtain ⟨x, hxs, hxt⟩ := hs htClub
  exact Set.disjoint_left.mp hd hxs hxt
