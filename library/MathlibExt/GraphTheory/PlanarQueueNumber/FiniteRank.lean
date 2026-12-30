/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic

/-! # Ranking a finite family of keys by natural numbers -/

namespace PlanarQueueNumber

/-- **Rank by a finite key.** The number of vertices with strictly smaller key. -/
@[expose] public noncomputable def rankBy {V L : Type*} [Fintype V] [LinearOrder L] (key : V → L)
    (v : V) : ℕ := by classical exact (Finset.univ.filter (fun w => key w < key v)).card

/-- **Comparison of ranks.** Natural-number ranks preserve and reflect strict comparisons of the
original keys. -/
public theorem rankBy_lt_iff {V L : Type*} [Fintype V] [LinearOrder L] {key : V → L} {x y : V} :
    rankBy key x < rankBy key y ↔ key x < key y := by
  classical
  have lt {a b : V} (h : key a < key b) : rankBy key a < rankBy key b := by
    apply Finset.card_lt_card
    apply lt_of_le_of_ne
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz).2).trans h⟩
    · intro eq
      have ha : a ∈ Finset.univ.filter (fun w => key w < key b) := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h⟩
      have hn := Finset.mem_filter.mp (eq ▸ ha)
      exact (lt_irrefl _ hn.2)
  refine ⟨fun h => ?_,lt⟩
  rcases lt_trichotomy (key x) (key y) with hh | hh | hh
  · exact hh
  · exact (h.ne (by simp only [rankBy,hh])).elim
  · exact ((lt hh).not_gt h).elim

/-- **Injectivity of ranks.** An injective key gives injective natural-number ranks on a finite
vertex type. -/
public theorem rankBy_injective {V L : Type*} [Fintype V] [LinearOrder L] {key : V → L}
    (hi : Function.Injective key) : Function.Injective (rankBy key) := by
  intro x y h
  apply hi
  apply le_antisymm
  · exact le_of_not_gt (fun hg => (rankBy_lt_iff.mpr hg).ne h.symm)
  · exact le_of_not_gt (fun hg => (rankBy_lt_iff.mpr hg).ne h)

end PlanarQueueNumber
