/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-!
# Replacing one petal at a time

A switch starts with the high family and ends with the equally large low family. At each step
one high member is replaced by one low member, leaving the remaining members unchanged.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Between disjoint `s`-element sets `L` and `H`, there is a path of `s` replacements from `H`
to `L` with all intermediate sets of size `s` inside their union; each step removes one high
element and adds one low element outside the common remainder. -/
public theorem exists_petal_switches {V : Type*} [DecidableEq V] (s : ℕ) (L H : Finset V)
    (hL : L.card = s) (hH : H.card = s) (hd : Disjoint L H) :
    ∃ S : ℕ → Finset V, S 0 = H ∧ S s = L ∧
      (∀ i ≤ s, S i ⊆ L ∪ H ∧ (S i).card = s) ∧
      ∀ i < s, ∃ x ∈ L, ∃ y ∈ H, ∃ C : Finset V,
        x ∉ C ∧ y ∉ C ∧ S i = insert y C ∧ S (i + 1) = insert x C := by
  induction s generalizing L H with
  | zero =>
    obtain rfl := card_eq_zero.mp hL
    obtain rfl := card_eq_zero.mp hH
    exact ⟨fun _ => ∅, rfl, rfl, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨h, hh⟩ := card_pos.mp (show 0 < H.card by omega)
    let L' := L.erase l
    let H' := H.erase h
    have h'L : L'.card = s := by simp [L', card_erase_of_mem hl, hL]
    have h'H : H'.card = s := by simp [H', card_erase_of_mem hh, hH]
    obtain ⟨T, h0, hlast, hT, hswitch⟩ :=
      ih L' H' h'L h'H (hd.mono (erase_subset ..) (erase_subset ..))
    let S i := if i ≤ s then insert h (T i) else L
    have hnot : h ∉ L' ∪ H' := fun hu => (mem_union.mp hu).elim
      (fun hu => disjoint_left.mp hd (mem_erase.mp hu).2 hh) (fun hu => (notMem_erase h H) hu)
    have hnotT (i : ℕ) (hi : i ≤ s) : h ∉ T i := fun hmem => hnot ((hT i hi).1 hmem)
    refine ⟨S, by simp [S, h0, H', insert_erase hh], by simp [S], ?_, ?_⟩
    · intro i hi
      by_cases hi' : i ≤ s
      · simp only [S, ite_eq_left hi']
        have hsub : L' ∪ H' ⊆ L ∪ H := union_subset_union (erase_subset ..) (erase_subset ..)
        exact ⟨insert_subset (mem_union_right _ hh) ((hT i hi').1.trans hsub),
          by rw [card_insert_of_notMem (hnotT _ hi'), (hT i hi').2]⟩
      · simp [S, hi', hL]
    · intro i hi
      by_cases hlt : i < s
      · obtain ⟨x,hx,y,hy,C,hxC,hyC,hTi,hTi'⟩ := hswitch i hlt
        have hxL := (mem_erase.mp hx).2
        have hxne : x ≠ h := fun heq => disjoint_left.mp hd hxL (heq ▸ hh)
        refine ⟨x,hxL,y,(mem_erase.mp hy).2,insert h C, by simpa using And.intro hxne hxC,
          by simpa using And.intro (mem_erase.mp hy).1 hyC, ?_, ?_⟩
        · simp only [S, ite_eq_left hlt.le, hTi, insert_comm h y]
        · simp only [S, ite_eq_left (show i + 1 ≤ s by omega), hTi', insert_comm h x]
      · have heq : i = s := by omega
        subst i
        refine ⟨l,hl,h,hh,L',notMem_erase l L,fun hu => hnot (mem_union_left _ hu), ?_, ?_⟩
        · simp [S, hlast]
        · simp [S, L', insert_erase hl]

end MathlibExt.GraphTheory.RamseyInducedSizes
