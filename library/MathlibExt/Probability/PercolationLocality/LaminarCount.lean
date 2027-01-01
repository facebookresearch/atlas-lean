/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! # Counting nested or disjoint nontrivial sets on a finite ground set -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

private theorem erase_faithful {α : Type*} [DecidableEq α] (X : Finset (Finset α)) {a b : α}
    (hab : a ≠ b) (h : ∀ S ∈ X, a ∈ S ↔ b ∈ S) :
    Set.InjOn (fun S : Finset α => S.erase b) (X : Set (Finset α)) := by
  intro S hs T ht he
  have heq (z : α) (hz : z ≠ b) : z ∈ S ↔ z ∈ T := by
    have hh := Finset.ext_iff.mp he z
    exact ⟨fun h => (Finset.mem_erase.mp (hh.mp (Finset.mem_erase.mpr ⟨hz, h⟩))).2,
      fun h => (Finset.mem_erase.mp (hh.mpr (Finset.mem_erase.mpr ⟨hz, h⟩))).2⟩
  ext z
  by_cases hz : z = b
  · subst z; exact (h S hs).symm.trans ((heq a hab).trans (h T ht))
  · exact heq z hz

/-- **Laminar family count.** A collection of distinct subsets of a nonempty finite set $T$, each
of size at least two, has strictly fewer members than the ground set if any two members are
nested or disjoint.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem laminar_card_lt {α : Type*} (T : Finset α) (X : Finset (Finset α)) (hne : T.Nonempty)
    (hsub : ∀ S ∈ X, S ⊆ T) (hbig : ∀ S ∈ X, 1 < S.card)
    (hl : ∀ S ∈ X, ∀ U ∈ X, S ⊆ U ∨ U ⊆ S ∨ Disjoint S U) : X.card < T.card := by
  classical
  induction T using Finset.strongInductionOn generalizing X with
  | _ T ih =>
    rcases X.eq_empty_or_nonempty with rfl | hx
    · simpa only [Finset.card_empty] using Finset.card_pos.mpr hne
    obtain ⟨S,hs,hmin⟩ := X.exists_min_image Finset.card hx
    obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (hbig S hs)
    let X' := X.erase S
    have tr {U : Finset α} (hU : U ∈ X') : S ⊂ U ∨ Disjoint S U := by
      obtain ⟨hne', hu⟩ := Finset.mem_erase.mp hU
      obtain hp | hp | hp := hl S hs U hu
      · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hp, Ne.symm hne'⟩)
      · exact (hne' (Finset.eq_of_subset_of_card_le hp (hmin U hu))).elim
      · exact Or.inr hp
    have pin (U : Finset α) (hU : U ∈ X') : a ∈ U ↔ b ∈ U := by
      rcases tr hU with h | h
      · exact iff_of_true (h.le ha) (h.le hb)
      · exact iff_of_false (Finset.disjoint_left.mp h ha) (Finset.disjoint_left.mp h hb)
    let f (U : Finset α) := U.erase b
    have hlt : T.erase b ⊂ T := Finset.erase_ssubset (hsub S hs hb)
    have bound := ih (T.erase b) hlt (X'.image f) ⟨a, Finset.mem_erase.mpr ⟨hab, hsub S hs ha⟩⟩
    have hs' : ∀ U ∈ X'.image f, U ⊆ T.erase b := by
      intro _ hh; obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.erase_subset_erase b (hsub U (Finset.mem_of_mem_erase hu))
    have hb' : ∀ U ∈ X'.image f, 1 < U.card := by
      intro _ hh; obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hh
      rcases tr hu with h | h
      · have H := Finset.card_lt_card h
        have hu' := Finset.card_erase_add_one (h.le hb)
        dsimp [f]; have hcard := hbig S hs; omega
      · dsimp [f]; rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp h hb)]
        exact hbig U (Finset.mem_of_mem_erase hu)
    have hl' : ∀ U ∈ X'.image f, ∀ V ∈ X'.image f, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V := by
      intro _ hU _ hV
      obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨V, hv, rfl⟩ := Finset.mem_image.mp hV
      rcases hl U (Finset.mem_of_mem_erase hu) V (Finset.mem_of_mem_erase hv) with h | h | h
      · exact Or.inl (Finset.erase_subset_erase b h)
      · exact Or.inr (Or.inl (Finset.erase_subset_erase b h))
      · exact Or.inr (Or.inr (h.mono (Finset.erase_subset ..) (Finset.erase_subset ..)))
    have h := bound hs' hb' hl'
    rw [Finset.card_image_of_injOn (erase_faithful X' hab pin)] at h
    have hc₁ := Finset.card_erase_add_one hs
    have hc₂ := Finset.card_erase_add_one (hsub S hs hb)
    dsimp only [X'] at h; omega

end MathlibExt.Probability.PercolationLocality
