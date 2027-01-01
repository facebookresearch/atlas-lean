/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Regular
public import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystem

import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# The Δ-system lemma for infinite families of finite sets

At an uncountable regular cardinal, every sufficiently large family of finite sets
contains a Δ-system of exactly that cardinality. The proof first treats sets of one
fixed size by induction, using a maximal disjoint subfamily when no point occurs in
enough members, and then applies the infinite pigeonhole principle to the sizes.

## References

* J. D. Monk, *Notes on Set Theory* (July 22, 2024), Theorem 21.29 and Proposition 21.30.
-/

@[expose] public section

open Cardinal Set

namespace MathlibExt.SetTheory.DeltaSystemWanted

universe u

private theorem exists_disjoint_subfamily {α : Type u} {κ : Cardinal.{u}}
    (hreg : κ.IsRegular) (A : Set (Set α)) (hfin : ∀ s ∈ A, s.Finite)
    (hne : ∀ s ∈ A, s.Nonempty) (hsize : κ ≤ #A)
    (hpoint : ∀ x : α, #{s ∈ A | x ∈ s} < κ) :
    ∃ B ⊆ A, #B = κ ∧ B.Pairwise Disjoint := by
  classical
  obtain ⟨D, hmax⟩ := zorn_subset {D : Set (Set α) | D ⊆ A ∧ D.Pairwise Disjoint}
    (by
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
      · rintro s ⟨d, hd, hs⟩
        exact (hc hd).1 hs
      · exact (pairwise_sUnion hchain.directedOn).2 fun d hd => (hc hd).2)
  obtain ⟨hDA, hdisj⟩ := hmax.prop
  have hlarge : κ ≤ #D := by
    by_contra hsmall
    have hDsmall : #D < κ := lt_of_not_ge hsmall
    let U : Set α := ⋃ s ∈ D, s
    have hU : #U < κ :=
      (card_biUnion_lt_iff_forall_of_isRegular hreg hDsmall).2 fun s hs => by
        have : Finite s := (hfin s (hDA hs)).to_subtype
        exact mk_lt_aleph0.trans_le hreg.aleph0_le
    have hmeet : ∀ s ∈ A, ∃ x ∈ U, x ∈ s := by
      intro s hs
      by_contra hno
      have hd : ∀ t ∈ D, Disjoint s t := by
        intro t ht
        exact disjoint_left.2 fun x hxs hxt =>
          hno ⟨x, mem_iUnion₂.2 ⟨t, ht, hxt⟩, hxs⟩
      have hins : insert s D ⊆ A ∧ (insert s D).Pairwise Disjoint :=
        ⟨insert_subset hs hDA, hdisj.insert_of_symm fun t ht _ => hd t ht⟩
      have heq : insert s D = D := (hmax.eq_of_subset hins (subset_insert s D)).symm
      obtain ⟨x, hx⟩ := hne s hs
      exact hno ⟨x, mem_iUnion₂.2 ⟨s, heq ▸ mem_insert s D, hx⟩, hx⟩
    have hcover : A ⊆ ⋃ x ∈ U, {s ∈ A | x ∈ s} := by
      intro s hs
      obtain ⟨x, hxU, hxs⟩ := hmeet s hs
      exact mem_iUnion₂.2 ⟨x, hxU, hs, hxs⟩
    exact (not_lt_of_ge hsize) <|
      (mk_le_mk_of_subset hcover).trans_lt
        ((card_biUnion_lt_iff_forall_of_isRegular hreg hU).2 fun x _ => hpoint x)
  obtain ⟨B, hBD, hB⟩ := le_mk_iff_exists_subset.1 hlarge
  exact ⟨B, hBD.trans hDA, hB, hdisj.mono hBD⟩

private theorem exists_deltaSystem_of_ncard {α : Type u} {κ : Cardinal.{u}}
    (hreg : κ.IsRegular) (n : ℕ) (A : Set (Set α)) (hfin : ∀ s ∈ A, s.Finite)
    (hn : ∀ s ∈ A, s.ncard = n) (hsize : κ ≤ #A) :
    ∃ B ⊆ A, #B = κ ∧ ∃ r : Set α, MetaMathlibExt.IsDeltaSystem B r := by
  classical
  induction n generalizing A with
  | zero =>
    have hsub : A ⊆ {∅} := fun s hs =>
      mem_singleton_iff.2 ((ncard_eq_zero (hfin s hs)).1 (hn s hs))
    have hsmall : #A ≤ 1 := by simpa using mk_le_mk_of_subset hsub
    exact ((hreg.nat_lt 1).not_ge (hsize.trans hsmall)).elim
  | succ n ih =>
    by_cases hp : ∃ x : α, κ ≤ #{s ∈ A | x ∈ s}
    · obtain ⟨x, hx⟩ := hp
      let C : Set (Set α) := {s ∈ A | x ∈ s}
      have hinj : InjOn (fun s : Set α => s \ {x}) C := by
        intro s hs t ht hst
        simpa only [insert_sdiff_singleton, insert_eq_of_mem hs.2,
          insert_eq_of_mem ht.2] using congrArg (insert x) hst
      have hfin' : ∀ t ∈ (fun s : Set α => s \ {x}) '' C, t.Finite := by
        rintro _ ⟨s, hs, rfl⟩
        exact (hfin s hs.1).sdiff
      have hn' : ∀ t ∈ (fun s : Set α => s \ {x}) '' C, t.ncard = n := by
        rintro _ ⟨s, hs, rfl⟩
        exact Nat.add_right_cancel <|
          (ncard_sdiff_singleton_add_one hs.2 (hfin s hs.1)).trans (hn s hs.1)
      have hsize' : κ ≤ #((fun s : Set α => s \ {x}) '' C) := by
        rwa [mk_image_eq_of_injOn _ _ hinj]
      obtain ⟨B, hBC, hB, r, hr⟩ := ih _ hfin' hn' hsize'
      refine ⟨(insert x) '' B, ?_, ?_, insert x r, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hBC ht
        simpa only [insert_sdiff_singleton, insert_eq_of_mem hs.2] using hs.1
      · rw [mk_image_eq_of_injOn _ _ ?_, hB]
        intro s hs t ht hst
        have hsx : x ∉ s := by
          obtain ⟨s', _, rfl⟩ := hBC hs
          simp
        have htx : x ∉ t := by
          obtain ⟨t', _, rfl⟩ := hBC ht
          simp
        simpa [hsx, htx] using
          congrArg (fun s : Set α => s \ {x}) hst
      · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
        rw [← insert_inter_distrib, hr hs ht (fun h => hst (congrArg (insert x) h))]
    · have hpoint : ∀ x : α, #{s ∈ A | x ∈ s} < κ :=
        fun x => lt_of_not_ge (fun hx => hp ⟨x, hx⟩)
      have hne : ∀ s ∈ A, s.Nonempty := by
        intro s hs
        exact (ncard_pos (hfin s hs)).1 (by rw [hn s hs]; exact Nat.succ_pos n)
      obtain ⟨B, hBA, hB, hdisj⟩ := exists_disjoint_subfamily hreg A hfin hne hsize hpoint
      exact ⟨B, hBA, hB, ∅, fun s hs t ht hst =>
        disjoint_iff_inter_eq_empty.1 (hdisj hs ht hst)⟩

/-- At an uncountable regular cardinal `κ`, every family of at least `κ` finite sets
contains a Δ-system of size exactly `κ`. In particular, taking `κ = ℵ₁` gives an
uncountable Δ-system inside any uncountable family of finite sets. -/
public theorem exists_deltaSystem_of_isRegular {α : Type u} {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hreg : κ.IsRegular) (A : Set (Set α))
    (hfin : ∀ s ∈ A, s.Finite) (hsize : κ ≤ #A) :
    ∃ B ⊆ A, #B = κ ∧ ∃ r : Set α, MetaMathlibExt.IsDeltaSystem B r
    := by
  obtain ⟨n, C, hCA, hC, hn⟩ := infinite_pigeonhole_set
    (fun s : A => (ULift.up s.val.ncard : ULift.{u} ℕ)) κ hsize hreg.aleph0_le
    (by simpa [hreg.cof_ord] using hunc)
  obtain ⟨B, hBC, hB, hr⟩ := exists_deltaSystem_of_ncard hreg n.down C
    (fun s hs => hfin s (hCA hs)) (fun s hs => congrArg ULift.down (hn hs)) hC
  exact ⟨B, hBC.trans hCA, hB, hr⟩

end MathlibExt.SetTheory.DeltaSystemWanted
