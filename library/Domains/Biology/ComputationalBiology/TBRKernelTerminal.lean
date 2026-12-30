/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelIsolated
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Terminal attachments and their costs

The first nontrivial lift above a leaf determines an oriented edge outside all spans.
When a part has two leaves we use the longer of the two paths between them, so its
endpoints determine two distinct attachments.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C D S : Finset X} {x y : X} {P : Finset (Finset X)}

theorem first_lift (hx : x ∈ C) (hc : 1 < C.card) (hm : 1 < (lifts T C {x}).card) :
    ∃ S ∈ edgeSplits T, x ∉ S ∧ insert x S ∈ lifts T C {x} ∧
      ((lifts T C {x}).card ≤ 2 ∨ 2 < Sᶜ.card) := by
  classical
  let H := (lifts T C {x}).erase {x}
  have hn : H.Nonempty := Finset.card_pos.mp (by
    rw [show H = (lifts T C {x}).erase {x} from rfl, Finset.card_erase_of_mem (singleton_lift T hx)]
    omega)
  obtain ⟨D, hd, hmin⟩ := H.exists_min_image Finset.card hn
  obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hd
  obtain ⟨hs, he⟩ := mem_lifts.mp hl
  have hxD : x ∈ D := (Finset.mem_inter.mp (he.symm ▸ Finset.mem_singleton_self x : x ∈ D ∩ C)).1
  have hbig : 1 < D.card := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hxD, Ne.symm hne⟩)
    simpa using this
  have hsd : D.erase x ∈ edgeSplits T := by
    obtain ⟨A, ha, B, hb, hdis, hu⟩ := split_children hs hbig
    have key : ∀ {U V : Finset X}, U ∈ edgeSplits T → V ∈ edgeSplits T → Disjoint U V →
        U ∪ V = D → x ∈ U → D.erase x ∈ edgeSplits T := by
      intro U V hU hV hUV hu' hxu
      have hsub : U ⊆ D := hu' ▸ Finset.subset_union_left
      have hle : U ∈ lifts T C {x} := mem_lifts.mpr ⟨hU, Finset.Subset.antisymm
        ((Finset.inter_subset_inter hsub le_rfl).trans he.le)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hxu, hx⟩))⟩
      have hu'' : U = {x} := by
        by_contra h
        have h₀ := hmin U (Finset.mem_erase.mpr ⟨h, hle⟩)
        have h₁ := (nonempty_of_mem_edgeSplits hV).card_pos
        rw [← hu', Finset.card_union_of_disjoint hUV] at h₀
        omega
      rw [← hu', hu'', Finset.singleton_union,
        Finset.erase_insert (Finset.disjoint_left.mp hUV hxu)]
      exact hV
    rw [← hu, Finset.mem_union] at hxD
    exact hxD.elim (key ha hb hdis hu) (key hb ha hdis.symm ((Finset.union_comm _ _).trans hu))
  refine ⟨D.erase x, hsd, Finset.notMem_erase _ _, by rwa [Finset.insert_erase hxD], ?_⟩
  by_cases h : 2 < (D.erase x)ᶜ.card
  · exact Or.inr h
  have he₂ : Dᶜ.card = 1 := by
    have := (compl_nonempty_of_mem_edgeSplits hs).card_pos
    rw [Finset.card_compl, Finset.card_erase_of_mem hxD] at h
    rw [Finset.card_compl] at this ⊢
    omega
  have hle : H.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A ha B hb => ?_
    have eq : ∀ E ∈ H, E = D := by
      intro E hE
      have h₁ := hmin E hE
      rw [Finset.card_compl] at he₂
      have h₂ := Finset.card_le_univ E
      have hl' := Finset.mem_of_mem_erase hE
      have h₃ := (compl_nonempty_of_mem_edgeSplits (mem_lifts.mp hl').1).card_pos
      rw [Finset.card_compl] at h₃
      obtain ⟨r, hr, hr'⟩ := Finset.not_subset.mp (show ¬ C ⊆ {x} by
        intro hh
        have := Finset.card_le_card hh
        rw [Finset.card_singleton] at this
        omega)
      have hrD : r ∉ D := fun e => hr' (he ▸ Finset.mem_inter.mpr ⟨e, hr⟩)
      have hrE : r ∉ E := fun e => hr' ((mem_lifts.mp hl').2 ▸ Finset.mem_inter.mpr ⟨e, hr⟩)
      have heq : ∀ F : Finset X, r ∉ F → D.card ≤ F.card → F = Finset.univ.erase r := by
        intro F hf hle
        apply Finset.eq_of_subset_of_card_le
        · exact fun z hz => Finset.mem_erase.mpr ⟨fun e => hf (e ▸ hz), Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      exact (heq E hrE h₁).trans (heq D hrD le_rfl).symm
    exact (eq A ha).trans (eq B hb).symm
  left
  rw [show H = (lifts T C {x}).erase {x} from rfl,
    Finset.card_erase_of_mem (singleton_lift T hx)] at hle
  omega

theorem first_payer (hx : x ∈ C) (hc : 1 < C.card) (hm : 1 < (lifts T C {x}).card)
    (h : 2 < C.card ∨ 2 < (lifts T C {x}).card)
    (hsep : ∀ A ∈ P, A ≠ C → Separates T C A) : (payers T P x).Nonempty := by
  classical
  obtain ⟨S, hs, hxs, hl, h'⟩ := first_lift hx hc hm
  obtain ⟨ho, hsub⟩ := leaf_payer_aux hc hx hxs hs hl hsep
  have hle := Finset.card_le_card hsub
  exact ⟨S, Finset.mem_filter.mpr ⟨ho, hxs, Or.inr ⟨by omega, (mem_lifts.mp hl).1⟩⟩⟩

theorem pair_lifts (T : UnrootedBinaryTree X) (hne : x ≠ y) :
    (lifts T {x, y} {y}).card = ports T {x, y} + 1 := by
  have hx : x ∈ ({x, y} : Finset X) := by simp
  have h₁ : 1 < ({x, y} : Finset X).card := by rw [Finset.card_pair hne]; decide
  have h₂ := card_traces T hx h₁
  rw [Finset.card_pair hne] at h₂
  have hm := (traces_binary (T := T) hx h₁).1
  rw [Finset.erase_insert (by simp [hne])] at hm
  have he : traces T x {x, y} = {{y}} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hm, fun _ hz => Finset.card_le_one.mp (by omega) _ hz _ hm⟩
  have h := span_lift_count T hx
  rw [he, Finset.sum_singleton] at h
  have hc := ports_span T x {x, y}
  rw [Finset.card_pair hne] at hc
  omega

open Classical in
/- Weight paid by an edge orientation according to the longest recognisable chain at its tip. -/
noncomputable def demand (T T' : UnrootedBinaryTree X) (S : Finset X) : ℕ :=
  if Sᶜ.card = 1 then 2 else if Heavy T T' S then 3 else
    if ∃ a b, PairGate T' T S a b then 2 else 1

noncomputable def payment (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) (x : X) :=
  ∑ S ∈ payers T P x, demand T T' S

theorem demand_pos (T T' : UnrootedBinaryTree X) (S : Finset X) : 1 ≤ demand T T' S := by
  unfold demand
  split_ifs <;> decide

theorem payment_ge (T' : UnrootedBinaryTree X) (hp : S ∈ payers T P x) :
    demand T T' S ≤ payment T T' P x :=
  Finset.single_le_sum (f := demand T T') (fun _ _ => Nat.zero_le _) hp

theorem payment_pos (T' : UnrootedBinaryTree X) (hp : (payers T P x).Nonempty) :
    1 ≤ payment T T' P x := by
  obtain ⟨S, hs⟩ := hp
  exact (demand_pos _ _ _).trans (payment_ge T' hs)

theorem singleton_payment (T' : UnrootedBinaryTree X)
    (hsep : ∀ A ∈ P, A ≠ {x} → Separates T {x} A) : 2 ≤ payment T T' P x := by
  classical
  have ho : ({x} : Finset X)ᶜ ∈ outside T P := by
    rw [mem_outside]
    refine ⟨compl_mem_edgeSplits (singleton_mem_edgeSplits _ _), ?_⟩
    rintro A ha ⟨⟨z, hz⟩, hn⟩
    rw [Finset.mem_inter, Finset.mem_compl] at hz
    have hne : A ≠ {x} := fun h => hz.2 (h ▸ hz.1)
    obtain ⟨D, _, h₁, h₂⟩ := hsep A ha hne
    exact hn fun _ he => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp (h₂ he) (h₁ h)
  have he : demand T T' {x}ᶜ = 2 := by simp [demand]
  rw [← he]
  exact payment_ge T' (Finset.mem_filter.mpr ⟨ho, by simp, Or.inl (compl_compl _)⟩)

theorem pair_payment (T' : UnrootedBinaryTree X) (hc : C.card = 2) (hp : 2 ≤ ports T C)
    (hsep : ∀ A ∈ P, A ≠ C → Separates T C A) : 2 ≤ ∑ x ∈ C, payment T T' P x := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
  have h₁ := pair_lifts T hxy
  have h₂ := pair_lifts T hxy.symm
  rw [Finset.pair_comm y x] at h₂
  have hx := payment_pos T' (first_payer (x := x) (by simp) (by omega) (by omega)
    (Or.inr (by omega)) hsep)
  have hy := payment_pos T' (first_payer (x := y) (by simp) (by omega) (by omega)
    (Or.inr (by omega)) hsep)
  rw [Finset.sum_pair hxy]
  omega

theorem twice_payment (hc : 2 < C.card) (hx : x ∈ C) (hm : marks T T' C {x} = 2)
    (hs : ∀ A ∈ P, A ≠ C → Separates T C A) (hs' : ∀ A ∈ P, A ≠ C → Separates T' C A) :
    1 ≤ payment T T' P x + payment T' T P x := by
  unfold marks at hm
  by_cases h : 1 < (lifts T C {x}).card
  · exact le_add_right (payment_pos T' (first_payer hx (by omega) h (.inl hc) hs))
  · exact le_add_left (payment_pos T (first_payer hx (by omega) (by omega) (.inl hc) hs'))

end WantedExt.Biology.TBRKernelWanted.Kernel
