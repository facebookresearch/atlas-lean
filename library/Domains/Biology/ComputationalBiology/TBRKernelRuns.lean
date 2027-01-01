/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelTraces
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Runs of taxa between attachments

The bottom and top of a fibre are the lift next to the child and the lift next to
the parent, respectively. At a bifurcation, the former is the disjoint union of the
latter two. This lets us count consecutive unmarked edges on a restricted tree.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D D' E G : Finset X} {r x : X}

omit [Fintype X] in
theorem children_match {H : Finset (Finset X)} (hh : IsBinaryHierarchy D H)
    (ha : A ∈ H) (hb : B ∈ H) (he : E ∈ H) (hd : Disjoint B E) (hu : B ∪ E = A)
    {U V : Finset X} (hu' : U ∈ H) (hv' : V ∈ H) (hd' : Disjoint U V) (he' : U ∪ V = A) :
    (U = B ∧ V = E) ∨ (U = E ∧ V = B) := by
  classical
  have hp := (children_eq hh ha hu' hv' hd' he').symm.trans (children_eq hh ha hb he hd hu)
  have hne : U ≠ V := by
    rintro rfl
    obtain ⟨a, hm⟩ := (hh.2.1 _ hu').1
    exact Finset.disjoint_left.mp hd' hm hm
  have h₁ : U ∈ ({B, E} : Finset (Finset X)) := by rw [← hp]; simp
  have h₂ : V ∈ ({B, E} : Finset (Finset X)) := by rw [← hp]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  grind

theorem split_low (hr : r ∈ C) (hc : 1 < C.card) (ha : A ∈ traces T r C)
    (hb : B ∈ traces T r C) (he : E ∈ traces T r C) (hd : Disjoint B E) (hu : B ∪ E = A)
    (hl : LowLift T C A D) : ∃ U V, HighLift T C B U ∧ HighLift T C E V ∧
      Disjoint U V ∧ U ∪ V = D := by
  have hcard : A.card = B.card + E.card := by rw [← hu, Finset.card_union_of_disjoint hd]
  have hn := ((mem_traces hr).mp hb).1.card_pos
  have hm := ((mem_traces hr).mp he).1.card_pos
  obtain ⟨U, V, -, -, hd', hu', h₁, h₂, h₃, h₄⟩ := child_traces hr ha (by omega) hl
  have hdis := hd'.mono (Finset.inter_subset_left (s₂ := C)) (Finset.inter_subset_left (s₂ := C))
  have heq : U ∩ C ∪ V ∩ C = A := by rw [← Finset.union_inter_distrib_right, hu',
    (mem_lifts.mp hl.1).2]
  rcases children_match (traces_binary hr hc) ha hb he hd hu h₁ h₂ hdis heq with
    ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩
  · exact ⟨U, V, h₅ ▸ h₃, h₆ ▸ h₄, hd', hu'⟩
  · exact ⟨V, U, h₆ ▸ h₄, h₅ ▸ h₃, hd'.symm, (Finset.union_comm _ _).trans hu'⟩

theorem singleton_lift (T : UnrootedBinaryTree X) (hx : x ∈ C) : {x} ∈ lifts T C {x} :=
  mem_lifts.mpr ⟨singleton_mem_edgeSplits T x,
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx)⟩

theorem short_leaf_lift (hx : x ∈ C) (hd : D ∈ lifts T C {x})
    (hm : (lifts T C {x}).card ≤ 2) : ChainCond T (D.erase x) := by
  intro hne _
  obtain ⟨hs, he⟩ := mem_lifts.mp hd
  have hxd : x ∈ D := (Finset.mem_inter.mp (he.symm ▸ Finset.mem_singleton_self x : x ∈ D ∩ C)).1
  have hcard := hne.card_pos
  rw [Finset.card_erase_of_mem hxd] at hcard
  obtain ⟨B, hb, E, he', hbe, hu⟩ := split_children hs (by omega)
  have step : ∀ {U V : Finset X}, U ∈ edgeSplits T → V ∈ edgeSplits T → Disjoint U V →
      U ∪ V = D → x ∈ U → D.erase x ∈ edgeSplits T := by
    intro U V hU hV hdis hUV hxU
    have hsub : U ⊆ D := hUV ▸ Finset.subset_union_left
    have hl : U ∈ lifts T C {x} := mem_lifts.mpr ⟨hU, Finset.Subset.antisymm
      ((Finset.inter_subset_inter hsub le_rfl).trans he.le)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hxU, hx⟩))⟩
    have hne : U ≠ D := by
      obtain ⟨v, hv⟩ := nonempty_of_mem_edgeSplits hV
      have : v ∈ D := hUV ▸ Finset.mem_union_right _ hv
      exact fun h => Finset.disjoint_right.mp hdis hv (h.symm ▸ this)
    have hd' : D ≠ {x} := by intro h; rw [h, Finset.card_singleton] at hcard; omega
    have heq : U = {x} := by
      by_contra h
      have := Finset.two_lt_card_iff.mpr ⟨D, U, {x}, hd, hl, singleton_lift T hx,
        hne.symm, hd', h⟩
      omega
    rw [← hUV, heq, Finset.singleton_union, Finset.erase_insert (Finset.disjoint_left.mp hdis hxU)]
    exact hV
  have hx' := Finset.mem_union.mp (hu.symm ▸ hxd : x ∈ B ∪ E)
  exact hx'.elim (step hb he' hbe hu) (step he' hb hbe.symm ((Finset.union_comm _ _).trans hu))

theorem complement_lift (ha : A ⊆ C) :
    D ∈ lifts T C A ↔ Dᶜ ∈ lifts T C (C \ A) := by
  rw [mem_lifts, mem_lifts]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨compl_mem_edgeSplits h, by ext; simp; tauto⟩
  · rintro ⟨h, he⟩
    refine ⟨by simpa using compl_mem_edgeSplits h, ?_⟩
    ext z
    have hz : z ∈ Dᶜ ∩ C ↔ z ∈ C \ A := by rw [he]
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl] at hz ⊢
    have : z ∈ A → z ∈ C := fun hm => ha hm
    tauto

theorem card_complement_lifts (T : UnrootedBinaryTree X) (ha : A ⊆ C) :
    (lifts T C A).card = (lifts T C (C \ A)).card := by
  refine Finset.card_bij' (fun D _ => Dᶜ) (fun E _ => Eᶜ) (fun _ hd => (complement_lift ha).mp hd)
    (fun _ he => (complement_lift ha).mpr (by simpa)) (fun _ _ => compl_compl _)
    (fun _ _ => compl_compl _)

theorem HighLift.unique (h : HighLift T C A D) (h' : HighLift T C A D') : D = D' :=
  Finset.Subset.antisymm (h'.2 _ h.1) (h.2 _ h'.1)

/- A common chain read from its uppermost splits towards its lower end. -/
inductive Run (T T' : UnrootedBinaryTree X) : Finset X → Finset X → ℕ → Prop where
  | nil {D D' : Finset X} : ChainCond T D → ChainCond T' D' → Run T T' D D' 0
  | step {D D' : Finset X} {n : ℕ} (x : X) : Run T T' D D' n → x ∉ D → x ∉ D' →
      ChainCond T (insert x D) → ChainCond T' (insert x D') →
      Run T T' (insert x D) (insert x D') (n + 1)

theorem Run.conds {n : ℕ} (h : Run T T' D D' n) : ChainCond T D ∧ ChainCond T' D' := by
  cases h with
  | nil h h' => exact ⟨h, h'⟩
  | step _ _ _ _ h h' => exact ⟨h, h'⟩

theorem Run.le_three {n : ℕ} (h : Run T T' D D' n) (hn : NoChain T T') : n ≤ 3 := by
  by_contra! hbig
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  cases h with | step d h hd hd' kd kd' =>
  cases h with | step c h hc hc' kc kc' =>
  cases h with | step b h hb hb' kb kb' =>
  cases h with | @step L L' _ a h ha ha' ka ka' =>
  simp only [Finset.mem_insert, not_or] at hd hd' hc hc' hb hb'
  have hnd : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or]
    grind
  exact hn a b c d L L' ((isChain_four_iff _ _ _ _ _ _).mpr
    ⟨hnd, ha, hb.2, hc.2.2, hd.2.2.2, h.conds.1, ka, kb, kc, kd⟩)
    ((isChain_four_iff _ _ _ _ _ _).mpr
    ⟨hnd, ha', hb'.2, hc'.2.2, hd'.2.2.2, h.conds.2, ka', kb', kc', kd'⟩)

theorem marks_zero_lifts (hm : marks T T' C A = 0) :
    (lifts T C A).card ≤ 1 ∧ (lifts T' C A).card ≤ 1 := by
  unfold marks at hm
  omega

theorem low_eq_high (hm : (lifts T C A).card ≤ 1) (hl : LowLift T C A D)
    (hh : HighLift T C A D') : D = D' := Finset.card_le_one.mp hm D hl.1 D' hh.1

theorem short_leaf_run (hx : x ∈ C) (hl : HighLift T C {x} D) (hl' : HighLift T' C {x} D')
    (hm : marks T T' C {x} ≤ 1) : Run T T' D D' 1 := by
  unfold marks at hm
  have hxD : x ∈ D := hl.2 _ (singleton_lift T hx) (Finset.mem_singleton_self x)
  have hxD' : x ∈ D' := hl'.2 _ (singleton_lift T' hx) (Finset.mem_singleton_self x)
  have h := Run.step x (Run.nil (short_leaf_lift hx hl.1 (by omega))
    (short_leaf_lift hx hl'.1 (by omega))) (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
    (by rw [Finset.insert_erase hxD]; exact fun _ _ => (mem_lifts.mp hl.1).1)
    (by rw [Finset.insert_erase hxD']; exact fun _ _ => (mem_lifts.mp hl'.1).1)
  rwa [Finset.insert_erase hxD, Finset.insert_erase hxD'] at h

theorem short_root_cond (hr : r ∈ C) (hd : LowLift T C (C.erase r) D)
    (hm : (lifts T C (C.erase r)).card ≤ 2) : ChainCond T (insert r D) := by
  have he : C \ C.erase r = {r} := by
    ext z
    by_cases h : z = r <;> simp [h, hr]
  have hl := (complement_lift (Finset.erase_subset r C)).mp hd.1
  rw [card_complement_lifts T (Finset.erase_subset r C)] at hm
  rw [he] at hl hm
  have hh := short_leaf_lift hr hl hm
  intro h₁ h₂
  have heq : (insert r D)ᶜ = Dᶜ.erase r := by ext; simp
  rw [heq] at h₂
  have h₃ : (Dᶜ.erase r)ᶜ = insert r D := by rw [← heq, compl_compl]
  rw [← h₃]
  exact compl_mem_edgeSplits (hh h₂ (by rwa [h₃]))

/- Number of attachments strictly below a given trace. -/
noncomputable def below (T T' : UnrootedBinaryTree X) (C : Finset X) (r : X) (A : Finset X) : ℕ :=
  ∑ B ∈ (traces T r C).filter (· ⊂ A), marks T T' C B

theorem below_children (hr : r ∈ C) (hc : 1 < C.card) (hb : B ∈ traces T r C)
    (he : E ∈ traces T r C) (hd : Disjoint B E) (hu : B ∪ E = A) :
    below T T' C r A = below T T' C r B + marks T T' C B +
      (below T T' C r E + marks T T' C E) := by
  classical
  let H := traces T r C
  let all := fun D => H.filter (· ⊆ D)
  have hh : IsBinaryHierarchy (C.erase r) H := traces_binary hr hc
  have hb₀ := (hh.2.1 B hb).1
  have he₀ := (hh.2.1 E he).1
  have split : H.filter (· ⊂ A) = all B ∪ all E := by
    ext D
    simp only [all, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hm, hlt⟩
      by_cases hdb : D ⊆ B
      · exact Or.inl ⟨hm, hdb⟩
      by_cases hde : D ⊆ E
      · exact Or.inr ⟨hm, hde⟩
      have aux : ∀ {U V}, U ∈ H → ¬ D ⊆ U → ¬ D ⊆ V → U ∪ V = A → U ⊆ D := by
        intro U V hu' hn hn' h
        rcases hh.2.2.2.1 D hm U hu' with h₁ | h₁ | h₁
        · exact (hn h₁).elim
        · exact h₁
        · exact (hn' (fun z hz => (Finset.mem_union.mp (h.symm ▸ hlt.1 hz : z ∈ U ∪ V)).resolve_left
            (Finset.disjoint_left.mp h₁ hz))).elim
      exact (hlt.2 (hu ▸ Finset.union_subset (aux hb hdb hde hu)
        (aux he hde hdb ((Finset.union_comm _ _).trans hu)))).elim
    · rintro (⟨hm, hs⟩ | ⟨hm, hs⟩)
      · obtain ⟨z, hz⟩ := he₀
        exact ⟨hm, hs.trans (hu ▸ Finset.subset_union_left), fun h =>
          Finset.disjoint_right.mp hd hz (hs (h (hu ▸ Finset.mem_union_right _ hz)))⟩
      · obtain ⟨z, hz⟩ := hb₀
        exact ⟨hm, hs.trans (hu ▸ Finset.subset_union_right), fun h =>
          Finset.disjoint_left.mp hd hz (hs (h (hu ▸ Finset.mem_union_left _ hz)))⟩
  have hdis : Disjoint (all B) (all E) := by
    refine Finset.disjoint_left.mpr fun D h₁ h₂ => ?_
    obtain ⟨hm, hb'⟩ := Finset.mem_filter.mp h₁
    obtain ⟨z, hz⟩ := (hh.2.1 _ hm).1
    exact Finset.disjoint_left.mp hd (hb' hz) ((Finset.mem_filter.mp h₂).2 hz)
  have weight : ∀ U ∈ H, (∑ D ∈ all U, marks T T' C D) =
      below T T' C r U + marks T T' C U := by
    intro U hu'
    have heq : all U = insert U (H.filter (· ⊂ U)) := by
      ext D
      simp only [all, Finset.mem_insert, Finset.mem_filter, Finset.ssubset_iff_subset_ne]
      by_cases h : D = U <;> simp [h, hu']
    rw [heq, Finset.sum_insert (by simp), Nat.add_comm]
    rfl
  unfold below
  rw [split, Finset.sum_union hdis, weight B hb, weight E he]
  rfl

end WantedExt.Biology.TBRKernelWanted.Kernel
