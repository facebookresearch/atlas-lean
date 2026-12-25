/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelReversalTest
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The exposed ends of costly sides

A short segment opposite a triple and either segment of a split pair have the same local
form. The break is in the first tree, and the second tree displays the four leaves in order.
The two sides `D,E` face the rest of the component in the two trees.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {d x a b u v w : X} {D E L S U V W U' V' : Finset X}

structure Front (T T' : UnrootedBinaryTree X) (d x a b : X) (D E : Finset X) : Prop where
  chain : IsChain T' Eᶜ [d, x, a, b]
  ends : (D = {x, d} ∧ {x, d} ∈ edgeSplits T ∧ {a, b} ∈ edgeSplits T) ∨
    (D = {d} ∧ {a, x} ∈ edgeSplits T ∧ {b, a, x} ∈ edgeSplits T)

theorem Front.broken (h : Front T T' d x a b D E) : Broken T x d a b :=
  h.ends.imp And.right And.right

theorem Front.start (h : Front T T' d x a b D E) : d ∈ D ∧ d ∈ E := by
  have hd := (chain_facts h.chain).2.2.2.2.2.2.1
  exact ⟨by rcases h.ends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp, by simpa using hd⟩

theorem Barrier.front (h : Barrier T T' S x a b) (hd : d ∈ S)
    (he : insert d Sᶜ ∈ edgeSplits T') : Front T T' d x a b {d} (insert d Sᶜ) := by
  have h₀ : d ∉ Sᶜ := by simpa using hd
  have hL : insert d (insert d Sᶜ)ᶜ = S := by rw [← flip_step h₀, compl_compl]
  have hx := h.na
  have ha := h.nb
  have hb := h.nc
  simp only [Finset.mem_insert, not_or] at ha hb
  have hdx : d ≠ x := fun eq => hx (eq ▸ hd)
  have hda : d ≠ a := fun eq => ha.2 (eq ▸ hd)
  have hdb : d ≠ b := fun eq => hb.2.2 (eq ▸ hd)
  refine ⟨(isChain_four_iff _ _ _ _ _ _).mpr ?_, .inr ⟨rfl, h.pair, h.triple⟩⟩
  have hnd : [d, x, a, b].Nodup := by
    simp [hdx, hda, hdb, Ne.symm ha.1, Ne.symm hb.1, Ne.symm hb.2.1]
  refine ⟨hnd, by simp, by simp [hx], by simp [ha.2], by simp [hb.2.2],
    (show ChainCond T' (insert d Sᶜ) from fun _ _ => he).flip, ?_⟩
  rw [hL]
  exact ⟨fun _ _ => h.side, fun _ _ => h.one, fun _ _ => h.two, h.three⟩

theorem PairGate.front (h : PairGate T T' S a b) (g : PairGate T T' Sᶜ x d) :
    Front T T' d x a b {x, d} (insert d (insert x Sᶜ)) := by
  have hx := g.ha
  have hd := g.hb
  have ha := h.ha
  have hb := h.hb
  simp only [Finset.mem_insert, Finset.mem_compl, not_not, not_or] at hx hd hb
  have hdx := hd.1
  have hda : d ≠ a := fun e => ha (e ▸ hd.2)
  have hdb : d ≠ b := fun e => hb.2 (e ▸ hd.2)
  have hxa : x ≠ a := fun e => ha (e ▸ hx)
  have hxb : x ≠ b := fun e => hb.2 (e ▸ hx)
  let L := (insert d (insert x Sᶜ))ᶜ
  have hdL : insert d L = (insert x Sᶜ)ᶜ := (flip_step g.hb).symm
  have hxL : insert x (insert d L) = S := by rw [hdL, ← flip_step g.ha, compl_compl]
  refine ⟨(isChain_four_iff _ _ _ _ _ _).mpr ?_, .inl ⟨rfl, g.pair, h.pair⟩⟩
  have hnd : [d, x, a, b].Nodup := by simp [hdx, hda, hdb, hxa, hxb, Ne.symm hb.1]
  refine ⟨hnd, by simp, by simp, by simp [ha], by simp [hb.2], g.two.flip,
    by rw [hdL]; exact (show ChainCond T' (insert x Sᶜ) from fun _ _ => g.one).flip, ?_⟩
  rw [hxL]
  exact ⟨fun _ _ => h.edge, fun _ _ => h.one, h.two⟩

structure Arms (D U V : Finset X) : Prop where
  du : Disjoint D U
  dv : Disjoint D V
  uv : Disjoint U V
  union : U ∪ V = Dᶜ

theorem Arms.swap (h : Arms D U V) : Arms D V U :=
  ⟨h.dv, h.du, h.uv.symm, (Finset.union_comm _ _).trans h.union⟩

theorem Arms.left (h : Arms D U V) : U ⊆ Dᶜ := h.union ▸ Finset.subset_union_left

theorem Arms.right (h : Arms D U V) : V ⊆ Dᶜ := h.swap.left

theorem Arms.mem (h : Arms D U V) {z} : z ∈ Vᶜ ↔ z ∈ D ∨ z ∈ U := by
  have he : z ∈ U ∨ z ∈ V ↔ z ∉ D := by rw [← Finset.mem_union, h.union, Finset.mem_compl]
  rw [Finset.mem_compl]
  constructor
  · intro hz
    by_cases hd : z ∈ D
    · exact .inl hd
    · exact .inr ((he.mpr hd).resolve_right hz)
  · exact fun hz => hz.elim (fun hm => Finset.disjoint_left.mp h.dv hm)
      (fun hm => Finset.disjoint_left.mp h.uv hm)

theorem Front.toward (h : Front T T' d x a b D E) (hu : Arms D U V) (hu' : Arms E U' V')
    (hs : U ∈ edgeSplits T) (hv : v ∈ U) (hv' : v ∈ U') (ha : a ∈ U) :
    b ∈ U ∧ x ∉ V := by
  obtain ⟨hdx, hda, hdb, _, _, _, _, hxL, haL, hbL, _⟩ := chain_facts h.chain
  have hd := Finset.disjoint_left.mp hu.du h.start.1
  have hnv := hu'.left hv'
  have hvx : v ≠ x := fun he => hxL (he ▸ hnv)
  have hva : v ≠ a := fun he => haL (he ▸ hnv)
  have hvb : v ≠ b := fun he => hbL (he ▸ hnv)
  rcases h.ends with ⟨hD, _, hpair⟩ | ⟨_, _, htr⟩
  · refine ⟨?_, Finset.disjoint_left.mp hu.dv (by simp [hD])⟩
    by_contra hh
    exact not_four hs hpair ha (by simp) hv (by simp [hva, hvb]) hh (by simp) hd
      (by simp [hda, hdb])
  · have aux : ({b, a, x} : Finset X) ⊆ U := by
      intro z hz
      by_contra hh
      exact not_four hs htr ha (by simp) hv (by simp [hva, hvb, hvx]) hh hz hd
        (by simp [hdx, hda, hdb])
    exact ⟨aux (by simp), Finset.disjoint_left.mp hu.uv (aux (by simp))⟩

theorem Front.off (h : Front T T' d x a b D E) (hu : Arms D U V) :
    ∀ z, z ≠ x → (z ∈ Vᶜ ↔ z ∈ insert d U) := by
  intro z hz
  rw [hu.mem, Finset.mem_insert]
  rcases h.ends with ⟨he, -⟩ | ⟨he, -⟩ <;> simp [he, hz]

theorem Front.no_long (h : Front T T' d x a b D E) (hn : NoFork T T')
    (hu : Arms D U V) (hu' : Arms E U' V') (ha : a ∈ U) {m n : ℕ}
    (hr : Run T T' U U' (m + 2)) (hr' : Run T T' V V' (n + 1)) : False := by
  obtain ⟨hdx, hda, hdb, hxa, hxb, hab, hdL, hxL, haL, hbL, k₀, k₁, k₂, _, _⟩ :=
    chain_facts h.chain
  cases hr with | @step A A' _ v hv hv₀ hv₁ hv₂ hv₃ =>
  cases hv with | @step U U' _ u h₀ hu₀ hu₁ hu₂ hu₃ =>
  cases hr' with | @step V V' _ w h₁ hw₀ hw₁ hw₂ hw₃ =>
  have hvU := Finset.mem_insert_self v (insert u U)
  have hvU' := Finset.mem_insert_self v (insert u U')
  have huU : u ∈ insert v (insert u U) := by simp
  have huU' : u ∈ insert v (insert u U') := by simp
  have hwV := Finset.mem_insert_self w V
  have hwV' := Finset.mem_insert_self w V'
  have hdu := Finset.disjoint_left.mp hu.du h.start.1
  have hdv := Finset.disjoint_left.mp hu.dv h.start.1
  have hh := h.toward hu hu' (hv₂.mem hvU hdu) hvU hvU' ha
  have hxu : x ≠ u := fun e => hxL (e.symm ▸ hu'.left huU')
  have hxv : x ≠ v := fun e => hxL (e.symm ▸ hu'.left hvU')
  have hxw : x ≠ w := fun e => hxL (e.symm ▸ hu'.right hwV')
  have huv : u ≠ v := fun e => hv₀ (by simp [e])
  have hud : u ≠ d := fun e => hdu (e ▸ huU)
  have hvd : v ≠ d := fun e => hdu (e ▸ hvU)
  have hdw : d ≠ w := fun e => hdv (e.symm ▸ hwV)
  have huw : u ≠ w := fun e => Finset.disjoint_left.mp hu.uv huU (e.symm ▸ hwV)
  have hvw : v ≠ w := fun e => Finset.disjoint_left.mp hu.uv hvU (e.symm ▸ hwV)
  have hnd : [x, u, v, d, w].Nodup := by
    simp [hxu, hxv, Ne.symm hdx, hxw, huv, hud, huw, hvd, hvw, hdw]
  have away : ∀ {G H J : Finset X}, Arms G (insert v (insert u H)) (insert w J) →
      d ∈ G → u ∉ H → v ∉ insert u H → w ∉ J →
      Disjoint ({u, v, d, w} : Finset X) H ∧ Disjoint ({u, v, d, w} : Finset X) J ∧
        Disjoint H J := by
    intro G H J hg hm h₁ h₂ h₃
    have hdf := Finset.disjoint_left.mp hg.du hm
    have hdg := Finset.disjoint_left.mp hg.dv hm
    have hd' := hg.uv
    simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert,
      Finset.disjoint_singleton_left, not_or] at hd' hdf hdg h₂ ⊢
    tauto
  obtain ⟨hU, _, _⟩ := away hu h.start.1 hu₀ hv₀ hw₀
  obtain ⟨hU', hV', hd'⟩ := away hu' h.start.2 hu₁ hv₁ hw₁
  let S := insert x (insert d Eᶜ)
  have hshape : Shape T T' x d u v w U U' V' S := by
    refine ⟨hnd, hU, hU', hV', hd', ?_, h₀.conds.1.off x, hu₂.off x, hv₂.off x,
      (hw₂.flip.off x).congr (h.off hu), ?_, k₂.flip.off x, ?_, h₀.conds.2.off x,
      hu₃.off x, hv₃.off x, h₁.conds.2.off x, hw₃.off x⟩
    · unfold S
      rw [← hu'.union, Finset.insert_union, Finset.insert_union, Finset.union_insert]
    · apply (h₁.conds.1.flip.off x).congr
      intro z hz
      rw [flip_step hw₀, Finset.mem_insert, h.off hu z hz]
      exact (Finset.mem_insert).symm
    · apply (k₀.flip.off x).congr
      intro z hz
      rw [flip_step hdL]
      simp only [S, Finset.mem_insert, Finset.mem_compl, hz, false_or]
  have haS : a ∉ S := by simp [S, hxa.symm, hda.symm, haL]
  have hbS : b ∉ S := by simp [S, hxb.symm, hdb.symm, hbL]
  have haU : a ∈ U := by
    have h₀ := (Finset.mem_insert.mp ha).resolve_left (fun e => haL (e.symm ▸ hu'.left hvU'))
    exact (Finset.mem_insert.mp h₀).resolve_left (fun e => haL (e.symm ▸ hu'.left huU'))
  have hbU : b ∈ U := by
    have h₀ := (Finset.mem_insert.mp hh.1).resolve_left (fun e => hbL (e.symm ▸ hu'.left hvU'))
    exact (Finset.mem_insert.mp h₀).resolve_left (fun e => hbL (e.symm ▸ hu'.left huU'))
  exact hn _ d x a b k₀ h.chain h.broken (hshape.hasFrame haU hbU haS hbS)

theorem Front.no_terminal (h : Front T T' d x a b D E) (hn : NoReversal T T')
    (hu : Arms D U V) (hu' : Arms E U' V') (ha : a ∈ U) {n : ℕ}
    (hr : Run T T' U U' 1) (he : U'.card = 1) (hr' : Run T T' V V' (n + 1)) : False := by
  obtain ⟨hdx, hda, hdb, hxa, hxb, hab, hdL, hxL, haL, hbL, k₀, k₁, k₂, _, _⟩ :=
    chain_facts h.chain
  cases hr with | @step R R' _ w hw hw₀ hw₁ hw₂ hw₃ =>
  cases hr' with | @step A A' _ v hv hv₀ hv₁ hv₂ hv₃ =>
  have hdU := Finset.disjoint_left.mp hu.du h.start.1
  have hdV := Finset.disjoint_left.mp hu.dv h.start.1
  have hdV' := Finset.disjoint_left.mp hu'.dv h.start.2
  have hwU := Finset.mem_insert_self w R
  have hwU' := Finset.mem_insert_self w R'
  have hvV := Finset.mem_insert_self v A
  have hvV' := Finset.mem_insert_self v A'
  have ht := h.toward hu hu' (hw₂.mem hwU hdU) hwU hwU' ha
  have hxw : x ≠ w := fun e => hxL (e.symm ▸ hu'.left hwU')
  have hdw : d ≠ w := fun e => hdU (e.symm ▸ hwU)
  have hwn := Finset.disjoint_left.mp hu.uv hwU
  have hwn' := Finset.disjoint_left.mp hu'.uv hwU'
  have h₀ : ∀ z, z ≠ x → z ≠ d → z ≠ w → z ∈ insert v A ∨ z ∈ R := by
    intro z hz hzd hzw
    have hnD : z ∉ D := by rcases h.ends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hz, hzd]
    have hz' := Finset.mem_compl.mpr hnD
    rw [← hu.union, Finset.mem_union, Finset.mem_insert] at hz'
    exact hz'.symm.imp_right fun h₀ => h₀.resolve_left hzw
  have hc : Corridor T x d w v (insert v A) R := by
    refine ⟨hdx.symm, hxw, hdw, hvV, ht.2, hdV, hwn, ?_, hw₀,
      hu.uv.symm.mono_right (Finset.subset_insert _ _), h₀, hv₂.mem hvV hdV, ?_, hw.conds.1,
      (hw₂.flip.off x).congr (h.off hu.swap)⟩
    · exact fun he => hdU (Finset.mem_insert_of_mem he)
    · rw [Finset.erase_insert hv₀]; exact hv.conds.1
  let S := insert x (insert d Eᶜ)
  have heq : Eᶜ = insert w (insert v A') := by
    have he' : insert w R' = ({w} : Finset X) :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hwU')
        (by rw [he, Finset.card_singleton]) |>.symm
    rw [← hu'.union, he', Finset.singleton_union]
  have hM : Corridor T' x w d v (insert v A') Sᶜ := by
    have hnV : x ∉ insert v A' := fun h₀ => hxL (hu'.right h₀)
    refine ⟨hxw, hdx.symm, hdw.symm, hvV', hnV, hwn', hdV', by simp [S, heq], by simp [S],
      ?_, ?_, hv₃.mem hvV' hdV', ?_, k₂.flip, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ hz h₀ => Finset.mem_compl.mp h₀
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hu'.right hz)))
    · intro z hz hzw hzd
      by_cases h₀ : z ∈ insert v A'
      · exact .inl h₀
      · exact .inr (by simpa [S, heq, hz, hzw, hzd] using h₀)
    · rw [Finset.erase_insert hv₁]; exact hv.conds.2
    · rw [← heq]; exact k₀.off _
  have haR := (Finset.mem_insert.mp ha).resolve_left (fun e => haL (e.symm ▸ hu'.left hwU'))
  have hbR := (Finset.mem_insert.mp ht.1).resolve_left (fun e => hbL (e.symm ▸ hu'.left hwU'))
  exact hn _ d x a b h.chain h.broken ⟨w, v, _, _, _, hc, hM, haR, hbR⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
