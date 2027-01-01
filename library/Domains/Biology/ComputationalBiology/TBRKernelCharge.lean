/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPayers
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Branch charges and the first linear bound

We count runs from the lowest lift to the highest lift of each edge of a restricted tree.
An edge carrying an attachment interrupts a run; otherwise passing through an unmarked leaf
extends the run by one.
-/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
namespace WantedExt.Biology.TBRKernelWanted.Kernel
variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D D' E G : Finset X} {r x : X}

-- Local charges for branches ending at an attachment.
structure Fees (T T' : UnrootedBinaryTree X) (C : Finset X) (price : ℕ) (w : X → ℕ) : Prop where
  min : 3 ≤ price
  twice : ∀ x ∈ C, marks T T' C {x} = 2 → 7 ≤ price * 2 + w x
  leaf : ∀ x ∈ C, ∀ D E, HighLift T C {x} D → HighLift T' C {x} E → marks T T' C {x} = 1 →
    ∃ v, Extends T T' D E v ∧ 7 ≤ price + w x + v
  root : ∀ x ∈ C, ∀ D E, HighLift T C {x} D → HighLift T' C {x} E → marks T T' C {x} = 1 →
    ∀ n, Run T T' Dᶜ Eᶜ n → n + 4 ≤ price + w x

variable {price : ℕ} {w : X → ℕ}

def Charged (T T' : UnrootedBinaryTree X) (A D D' : Finset X) (cost : ℕ) : Prop :=
  ∃ n v, Run T T' D D' n ∧ (v = n ∨ (A.card = n ∧ Extends T T' D D' v)) ∧
    A.card + 6 ≤ cost + v

def Branch (T T' : UnrootedBinaryTree X) (A D D' : Finset X) (cost : ℕ) : Prop :=
  (∃ x, A = {x} ∧ D = {x} ∧ D' = {x}) ∨ Charged T T' A D D' cost

theorem Charged.limit {p} (h : Charged T T' A D D' p) (hch : NoChain T T') : A.card + 3 ≤ p := by
  obtain ⟨n, v, hr, he, hc⟩ := h
  rcases he with e | ⟨-, he⟩
  · have := hr.le_three hch; omega
  · have := he.1; omega

theorem Charged.step {p q : ℕ} (h : Charged T T' A D D' p) (hx : x ∉ D) (hx' : x ∉ D')
    (h₁ : insert x D ∈ edgeSplits T) (h₂ : insert x D' ∈ edgeSplits T')
    (he : B.card = A.card + 1) (hle : p ≤ q) : Charged T T' B (insert x D) (insert x D') q := by
  obtain ⟨n, v, hr, hv, hc⟩ := h
  refine ⟨n + 1, v + 1, Run.step x hr hx hx' (fun _ _ => h₁) (fun _ _ => h₂), ?_, by omega⟩
  rcases hv with hv | ⟨hs, hv⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, hv.step hx hx' (fun _ _ => h₁) (fun _ _ => h₂)⟩

theorem join_branches {U V U' V' : Finset X} {p q : ℕ} (hn : NoCherry T T')
    (hch : NoChain T T') (hb : Branch T T' B U U' p) (he : Branch T T' E V V' q)
    (hd : Disjoint B E) (hu : B ∪ E = A) (hs : D ∈ edgeSplits T) (hs' : D' ∈ edgeSplits T')
    (h₁ : Disjoint U V) (h₂ : U ∪ V = D) (h₃ : Disjoint U' V') (h₄ : U' ∪ V' = D') :
    Charged T T' A D D' (p + q) := by
  have hcard : A.card = B.card + E.card := by rw [← hu, Finset.card_union_of_disjoint hd]
  subst D D'
  rcases hb with ⟨x, rfl, rfl, rfl⟩ | hm <;> rcases he with ⟨y, rfl, rfl, rfl⟩ | hm'
  · rw [Finset.singleton_union] at hs hs'
    exact (hn x y (by simpa using hd) hs hs').elim
  · rw [Finset.singleton_union] at hs hs' ⊢
    rw [Finset.card_singleton] at hcard
    exact hm'.step (Finset.disjoint_singleton_left.mp h₁) (Finset.disjoint_singleton_left.mp h₃)
      hs hs' (by omega) (by omega)
  · rw [Finset.union_comm, Finset.singleton_union] at hs hs'
    rw [Finset.union_comm U, Finset.union_comm U', Finset.singleton_union, Finset.singleton_union]
    rw [Finset.card_singleton] at hcard
    exact hm.step (Finset.disjoint_singleton_right.mp h₁) (Finset.disjoint_singleton_right.mp h₃)
      hs hs' (by omega) (by omega)
  · have := hm.limit hch
    have := hm'.limit hch
    exact ⟨0, 0, Run.nil (fun _ _ => hs) (fun _ _ => hs'), Or.inl rfl, by omega⟩

theorem charge_high (hf : Fees T T' C price w) (hch : NoChain T T') (hA : A ∈ traces T r C)
    (hr : r ∈ C) (hh : HighLift T C A D) (hh' : HighLift T' C A D')
    (h : 1 < A.card → ∀ L L', LowLift T C A L → LowLift T' C A L' →
      Charged T T' A L L' (price * below T T' C r A + ∑ x ∈ A, w x)) (hag : PairsAgree T T' C) :
    Branch T T' A D D' (price * (below T T' C r A + marks T T' C A) + ∑ x ∈ A, w x) := by
  have hs := (mem_lifts.mp hh.1).1
  have hs' := (mem_lifts.mp hh'.1).1
  have hprice := hf.min
  rw [Nat.mul_add]
  by_cases ha : 1 < A.card
  · obtain ⟨L, hl⟩ := low_lift hr hA
    obtain ⟨L', hl'⟩ := low_lift hr (hag.traces_eq hr ▸ hA : A ∈ traces T' r C)
    have he := h ha L L' hl hl'
    right
    by_cases h0 : marks T T' C A = 0
    · obtain ⟨h₁, h₂⟩ := marks_zero_lifts h0
      rw [← low_eq_high h₁ hl hh, ← low_eq_high h₂ hl' hh', h0, mul_zero, add_zero]
      exact he
    · have := he.limit hch
      have := Nat.mul_le_mul_left price (show 1 ≤ marks T T' C A by omega)
      exact ⟨0, 0, Run.nil (fun _ _ => hs) (fun _ _ => hs'), Or.inl rfl, by omega⟩
  have hn := ((mem_traces hr).mp hA).1.card_pos
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  have hz := Finset.singleton_subset_iff.mp ((mem_traces hr).mp hA).2.1
  by_cases h0 : marks T T' C {z} = 0
  · obtain ⟨h₁, h₂⟩ := marks_zero_lifts h0
    exact Or.inl ⟨z, rfl, Finset.card_le_one.mp h₁ _ hh.1 _ (singleton_lift _ hz),
      Finset.card_le_one.mp h₂ _ hh'.1 _ (singleton_lift _ hz)⟩
  right
  rw [Finset.sum_singleton]
  by_cases h1 : marks T T' C {z} = 1
  · obtain ⟨v, he, hle⟩ := hf.leaf z hz D D' hh hh' h1
    exact ⟨1, v, short_leaf_run hz hh hh' h1.le, Or.inr ⟨Finset.card_singleton _, he⟩,
      by rw [Finset.card_singleton, h1, mul_one]; omega⟩
  · have hle : 7 ≤ price * marks T T' C {z} + w z := by
      by_cases h₂ : marks T T' C {z} = 2
      · rw [h₂]; exact hf.twice z hz h₂
      have := Nat.mul_le_mul_left price (show 3 ≤ marks T T' C {z} by omega)
      omega
    exact ⟨0, 0, Run.nil (fun _ _ => hs) (fun _ _ => hs'), Or.inl rfl,
      by rw [Finset.card_singleton]; omega⟩

theorem charge_low (hf : Fees T T' C price w) (hr : r ∈ C) (hc : 1 < C.card)
    (hag : PairsAgree T T' C)
    (hn : NoCherry T T') (hch : NoChain T T') (hA : A ∈ traces T r C) (ha : 1 < A.card)
    (hl : LowLift T C A D) (hl' : LowLift T' C A D') :
    Charged T T' A D D' (price * below T T' C r A + ∑ x ∈ A, w x) := by
  induction A using Finset.strongInductionOn generalizing D D' with
  | _ A ih =>
    obtain ⟨B, hb, E, he, hd, hu⟩ := (traces_binary hr hc).2.2.2.2 A hA ha
    obtain ⟨U, V, hU, hV, hd₁, hu₁⟩ := split_low hr hc hA hb he hd hu hl
    have ht := hag.traces_eq hr
    obtain ⟨U', V', hU', hV', hd₂, hu₂⟩ := split_low hr hc (ht ▸ hA : A ∈ traces T' r C)
      (ht ▸ hb) (ht ▸ he) hd hu hl'
    have hba : B ⊂ A := by
      obtain ⟨z, hz⟩ := ((mem_traces hr).mp he).1
      exact ⟨hu ▸ Finset.subset_union_left, fun h =>
        Finset.disjoint_right.mp hd hz (h (hu ▸ Finset.mem_union_right _ hz))⟩
    have hea : E ⊂ A := by
      obtain ⟨z, hz⟩ := ((mem_traces hr).mp hb).1
      exact ⟨hu ▸ Finset.subset_union_right, fun h =>
        Finset.disjoint_left.mp hd hz (h (hu ▸ Finset.mem_union_left _ hz))⟩
    have hb' := charge_high hf hch hb hr hU hU' (fun h _ _ h₁ h₂ => ih B hba hb h h₁ h₂) hag
    have he' := charge_high hf hch he hr hV hV' (fun h _ _ h₁ h₂ => ih E hea he h h₁ h₂) hag
    rw [below_children hr hc hb he hd hu]
    have hj := join_branches hn hch hb' he' hd hu (mem_lifts.mp hl.1).1 (mem_lifts.mp hl'.1).1
      hd₁ hu₁ hd₂ hu₂
    have hw : ∑ x ∈ A, w x = (∑ x ∈ B, w x) + ∑ x ∈ E, w x := by
      rw [← hu, Finset.sum_union hd]
    rw [hw, Nat.mul_add, add_add_add_comm]
    exact hj

theorem marked_root (hc : 2 < C.card) (hag : PairsAgree T T' C) (hn : NoCherry T T') :
    ∃ z ∈ C, 0 < marks T T' C (C.erase z) := by
  classical
  by_contra! hm
  have hzero : ∀ x ∈ C, marks T T' C {x} = 0 := by
    intro x hx
    have heq : C \ C.erase x = {x} := by ext y; by_cases h : y = x <;> simp [h, hx]
    have hh := hm x hx
    unfold marks at hh
    rw [card_complement_lifts T (Finset.erase_subset _ _),
      card_complement_lifts T' (Finset.erase_subset _ _), heq] at hh
    exact Nat.eq_zero_of_le_zero hh
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have hnC : 1 < C.card := by omega
  let H := traces T r C
  have hh : IsBinaryHierarchy (C.erase r) H := traces_binary hr hnC
  have hs : C.erase r ∈ H.filter (fun A => 1 < A.card) := Finset.mem_filter.mpr
    ⟨hh.1, by rw [Finset.card_erase_of_mem hr]; omega⟩
  obtain ⟨A, ha, hmin⟩ := (H.filter (fun A => 1 < A.card)).exists_min_image Finset.card ⟨_, hs⟩
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨B, hb, E, he, hd, hu⟩ := hh.2.2.2.2 A ha ha'
  have hsum : A.card = B.card + E.card := by rw [← hu, Finset.card_union_of_disjoint hd]
  have hbn := (hh.2.1 B hb).1.card_pos
  have hen := (hh.2.1 E he).1.card_pos
  have small : ∀ U ∈ H, U.card < A.card → U.card = 1 := by
    intro U hU hlt
    have hp := (hh.2.1 U hU).1.card_pos
    by_contra heq
    exact hlt.not_ge (hmin U (Finset.mem_filter.mpr ⟨hU, by omega⟩))
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (small B hb (by omega))
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (small E he (by omega))
  have hx := Finset.singleton_subset_iff.mp ((mem_traces hr).mp hb).2.1
  have hy := Finset.singleton_subset_iff.mp ((mem_traces hr).mp he).2.1
  have sx := marks_zero_lifts (hzero x hx)
  have sy := marks_zero_lifts (hzero y hy)
  have cherry : ∀ {W : UnrootedBinaryTree X}, H = traces W r C → (lifts W C {x}).card ≤ 1 →
      (lifts W C {y}).card ≤ 1 → {x, y} ∈ edgeSplits W := by
    intro W hH h₁ h₂
    obtain ⟨D, hl⟩ := low_lift hr (hH ▸ ha : A ∈ traces W r C)
    obtain ⟨U, V, hU, hV, -, h⟩ := split_low hr hnC (hH ▸ ha) (hH ▸ hb) (hH ▸ he) hd hu hl
    have heqU := Finset.card_le_one.mp h₁ _ hU.1 _ (singleton_lift _ hx)
    have heqV := Finset.card_le_one.mp h₂ _ hV.1 _ (singleton_lift _ hy)
    rw [heqU, heqV, Finset.singleton_union] at h
    exact h.symm ▸ (mem_lifts.mp hl.1).1
  exact hn x y (by simpa using hd) (cherry rfl sx.1 sy.1) (cherry (hag.traces_eq hr) sx.2 sy.2)

theorem below_root (hr : r ∈ C) (hc : 1 < C.card) (hag : PairsAgree T T' C) :
    below T T' C r (C.erase r) + marks T T' C (C.erase r) = ports T C + ports T' C := by
  classical
  have hh := traces_binary (T := T) hr hc
  have he : (traces T r C).filter (· ⊂ C.erase r) = (traces T r C).erase (C.erase r) := by
    ext A
    rw [Finset.mem_filter, Finset.mem_erase, Finset.ssubset_iff_subset_ne]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, (hh.2.1 A h.2).2, h.1⟩⟩
  unfold below
  rw [he, Finset.sum_erase_add _ _ hh.1, marks_sum hag hr hc]

theorem root_high (hr : r ∈ C) (hl : LowLift T C (C.erase r) D) : HighLift T C {r} Dᶜ := by
  have he : C \ C.erase r = {r} := by ext z; by_cases h : z = r <;> simp [h, hr]
  rw [← he]
  refine ⟨(complement_lift (Finset.erase_subset _ _)).mp hl.1, ?_⟩
  intro E hE
  have he' := (complement_lift (D := Eᶜ) (Finset.erase_subset r C)).mpr (by simpa using hE)
  exact fun z hz => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp (hl.2 Eᶜ he' h) hz

theorem charge_component_fees (hf : Fees T T' C price w) (hc : 2 < C.card)
    (hag : PairsAgree T T' C) (hn : NoCherry T T') (hch : NoChain T T') :
    C.card + 9 ≤ price * (ports T C + ports T' C) + ∑ x ∈ C, w x := by
  obtain ⟨r, hr, hp⟩ := marked_root hc hag hn
  have hc₁ : 1 < C.card := by omega
  have ha : C.erase r ∈ traces T r C := (traces_binary hr hc₁).1
  have ha' : C.erase r ∈ traces T' r C := (traces_binary hr hc₁).1
  obtain ⟨D, hd⟩ := low_lift hr ha
  obtain ⟨D', hd'⟩ := low_lift hr ha'
  have hcard := Finset.card_erase_of_mem hr
  obtain ⟨n, v, hrun, hv, hle⟩ := charge_low hf hr hc₁ hag hn hch ha (by omega) hd hd'
  rw [← below_root hr hc₁ hag, Nat.mul_add, ← Finset.sum_erase_add C w hr]
  have hprice := hf.min
  by_cases hmark : marks T T' C (C.erase r) = 1
  · rw [hmark, mul_one]
    have hm : marks T T' C {r} = 1 := by
      have he : C \ C.erase r = {r} := by ext z; by_cases h : z = r <;> simp [h, hr]
      unfold marks at hmark ⊢
      rwa [card_complement_lifts T (Finset.erase_subset _ _),
        card_complement_lifts T' (Finset.erase_subset _ _), he] at hmark
    have hroot := hf.root _ hr _ _ (root_high hr hd) (root_high hr hd') hm n (by simpa using hrun)
    rcases hv with he | ⟨he, hex⟩
    · omega
    unfold marks at hmark
    have hs := short_root_cond hr hd (by omega)
    have hs' := short_root_cond hr hd' (by omega)
    have hrD := notMem_of_mem_clusterSet _ _ (mem_spanClusters.mp (lift_in_span hr ha hd.1)).1
    have hrD' := notMem_of_mem_clusterSet _ _ (mem_spanClusters.mp (lift_in_span hr ha' hd'.1)).1
    have h₃ := (hex.2 r hrD hrD' hs hs').1
    omega
  · have hle' : 7 ≤ price * marks T T' C (C.erase r) + w r := by
      by_cases h₂ : marks T T' C (C.erase r) = 2
      · rw [h₂]
        apply hf.twice r hr
        have he : C \ C.erase r = {r} := by ext z; by_cases h : z = r <;> simp [h, hr]
        unfold marks at h₂ ⊢
        rwa [card_complement_lifts T (Finset.erase_subset _ _),
          card_complement_lifts T' (Finset.erase_subset _ _), he] at h₂
      have := Nat.mul_le_mul_left price (show 3 ≤ marks T T' C (C.erase r) by omega)
      omega
    rcases hv with he | ⟨-, he⟩
    · have := hrun.le_three hch; omega
    · have := he.1; omega

theorem charge_component (hc : 2 < C.card) (hag : PairsAgree T T' C) (hn : NoCherry T T')
    (hch : NoChain T T') : C.card + 9 ≤ 6 * (ports T C + ports T' C) := by
  have hf : Fees T T' C 6 (fun _ => 0) := by
    refine ⟨by decide, fun _ _ _ => by decide, fun x hx _ _ h h' hm => ⟨1,
      (short_leaf_run hx h h' hm.le).extends hch (by decide), by decide⟩, ?_⟩
    intro x hx D E hd he hm n h
    unfold marks at hm
    have hxd := hd.2 _ (singleton_lift T hx) (Finset.mem_singleton_self x)
    have hxe := he.2 _ (singleton_lift T' hx) (Finset.mem_singleton_self x)
    have ext : ∀ {W : UnrootedBinaryTree X} {L}, L ∈ lifts W C {x} → (lifts W C {x}).card ≤ 2 →
        ChainCond W (insert x Lᶜ) := by
      intro W L hL hle
      have heq : insert x Lᶜ = (L.erase x)ᶜ := by ext; simp
      rw [heq]
      exact (short_leaf_lift hx hL hle).flip
    have := (Run.step x h (by simp [hxd]) (by simp [hxe]) (ext hd.1 (by omega))
      (ext he.1 (by omega))).le_three hch
    omega
  simpa using charge_component_fees hf hc hag hn hch

theorem ports_pair_pos (T : UnrootedBinaryTree X) (hn : 3 ≤ Fintype.card X)
    (hc : C.card = 2) : 0 < ports T C := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
  have hx : x ∈ ({x, y} : Finset X) := by simp
  have hy : y ∈ ({x, y} : Finset X) := by simp
  have hb : 2 ≤ (spanClusters T x {x, y}).card := by
    have hne : ({y} : Finset X) ≠ {x}ᶜ := by
      intro e
      have := congrArg Finset.card e
      rw [Finset.card_compl, Finset.card_singleton, Finset.card_singleton] at this
      omega
    exact Finset.one_lt_card_iff.mpr ⟨{y}, {x}ᶜ, mem_spanClusters.mpr
      ⟨cluster_of_split (singleton_mem_edgeSplits T y) (by simp [hxy]),
        ⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩, fun h => hxy (Finset.mem_singleton.mp (h hx))⟩,
      mem_spanClusters.mpr ⟨cluster_of_split (compl_mem_edgeSplits (singleton_mem_edgeSplits T x))
        (by simp), ⟨y, Finset.mem_inter.mpr ⟨hy, by simp [hxy.symm]⟩⟩,
        fun h => Finset.mem_compl.mp (h hx) (by simp)⟩, hne⟩
  have := ports_span T x {x, y}
  omega

theorem component_bound (hX : 3 ≤ Fintype.card X) (hc : C.Nonempty) (hag : PairsAgree T T' C)
    (hn : NoCherry T T') (hch : NoChain T T') : C.card + 9 ≤ 6 * (ports T C + ports T' C) := by
  by_cases h : 2 < C.card
  · exact charge_component h hag hn hch
  by_cases h₂ : C.card = 2
  · have := ports_pair_pos T hX h₂
    have := ports_pair_pos T' hX h₂
    omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by have := hc.card_pos; omega)
  rw [ports_singleton, ports_singleton, Finset.card_singleton]
  decide

/- The preliminary linear estimate from only cherry and chain reduction. -/
theorem basic_linear_bound (hX : 3 ≤ Fintype.card X) (hn : NoCherry T T') (hch : NoChain T T') :
    Fintype.card X + 9 ≤ 15 * mafNumber T T' := by
  obtain ⟨F, hf, he⟩ := optimal T T'
  have hp := combined_ports_budget hf
  rw [isAgreementForest_iff] at hf
  have hsum := Finset.sum_le_sum (s := F.parts) (fun A ha => component_bound hX
    (F.nonempty_of_mem_parts ha) (quartetsAgree_iff_pairsAgree.mp (hf.1 A ha)) hn hch)
  rw [Finset.sum_add_distrib, F.sum_card_parts, Finset.card_univ, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum] at hsum
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
