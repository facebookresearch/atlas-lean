/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelLabels
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The neighbourhood of the short side of a break

Certify a frame from the first few edges of the two other arms of a fork. All the
split conditions ignore the leaf being deleted; it can lie on either side.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open Fork

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D E S L U V W : Finset X} {x a b d u v w : X}

def SideOff (T : UnrootedBinaryTree X) (x : X) (A : Finset X) : Prop :=
  ∃ B, ChainCond T B ∧ ∀ z, z ≠ x → (z ∈ B ↔ z ∈ A)

theorem ChainCond.off (h : ChainCond T A) (x : X) : SideOff T x A :=
  ⟨A, h, fun _ _ => Iff.rfl⟩

theorem SideOff.congr (h : SideOff T x A) (he : ∀ z, z ≠ x → (z ∈ A ↔ z ∈ B)) : SideOff T x B := by
  obtain ⟨D, hd, hm⟩ := h
  exact ⟨D, hd, fun z hz => (hm z hz).trans (he z hz)⟩

theorem SideOff.flip (h : SideOff T x A) : SideOff T x Aᶜ := by
  obtain ⟨D, hd, hm⟩ := h
  exact ⟨Dᶜ, hd.flip, fun z hz => by rw [Finset.mem_compl, Finset.mem_compl, hm z hz]⟩

theorem SideOff.display {f : X → Tag} {r : Region} (h : SideOff T x A)
    (he : ∀ z, z ≠ x → (z ∈ A ↔ r (f z) = true)) : Displays T x f r := by
  obtain ⟨D, hd, hm⟩ := h
  exact ⟨D, hd, fun z hz => (hm z hz).trans (he z hz)⟩

structure Shape (T T' : UnrootedBinaryTree X) (x d u v w : X) (U V W S : Finset X) : Prop where
  distinct : [x, u, v, d, w].Nodup
  outside : Disjoint ({u, v, d, w} : Finset X) U
  sv : Disjoint ({u, v, d, w} : Finset X) V
  sw : Disjoint ({u, v, d, w} : Finset X) W
  vw : Disjoint V W
  sides : S = insert x (insert d (insert v (insert u (insert w (V ∪ W)))))
  l₀ : SideOff T x U
  l₁ : SideOff T x (insert u U)
  l₂ : SideOff T x (insert v (insert u U))
  l₃ : SideOff T x (insert d (insert v (insert u U)))
  l₄ : SideOff T x (insert w (insert d (insert v (insert u U))))
  r₀ : SideOff T' x Sᶜ
  r₁ : SideOff T' x (insert d Sᶜ)
  r₂ : SideOff T' x V
  r₃ : SideOff T' x (insert u V)
  r₄ : SideOff T' x (insert v (insert u V))
  r₅ : SideOff T' x W
  r₆ : SideOff T' x (insert w W)

theorem Shape.agree (h : Shape T T' x d u v w U V W S) : PairsAgree T T' {u, v, d, w} := by
  obtain ⟨D, hd, hm⟩ := h.l₂
  obtain ⟨E, he, hn⟩ := h.r₄
  have hh := h.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hh
  obtain ⟨⟨hxu, hxv, hxd, hxw⟩, ⟨huv, hud, huw⟩, ⟨hvd, hvw⟩, hdw, -⟩ := hh
  have pair : ∀ {Z R : Finset X} {Q : UnrootedBinaryTree X},
      Disjoint ({u, v, d, w} : Finset X) R → ChainCond Q Z →
      (∀ z, z ≠ x → (z ∈ Z ↔ z ∈ insert v (insert u R))) → Separates Q {u, v} {d, w} := by
    intro Z R Q hdis hc hz
    have h₁ : u ∈ Z := (hz u (Ne.symm hxu)).mpr (by simp)
    have h₂ : v ∈ Z := (hz v (Ne.symm hxv)).mpr (by simp)
    have h₃ : d ∉ Z := by
      rw [hz d (Ne.symm hxd)]
      simp [Ne.symm hvd, Ne.symm hud, Finset.disjoint_left.mp hdis (show d ∈ _ by simp)]
    have h₄ : w ∉ Z := by
      rw [hz w (Ne.symm hxw)]
      simp [Ne.symm hvw, Ne.symm huw, Finset.disjoint_left.mp hdis (show w ∈ _ by simp)]
    exact ⟨Z, hc.mem h₁ h₃, by simp [Finset.insert_subset_iff, h₁, h₂],
      by simp [Finset.insert_subset_iff, h₃, h₄]⟩
  have ht := pair h.outside hd hm
  have ht' := pair h.sv he hn
  have key : ∀ {Q : UnrootedBinaryTree X}, Separates Q {u, v} {d, w} → ∀ A B : Finset X,
      A ⊆ {u, v, d, w} → B ⊆ {u, v, d, w} → A.card = 2 → B.card = 2 → Disjoint A B →
      Separates Q A B → (A = {u, v} ∧ B = {d, w}) ∨ (A = {d, w} ∧ B = {u, v}) := by
    intro Q h A B ha hb ha' hb' hdis hs
    have hcard : ({u, v, d, w} : Finset X).card = 4 := by simp [huv, hud, huw, hvd, hvw, hdw]
    have heq := Finset.eq_of_subset_of_card_le (Finset.union_subset ha hb)
      (by rw [hcard, Finset.card_union_of_disjoint hdis, ha', hb'])
    have has : ∀ z ∈ ({u, v, d, w} : Finset X), z ∈ A ∨ z ∈ B :=
      fun z hz => Finset.mem_union.mp (heq.symm ▸ hz)
    have sub : ∀ {M N : Finset X}, M.card = 2 → N.card = 2 → Disjoint M N → Separates Q M N →
        (∀ z ∈ ({u, v, d, w} : Finset X), z ∈ M ∨ z ∈ N) → u ∈ M → M = {u, v} ∧ N = {d, w} := by
      intro M N hM hN hmn hsep hmem hu
      have hv : v ∈ M := by
        by_contra hv
        have hv' := (hmem v (by simp)).resolve_left hv
        obtain ⟨Z, hz, hi, ho⟩ := hsep
        obtain ⟨Y, hy, hy₁, hy₂⟩ := h
        have inY : u ∈ Y := hy₁ (by simp)
        have inY' : v ∈ Y := hy₁ (by simp)
        have hzM : ∃ y ∈ M, y ≠ u := by
          by_contra! h
          have hsub : M ⊆ {u} := fun _ hm => Finset.mem_singleton.mpr (h _ hm)
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
        obtain ⟨y, hmy, hyu⟩ := hzM
        obtain ⟨z, hnz, hzv⟩ : ∃ z ∈ N, z ≠ v := by
          by_contra! h
          have hsub : N ⊆ {v} := fun _ hm => Finset.mem_singleton.mpr (h _ hm)
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
        have hout : ∀ y ∈ M ∪ N, y ≠ u → y ≠ v → y ∉ Y := by
          have he : ({u, v, d, w} : Finset X) ⊆ M ∪ N :=
            fun z hz => Finset.mem_union.mpr (hmem z hz)
          have htot := Finset.eq_of_subset_of_card_le he
            (by rw [Finset.card_union_of_disjoint hmn, hM, hN, hcard])
          intro t ht htu htv
          rw [← htot, Finset.mem_insert, Finset.mem_insert, or_iff_right htu,
            or_iff_right htv] at ht
          exact Finset.mem_compl.mp (hy₂ ht)
        exact not_four hz hy (hi hu) inY (hi hmy) (hout _ (Finset.mem_union_left _ hmy) hyu
            (fun e => hv (e ▸ hmy))) (Finset.mem_compl.mp (ho hv')) inY'
          (Finset.mem_compl.mp (ho hnz)) (hout _ (Finset.mem_union_right _ hnz)
            (fun e => Finset.disjoint_left.mp hmn hu (e ▸ hnz)) hzv)
      have he : M = {u, v} := (Finset.eq_of_subset_of_card_le
        (show ({u, v} : Finset X) ⊆ M by simp [Finset.insert_subset_iff, hu, hv])
          (by rw [hM, Finset.card_pair huv])).symm
      rw [he] at hmn
      have hd' := (hmem d (by simp)).resolve_left (by simp [he, Ne.symm hud, Ne.symm hvd])
      have hw' := (hmem w (by simp)).resolve_left (by simp [he, Ne.symm huw, Ne.symm hvw])
      exact ⟨he, (Finset.eq_of_subset_of_card_le (show ({d, w} : Finset X) ⊆ N by
        simp [Finset.insert_subset_iff, hd', hw']) (by rw [hN, Finset.card_pair hdw])).symm⟩
    rcases has u (by simp) with hu | hu
    · exact Or.inl (sub ha' hb' hdis hs has hu)
    · exact Or.inr (sub hb' ha' hdis.symm hs.symm (fun z hz => (has z hz).symm) hu).symm
  intro A ha B hb hm hn hdis
  constructor
  · intro h
    rcases key ht _ _ ha hb hm hn hdis h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ht', ht'.symm]
  · intro h
    rcases key ht' _ _ ha hb hm hn hdis h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ht, ht.symm]

theorem Shape.hasFrame (h : Shape T T' x d u v w U V W S) (ha : a ∈ U) (hb : b ∈ U)
    (ha' : a ∉ S) (hb' : b ∉ S) : HasFrame T T' x a b S := by
  let f := assignTags x u v d w U V S 0
  let K : Finset X := {u, v, d, w}
  have hnd := h.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hxu, hxv, hxd, hxw⟩, ⟨huv, hud, huw⟩, ⟨hvd, hvw⟩, hdw, -⟩ := hnd
  have hu : f u = 6 := by simp [f, assignTags, Ne.symm hxu]
  have hv : f v = 7 := by simp [f, assignTags, Ne.symm hxv, Ne.symm huv]
  have hd : f d = 8 := by simp [f, assignTags, Ne.symm hxd, Ne.symm hud, Ne.symm hvd]
  have hw : f w = 9 := by simp [f, assignTags, Ne.symm hxw, Ne.symm huw, Ne.symm hvw, Ne.symm hdw]
  have hxS : x ∈ S := by rw [h.sides]; simp
  have hKS : K ⊆ S := by rw [h.sides]; simp [K, Finset.insert_subset_iff]
  have ineq : ∀ z, z ≠ x → z ∉ K → (z ∈ S ↔ z ∈ V ∨ z ∈ W) := by
    intro z hz hn
    simp [K] at hn
    simp [h.sides, hz, hn]
  have shape : ∀ z, z ≠ x → z ∉ K →
      f z = (if z ∈ U then (if z ∈ S then (if z ∈ V then 1 else 2) else 0)
        else if z ∈ S then (if z ∈ V then 4 else 5) else 3) := by
    intro z hz hn
    simp [K] at hn
    simp [f, assignTags, hz, hn]
  have out : ∀ z, z ≠ x → z ∉ K → inside (f z) = false := by
    intro z hz hn
    rw [shape z hz hn]; split_ifs <;> rfl
  have zero : ∀ z ∈ U, z ∉ S → f z = 0 := by
    intro z hz hn
    have n₁ : z ≠ x := fun e => hn (e.symm ▸ hxS)
    rw [shape z n₁ (fun h => hn (hKS h))]
    simp [hz, hn]
  have hcore : coreSet x f = K := by
    ext z
    rw [mem_coreSet]
    constructor
    · exact fun he => by_contra fun hn => Bool.false_ne_true ((out z he.1 hn).symm.trans he.2)
    · intro he
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨Ne.symm hxu, by rw [hu]; rfl⟩
      · exact ⟨Ne.symm hxv, by rw [hv]; rfl⟩
      · exact ⟨Ne.symm hxd, by rw [hd]; rfl⟩
      · exact ⟨Ne.symm hxw, by rw [hw]; rfl⟩
  have hrow : ∀ z, z ≠ x → (z ∈ U ↔ row 0 (f z) = true) ∧
      (z ∈ insert u U ↔ row 1 (f z) = true) ∧
      (z ∈ insert v (insert u U) ↔ row 2 (f z) = true) ∧
      (z ∈ insert d (insert v (insert u U)) ↔ row 3 (f z) = true) ∧
      (z ∈ insert w (insert d (insert v (insert u U))) ↔ row 4 (f z) = true) := by
    intro z hz
    by_cases hn : z ∈ K
    · have ho := Finset.disjoint_left.mp h.outside hn
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl <;>
        simp [hu, hv, hd, hw, ho, row, inside, huv, hud, huw, hvd, hvw, hdw,
          Ne.symm huv, Ne.symm hud, Ne.symm huw, Ne.symm hvd, Ne.symm hvw, Ne.symm hdw]
    rw [shape z hz hn]
    simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    split_ifs <;> simp_all only [Finset.mem_insert, false_or,
      hn.1, hn.2.1, hn.2.2.1, hn.2.2.2] <;> decide
  have hcol : ∀ z, z ≠ x → (z ∈ Sᶜ ↔ col 0 (f z) = true) ∧
      (z ∈ insert d Sᶜ ↔ col 1 (f z) = true) ∧ (z ∈ V ↔ col 2 (f z) = true) ∧
      (z ∈ insert u V ↔ col 3 (f z) = true) ∧ (z ∈ insert v (insert u V) ↔ col 4 (f z) = true) ∧
      (z ∈ W ↔ col 5 (f z) = true) ∧ (z ∈ insert w W ↔ col 6 (f z) = true) := by
    intro z hz
    by_cases hn : z ∈ K
    · have h₁ := Finset.disjoint_left.mp h.sv hn
      have h₂ := Finset.disjoint_left.mp h.sw hn
      have h₃ := hKS hn
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl <;>
        simp [hu, hv, hd, hw, h₁, h₂, h₃, col, huv, hud, huw, hvd, hvw, hdw,
          Ne.symm huv, Ne.symm hud, Ne.symm huw, Ne.symm hvd, Ne.symm hvw, Ne.symm hdw]
    rw [shape z hz hn]
    have heq := ineq z hz hn
    have hn' : z ∈ V → z ∉ W := fun hz => Finset.disjoint_left.mp h.vw hz
    simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [Finset.mem_insert, Finset.mem_compl, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, false_or]
    split_ifs <;> simp [col] <;> tauto
  refine ⟨f, ⟨?_, ?_, ?_, ?_, ?_⟩, zero a ha ha', zero b hb hb', ?_⟩
  · intro i
    fin_cases i
    · exact h.l₀.display fun z hz => (hrow z hz).1
    · exact h.l₁.display fun z hz => (hrow z hz).2.1
    · exact h.l₂.display fun z hz => (hrow z hz).2.2.1
    · exact h.l₃.display fun z hz => (hrow z hz).2.2.2.1
    · exact h.l₄.display fun z hz => (hrow z hz).2.2.2.2
  · intro i
    fin_cases i
    · exact h.r₀.display fun z hz => (hcol z hz).1
    · exact h.r₁.display fun z hz => (hcol z hz).2.1
    · exact h.r₂.display fun z hz => (hcol z hz).2.2.1
    · exact h.r₃.display fun z hz => (hcol z hz).2.2.2.1
    · exact h.r₄.display fun z hz => (hcol z hz).2.2.2.2.1
    · exact h.r₅.display fun z hz => (hcol z hz).2.2.2.2.2.1
    · exact h.r₆.display fun z hz => (hcol z hz).2.2.2.2.2.2
  · intro i hi
    have htag : ∀ i, inside i = true → i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by decide
    rcases htag _ hi with rfl | rfl | rfl | rfl
    exacts [⟨u, Ne.symm hxu, hu⟩, ⟨v, Ne.symm hxv, hv⟩, ⟨d, Ne.symm hxd, hd⟩, ⟨w, Ne.symm hxw, hw⟩]
  · intro z y hz hy hi he
    have hzK : z ∈ K := hcore ▸ mem_coreSet.mpr ⟨hz, hi⟩
    have hyK : y ∈ K := hcore ▸ mem_coreSet.mpr ⟨hy, by rwa [← he]⟩
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hzK hyK
    rcases hzK with rfl | rfl | rfl | rfl <;> rcases hyK with rfl | rfl | rfl | rfl <;>
      first | rfl | simp [hu, hv, hd, hw] at he
  · rw [hcore]
    exact h.agree
  · intro z hz
    have he := (hcol z hz).1
    rw [Finset.mem_compl] at he
    simpa using not_congr he

end WantedExt.Biology.TBRKernelWanted.Kernel
