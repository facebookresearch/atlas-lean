/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.AgreementForestMetric
import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import Domains.Biology.ComputationalBiology.TBRAgreementForest

/-!
# Agreement forests through edge splits

The trees agree on a component when they separate the same pairs of its leaves.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open Cslib.Bioinformatics.Phylogenetics.BranchLengthScore (edgeSide_mem_edgeSplits edgeSide_of_leaf)

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Deleted leaves and chains -/

/- `T₁` is `T` with the leaf `x` deleted and the other taxa renamed along `e`: the image of `e`
is the set of taxa other than `x`, and the edge splits of `T₁` are the nonempty proper traces of
the edge splits of `T`. -/
def DeletesTo {Y : Type} [Fintype Y] [DecidableEq Y] (T : UnrootedBinaryTree X) (x : X)
    (e : Y ↪ X) (T₁ : UnrootedBinaryTree Y) : Prop :=
  (∀ z, z ≠ x ↔ ∃ y, e y = z) ∧
    ∀ A : Finset Y, A ∈ edgeSplits T₁ ↔
      A.Nonempty ∧ Aᶜ.Nonempty ∧ ∃ C ∈ edgeSplits T, A.map e = C.erase x

/- The list `a` of distinct taxa is a chain of `T` with side `L` (disjoint from `a`): `L`
followed by every prefix of `a` is an edge split of `T`, whenever it is nonempty and proper. -/
def IsChain (T : UnrootedBinaryTree X) (L : Finset X) (a : List X) : Prop :=
  a.Nodup ∧ (∀ z ∈ a, z ∉ L) ∧ ∀ i ≤ a.length, (L ∪ (a.take i).toFinset).Nonempty →
    (L ∪ (a.take i).toFinset)ᶜ.Nonempty → L ∪ (a.take i).toFinset ∈ edgeSplits T


/-! ### Agreement forests through edge splits -/

/- Some edge split of `T` has `A` on one side and `B` on the other. -/
def Separates (T : UnrootedBinaryTree X) (A B : Finset X) : Prop :=
  ∃ C ∈ edgeSplits T, A ⊆ C ∧ B ⊆ Cᶜ

/- `T` and `T'` display the same quartets on any four distinct taxa of `L`. -/
def QuartetsAgree (T T' : UnrootedBinaryTree X) (L : Finset X) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, [a, b, c, d].Nodup →
    (DisplaysQuartet T a b c d ↔ DisplaysQuartet T' a b c d)

/- A quartet is displayed when its two pairs are separated. -/
theorem displaysQuartet_iff_separates (T : UnrootedBinaryTree X) (a b c d : X) :
    DisplaysQuartet T a b c d ↔ Separates T {a, b} {c, d} := by
  simp only [DisplaysQuartet, Separates, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_compl, and_assoc]

/- **Agreement forests through edge splits.** A partition is an agreement forest exactly when
the quartets agree on each part and any two parts are separated by an edge in both trees. -/
theorem isAgreementForest_iff {T T' : UnrootedBinaryTree X}
    {F : Finpartition (Finset.univ : Finset X)} :
    IsAgreementForest T T' F ↔ (∀ L ∈ F.parts, QuartetsAgree T T' L) ∧
      ∀ L ∈ F.parts, ∀ L' ∈ F.parts, L ≠ L' → Separates T L L' ∧ Separates T' L L' := by
  refine and_congr Iff.rfl (forall₂_congr fun L hL => forall₂_congr fun L' hL' => ?_)
  refine imp_congr_right fun _ => and_congr ?_ ?_
  · exact disjoint_spanVerts_iff_exists_split (F.nonempty_of_mem_parts hL)
      (F.nonempty_of_mem_parts hL')
  · exact disjoint_spanVerts_iff_exists_split (F.nonempty_of_mem_parts hL)
      (F.nonempty_of_mem_parts hL')

omit [Fintype X] [DecidableEq X] in
/- Every unrooted binary tree has a taxon. -/
theorem nonempty_taxa (T : UnrootedBinaryTree X) : Nonempty X := by
  obtain ⟨v⟩ := T.isTree.connected.nonempty
  have hnt : Nontrivial T.V := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have h0 : T.G.degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact (T.G.mem_neighborFinset v w).mp hw |>.ne (Subsingleton.elim v w)
    have := T.degree_eq_three v (by omega)
    omega
  obtain ⟨w, hw⟩ := T.isTree.exists_vert_degree_one_of_nontrivial
  exact ⟨T.label.symm ⟨w, hw⟩⟩

/- The pendant edge of a taxon gives the singleton split. -/
theorem singleton_mem_edgeSplits (T : UnrootedBinaryTree X) (x : X) : {x} ∈ edgeSplits T := by
  have hdeg : T.G.degree (T.label x) = 1 := (T.label x).2
  obtain ⟨p, hp⟩ : ∃ p, T.G.Adj (T.label x) p := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
    obtain ⟨p, hp⟩ := hdeg
    exact ⟨p, (T.G.mem_neighborFinset _ p).mp (hp ▸ Finset.mem_singleton_self p)⟩
  rw [← edgeSide_of_leaf T hp.symm]
  exact edgeSide_mem_edgeSplits T hp.symm

/- Distinct taxa are separated by the pendant edge of either. -/
theorem separates_singleton (T : UnrootedBinaryTree X) {x : X} {B : Finset X} (hx : x ∉ B) :
    Separates T {x} B :=
  ⟨{x}, singleton_mem_edgeSplits T x, le_rfl, fun b hb => by
    rw [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hx hb⟩

/- The maximum agreement forest number depends only on the edge splits of the two trees. -/
theorem mafNumber_congr {T T' U U' : UnrootedBinaryTree X} (h : edgeSplits T = edgeSplits U)
    (h' : edgeSplits T' = edgeSplits U') : mafNumber T T' = mafNumber U U' := by
  have hF : ∀ F : Finpartition (Finset.univ : Finset X),
      IsAgreementForest T T' F ↔ IsAgreementForest U U' F := by
    intro F
    simp only [isAgreementForest_iff, QuartetsAgree, DisplaysQuartet, Separates, h, h']
  unfold mafNumber
  simp_rw [hF]

/- Edge splits are nonempty. -/
theorem nonempty_of_mem_edgeSplits {T : UnrootedBinaryTree X} {A : Finset X}
    (hA : A ∈ edgeSplits T) : A.Nonempty := by
  obtain ⟨a⟩ := nonempty_taxa T
  rw [← splitSet_eq_edgeSplits T a, splitSet, Finset.mem_union, Finset.mem_image] at hA
  rcases hA with hA | ⟨C, hC, rfl⟩
  · exact ((isBinaryHierarchy_clusterSet T a).2.1 A hA).1
  · exact ⟨a, Finset.mem_compl.mpr (notMem_of_mem_clusterSet T a hC)⟩

/- Edge splits are proper. -/
theorem compl_nonempty_of_mem_edgeSplits {T : UnrootedBinaryTree X} {A : Finset X}
    (hA : A ∈ edgeSplits T) : Aᶜ.Nonempty :=
  nonempty_of_mem_edgeSplits (compl_mem_edgeSplits hA)

/- An agreement forest has at least `mafNumber T T' + 1` parts. -/
theorem mafNumber_succ_le {T T' : UnrootedBinaryTree X}
    {F : Finpartition (Finset.univ : Finset X)} (hF : IsAgreementForest T T' F) :
    mafNumber T T' + 1 ≤ F.parts.card := by
  have := nonempty_taxa T
  obtain ⟨a⟩ := this
  obtain ⟨L, hL, -⟩ := F.exists_mem (Finset.mem_univ a)
  have hpos : 0 < F.parts.card := Finset.card_pos.mpr ⟨L, hL⟩
  have h : mafNumber T T' ≤ F.parts.card - 1 :=
    Nat.sInf_le ⟨F, hF, (Nat.sub_add_cancel hpos).symm⟩
  omega

/-! ### Separation and quartets -/

theorem Separates.mono {T : UnrootedBinaryTree X} {A B A' B' : Finset X} (h : Separates T A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : Separates T A' B' := by
  obtain ⟨C, hC, hAC, hBC⟩ := h
  exact ⟨C, hC, hA.trans hAC, hB.trans hBC⟩

theorem Separates.symm {T : UnrootedBinaryTree X} {A B : Finset X} (h : Separates T A B) :
    Separates T B A := by
  obtain ⟨C, hC, hAC, hBC⟩ := h
  exact ⟨Cᶜ, compl_mem_edgeSplits hC, hBC, by rw [compl_compl]; exact hAC⟩

/- Taxa on both sides of a split cannot be separated the other way: at most one way to
separate four taxa into two pairs. -/
theorem not_separates_of_separates {T : UnrootedBinaryTree X} {a b c d : X}
    (h : Separates T {a, b} {c, d}) : ¬ Separates T {a, c} {b, d} := by
  rintro ⟨D, hD, hacD, hbdD⟩
  obtain ⟨C, hC, habC, hcdC⟩ := h
  have hab := Finset.insert_subset_iff.mp habC
  have hcd := Finset.insert_subset_iff.mp hcdC
  have hac := Finset.insert_subset_iff.mp hacD
  have hbd := Finset.insert_subset_iff.mp hbdD
  simp only [Finset.singleton_subset_iff, Finset.mem_compl] at hab hcd hac hbd
  rcases compatible_of_mem_edgeSplits hC hD with h | h | h | h
  · exact Finset.disjoint_left.mp h hab.1 hac.1
  · exact Finset.disjoint_left.mp h hab.2 (Finset.mem_compl.mpr hbd.1)
  · exact Finset.disjoint_left.mp h (Finset.mem_compl.mpr hcd.1) hac.2
  · exact Finset.disjoint_left.mp h (Finset.mem_compl.mpr hcd.2) (Finset.mem_compl.mpr hbd.2)

/- Moving `x` next to its cherry partner `y` keeps a separation from a set avoiding both. -/
theorem separates_insert_cherry {T : UnrootedBinaryTree X} {x y : X} {A B : Finset X}
    (hK : {x, y} ∈ edgeSplits T) (hy : y ∈ A) (hxB : x ∉ B) (hyB : y ∉ B) (hB : B.Nonempty)
    (h : Separates T A B) : Separates T (insert x A) B := by
  obtain ⟨C, hC, hAC, hBC⟩ := h
  have hBK : ∀ b ∈ B, b ∉ ({x, y} : Finset X) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hxB (e ▸ hb), fun e => hyB (e ▸ hb)⟩
  by_cases hx : x ∈ C
  · exact ⟨C, hC, Finset.insert_subset hx hAC, hBC⟩
  · have hCK : C ⊆ {x, y} := by
      obtain ⟨b, hb⟩ := hB
      rcases compatible_of_mem_edgeSplits hK hC with h | h | h | h
      · exact absurd (hAC hy) (Finset.disjoint_left.mp h (by simp))
      · exact absurd (Finset.mem_compl.mpr hx) (Finset.disjoint_left.mp h (by simp))
      · intro z hz
        by_contra hzK
        exact Finset.disjoint_left.mp h (Finset.mem_compl.mpr hzK) hz
      · exact absurd (hBC hb) (Finset.disjoint_left.mp h (Finset.mem_compl.mpr (hBK b hb)))
    refine ⟨{x, y}, hK, ?_, fun b hb => Finset.mem_compl.mpr (hBK b hb)⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]
      exact Finset.mem_insert_self x {y}
    · have := hCK (hAC h)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact absurd (h' ▸ hAC h) hx
      · rw [h']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)

/- With `x` and `y` a cherry, a separation of a set containing `x` but not `y` from a set
avoiding both survives replacing `x` by `y`. -/
theorem separates_swap_cherry {T : UnrootedBinaryTree X} {x y : X} {A B : Finset X}
    (hK : {x, y} ∈ edgeSplits T) (hx : x ∈ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hB : B.Nonempty) (h : Separates T A B) : Separates T (insert y (A.erase x)) B := by
  have hK' : {y, x} ∈ edgeSplits T := by rw [Finset.pair_comm]; exact hK
  by_cases hAx : A.erase x = ∅
  · rw [hAx, insert_empty_eq]
    exact separates_singleton T hyB
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hAx
    obtain ⟨C, hC, hAC, hBC⟩ := h
    have hyC : y ∈ C := by
      obtain ⟨b, hb⟩ := hB
      have hax := Finset.ne_of_mem_erase ha
      have haA := Finset.mem_of_mem_erase ha
      have hay : a ≠ y := fun e => hyA (e ▸ haA)
      by_contra hyC
      rcases compatible_of_mem_edgeSplits hK hC with h | h | h | h
      · exact Finset.disjoint_left.mp h (by simp) (hAC hx)
      · exact Finset.disjoint_left.mp h (by simp) (Finset.mem_compl.mpr hyC)
      · exact Finset.disjoint_left.mp h (by simp [hax, hay]) (hAC haA)
      · refine Finset.disjoint_left.mp h ?_ (hBC hb)
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hxB (e ▸ hb), fun e => hyB (e ▸ hb)⟩
    exact ⟨C, hC, Finset.insert_subset hyC ((Finset.erase_subset x A).trans hAC), hBC⟩

omit [Fintype X] in
/- A two-element set containing `x` is `{x, a}` for some `a ≠ x`. -/
theorem exists_eq_pair_of_mem {A : Finset X} {x : X} (h : A.card = 2) (hx : x ∈ A) :
    ∃ a, a ≠ x ∧ A = {x, a} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, h] :
    (A.erase x).card = 1)
  refine ⟨a, fun e => ?_, ?_⟩
  · have : a ∈ A.erase x := ha ▸ Finset.mem_singleton_self a
    exact Finset.ne_of_mem_erase this e
  · rw [← ha, Finset.insert_erase hx]

/- `T` and `T'` separate the same disjoint pairs of taxa of `L`. -/
def PairsAgree (T T' : UnrootedBinaryTree X) (L : Finset X) : Prop :=
  ∀ A ⊆ L, ∀ B ⊆ L, A.card = 2 → B.card = 2 → Disjoint A B → (Separates T A B ↔ Separates T' A B)

/- Quartet agreement is agreement on separated pairs. -/
theorem quartetsAgree_iff_pairsAgree {T T' : UnrootedBinaryTree X} {L : Finset X} :
    QuartetsAgree T T' L ↔ PairsAgree T T' L := by
  constructor
  · intro h A hA B hB hAc hBc hAB
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hAc
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hBc
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hA hB
    have hn : [a, b, c, d].Nodup := by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right,
        Finset.disjoint_singleton, Finset.mem_insert, Finset.mem_singleton, not_or] at hAB
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      tauto
    rw [← displaysQuartet_iff_separates, ← displaysQuartet_iff_separates]
    exact h a hA.1 b hA.2 c hB.1 d hB.2 hn
  · intro h a ha b hb c hc d hd hn
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    rw [displaysQuartet_iff_separates, displaysQuartet_iff_separates]
    refine h {a, b} (by simp [Finset.insert_subset_iff, ha, hb]) {c, d}
      (by simp [Finset.insert_subset_iff, hc, hd]) (Finset.card_pair (by tauto))
      (Finset.card_pair (by tauto)) ?_
    simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right,
      Finset.disjoint_singleton, Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto

/- Adding `x` to a set holding its common cherry partner `y` keeps the trees in agreement. -/
theorem pairsAgree_insert_cherry {T T' : UnrootedBinaryTree X} {x y : X} {M : Finset X}
    (hK : {x, y} ∈ edgeSplits T) (hK' : {x, y} ∈ edgeSplits T') (hy : y ∈ M) (hx : x ∉ M)
    (h : PairsAgree T T' M) : PairsAgree T T' (insert x M) := by
  have hxy : x ≠ y := fun e => hx (e ▸ hy)
  -- the case `x ∈ A`
  have key : ∀ A ⊆ insert x M, ∀ B ⊆ insert x M, A.card = 2 → B.card = 2 → Disjoint A B →
      x ∈ A → (Separates T A B ↔ Separates T' A B) := by
    intro A hA B hB hAc hBc hAB hxA
    have hxB : x ∉ B := Finset.disjoint_left.mp hAB hxA
    have hBM : B ⊆ M := fun z hz => (Finset.mem_insert.mp (hB hz)).resolve_left
      (fun e => hxB (e ▸ hz))
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hyA : y ∈ A
    · have hA' : A = {x, y} := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hAc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hyA
        rcases hxA with rfl | rfl <;> rcases hyA with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact Finset.pair_comm _ _
        · exact absurd rfl hxy
      subst hA'
      have hyB : y ∉ B := Finset.disjoint_left.mp hAB (by simp)
      have hBK : B ⊆ ({x, y} : Finset X)ᶜ := fun z hz => by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hxB (e ▸ hz), fun e => hyB (e ▸ hz)⟩
      exact iff_of_true ⟨_, hK, le_rfl, hBK⟩ ⟨_, hK', le_rfl, hBK⟩
    by_cases hyB : y ∈ B
    · -- `A = {x, a}`, `B = {y, b}`: neither tree separates them
      obtain ⟨a, hax, rfl⟩ := exists_eq_pair_of_mem hAc hxA
      obtain ⟨b, hby, rfl⟩ := exists_eq_pair_of_mem hBc hyB
      have hay : a ≠ y := fun e => hyA (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
      have hbx : b ≠ x := fun e => hxB (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have no : ∀ U : UnrootedBinaryTree X, {x, y} ∈ edgeSplits U →
          ¬ Separates U {x, a} {y, b} := by
        intro U hU
        refine not_separates_of_separates ⟨_, hU, le_rfl, ?_⟩
        intro z hz
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz ⊢
        rcases hz with rfl | rfl
        · exact ⟨hax, hay⟩
        · exact ⟨hbx, hby⟩
      exact iff_of_false (no T hK) (no T' hK')
    · have hAM : insert y (A.erase x) ⊆ M := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        · exact (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hz))).resolve_left
            (Finset.ne_of_mem_erase hz)
      have hAc' : (insert y (A.erase x)).card = 2 := by
        rw [Finset.card_insert_of_notMem (fun h => hyA (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hxA, hAc]
      have hAB' : Disjoint (insert y (A.erase x)) B := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hyB, Finset.disjoint_of_subset_left (Finset.erase_subset x A) hAB⟩
      have hback : ∀ U : UnrootedBinaryTree X, {x, y} ∈ edgeSplits U →
          (Separates U A B ↔ Separates U (insert y (A.erase x)) B) := by
        intro U hU
        have hU' : {y, x} ∈ edgeSplits U := by rw [Finset.pair_comm]; exact hU
        constructor
        · exact separates_swap_cherry hU hxA hyA hxB hyB hBne
        · intro hs
          have := separates_swap_cherry hU' (Finset.mem_insert_self y _)
            (fun h => hx (by
              rcases Finset.mem_insert.mp h with h | h
              · exact absurd h hxy
              · exact absurd rfl (Finset.ne_of_mem_erase h))) hyB hxB hBne hs
          rwa [Finset.erase_insert (fun h => hyA (Finset.mem_of_mem_erase h)),
            Finset.insert_erase hxA] at this
      rw [hback T hK, hback T' hK']
      exact h _ hAM B hBM hAc' hBc hAB'
  intro A hA B hB hAc hBc hAB
  by_cases hxA : x ∈ A
  · exact key A hA B hB hAc hBc hAB hxA
  by_cases hxB : x ∈ B
  · exact ⟨fun hs => (key B hB A hA hBc hAc hAB.symm hxB |>.mp hs.symm).symm,
      fun hs => (key B hB A hA hBc hAc hAB.symm hxB |>.mpr hs.symm).symm⟩
  · have hAM : A ⊆ M := fun z hz => (Finset.mem_insert.mp (hA hz)).resolve_left
      (fun e => hxA (e ▸ hz))
    have hBM : B ⊆ M := fun z hz => (Finset.mem_insert.mp (hB hz)).resolve_left
      (fun e => hxB (e ▸ hz))
    exact h A hAM B hBM hAc hBc hAB

/-! ### Deleting a leaf -/

section Delete

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/- The taxa of `Y` whose image under `e` lies in `C`. -/
def pull (e : Y ↪ X) (C : Finset X) : Finset Y := Finset.univ.filter fun y => e y ∈ C

omit [Fintype X] [DecidableEq Y] in
theorem mem_pull {e : Y ↪ X} {C : Finset X} {y : Y} : y ∈ pull e C ↔ e y ∈ C := by
  simp [pull]

omit [Fintype X] [DecidableEq Y] in
theorem pull_map (e : Y ↪ X) (A : Finset Y) : pull e (A.map e) = A := by
  ext y
  simp [mem_pull]

omit [Fintype X] [DecidableEq Y] in
theorem map_pull_subset (e : Y ↪ X) (C : Finset X) : (pull e C).map e ⊆ C := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
  exact mem_pull.mp hy

omit [Fintype X] [DecidableEq Y] in
/- Pulling back and pushing forward a set of taxa only loses the deleted taxon. -/
theorem map_pull {e : Y ↪ X} {x : X} (hx : ∀ z, z ≠ x ↔ ∃ y, e y = z) (C : Finset X) :
    (pull e C).map e = C.erase x := by
  ext z
  simp only [Finset.mem_map, mem_pull, Finset.mem_erase]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(hx (e y)).2 ⟨y, rfl⟩, hy⟩
  · rintro ⟨hzx, hz⟩
    obtain ⟨y, rfl⟩ := (hx z).1 hzx
    exact ⟨y, hz, rfl⟩

variable {T T' : UnrootedBinaryTree X} {T₁ T₁' : UnrootedBinaryTree Y} {x : X} {e : Y ↪ X}

/- Separation of nonempty sets transfers along a deleted leaf. -/
theorem separates_deletesTo (hd : DeletesTo T x e T₁) {A B : Finset Y} (hA : A.Nonempty)
    (hB : B.Nonempty) : Separates T₁ A B ↔ Separates T (A.map e) (B.map e) := by
  constructor
  · rintro ⟨S, hS, hAS, hBS⟩
    obtain ⟨-, -, C, hC, hSC⟩ := (hd.2 S).1 hS
    refine ⟨C, hC, ?_, ?_⟩
    · intro z hz
      have : z ∈ S.map e := Finset.map_subset_map.mpr hAS hz
      rw [hSC] at this
      exact Finset.mem_of_mem_erase this
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      rw [Finset.mem_compl]
      intro hC'
      have : e y ∈ C.erase x := Finset.mem_erase.mpr ⟨(hd.1 (e y)).2 ⟨y, rfl⟩, hC'⟩
      rw [← hSC] at this
      obtain ⟨y', hy', he⟩ := Finset.mem_map.mp this
      rw [e.injective he] at hy'
      exact Finset.mem_compl.mp (hBS hy) hy'
  · rintro ⟨C, hC, hAC, hBC⟩
    have hA' : A ⊆ pull e C := fun a ha => mem_pull.mpr (hAC (Finset.mem_map_of_mem e ha))
    have hB' : B ⊆ (pull e C)ᶜ := fun b hb => Finset.mem_compl.mpr fun h =>
      Finset.mem_compl.mp (hBC (Finset.mem_map_of_mem e hb)) (mem_pull.mp h)
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨pull e C, (hd.2 _).2 ⟨⟨a, hA' ha⟩, ⟨b, hB' hb⟩, C, hC, map_pull hd.1 C⟩, hA', hB'⟩

/- Agreement on a set of taxa transfers to its trace after deleting a leaf. -/
theorem pairsAgree_pull (hd : DeletesTo T x e T₁) (hd' : DeletesTo T' x e T₁') {L : Finset X}
    (h : PairsAgree T T' L) : PairsAgree T₁ T₁' (pull e L) := by
  intro A hA B hB hAc hBc hAB
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBn : B.Nonempty := Finset.card_pos.mp (by omega)
  rw [separates_deletesTo hd hAn hBn, separates_deletesTo hd' hAn hBn]
  refine h _ ((Finset.map_subset_map.mpr hA).trans (map_pull_subset e L)) _
    ((Finset.map_subset_map.mpr hB).trans (map_pull_subset e L)) (by rw [Finset.card_map, hAc])
    (by rw [Finset.card_map, hBc]) ((Finset.disjoint_map e).mpr hAB)

/- Agreement on a set of remaining taxa transfers back to the original trees. -/
theorem pairsAgree_map (hd : DeletesTo T x e T₁) (hd' : DeletesTo T' x e T₁') {S : Finset Y}
    (h : PairsAgree T₁ T₁' S) : PairsAgree T T' (S.map e) := by
  have hrange : ∀ A ⊆ S.map e, (pull e A).map e = A := by
    intro A hA
    rw [map_pull hd.1]
    refine Finset.erase_eq_of_notMem fun hx => ?_
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp (hA hx)
    exact (hd.1 x).2 ⟨y, hy⟩ rfl
  intro A hA B hB hAc hBc hAB
  rw [← hrange A hA, ← hrange B hB] at hAB ⊢
  have hAc' : (pull e A).card = 2 := by rw [← Finset.card_map e, hrange A hA, hAc]
  have hBc' : (pull e B).card = 2 := by rw [← Finset.card_map e, hrange B hB, hBc]
  have hAn : (pull e A).Nonempty := Finset.card_pos.mp (by omega)
  have hBn : (pull e B).Nonempty := Finset.card_pos.mp (by omega)
  rw [← separates_deletesTo hd hAn hBn, ← separates_deletesTo hd' hAn hBn]
  have hsub : ∀ A ⊆ S.map e, pull e A ⊆ S := by
    intro A hA y hy
    have := hA (mem_pull.mp hy)
    rwa [Finset.mem_map' e] at this
  exact h _ (hsub A hA) _ (hsub B hB) hAc' hBc' ((Finset.disjoint_map e).mp hAB)

/- A partition of all taxa from pairwise disjoint sets covering them; empty sets are dropped. -/
def partitionOf (P : Finset (Finset Y)) (hdis : (P : Set (Finset Y)).PairwiseDisjoint id)
    (hcov : ∀ y, ∃ L ∈ P, y ∈ L) : Finpartition (Finset.univ : Finset Y) :=
  Finpartition.ofErase P hdis.supIndep (Finset.eq_univ_of_forall fun y => by
    obtain ⟨L, hL, hy⟩ := hcov y
    exact Finset.mem_sup.mpr ⟨L, hL, hy⟩)

theorem mem_parts_partitionOf {P : Finset (Finset Y)}
    {hdis : (P : Set (Finset Y)).PairwiseDisjoint id} {hcov : ∀ y, ∃ L ∈ P, y ∈ L}
    {L : Finset Y} : L ∈ (partitionOf P hdis hcov).parts ↔ L ∈ P ∧ L ≠ ∅ := by
  simp [partitionOf, Finpartition.ofErase_parts, Finset.mem_erase, and_comm]

theorem card_parts_partitionOf_le {P : Finset (Finset Y)}
    {hdis : (P : Set (Finset Y)).PairwiseDisjoint id} {hcov : ∀ y, ∃ L ∈ P, y ∈ L} :
    (partitionOf P hdis hcov).parts.card ≤ P.card :=
  Finset.card_erase_le

/- Trace each part of a forest through deletion and drop the empty part, if any. -/
theorem forest_of_deletesTo (hd : DeletesTo T x e T₁) (hd' : DeletesTo T' x e T₁')
    {F : Finpartition (Finset.univ : Finset X)} (hF : IsAgreementForest T T' F) :
    ∃ G : Finpartition (Finset.univ : Finset Y), IsAgreementForest T₁ T₁' G ∧
      G.parts.card ≤ F.parts.card ∧ ∀ y : Y, {e y} ∈ F.parts → {y} ∈ G.parts := by
  rw [isAgreementForest_iff] at hF
  have hdis : ((F.parts.image (pull e) : Finset (Finset Y)) : Set (Finset Y)).PairwiseDisjoint
      id := by
    intro S hS S' hS' hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hS hS'
    obtain ⟨L, hL, rfl⟩ := hS
    obtain ⟨L', hL', rfl⟩ := hS'
    have hLL : L ≠ L' := fun h => hne (by rw [h])
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro y hy hy'
    exact Finset.disjoint_left.mp (F.disjoint hL hL' hLL) (mem_pull.mp hy) (mem_pull.mp hy')
  have hcov : ∀ y, ∃ L ∈ F.parts.image (pull e), y ∈ L := by
    intro y
    obtain ⟨L, hL, hy⟩ := F.exists_mem (Finset.mem_univ (e y))
    exact ⟨pull e L, Finset.mem_image_of_mem _ hL, mem_pull.mpr hy⟩
  have hF₁ : IsAgreementForest T₁ T₁' (partitionOf _ hdis hcov) := by
    rw [isAgreementForest_iff]
    constructor
    · intro S hS
      obtain ⟨hSP, -⟩ := mem_parts_partitionOf.mp hS
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hSP
      exact quartetsAgree_iff_pairsAgree.mpr
        (pairsAgree_pull hd hd' (quartetsAgree_iff_pairsAgree.mp (hF.1 L hL)))
    · intro S hS S' hS' hne
      obtain ⟨hSP, hS0⟩ := mem_parts_partitionOf.mp hS
      obtain ⟨hSP', hS0'⟩ := mem_parts_partitionOf.mp hS'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hSP
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hSP'
      have hLL : L ≠ L' := fun h => hne (by rw [h])
      have h1 := Finset.nonempty_iff_ne_empty.mpr hS0
      have h2 := Finset.nonempty_iff_ne_empty.mpr hS0'
      exact ⟨(separates_deletesTo hd h1 h2).mpr ((hF.2 L hL L' hL' hLL).1.mono
          (map_pull_subset e L) (map_pull_subset e L')),
        (separates_deletesTo hd' h1 h2).mpr ((hF.2 L hL L' hL' hLL).2.mono
          (map_pull_subset e L) (map_pull_subset e L'))⟩
  refine ⟨_, hF₁, card_parts_partitionOf_le.trans Finset.card_image_le, fun y hy => ?_⟩
  refine mem_parts_partitionOf.mpr ⟨Finset.mem_image.mpr ⟨{e y}, hy, ?_⟩, by simp⟩
  ext z
  simp [mem_pull, e.injective.eq_iff]

/- **Deleting a leaf does not raise the maximum agreement forest number.** -/
theorem mafNumber_le_of_deletesTo (hd : DeletesTo T x e T₁) (hd' : DeletesTo T' x e T₁') :
    mafNumber T₁ T₁' ≤ mafNumber T T' := by
  obtain ⟨F, hF, hc⟩ := optimal T T'
  obtain ⟨G, hG, hle, -⟩ := forest_of_deletesTo hd hd' hF
  have := mafNumber_succ_le hG
  omega

/- **Deleting a leaf lowers the maximum agreement forest number by at most one.** -/
theorem mafNumber_le_succ_of_deletesTo (hd : DeletesTo T x e T₁)
    (hd' : DeletesTo T' x e T₁') : mafNumber T T' ≤ mafNumber T₁ T₁' + 1 := by
  obtain ⟨F₁, hF₁, hc⟩ := optimal T₁ T₁'
  rw [isAgreementForest_iff] at hF₁
  have hxe : ∀ y, e y ≠ x := fun y => (hd.1 (e y)).2 ⟨y, rfl⟩
  have hxm : ∀ L : Finset Y, x ∉ L.map e := fun L h => by
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp h
    exact hxe y hy
  let P : Finset (Finset X) := insert {x} (F₁.parts.image (Finset.map e))
  have hdis : (P : Set (Finset X)).PairwiseDisjoint id := by
    intro S hS S' hS' hne
    simp only [P, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at hS hS'
    rw [Function.onFun, id, id]
    rcases hS with rfl | ⟨L, hL, rfl⟩ <;> rcases hS' with rfl | ⟨L', hL', rfl⟩
    · exact absurd rfl hne
    · exact Finset.disjoint_singleton_left.mpr (hxm L')
    · exact Finset.disjoint_singleton_right.mpr (hxm L)
    · have hLL : L ≠ L' := fun h => hne (by rw [h])
      exact (Finset.disjoint_map e).mpr (F₁.disjoint hL hL' hLL : Disjoint L L')
  have hcov : ∀ z, ∃ L ∈ P, z ∈ L := by
    intro z
    by_cases hz : z = x
    · exact ⟨{x}, Finset.mem_insert_self _ _, hz ▸ Finset.mem_singleton_self z⟩
    · obtain ⟨y, rfl⟩ := (hd.1 z).1 hz
      obtain ⟨L, hL, hy⟩ := F₁.exists_mem (Finset.mem_univ y)
      exact ⟨L.map e, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hL),
        Finset.mem_map_of_mem e hy⟩
  have hF : IsAgreementForest T T' (partitionOf P hdis hcov) := by
    rw [isAgreementForest_iff]
    constructor
    · intro S hS
      obtain ⟨hSP, -⟩ := mem_parts_partitionOf.mp hS
      rcases Finset.mem_insert.mp hSP with rfl | hSP
      · rw [quartetsAgree_iff_pairsAgree]
        intro A hA B hB hAc hBc hAB
        have := Finset.card_le_card hA
        rw [Finset.card_singleton] at this
        omega
      · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hSP
        exact quartetsAgree_iff_pairsAgree.mpr
          (pairsAgree_map hd hd' (quartetsAgree_iff_pairsAgree.mp (hF₁.1 L hL)))
    · intro S hS S' hS' hne
      obtain ⟨hSP, -⟩ := mem_parts_partitionOf.mp hS
      obtain ⟨hSP', -⟩ := mem_parts_partitionOf.mp hS'
      rcases Finset.mem_insert.mp hSP with rfl | hSP <;>
        rcases Finset.mem_insert.mp hSP' with rfl | hSP'
      · exact absurd rfl hne
      · obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hSP'
        exact ⟨separates_singleton T (hxm L'), separates_singleton T' (hxm L')⟩
      · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hSP
        exact ⟨(separates_singleton T (hxm L)).symm, (separates_singleton T' (hxm L)).symm⟩
      · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hSP
        obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hSP'
        have hLL : L ≠ L' := fun h => hne (by rw [h])
        have h1 := F₁.nonempty_of_mem_parts hL
        have h2 := F₁.nonempty_of_mem_parts hL'
        exact ⟨(separates_deletesTo hd h1 h2).mp (hF₁.2 L hL L' hL' hLL).1,
          (separates_deletesTo hd' h1 h2).mp (hF₁.2 L hL L' hL' hLL).2⟩
  have h1 := mafNumber_succ_le hF
  have h2 : (partitionOf P hdis hcov).parts.card ≤ F₁.parts.card + 1 :=
    card_parts_partitionOf_le.trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
  omega

/- **Deleting one taxon of a common cherry keeps the maximum agreement forest number.** -/
theorem mafNumber_le_of_cherry (hd : DeletesTo T x e T₁) (hd' : DeletesTo T' x e T₁') {y : X}
    (hxy : x ≠ y) (hK : {x, y} ∈ edgeSplits T) (hK' : {x, y} ∈ edgeSplits T') :
    mafNumber T T' ≤ mafNumber T₁ T₁' := by
  obtain ⟨y₀, rfl⟩ := (hd.1 y).1 (Ne.symm hxy)
  obtain ⟨F₁, hF₁, hc⟩ := optimal T₁ T₁'
  rw [isAgreementForest_iff] at hF₁
  have hxe : ∀ y, e y ≠ x := fun y => (hd.1 (e y)).2 ⟨y, rfl⟩
  have hxm : ∀ L : Finset Y, x ∉ L.map e := fun L h => by
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp h
    exact hxe y hy
  let g : Finset Y → Finset X := fun L => if y₀ ∈ L then insert x (L.map e) else L.map e
  have hg : ∀ L ∈ F₁.parts, ∀ L' ∈ F₁.parts, L ≠ L' → Disjoint (g L) (g L') := by
    intro L hL L' hL' hne
    have hd00 : Disjoint L L' := F₁.disjoint hL hL' hne
    have hd0 := (Finset.disjoint_map e).mpr hd00
    by_cases h1 : y₀ ∈ L <;> by_cases h2 : y₀ ∈ L'
    · exact absurd (F₁.eq_of_mem_parts hL hL' h1 h2) hne
    · simp only [g, h1, h2, ↓reduceIte, Finset.disjoint_insert_left]
      exact ⟨hxm L', hd0⟩
    · simp only [g, h1, h2, ↓reduceIte, Finset.disjoint_insert_right]
      exact ⟨hxm L, hd0⟩
    · simpa only [g, h1, h2, ↓reduceIte] using hd0
  have hdis : ((F₁.parts.image g : Finset (Finset X)) : Set (Finset X)).PairwiseDisjoint id := by
    intro S hS S' hS' hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hS hS'
    obtain ⟨L, hL, rfl⟩ := hS
    obtain ⟨L', hL', rfl⟩ := hS'
    exact hg L hL L' hL' (fun h => hne (by rw [h]))
  have hmap : ∀ L, L.map e ⊆ g L := by
    intro L
    by_cases h : y₀ ∈ L
    · simp only [g, h, ↓reduceIte]
      exact Finset.subset_insert _ _
    · simp only [g, h, ↓reduceIte, subset_refl]
  have hcov : ∀ z, ∃ L ∈ F₁.parts.image g, z ∈ L := by
    intro z
    by_cases hz : z = x
    · obtain ⟨L, hL, hy⟩ := F₁.exists_mem (Finset.mem_univ y₀)
      refine ⟨g L, Finset.mem_image_of_mem _ hL, ?_⟩
      simp only [g, hy, ↓reduceIte, hz, Finset.mem_insert_self]
    · obtain ⟨y, rfl⟩ := (hd.1 z).1 hz
      obtain ⟨L, hL, hy⟩ := F₁.exists_mem (Finset.mem_univ y)
      exact ⟨g L, Finset.mem_image_of_mem _ hL, hmap L (Finset.mem_map_of_mem e hy)⟩
  have hF : IsAgreementForest T T' (partitionOf _ hdis hcov) := by
    rw [isAgreementForest_iff]
    constructor
    · intro S hS
      obtain ⟨hSP, -⟩ := mem_parts_partitionOf.mp hS
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hSP
      have hm := pairsAgree_map hd hd' (quartetsAgree_iff_pairsAgree.mp (hF₁.1 L hL))
      rw [quartetsAgree_iff_pairsAgree]
      by_cases h : y₀ ∈ L
      · simp only [g, h, ↓reduceIte]
        exact pairsAgree_insert_cherry hK hK' (Finset.mem_map_of_mem e h) (hxm L) hm
      · simpa only [g, h, ↓reduceIte] using hm
    · intro S hS S' hS' hne
      obtain ⟨hSP, -⟩ := mem_parts_partitionOf.mp hS
      obtain ⟨hSP', -⟩ := mem_parts_partitionOf.mp hS'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hSP
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hSP'
      have hLL : L ≠ L' := fun h => hne (by rw [h])
      have h1 := F₁.nonempty_of_mem_parts hL
      have h2 := F₁.nonempty_of_mem_parts hL'
      have hsep : ∀ U : UnrootedBinaryTree X, ∀ U₁ : UnrootedBinaryTree Y,
          DeletesTo U x e U₁ → {x, e y₀} ∈ edgeSplits U → Separates U₁ L L' →
          Separates U (g L) (g L') := by
        intro U U₁ hdU hKU hs
        have hs' := (separates_deletesTo hdU h1 h2).mp hs
        by_cases hy : y₀ ∈ L
        · have hy' : y₀ ∉ L' := fun h => hLL (F₁.eq_of_mem_parts hL hL' hy h)
          simp only [g, hy, hy', ↓reduceIte]
          refine separates_insert_cherry hKU (Finset.mem_map_of_mem e hy) (hxm L') ?_
            (h2.map) hs'
          rwa [Finset.mem_map' e]
        · by_cases hy' : y₀ ∈ L'
          · simp only [g, hy, hy', ↓reduceIte]
            refine (separates_insert_cherry hKU (Finset.mem_map_of_mem e hy') (hxm L) ?_
              (h1.map) hs'.symm).symm
            rwa [Finset.mem_map' e]
          · simpa only [g, hy, hy', ↓reduceIte] using hs'
      exact ⟨hsep T T₁ hd hK (hF₁.2 L hL L' hL' hLL).1,
        hsep T' T₁' hd' hK' (hF₁.2 L hL L' hL' hLL).2⟩
  have h1 := mafNumber_succ_le hF
  have h2 := (card_parts_partitionOf_le (hdis := hdis) (hcov := hcov)).trans
    (Finset.card_image_le (s := F₁.parts) (f := g))
  omega

omit [DecidableEq X] [DecidableEq Y] in
/- Deleting a leaf removes exactly one taxon. -/
theorem card_add_one_of_deletesTo (hx : ∀ z, z ≠ x ↔ ∃ y, e y = z) :
    Fintype.card Y + 1 = Fintype.card X := by
  classical
  have h : (Finset.univ.map e) = Finset.univ.erase x := by
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact (hx z).symm
  have := congrArg Finset.card h
  rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    Finset.card_univ] at this
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

end Delete

/-! ### Trees with a deleted leaf exist -/

section Exists

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [Fintype X] in
theorem pull_union (e : Y ↪ X) (A B : Finset X) : pull e (A ∪ B) = pull e A ∪ pull e B := by
  ext y
  simp [mem_pull]

omit [Fintype X] [DecidableEq Y] in
theorem card_pull_le (e : Y ↪ X) (C : Finset X) : (pull e C).card ≤ C.card := by
  rw [← Finset.card_map e]
  exact Finset.card_le_card (map_pull_subset e C)

theorem pull_compl (e : Y ↪ X) (C : Finset X) : pull e Cᶜ = (pull e C)ᶜ := by
  ext y
  simp [mem_pull]

/- Restricting a binary hierarchy along `e`, which misses only `x`, gives a binary hierarchy. -/
theorem isBinaryHierarchy_pull {e : Y ↪ X} {a₀ : Y} (hY : 2 ≤ Fintype.card Y)
    {H : Finset (Finset X)} (hH : IsBinaryHierarchy (Finset.univ.erase (e a₀)) H) :
    IsBinaryHierarchy (Finset.univ.erase a₀) ((H.image (pull e)).erase ∅) := by
  obtain ⟨hS, hsub, hsing, hlam, hsplit⟩ := hH
  have hmem : ∀ {A : Finset Y}, A ∈ (H.image (pull e)).erase ∅ ↔
      A ≠ ∅ ∧ ∃ C ∈ H, pull e C = A := by
    intro A
    simp only [Finset.mem_erase, Finset.mem_image]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : pull e (Finset.univ.erase (e a₀)) = Finset.univ.erase a₀ := by
      ext y
      simp [mem_pull, e.injective.eq_iff]
    refine hmem.mpr ⟨?_, _, hS, h⟩
    rw [← Finset.nonempty_iff_ne_empty, ← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
    omega
  · intro A hA
    obtain ⟨hA0, C, hC, rfl⟩ := hmem.mp hA
    refine ⟨Finset.nonempty_iff_ne_empty.mpr hA0, fun y hy => ?_⟩
    have := (hsub C hC).2 (mem_pull.mp hy)
    rw [Finset.mem_erase] at this ⊢
    exact ⟨fun h => this.1 (h ▸ rfl), Finset.mem_univ y⟩
  · intro y hy
    have hya : e y ≠ e a₀ := fun h => (Finset.mem_erase.mp hy).1 (e.injective h)
    have hC := hsing (e y) (Finset.mem_erase.mpr ⟨hya, Finset.mem_univ _⟩)
    have h : pull e {e y} = {y} := by
      ext z
      simp [mem_pull, e.injective.eq_iff]
    exact hmem.mpr ⟨by simp, _, hC, h⟩
  · intro A hA B hB
    obtain ⟨-, C, hC, rfl⟩ := hmem.mp hA
    obtain ⟨-, D, hD, rfl⟩ := hmem.mp hB
    rcases hlam C hC D hD with h | h | h
    · exact Or.inl fun y hy => mem_pull.mpr (h (mem_pull.mp hy))
    · exact Or.inr (Or.inl fun y hy => mem_pull.mpr (h (mem_pull.mp hy)))
    · refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun y hy hy' => ?_))
      exact Finset.disjoint_left.mp h (mem_pull.mp hy) (mem_pull.mp hy')
  · suffices key : ∀ n, ∀ C ∈ H, C.card = n → 1 < (pull e C).card →
        ∃ D₁ ∈ (H.image (pull e)).erase ∅, ∃ D₂ ∈ (H.image (pull e)).erase ∅,
          Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = pull e C by
      intro A hA hA2
      obtain ⟨-, C, hC, rfl⟩ := hmem.mp hA
      exact key _ C hC rfl hA2
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro C hC hn hc
    have hC2 : 1 < C.card := lt_of_lt_of_le hc (card_pull_le e C)
    obtain ⟨C₁, hC₁, C₂, hC₂, hd, hu⟩ := hsplit C hC hC2
    have hcard : C.card = C₁.card + C₂.card := by rw [← hu, Finset.card_union_of_disjoint hd]
    have hne₁ := (hsub C₁ hC₁).1
    have hne₂ := (hsub C₂ hC₂).1
    by_cases h1 : pull e C₁ = ∅
    · have heq : pull e C = pull e C₂ := by rw [← hu, pull_union, h1, Finset.empty_union]
      rw [heq] at hc ⊢
      exact ih _ (by have := hne₁.card_pos; omega) C₂ hC₂ rfl hc
    by_cases h2 : pull e C₂ = ∅
    · have heq : pull e C = pull e C₁ := by rw [← hu, pull_union, h2, Finset.union_empty]
      rw [heq] at hc ⊢
      exact ih _ (by have := hne₂.card_pos; omega) C₁ hC₁ rfl hc
    refine ⟨pull e C₁, hmem.mpr ⟨h1, C₁, hC₁, rfl⟩, pull e C₂, hmem.mpr ⟨h2, C₂, hC₂, rfl⟩,
      Finset.disjoint_left.mpr fun y hy hy' => ?_, by rw [← pull_union, hu]⟩
    exact Finset.disjoint_left.mp hd (mem_pull.mp hy) (mem_pull.mp hy')

/- **A tree with a deleted leaf exists**: for every tree `T`, taxon `x` and embedding `e`
onto the other taxa, of which there are at least two, some tree on `Y` is `T` with `x`
deleted. -/
theorem exists_deletesTo (T : UnrootedBinaryTree X) {x : X} {e : Y ↪ X}
    (hx : ∀ z, z ≠ x ↔ ∃ y, e y = z) (hY : 2 ≤ Fintype.card Y) :
    ∃ T₁ : UnrootedBinaryTree Y, DeletesTo T x e T₁ := by
  obtain ⟨a₀⟩ : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have hH := isBinaryHierarchy_clusterSet T (e a₀)
  obtain ⟨T₁, hT₁⟩ := exists_clusterSet_eq a₀ _ (isBinaryHierarchy_pull hY hH)
  have hcl : ∀ C ∈ clusterSet T (e a₀), e a₀ ∉ C := fun C hC =>
    notMem_of_mem_clusterSet T (e a₀) hC
  have hsplits : ∀ C, C ∈ edgeSplits T ↔
      C ∈ clusterSet T (e a₀) ∨ Cᶜ ∈ clusterSet T (e a₀) := by
    intro C
    rw [← splitSet_eq_edgeSplits T (e a₀), splitSet, Finset.mem_union, Finset.mem_image]
    refine or_congr Iff.rfl ⟨?_, fun h => ⟨Cᶜ, h, compl_compl C⟩⟩
    rintro ⟨D, hD, rfl⟩
    rwa [compl_compl]
  refine ⟨T₁, hx, fun A => ?_⟩
  rw [← splitSet_eq_edgeSplits T₁ a₀, splitSet, hT₁, Finset.mem_union, Finset.mem_image]
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro (⟨hA0, C, hC, rfl⟩ | ⟨B, ⟨hB0, C, hC, rfl⟩, rfl⟩)
    · refine ⟨Finset.nonempty_iff_ne_empty.mpr hA0, ⟨a₀, ?_⟩, C, (hsplits C).2 (Or.inl hC),
        map_pull hx C⟩
      rw [Finset.mem_compl, mem_pull]
      exact hcl C hC
    · refine ⟨⟨a₀, ?_⟩, ?_, Cᶜ, (hsplits Cᶜ).2 (Or.inr (by rwa [compl_compl])), ?_⟩
      · rw [Finset.mem_compl, mem_pull]
        exact hcl C hC
      · rw [compl_compl]
        exact Finset.nonempty_iff_ne_empty.mpr hB0
      · rw [← pull_compl, map_pull hx]
  · rintro ⟨hA, hAc, C, hC, hAC⟩
    have hApull : A = pull e C := by
      rw [← pull_map e A, hAC]
      ext y
      simp only [mem_pull, Finset.mem_erase, and_iff_right_iff_imp]
      intro _ h
      exact (hx (e y)).2 ⟨y, rfl⟩ h
    rcases (hsplits C).1 hC with h | h
    · exact Or.inl ⟨Finset.nonempty_iff_ne_empty.mp (hApull ▸ hA), C, h, hApull.symm⟩
    · refine Or.inr ⟨pull e Cᶜ, ⟨?_, Cᶜ, h, rfl⟩, ?_⟩
      · rw [pull_compl, ← hApull]
        exact Finset.nonempty_iff_ne_empty.mp hAc
      · rw [pull_compl, compl_compl, hApull]

end Exists

/-! ### Lists of splits -/

/- The taxa below `m` listed in `s`. -/
def finsetOf (m : ℕ) (s : List ℕ) : Finset (Fin m) := Finset.univ.filter fun i => (i : ℕ) ∈ s

/- `l` lists exactly the edge splits of `U`. -/
def ListsSplits {m : ℕ} (l : List (List ℕ)) (U : UnrootedBinaryTree (Fin m)) : Prop :=
  ∀ A, A ∈ edgeSplits U ↔ ∃ s ∈ l, finsetOf m s = A

/- Lists of taxa in canonical form: strictly increasing and below `m`. -/
def Canon (m : ℕ) (l : List (List ℕ)) : Prop := ∀ S ∈ l, S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m

/-! ### Canonical lists of taxa -/

theorem mem_finsetOf {m : ℕ} {S : List ℕ} {i : Fin m} : i ∈ finsetOf m S ↔ (i : ℕ) ∈ S := by
  simp [finsetOf]

/- Canonical lists listing the same taxa are equal. -/
theorem eq_of_finsetOf_eq {m : ℕ} {S S' : List ℕ} (hS : S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m)
    (hS' : S'.Pairwise (· < ·) ∧ ∀ z ∈ S', z < m) (h : finsetOf m S = finsetOf m S') :
    S = S' := by
  refine List.Pairwise.eq_of_mem_iff hS.1 hS'.1 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · have := mem_finsetOf.mpr (show ((⟨z, hS.2 z hz⟩ : Fin m) : ℕ) ∈ S from hz)
    rw [h] at this
    exact mem_finsetOf.mp this
  · have := mem_finsetOf.mpr (show ((⟨z, hS'.2 z hz⟩ : Fin m) : ℕ) ∈ S' from hz)
    rw [← h] at this
    exact mem_finsetOf.mp this

/- A canonical list has as many entries as it lists taxa. -/
theorem card_finsetOf {m : ℕ} {S : List ℕ} (hS : S.Pairwise (· < ·) ∧ ∀ z ∈ S, z < m) :
    (finsetOf m S).card = S.length := by
  have h : (finsetOf m S).map Fin.valEmbedding = S.toFinset := by
    ext z
    simp only [Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset, mem_finsetOf]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hz
      exact ⟨⟨z, hS.2 z hz⟩, hz, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, List.toFinset_card_of_nodup (hS.1.nodup)]


end WantedExt.Biology.TBRKernelWanted.Kernel
