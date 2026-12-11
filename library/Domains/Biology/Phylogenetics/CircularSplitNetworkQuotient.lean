/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CircularSplitNetworkSpace
public import MathlibExt.Combinatorics.Enumerative.PolygonSplitCounts
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-! # The space of circular split networks, glued from its orthants

In a polygon on `m + 1` labels, position `i` labels the edge ending at vertex `i` in
positive cyclic order. The interval `(a, b]` therefore records one side of a chord. Always
storing the side avoiding label zero identifies both orientations of the same split.
The topology on networks is the quotient topology from the disjoint union of the closed
orthants, not a topology defined by pulling back the proposed embedding.

The splits, their chambers and the closed orthants are those of the module
`CircularSplitNetworkSpace`; the glued space maps homeomorphically onto its cone.
-/

@[expose] public section

namespace CircularSplitNetwork

open Finset SimpleGraph Set Topology
open Domains.Biology.Phylogenetics.CircularSplitNetworks

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick) in
/-- Whether a set of labels is a side of a nontrivial split can be decided by counting. -/
instance {m : ℕ} (C : Finset (Fin (m + 1))) : Decidable (IsThick m C) :=
  inferInstanceAs (Decidable (0 ∉ C ∧ 2 ≤ C.card ∧ C.card + 2 ≤ m + 1))

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick) in
/-- On `m + 1` labelled leaves, a set `C` is a side indexing a nontrivial network split iff
it is a thick tree partition: `C` excludes leaf zero and both `C` and its complement contain
at least two leaves. This equivalence does not require a lower bound on `m`.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.1 and 3.2;
Billera, Holmes and Vogtmann, *Geometry of the Space of Phylogenetic Trees*, §3.2. -/
theorem mem_split_iff_isThick {m : ℕ} (C : Finset (Fin (m + 1))) :
    C ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).properSubsetsOfCardAtLeastTwo ↔
      IsThick m C := by
  let U := (Finset.univ : Finset (Fin (m + 1))).erase 0
  have hU : U.card = m := by simp [U]
  change C ∈ U.properSubsetsOfCardAtLeastTwo ↔ _
  simp only [properSubsetsOfCardAtLeastTwo, Finset.mem_filter, Finset.mem_powerset, IsThick]
  constructor
  · rintro ⟨hsub, htwo, hne⟩
    have hcard := Finset.card_lt_card (lt_of_le_of_ne hsub hne)
    exact ⟨fun h => (Finset.mem_erase.mp (hsub h)).1 rfl, htwo, by omega⟩
  · rintro ⟨hz, htwo, hcomp⟩
    refine ⟨?_, htwo, ?_⟩
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hi), Finset.mem_univ _⟩
    · intro heq
      have := congrArg Finset.card heq
      omega

/-- Given a permutation `π` labelling the sides of an `(m + 1)`-gon, a chord with unordered
endpoints `a,b` cuts off the side `π((min a b, max a b])`; if this contains label zero,
use its complement. On coincident endpoints the same formula returns the empty set.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.2–2.3. -/
def chordSide {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Sym2 (Fin (m + 1)) → Finset (Fin (m + 1)) :=
  Sym2.lift ⟨fun a b =>
    let t := (Finset.Ioc (min a b) (max a b)).map π.toEmbedding
    if 0 ∈ t then tᶜ else t, fun a b => by simp only [min_comm a b, max_comm a b]⟩

/-- For the side labelling `π` of an `(m + 1)`-gon, its internal splits are the canonical
sides cut off by all unordered pairs of distinct nonadjacent vertices.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.3 and 3.2. -/
def chamberSplits {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Finset (Finset (Fin (m + 1))) :=
  (cycleGraph (m + 1))ᶜ.edgeFinset.image (chordSide π)

private theorem diagonal_rep {m : ℕ} {d : Sym2 (Fin (m + 1))}
    (hd : d ∈ (cycleGraph (m + 1))ᶜ.edgeFinset) : ∃ a b, a < b ∧ d = s(a, b) := by
  induction d using Sym2.inductionOn with
  | _ a b =>
    have hab := ((cycleGraph (m + 1)).compl_adj a b).mp (mem_edgeFinset.mp hd)
    rcases lt_or_gt_of_ne hab.1 with h | h
    · exact ⟨a, b, h, rfl⟩
    · exact ⟨b, a, h, Sym2.eq_swap⟩

private theorem chordSide_ordered {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {a b : Fin (m + 1)} (h : a < b) :
    chordSide π s(a, b) = let t := (Finset.Ioc a b).map π.toEmbedding
                         if 0 ∈ t then tᶜ else t := by
  simp only [chordSide, Sym2.lift_mk, min_eq_left h.le, max_eq_right h.le]

private theorem chordSide_injOn {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    Set.InjOn (chordSide π) (cycleGraph (m + 1))ᶜ.edgeSet := by
  intro d hd e he h
  obtain ⟨a, b, hab, rfl⟩ := diagonal_rep (mem_edgeFinset.mpr hd)
  obtain ⟨u, v, huv, rfl⟩ := diagonal_rep (mem_edgeFinset.mpr he)
  rw [chordSide_ordered π hab, chordSide_ordered π huv] at h
  let A := (Finset.Ioc a b).map π.toEmbedding
  let B := (Finset.Ioc u v).map π.toEmbedding
  change (if 0 ∈ A then Aᶜ else A) = (if 0 ∈ B then Bᶜ else B) at h
  have hA : π 0 ∉ A := by simp [A]
  have hB : π 0 ∉ B := by simp [B]
  have hAB : A = B := by
    split at h <;> split at h
    · simpa using congrArg Compl.compl h
    · exact False.elim (hB (h ▸ Finset.mem_compl.mpr hA))
    · exact False.elim (hA (h.symm ▸ Finset.mem_compl.mpr hB))
    · exact h
  have hi := Finset.map_injective π.toEmbedding hAB
  have hb : b = v := le_antisymm
    (Finset.mem_Ioc.mp (hi ▸ Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩)).2
    (Finset.mem_Ioc.mp (hi.symm ▸ Finset.mem_Ioc.mpr ⟨huv, le_rfl⟩)).2
  subst v
  have hc := congrArg Finset.card hi
  simp only [Fin.card_Ioc] at hc
  have ha : a = u := Fin.ext (by omega)
  subst u
  rfl

/-- For any side labelling of an `(m + 1)`-gon with `m + 1 ≥ 3`, its diagonal splits are
all distinct and their number is `(m + 1) * (m + 1 - 3) / 2`.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.3 and 3.2. -/
theorem card_chamberSplits {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin (m + 1))) :
    (chamberSplits π).card = (m + 1) * (m + 1 - 3) / 2 := by
  rw [chamberSplits, Finset.card_image_of_injOn (by simpa using chordSide_injOn π)]
  exact card_edgeFinset_compl_cycleGraph (by omega)

private theorem chamberSplit_mem_index {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    {t : Finset (Fin (m + 1))} (ht : t ∈ chamberSplits π) :
    t ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).properSubsetsOfCardAtLeastTwo := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨a, b, hab, rfl⟩ := diagonal_rep hd
  have hnon := (((cycleGraph (m + 1)).compl_adj a b).mp (mem_edgeFinset.mp hd)).2
  rw [cycleGraph_adj', Fin.sub_val_of_le hab.le, Fin.coe_sub_iff_lt.mpr hab] at hnon
  let A := (Finset.Ioc a b).map π.toEmbedding
  have hcard : A.card = b.val - a.val := by simp [A, Fin.card_Ioc]
  have hcomp : Aᶜ.card = m + 1 - (b.val - a.val) := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hother : ((Finset.univ : Finset (Fin (m + 1))).erase 0).card = m := by simp
  rw [chordSide_ordered π hab]
  let U := if 0 ∈ A then Aᶜ else A
  have hz : 0 ∉ U := by by_cases h : 0 ∈ A <;> simp [U, h]
  have hsize : 2 ≤ U.card ∧ U.card < m := by
    have hlt : a.val < b.val := hab
    dsimp only [U]; split <;> omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hsize.1, ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hx), Finset.mem_univ _⟩
  · intro heq
    change U = _ at heq
    have := congrArg Finset.card heq
    omega

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick) in
/-- A nontrivial split is displayed by the order `π` exactly when it is the side of a
diagonal of the polygon labelled by `π`.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.2–2.3. -/
theorem displays_iff_mem_chamberSplits {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {C : Finset (Fin (m + 1))} (hC : IsThick m C) :
    Displays π C ↔ C ∈ chamberSplits π := by
  obtain ⟨hz, htwo, hcomp⟩ := hC
  have hCc : 2 ≤ Cᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  -- a chord whose side is the split or its complement displays the split
  have key : ∀ a b : Fin (m + 1), a < b → ((Finset.Ioc a b).map π.toEmbedding = C ∨
      (Finset.Ioc a b).map π.toEmbedding = Cᶜ) → C ∈ chamberSplits π := by
    intro a b hab h
    refine Finset.mem_image.mpr ⟨s(a, b), ?_, ?_⟩
    · rw [mem_edgeFinset, mem_edgeSet, compl_adj, cycleGraph_adj', Fin.sub_val_of_le hab.le,
        Fin.coe_sub_iff_lt.mpr hab]
      have hcard : b.val - a.val = ((Finset.Ioc a b).map π.toEmbedding).card := by
        simp [Fin.card_Ioc]
      have hlt : a.val < b.val := hab
      have hCc' : Cᶜ.card = m + 1 - C.card := by rw [Finset.card_compl, Fintype.card_fin]
      refine ⟨hab.ne, ?_⟩
      rcases h with h | h <;> rw [h] at hcard <;> omega
    · rw [chordSide_ordered π hab]
      rcases h with h | h
      · simp [h, hz]
      · simp [h, hz]
  constructor
  · rintro ⟨i, j, h⟩
    have hij : i ≤ j := by
      by_contra hn
      have he : window π i j = ∅ := by simp [window, Finset.Icc_eq_empty hn]
      rcases h with h | h <;> rw [he] at h <;> subst h <;> simp at htwo hCc
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · -- the window starts at the first position: use the arc behind it
      have hw : (Finset.Ioc j (Fin.last m)).map π.toEmbedding = (window π 0 j)ᶜ := by
        ext x
        simp only [window, Finset.mem_map_equiv, Finset.mem_Ioc, Finset.mem_compl,
          Finset.mem_Icc, Fin.zero_le, true_and, not_le, Fin.le_last, and_true]
      have hj : j < Fin.last m := by
        refine lt_of_le_of_ne (Fin.le_last j) ?_
        rintro rfl
        have he : window π 0 (Fin.last m) = Finset.univ := by
          ext x; simp [window, Finset.mem_map_equiv, Fin.le_last]
        rcases h with h | h <;> rw [he] at h <;> subst h <;> simp at htwo hCc
      refine key j (Fin.last m) hj ?_
      rcases h with rfl | rfl
      · exact Or.inr hw
      · exact Or.inl hw
    · have hw : (Finset.Ioc i'.castSucc j).map π.toEmbedding = window π i'.succ j := by
        ext x
        simp only [window, Finset.mem_map_equiv, Finset.mem_Ioc, Finset.mem_Icc,
          Fin.castSucc_lt_iff_succ_le]
      refine key i'.castSucc j (Fin.castSucc_lt_iff_succ_le.mpr hij) ?_
      rcases h with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr (by rw [compl_compl]; exact hw)
  · intro h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a, b, hab, rfl⟩ := diagonal_rep hd
    rw [chordSide_ordered π hab]
    have ha : a.val < m := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)
    have hw : (Finset.Ioc a b).map π.toEmbedding = window π (Fin.succ ⟨a.val, ha⟩) b := by
      ext x
      simp only [window, Finset.mem_map_equiv, Finset.mem_Ioc, Finset.mem_Icc, Fin.lt_def,
        Fin.le_def, Fin.val_succ, Nat.succ_le_iff]
    refine ⟨Fin.succ ⟨a.val, ha⟩, b, ?_⟩
    dsimp only
    split
    · exact Or.inr (by rw [hw])
    · exact Or.inl hw

/-- The chamber of an order consists of the splits cut off by the diagonals of its polygon.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.3 and 3.2. -/
theorem mem_chamber_iff {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (s : InternalSplit m) :
    s ∈ chamber π ↔ s.val ∈ chamberSplits π :=
  (mem_chamber π s).trans (displays_iff_mem_chamberSplits π s.property)

private theorem isClosed_orthant {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : IsClosed (orthant π) := by
  simp only [orthant, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply s) continuous_const)

/-- For at least three taxa, the chamber of any order has exactly the number of
internal diagonals of its polygon.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2 and Proposition 4. -/
theorem _root_.Domains.Biology.Phylogenetics.CircularSplitNetworks.card_chamber {n : ℕ}
    (hn : 2 ≤ n) (π : CircularOrder n) : (chamber π).card = diagonalCount n := by
  have h : (chamber π).image Subtype.val = chamberSplits π := by
    ext C
    constructor
    · intro hC
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hC
      exact (mem_chamber_iff π s).mp hs
    · intro hC
      exact Finset.mem_image.mpr
        ⟨⟨C, (mem_split_iff_isThick C).mp (chamberSplit_mem_index hC)⟩,
          (mem_chamber_iff π _).mpr hC, rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, h, card_chamberSplits hn,
    diagonalCount, show n + 1 - 3 = n - 2 by omega]

/-- A chart representative on `m + 1` labels consists of a polygon labelling `π` and a
nonnegative split-weight vector supported on its internal splits.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2. -/
abbrev Chart (m : ℕ) := Σ π : Equiv.Perm (Fin (m + 1)), ↥(orthant π)

/-- The glued space on `m + 1` labels is the quotient of the disjoint union of the polygon
orthants identifying representatives exactly when every split has the same weight.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, Proposition 4. -/
abbrev Space (m : ℕ) := Quotient (Setoid.ker (fun c : Chart m => c.2.val))

/-- The split coordinates of a point of the glued space on `m + 1` labels are the common
weight vector of its chart representatives, with zero on absent splits.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, Proposition 4. -/
def coordinates {m : ℕ} : Space m → InternalSplit m → ℝ :=
  Setoid.kerLift fun c : Chart m => c.2.val

/-- The split coordinates of the glued networks are exactly the points of the cone, the union
of the orthants in split coordinates.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, Proposition 4. -/
theorem range_coordinates (m : ℕ) : Set.range (coordinates (m := m)) = cone m := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | _ c => exact Set.mem_iUnion.mpr ⟨c.1, c.2.property⟩
  · intro hw
    obtain ⟨π, h⟩ := Set.mem_iUnion.mp hw
    exact ⟨Quotient.mk _ ⟨π, w, h⟩, rfl⟩

/-- For `m + 1` labels the coordinate map of the glued space, with its quotient topology,
is a closed topological embedding into the real coordinate space indexed by nontrivial splits.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, Proposition 4;
closedness follows here from the finite closed-orthant description. -/
theorem isClosedEmbedding_coordinates (m : ℕ) :
    IsClosedEmbedding (coordinates (m := m)) := by
  let q : Chart m → Space m := Quotient.mk _
  have hq : Continuous q := continuous_quotient_mk'
  refine .of_continuous_injective_isClosedMap ?_ (Setoid.kerLift_injective _) ?_
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_sigma fun _ => continuous_subtype_val
  · intro A hA
    have hi : coordinates '' A = ⋃ π : Equiv.Perm (Fin (m + 1)),
        Subtype.val '' ((fun w : orthant π => q ⟨π, w⟩) ⁻¹' A) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with
        | _ c => exact Set.mem_iUnion.mpr ⟨c.1, c.2, hx, rfl⟩
      · intro hy
        obtain ⟨π, w, hw, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨q ⟨π, w⟩, hw, rfl⟩
    rw [hi]
    exact isClosed_iUnion_of_finite fun π => (isClosed_orthant π).isClosedMap_subtype_val _
      (hA.preimage (hq.comp continuous_sigmaMk))

/-- For `m + 1 ≥ 3` labels, each network has at most `(m + 1) * (m + 1 - 3) / 2`
nonzero split coordinates, including on faces where several labellings represent it.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, before Proposition 4. -/
theorem card_support_le {m : ℕ} (hm : 2 ≤ m) (x : Space m) :
    (Finset.univ.filter fun s => coordinates x s ≠ 0).card ≤ (m + 1) * (m + 1 - 3) / 2 := by
  induction x using Quotient.inductionOn with
  | _ c =>
    let S := Finset.univ.filter fun s => c.2.val s ≠ 0
    change S.card ≤ _
    have hS : S.image Subtype.val ⊆ chamberSplits c.1 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      by_contra habs
      exact (Finset.mem_filter.mp hs).2
        (c.2.property.2 s fun h => habs ((mem_chamber_iff c.1 s).mp h))
    calc
      S.card = (S.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (chamberSplits c.1).card := Finset.card_le_card hS
      _ ≤ (cycleGraph (m + 1))ᶜ.edgeFinset.card := Finset.card_image_le
      _ = _ := card_edgeFinset_compl_cycleGraph (by omega)

/-- For `m + 1 ≥ 3` labels the support bound is attained in every polygon labelling `π`:
there is a network represented in that orthant with exactly `(m + 1) * (m + 1 - 3) / 2`
nonzero internal split weights.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, before Proposition 4. -/
theorem exists_full_support {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin (m + 1))) :
    ∃ w : orthant π, (Finset.univ.filter fun s => w.val s ≠ 0).card =
      (m + 1) * (m + 1 - 3) / 2 := by
  let w (s : InternalSplit m) : ℝ := if s.val ∈ chamberSplits π then 1 else 0
  have hw : w ∈ orthant π := by
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · dsimp [w]; split <;> norm_num
    · simpa [w] using fun h => hs ((mem_chamber_iff π s).mpr h)
  refine ⟨⟨w, hw⟩, ?_⟩
  let S := Finset.univ.filter fun s => w s ≠ 0
  change S.card = _
  have hS : S.image Subtype.val = chamberSplits π := by
    ext t
    constructor
    · intro ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      by_contra h
      exact (Finset.mem_filter.mp hs).2 (by simp [w, h])
    · intro ht
      refine Finset.mem_image.mpr ⟨⟨t, (mem_split_iff_isThick t).mp (chamberSplit_mem_index ht)⟩,
        ?_, rfl⟩
      simp [S, w, ht]
  rw [← Finset.card_image_of_injective S Subtype.val_injective, hS, card_chamberSplits hm]

/-- The normalized link consists of the glued networks on `m + 1` labels whose internal
split weights sum to one; there are no pendant-edge weights in this sum.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.3, Proposition 5. -/
def normalizedLink (m : ℕ) : Set (Space m) := {x | ∑ s, coordinates x s = 1}

/-- With exactly three labels the normalized link is empty: no internal split can have
positive weight, let alone total weight one.

Sources: Derived here from Devadoss and Petti, *A Space of Phylogenetic Networks*,
(3.1) and the normalization in §3.3. -/
theorem normalizedLink_three : normalizedLink 2 = ∅ := by
  have := isEmpty_internalSplit_three
  ext x
  simp [normalizedLink]

/-- With `m + 1` labels the origin is the glued network in which every internal split has
weight zero; the identity polygon labelling gives one representative.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, Figure 8. -/
def origin (m : ℕ) : Space m :=
  Quotient.mk _ ⟨Equiv.refl _, ⟨0, fun _ => le_rfl, fun _ _ => rfl⟩⟩

/-- With exactly three labels every network is the origin, even before normalization.

Sources: Derived here from Devadoss and Petti, *A Space of Phylogenetic Networks*,
§3.2, (3.1) and Proposition 4. -/
theorem eq_origin_three (x : Space 2) : x = origin 2 := by
  have := isEmpty_internalSplit_three
  exact (isClosedEmbedding_coordinates 2).injective (funext fun s => isEmptyElim s)

end CircularSplitNetwork
