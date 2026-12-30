/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.JointRepair
public import MathlibExt.Combinatorics.UniversalCycles.SignedPackets
import MathlibExt.Combinatorics.UniversalCycles.CommonNeighbors
import MathlibExt.Combinatorics.UniversalCycles.Vortex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Equalizing all pairs from the actual missing edges at the initial link level
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem dense_supply {n r h a d : ℕ} (ha : 0 < a) (fixed : 4 * a * h * r ≤ n)
    (denom : 4 * a * h ≤ d) (Y : Finset (Fin n)) (big : n ≤ a * Y.card)
    (M : Finset (Finset (Fin n))) (degree : ∀ s : Finset (Fin n), s.card = r →
      (M.filter (s ⊆ ·)).card ≤ n / d) (T : Finset (Finset (Fin n))) (short : T.card ≤ h)
    (rank : ∀ s ∈ T, s.card = r) : n / (4 * a) ≤ (Y.filter fun y ↦ ∀ s ∈ T,
      insert y s ∈ Finset.univ \ M).card := by
  classical
  let G := Finset.univ \ M
  have all := common_neighbors_after_deletion M T rank (fun s hs ↦ degree s (rank s hs))
  have inY := common_neighbors_in_subset (b := T.card * (r + n / d)) G T Y (all.trans
    (Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun s hs ↦
      ⟨((Finset.mem_filter.mp hy).2 s hs).1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp hy).2 s hs).2⟩⟩⟩))
  have paid := (Nat.mul_le_mul_right (n / d) denom).trans (Nat.mul_div_le n d)
  have base := Nat.mul_div_le n (4 * a)
  have need : n / (4 * a) + h * (r + n / d) ≤ Y.card := by
    apply Nat.le_of_mul_le_mul_left (c := 4 * a) _ (by omega)
    calc
      _ = 4 * a * (n / (4 * a)) + 4 * a * h * r + 4 * a * h * (n / d) := by ring
      _ ≤ 4 * n := by omega
      _ ≤ _ := (Nat.mul_le_mul_left 4 big).trans_eq (Nat.mul_assoc ..).symm
  have count := Nat.mul_le_mul_right (r + n / d) short
  apply ((show n / (4 * a) ≤ Y.card - T.card * (r + n / d) by omega).trans inY).trans
    (Finset.card_le_card ?_)
  intro y hy; simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, fun s hs ↦ (hy.2 s hs).2⟩

private theorem signed_part {V : Type*} [DecidableEq V] (H : Bool → Finset V) (R : Finset V)
    (sub : R ⊆ (H false \ H true) ∪ (H true \ H false)) (z : Bool) :
    (Finset.univ.filter (fun v : ↥R ↦ decide (v.val ∈ H true) = z)).image Subtype.val =
      R ∩ (H z \ H (!z)) := by
  classical
  ext v
  have signature (hv : v ∈ R) : decide (v ∈ H true) = z ↔ v ∈ H z \ H (!z) := by
    have inside := sub hv; cases z <;> simp_all only [Finset.mem_union, Finset.mem_sdiff,
      Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] <;> tauto
  constructor
  · intro hv; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_inter.mpr ⟨j.property,(signature j.property).mp (Finset.mem_filter.mp hj).2⟩
  · intro hv; obtain ⟨vr,vz⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_image.mpr ⟨⟨v,vr⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(signature vr).mpr vz⟩,rfl⟩

/-- **Equalizing pairs with separate common and directional hole budgets.** For
$r,a>0$, choose the tolerance for missing common faces before every output denominator
$t>0$. Only the bound on one-sided faces must then be made sufficiently small depending
on $t$. Both missing families are coned at the representative tags, so both local link
holes and repetition across pairs are controlled. With a pool $Y\subseteq U$ of size
at least $n/a$, two divisible rank-$r$ sheets per pair and distinct exterior tags,
the same common extra faces plus the appropriate directional differences partition into
actual words on both sheets. Every common extra face meets $Y$, and both its tagged
degree and the joint full-word incidence are at most $n/t$ per $r$-set.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; separating host supply from directional demands)][glockKuhnLoOsthus2023]. -/
public theorem two_scale_link_equalization (r a : ℕ) (hr : 0 < r) (ha : 0 < a) :
    ∃ f : ℕ, 0 < f ∧ ∀ t > 0, ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I]
      (U Y : Finset (Fin n))
      (x : I ↪ Fin n) (H : I → Bool → Finset (Finset (Fin n))), Y ⊆ U → n ≤ a * Y.card →
      (∀ i, x i ∉ U) → (∀ i z, H i z ⊆ U.powersetCard r ∧ r + 1 ∣ (H i z).card) →
      let M := Finset.univ.biUnion fun i ↦ (U.powersetCard r \ (H i false ∩ H i true)).image
        (insert (x i))
      let delta := Finset.univ.biUnion fun i ↦
        ((H i false \ H i true) ∪ (H i true \ H i false)).image (insert (x i))
      (∀ s : Finset (Fin n), s.card = r → (M.filter (s ⊆ ·)).card ≤ n / f) →
      (∀ s : Finset (Fin n), s.card = r → (delta.filter (s ⊆ ·)).card ≤ n / d) →
      ∃ (B : I → Finset (Finset (Fin n))) (C : I → Bool → Finset (Fin (r + (r + 1) - 1) ↪ Fin n)),
        (∀ i, B i ⊆ H i false ∩ H i true ∧ ∀ e ∈ B i, (e ∩ Y).Nonempty) ∧
        (∀ i z, (↑(C i z) : Set (Fin (r + (r + 1) - 1) ↪ Fin n)).PairwiseDisjoint
          (pathCopy r (r + 1)) ∧
          (C i z).biUnion (pathCopy r (r + 1)) = B i ∪ (H i z \ H i (!z)) ∧
          ∀ w ∈ C i z, Finset.univ.image w ⊆ U) ∧
        (∀ i, H i false \ ((C i false).biUnion (pathCopy r (r + 1))) =
          H i true \ ((C i true).biUnion (pathCopy r (r + 1)))) ∧
        ∀ s : Finset (Fin n), s.card = r →
          ((Finset.univ.biUnion fun i ↦ (B i).image (insert (x i))).filter (s ⊆ ·)).card ≤ n / t ∧
          (∑ i, ∑ z, ((C i z).filter fun w : Fin (r + (r + 1) - 1) ↪ Fin n ↦
            s ⊆ Finset.univ.image w).card) ≤ n / t := by
  classical
  obtain ⟨h,go⟩ := neutral_packets_fixed_supply r (2 * (r + 1)) (4 * a) hr (by omega)
  let f := 4*a*h+1
  refine ⟨f,Nat.succ_pos _,fun t ht ↦ ?_⟩
  obtain ⟨g,K,hg,run⟩ := go t ht
  refine ⟨g,max K (4*a*h*r),hg,?_⟩
  intro n hn I fi U Y x H yu big out shape M delta missing tiny
  let D (i : I) := (H i false \ H i true) ∪ (H i true \ H i false)
  have make (i) := signed_sheet_packets (Nat.succ_pos r) (H i) (fun z ↦ (shape i z).2)
  choose P cov dis props using make
  have coverage (i : I) : (P i).biUnion id = D i := cov i
  let J := (i : I) × ↥(P i)
  let R (j : J) := j.2.val
  let part (j : J) (e : ↥(R j)) := decide (e.val ∈ H j.1 true)
  let L (j : J) := (R j).image (insert (x j.1))
  have inDiff (j : J) : R j ⊆ D j.1 := fun e he ↦ coverage j.1 ▸ Finset.mem_biUnion.mpr
    ⟨j.2.val,j.2.property,he⟩
  have under (j : J) : R j ⊆ U.powersetCard r := (inDiff j).trans (Finset.union_subset
    (Finset.sdiff_subset.trans (shape _ false).1) (Finset.sdiff_subset.trans (shape _ true).1))
  have inside (j : J) {e} (he : e ∈ R j) := (Finset.mem_powersetCard.mp (under j he)).1
  have distinction {i j : J} {s u : Finset (Fin n)} (si : s ⊆ U) (uj : u ⊆ U)
      (eq : insert (x i.1) s = insert (x j.1) u) : i.1 = j.1 ∧ s = u := by
    have same := (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self (x i.1) s)).resolve_right
      (fun h ↦ out _ (uj h))
    have erase := congrArg (fun e ↦ e.erase (x j.1)) (same ▸ eq)
    rw [Finset.erase_insert (fun h ↦ out _ (si h)),
      Finset.erase_insert (fun h ↦ out _ (uj h))] at erase
    exact ⟨x.injective same,erase⟩
  have unique (i j : J) (ne : i ≠ j) : Disjoint (L i) (L j) := by
    apply Finset.disjoint_left.mpr; intro v hi hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi; obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hj
    obtain ⟨ij,ef⟩ := distinction (i := j) (j := i) (inside j hu) (inside i hs) eq
    rcases i with ⟨i,l⟩; rcases j with ⟨j,b⟩; change j = i at ij; subst j
    exact Finset.disjoint_left.mp (dis i l.property b.property (fun h ↦ ne
      (congrArg (Sigma.mk i) (Subtype.ext h)))) hs (ef ▸ hu)
  have total : Finset.univ.biUnion L ⊆ delta := by
    intro v hv; obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨j.1,Finset.mem_univ _,Finset.mem_image_of_mem _ (inDiff j hs)⟩
  have pad (j : J) := (props j.1 j.2.val j.2.property).2.2
  have compare (j : J) (z) : (Finset.univ.filter (part j · = z)).card =
      ((R j).filter (fun e ↦ decide (e ∈ H j.1 true) = z)).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    apply congrArg Finset.card; ext e
    simp only [Finset.univ_eq_attach, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
      true_and, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨he,hz⟩ ↦ ⟨he,hz⟩, fun ⟨he,hz⟩ ↦ ⟨he,hz⟩⟩
  let G := Finset.univ \ M
  obtain ⟨B,C,legal,rows,sep,cost⟩ := run n ((le_max_left ..).trans hn) J U Y G (fun j ↦ x j.1) R
    part yu (fun j ↦ out _) (fun j ↦ ⟨(props _ _ j.2.property).1,(props _ _ j.2.property).2.1,
      under j⟩) (fun j ↦ by obtain ⟨p,hp,ok⟩ := pad j; exact ⟨p,hp,fun z ↦ compare j z ▸ ok z⟩)
    unique (fun s hs ↦ (Finset.card_le_card (Finset.filter_subset_filter _ total)).trans
      (tiny s hs))
    (dense_supply ha ((le_max_right ..).trans hn) (Nat.le_succ _) Y big M missing)
  let common (i : I) := Finset.univ.biUnion fun j : ↥(P i) ↦ B ⟨i,j⟩
  let words (i : I) (z : Bool) := Finset.univ.biUnion fun j : ↥(P i) ↦ C ⟨i,j⟩ z
  have cover (j : J) (z) : (C j z).biUnion (pathCopy r (r + 1)) =
      B j ∪ (R j ∩ (H j.1 z \ H j.1 (!z))) := (rows j z).2.1.trans (by
    rw [show (Finset.univ.filter (part j · = z)).image Subtype.val = _ from
      signed_part (H j.1) (R j) (inDiff j) z])
  have forward (j : J) (z) {w} (hw : w ∈ C j z) {e} (he : e ∈ pathCopy r (r + 1) w) :
      e ∈ B j ∪ R j := by
    have hit := cover j z ▸ Finset.mem_biUnion.mpr ⟨w,hw,he⟩
    exact (Finset.mem_union.mp hit).elim (Finset.mem_union_left _) (fun h ↦
      Finset.mem_union_right _ (Finset.mem_inter.mp h).1)
  have available (j : J) {e} (he : e ∈ B j) : e ∈ H j.1 false ∩ H j.1 true := by
    obtain ⟨w,hw,face⟩ := Finset.mem_biUnion.mp ((cover j false).symm ▸ Finset.mem_union_left _ he)
    have facts := path_window_support w face
    have full := Finset.mem_powersetCard.mpr ⟨facts.1.trans ((rows j false).2.2 w hw),facts.2⟩
    by_contra absent
    exact (Finset.mem_sdiff.mp ((legal j).1 (Finset.mem_image_of_mem _ he))).2
      (Finset.mem_biUnion.mpr ⟨j.1,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
        ⟨full,absent⟩)⟩)
  have combine (i : I) (z : Bool) : (words i z).biUnion (pathCopy r (r + 1)) =
      common i ∪ (H i z \ H i (!z)) := by
    ext e; constructor
    · intro he; obtain ⟨w,hw,face⟩ := Finset.mem_biUnion.mp he
      obtain ⟨j,_,wj⟩ := Finset.mem_biUnion.mp hw
      have hit := cover ⟨i,j⟩ z ▸ Finset.mem_biUnion.mpr ⟨w,wj,face⟩
      exact (Finset.mem_union.mp hit).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_univ _,h⟩)) (fun h ↦ Finset.mem_union_right _ (Finset.mem_inter.mp h).2)
    · intro he
      have lift (j : ↥(P i)) (h : e ∈ B ⟨i,j⟩ ∪ (R ⟨i,j⟩ ∩ (H i z \ H i (!z)))) :
          e ∈ (words i z).biUnion (pathCopy r (r + 1)) := by
        obtain ⟨w,hw,ew⟩ := Finset.mem_biUnion.mp ((cover ⟨i,j⟩ z).symm ▸ h)
        exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hw⟩,ew⟩
      rcases Finset.mem_union.mp he with hb | hd
      · obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp hb; exact lift j (Finset.mem_union_left _ hit)
      · have all : e ∈ D i := by
          cases z
          · exact Finset.mem_union_left _ hd
          · exact Finset.mem_union_right _ hd
        obtain ⟨j,jp,ej⟩ := Finset.mem_biUnion.mp ((coverage i).symm ▸ all)
        exact lift ⟨j,jp⟩ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ej,hd⟩))
  refine ⟨common,words,fun i ↦ ⟨?_,?_⟩,fun i z ↦ ⟨?_,combine i z,?_⟩,fun i ↦ ?_,fun s hs ↦ ⟨?_,?_⟩⟩
  · intro e he; obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp he; exact available ⟨i,j⟩ hit
  · intro e he; obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp he; exact (legal ⟨i,j⟩).2 e hit
  · intro w hw v hv ne
    obtain ⟨j,_,wj⟩ := Finset.mem_biUnion.mp hw; obtain ⟨l,_,vl⟩ := Finset.mem_biUnion.mp hv
    by_cases jl : j = l
    · subst l; exact (rows ⟨i,j⟩ z).1 wj vl ne
    · apply Finset.disjoint_left.mpr; intro e he hf
      have ij : (⟨i,j⟩ : J) ≠ ⟨i,l⟩ := fun eq ↦ jl (@sigma_mk_injective I (fun k ↦ ↥(P k)) i j l eq)
      exact Finset.disjoint_left.mp (sep _ _ ij)
        (Finset.mem_image_of_mem (insert (x i)) (forward ⟨i,j⟩ z wj he))
        (Finset.mem_image_of_mem (insert (x i)) (forward ⟨i,l⟩ z vl hf))
  · intro w hw; obtain ⟨j,_,wj⟩ := Finset.mem_biUnion.mp hw; exact (rows ⟨i,j⟩ z).2.2 w wj
  · rw [combine,combine]; ext e; simp only [Bool.not_false,Bool.not_true,Finset.mem_sdiff,
      Finset.mem_union]; tauto
  · apply le_trans _ (cost s hs).1; apply Finset.card_le_card; apply Finset.filter_subset_filter
    intro e he; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hi; obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hf
    exact Finset.mem_biUnion.mpr ⟨⟨i,j⟩,Finset.mem_univ _,Finset.mem_image_of_mem _ hj⟩
  · apply le_trans _ (cost s hs).2
    let charge := fun (j : J) z ↦ ((C j z).filter fun w : Fin (r + (r + 1) - 1) ↪ Fin n ↦
      s ⊆ Finset.univ.image w).card
    have per (i) (z : Bool) : ((words i z).filter fun w : Fin (r + (r + 1) - 1) ↪ Fin n ↦
        s ⊆ Finset.univ.image w).card ≤ ∑ j : ↥(P i), charge ⟨i,j⟩ z := by
      dsimp only [words,charge]; rw [Finset.filter_biUnion]; exact Finset.card_biUnion_le
    calc
      _ ≤ ∑ i, ∑ z, ∑ j : ↥(P i), charge ⟨i,j⟩ z := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun z _ ↦ per i z
      _ = ∑ i, ∑ j : ↥(P i), ∑ z, charge ⟨i,j⟩ z := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := (Fintype.sum_sigma (fun j : J ↦ ∑ z : Bool, charge j z)).symm

end MathlibExt.Combinatorics.UniversalCycles
