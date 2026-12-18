/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.WeightedCactus
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimum cuts of a weighted cactus

Deleting a tree edge, or two edges of one cycle, separates the ends of a deleted edge:
otherwise a simple path in the remaining graph closes to a forbidden cycle. Conversely, a cut
cannot cross a cycle exactly once. These facts identify the minimum boundaries. To count
unordered cuts we select the unique side containing a specified root.
-/

namespace WeightedCactus

open Graph Finset

variable {V E : Type*} {H : Graph V E}

private theorem cycle_other {C : Set E} (hC : IsCycle H C) {S : Set V} {a : E}
    (ha : a ∈ C) (hs : a ∈ H.edgeCut S) : ∃ b ∈ C, b ≠ a ∧ b ∈ H.edgeCut S := by
  classical
  obtain ⟨n, v, e, _, he, link, rfl⟩ := hC
  obtain ⟨j, rfl⟩ := ha
  let f (i : Fin (n + 2)) : ℤ := if v i ∈ S then 1 else 0
  have total : ∑ i, (f (i + 1) - f i) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 2))) f
  by_contra! hn
  have eq0 (i : Fin (n + 2)) (hij : i ≠ j) : f (i + 1) - f i = 0 := by
    have h := hn (e i) ⟨i, rfl⟩ (he.ne hij)
    rw [(link i).mem_edgeCut_iff] at h
    by_cases hi : v i ∈ S <;> by_cases hi' : v (i + 1) ∈ S <;> simp_all [f]
  rw [sum_eq_single j (fun i _ hij ↦ eq0 i hij) (by simp)] at total
  rcases (link j).mem_edgeCut_iff.mp hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [f, h₁, h₂] at total

-- Close a path of length n+1 by an extra edge. Its ordinary steps have increasing indices;
-- unordered endpoint uniqueness rules out using the same label twice.
private theorem close_path {F : Set E} {a : E} (ha : a ∈ F) {x y : (H.deleteEdges F).vertexSet}
    (hxy : H.IsLink a x.val y.val) (hne : x ≠ y)
    (hr : (H.deleteEdges F).toSimpleGraph.Reachable x y) :
    ∃ C, IsCycle H C ∧ a ∈ C ∧ ∀ b ∈ C, b ∈ F → b = a := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_isPath
  obtain ⟨n, len⟩ : ∃ n, p.length = n + 1 := by
    cases h : p.length with
    | zero => exact (hne (p.getVert_zero.symm.trans (h ▸ p.getVert_length))).elim
    | succ n => exact ⟨n, rfl⟩
  let v (i : Fin (n + 2)) := (p.getVert i.val).val
  have vi : Function.Injective v := by
    intro i j h
    exact Fin.ext (hp.getVert_injOn (by change i.val ≤ p.length; omega)
      (by change j.val ≤ p.length; omega) (Subtype.ext h))
  have steps (i : Fin (n + 1)) : ∃ e ∉ F, H.IsLink e (p.getVert i.val) (p.getVert (i.val+1)) :=
    by
      obtain ⟨e, he, hout⟩ := (p.adj_getVert_succ (by omega : i.val < p.length)).2
      exact ⟨e, hout, he⟩
  choose d dout dlink using steps
  let e (i : Fin (n + 2)) := if h : i.val < n + 1 then d ⟨i.val, h⟩ else a
  have ordinary {i : Fin (n + 2)} (h : i.val < n + 1) :
      H.IsLink (e i) (v i) (p.getVert (i.val + 1)) := by
    simpa only [e, v, dite_eq_left h] using dlink ⟨i.val, h⟩
  have endcase {i : Fin (n + 2)} (h : ¬ i.val < n + 1) : i = Fin.last (n + 1) := Fin.ext (by
    change i.val = n + 1; omega)
  have link (i : Fin (n + 2)) : H.IsLink (e i) (v i) (v (i + 1)) := by
    by_cases h : i.val < n + 1
    · simpa [v, Fin.val_add_one_of_lt (show i < Fin.last (n + 1) from h)] using ordinary h
    · rw [endcase h, Fin.last_add_one]
      simpa [e, v, ← len] using hxy.symm
  have idx {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
      (eq : (p.getVert a).val = (p.getVert b).val) :
      a = b := hp.getVert_injOn ha hb (Subtype.ext eq)
  have ei : Function.Injective e := by
    intro i j eq
    by_cases hi : i.val < n + 1 <;> by_cases hj : j.val < n + 1
    · have h := (ordinary hi).eq_and_eq_or_eq_and_eq (eq ▸ ordinary hj)
      rcases h with ⟨hu, _⟩ | ⟨hu, hw⟩
      · exact vi hu
      · have h₁ := idx (a := i.val) (b := j.val + 1) (by omega) (by omega) hu
        have h₂ := idx (a := i.val + 1) (b := j.val) (by omega) (by omega) hw
        omega
    · simp only [e, dite_eq_left hi, dite_eq_right hj] at eq
      exact (dout ⟨i.val, hi⟩ (eq ▸ ha)).elim
    · simp only [e, dite_eq_right hi, dite_eq_left hj] at eq
      exact (dout ⟨j.val, hj⟩ (eq ▸ ha)).elim
    · exact (endcase hi).trans (endcase hj).symm
  refine ⟨Set.range e, ⟨n, v, e, vi, ei, link, rfl⟩, ⟨Fin.last (n + 1), by simp [e]⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ hin
  by_cases h : i.val < n + 1
  · exact (dout ⟨i.val, h⟩ (by simpa only [e, dite_eq_left h] using hin)).elim
  · simp only [e, dite_eq_right h]

private theorem isolating_cut [H.Loopless] {F : Set E} {a : E} (ha : a ∈ F)
    (hedge : a ∈ H.edgeSet)
    (hc : ¬ ∃ C, IsCycle H C ∧ a ∈ C ∧ ∀ b ∈ C, b ∈ F → b = a) :
    ∃ S, a ∈ H.edgeCut S ∧ H.edgeCut S ⊆ F := by
  obtain ⟨x,y,hxy⟩ := H.exists_isLink_of_mem_edgeSet hedge
  let x' : (H.deleteEdges F).vertexSet := ⟨x, hxy.left_mem⟩
  let S := {v | ∃ hv : v ∈ (H.deleteEdges F).vertexSet,
    (H.deleteEdges F).toSimpleGraph.Reachable x' ⟨v, hv⟩}
  have hy : y ∉ S := by
    rintro ⟨hy, h⟩
    exact hc (close_path ha hxy (fun eq ↦ hxy.ne (congrArg Subtype.val eq)) h)
  refine ⟨S, hxy.mem_edgeCut_iff.mpr (.inl ⟨⟨x'.prop, .refl x'⟩, hy⟩), ?_⟩
  intro b hbcut
  obtain ⟨u, v, huv, ⟨hu, hreach⟩, hv⟩ := Graph.mem_edgeCut_iff.mp hbcut
  by_contra hb
  have step : (H.deleteEdges F).toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, huv.right_mem⟩ :=
    ⟨fun heq ↦ huv.ne (congrArg Subtype.val heq), b, huv, hb⟩
  exact hv ⟨huv.right_mem, hreach.trans step.reachable⟩

private theorem cycle_edge_mem {C : Set E} (hc : IsCycle H C) {e : E} (he : e ∈ C) :
    e ∈ H.edgeSet := by
  obtain ⟨_, _, _, _, _, h, rfl⟩ := hc
  obtain ⟨i, rfl⟩ := he
  exact (h i).edge_mem

private theorem tree_realized [H.Loopless] {e : E} (he : IsTreeEdge H e) :
    ∃ S, H.edgeCut S = {e} := by
  obtain ⟨S, hmem, hsub⟩ := isolating_cut (F := {e}) (Set.mem_singleton e) he.1 (by
    rintro ⟨C, hc, hin, _⟩
    exact he.2 ⟨he.1, C, hc, hin⟩)
  exact ⟨S, Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hmem)⟩

private theorem pair_realized [H.Loopless] (hH : IsCactus H) {C : Set E} (hc : IsCycle H C)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : ∃ S, H.edgeCut S = {a, b} := by
  classical
  obtain ⟨S, hmem, hsub⟩ := isolating_cut (F := {a, b}) (a := a) (by simp)
    (cycle_edge_mem hc ha) (by
      rintro ⟨D, hD, haD, h⟩
      have eq := hH.2.2 a D C hD hc haD ha
      exact hab (h b (eq.symm ▸ hb) (by simp)).symm)
  obtain ⟨z, _, hza, hz⟩ := cycle_other hc ha hmem
  have hzb : z = b := by simpa [hza] using hsub hz
  exact ⟨S, Set.Subset.antisymm hsub
    (Set.insert_subset hmem (Set.singleton_subset_iff.mpr (hzb ▸ hz)))⟩

private theorem side_agree (hH : IsCactus H) {r : V} (hr : r ∈ H.vertexSet) {S T : Set V}
    (hS : S ⊆ H.vertexSet) (hT : T ⊆ H.vertexSet) (hcut : H.edgeCut S = H.edgeCut T)
    (hroot : r ∈ S ↔ r ∈ T) : S = T := by
  classical
  ext v
  by_cases hv : v ∈ H.vertexSet
  · induction hH.2.1 r hr v hv with
    | refl => exact hroot
    | @tail x y _ hadj ih =>
      obtain ⟨e, he⟩ := hadj
      have hh : e ∈ H.edgeCut S ↔ e ∈ H.edgeCut T := by rw [hcut]
      rw [he.mem_edgeCut_iff, he.mem_edgeCut_iff] at hh
      specialize ih he.left_mem
      tauto
  · exact iff_of_false (fun h ↦ hv (hS h)) (fun h ↦ hv (hT h))

private noncomputable abbrev edges (H : Graph V E) (hf : H.edgeSet.Finite) : Finset E := hf.toFinset

variable {H : Graph V E} (heFin : H.edgeSet.Finite)
include heFin

private noncomputable abbrev boundary (S : Set V) :=
  (heFin.subset (H.edgeCut_subset_edgeSet (S := S))).toFinset

private noncomputable def trees : Finset E := by
  classical exact (edges H heFin).filter (IsTreeEdge H)

private noncomputable def cycles : Finset (Finset E) := by
  classical exact (edges H heFin).powerset.filter fun C : Finset E ↦ IsCycle H (C : Set E)

private noncomputable def shapes : Finset (Finset E) := by
  classical
  exact ((trees heFin).image fun e ↦ {e}) ∪ (cycles heFin).biUnion (fun C ↦ C.powersetCard 2)

private theorem mem_shapes {F : Finset E} : F ∈ shapes heFin ↔
    (∃ e, IsTreeEdge H e ∧ (F : Set E) = {e}) ∨
    ∃ C, IsCycle H C ∧ (F : Set E) ⊆ C ∧ F.card = 2 := by
  classical
  have eqT (e : E) : (e ∈ edges H heFin ∧ IsTreeEdge H e) ↔ IsTreeEdge H e :=
    ⟨And.right, fun he ↦ ⟨heFin.mem_toFinset.mpr he.1, he⟩⟩
  have eqC (C : Finset E) : (C ⊆ edges H heFin ∧ IsCycle H (C : Set E)) ↔
      IsCycle H (C : Set E) :=
    ⟨And.right, fun h ↦ ⟨fun e he ↦ heFin.mem_toFinset.mpr (cycle_edge_mem h he), h⟩⟩
  simp only [shapes, mem_union, mem_image, trees, mem_filter, mem_biUnion,
    cycles, mem_powerset, eqT, eqC, mem_powersetCard]
  constructor
  · rintro (⟨e, h, rfl⟩ | ⟨C, hc, h, hcard⟩)
    · exact .inl ⟨e, h, coe_singleton e⟩
    · exact .inr ⟨C, hc, h, hcard⟩
  · rintro (⟨e, he, hh⟩ | ⟨C, hc, h, hcard⟩)
    · exact .inl ⟨e, he, coe_injective (by rw [coe_singleton, hh])⟩
    · right
      have hf : C.Finite := heFin.subset (fun e he ↦ cycle_edge_mem hc he)
      exact ⟨hf.toFinset, by simpa using hc, fun e he ↦ hf.mem_toFinset.mpr (h he), hcard⟩

private theorem shapes_card (hH : IsCactus H) :
    (shapes heFin).card = (trees heFin).card + ∑ C ∈ cycles heFin, C.card.choose 2 := by
  classical
  have dis : Disjoint ((trees heFin).image fun e ↦ ({e} : Finset E))
      ((cycles heFin).biUnion fun C ↦ C.powersetCard 2) := by
    rw [disjoint_left]
    rintro F hf hg
    obtain ⟨e, _, rfl⟩ := mem_image.mp hf
    obtain ⟨C, _, h⟩ := mem_biUnion.mp hg
    simpa using (mem_powersetCard.mp h).2
  have pairwise : (↑(cycles heFin) : Set (Finset E)).PairwiseDisjoint
      (fun C ↦ C.powersetCard 2) := by
    intro C hc D hd hne
    apply disjoint_left.mpr
    rintro F hf hg
    obtain ⟨hFC, hcard⟩ := mem_powersetCard.mp hf
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < F.card by omega)
    have hC : IsCycle H (C : Set E) := (mem_filter.mp hc).2
    have hD : IsCycle H (D : Set E) := (mem_filter.mp hd).2
    exact hne (coe_injective (hH.2.2 a _ _ hC hD (hFC ha) ((mem_powersetCard.mp hg).1 ha)))
  rw [shapes, card_union_of_disjoint dis, card_biUnion pairwise,
    card_image_of_injective _ (fun _ _ h ↦ singleton_injective h)]
  simp only [card_powersetCard]

private theorem shape_realized [H.Loopless] (hc : IsCactus H) {F : Finset E}
    (hf : F ∈ shapes heFin) :
    F.Nonempty ∧ ∃ S, H.edgeCut S = (F : Set E) := by
  classical
  rcases (mem_shapes heFin).mp hf with ⟨e, he, eq⟩ | ⟨C, hC, hFC, hn⟩
  · obtain ⟨S, hS⟩ := tree_realized he
    exact ⟨⟨e, (show e ∈ (F : Set E) by simp [eq])⟩, S, hS.trans eq.symm⟩
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hn
    obtain ⟨S, hS⟩ := pair_realized hc hC (hFC (by simp : a ∈ ({a,b} : Finset E)))
      (hFC (by simp : b ∈ ({a,b} : Finset E))) hab
    exact ⟨by simp, S, by simpa using hS⟩

private theorem weight_classify (w : E → ℝ) {lam : ℝ} (hl : 0 < lam)
    (ht : ∀ e, IsTreeEdge H e → w e = lam) (hc : ∀ e, IsCycleEdge H e → w e = lam / 2)
    (S : Set V) (hn : (boundary heFin S).Nonempty) :
    lam ≤ ∑ e ∈ boundary heFin S, w e ∧
      ((∑ e ∈ boundary heFin S, w e) = lam ↔ boundary heFin S ∈ shapes heFin) := by
  classical
  let F := boundary heFin S
  have memF {e : E} : e ∈ F ↔ e ∈ H.edgeCut S :=
    (heFin.subset (H.edgeCut_subset_edgeSet (S := S))).mem_toFinset
  have actual {e : E} (he : e ∈ F) := H.edgeCut_subset_edgeSet (memF.mp he)
  have lo {e : E} (he : e ∈ F) : lam / 2 ≤ w e := by
    by_cases cy : IsCycleEdge H e
    · exact (hc _ cy).ge
    · rw [ht _ ⟨actual he, cy⟩]; linarith
  have total : (F.card : ℝ) * (lam / 2) ≤ ∑ e ∈ F, w e := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := F) (fun e he ↦ lo he)
  change lam ≤ ∑ e ∈ F, w e ∧ ((∑ e ∈ F, w e) = lam ↔ F ∈ shapes heFin)
  by_cases hone : F.card = 1
  · obtain ⟨a, ha⟩ := card_eq_one.mp hone
    have ham : a ∈ F := by simp [ha]
    have tree : IsTreeEdge H a := by
      refine ⟨actual ham, ?_⟩
      rintro ⟨_, C, cy, hin⟩
      obtain ⟨b, _, hba, hb⟩ := cycle_other cy hin (memF.mp ham)
      exact hba (by simpa [ha] using memF.mpr hb)
    have form : F ∈ shapes heFin := (mem_shapes heFin).mpr (.inl ⟨a, tree, by simp [ha]⟩)
    have hsum : (∑ e ∈ F, w e) = lam := by simp [ha, ht a tree]
    exact ⟨hsum.ge, iff_of_true hsum form⟩
  have two : 2 ≤ F.card := by have := card_pos.mpr hn; change 0 < F.card at this; omega
  have lower : lam ≤ ∑ e ∈ F, w e := by
    have le : (2 : ℝ) ≤ F.card := by exact_mod_cast two
    nlinarith only [total, mul_le_mul_of_nonneg_right le (show 0 ≤ lam/2 by linarith)]
  refine ⟨lower, ?_, ?_⟩
  · intro eq
    have hi : (F.card : ℝ) ≤ 2 := (mul_le_mul_iff_left₀ (show 0 < lam / 2 by linarith)).mp
      (show (F.card : ℝ) * (lam / 2) ≤ 2 * (lam / 2) by linarith)
    have hn2 : F.card = 2 := Nat.le_antisymm (by exact_mod_cast hi) two
    obtain ⟨a, b, hab, eqF⟩ := card_eq_two.mp hn2
    have ha : a ∈ F := by simp [eqF]
    have hb : b ∈ F := by simp [eqF]
    have sum2 : w a + w b = lam := by simpa [eqF, hab] using eq
    have cy : IsCycleEdge H a := by
      by_contra h
      rw [ht _ ⟨actual ha, h⟩] at sum2
      linarith [lo hb]
    obtain ⟨_, C, hC, hin⟩ := cy
    obtain ⟨c, hcC, hca, hcut⟩ := cycle_other hC hin (memF.mp ha)
    have hcb : c = b := by simpa [eqF, hca] using memF.mpr hcut
    exact (mem_shapes heFin).mpr (.inr ⟨C, hC, by
      rw [eqF, coe_insert, coe_singleton]
      exact Set.insert_subset hin (Set.singleton_subset_iff.mpr (hcb ▸ hcC)), hn2⟩)
  · intro h
    rcases (mem_shapes heFin).mp h with ⟨a, _, hh⟩ | ⟨C, hC, hFC, hn2⟩
    · have heq : F = {a} := coe_injective (by simpa using hh)
      simp [heq] at hone
    · obtain ⟨a,b,hab,hh⟩ := card_eq_two.mp hn2
      have hw (e : E) (hm : e ∈ F) : w e = lam / 2 := hc _ ⟨actual hm, C, hC, hFC hm⟩
      have ha := hw a (by simp [hh]); have hb := hw b (by simp [hh])
      simp [hh, hab, ha, hb]

omit heFin in
private theorem vertex_cut_empty (H : Graph V E) : H.edgeCut H.vertexSet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨_, _, h, _, hnot⟩ := Graph.mem_edgeCut_iff.mp he
  exact hnot h.right_mem

private theorem nonempty_boundary (hc : IsCactus H) {S : Set V} (hn : S.Nonempty)
    (hs : S ⊂ H.vertexSet) : (boundary heFin S).Nonempty := by
  obtain ⟨u, hu⟩ := hn
  by_contra h
  have eq : H.edgeCut S = H.edgeCut H.vertexSet := by
    rw [vertex_cut_empty]
    exact Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
      h ⟨e, (heFin.subset (H.edgeCut_subset_edgeSet (S := S))).mem_toFinset.mpr he⟩
  exact hs.ne (side_agree hc (hs.le hu) hs.le Set.Subset.rfl eq (iff_of_true hu (hs.le hu)))

private theorem rooted_shape [H.Loopless] (hc : IsCactus H) {r : V} (hr : r ∈ H.vertexSet)
    {F : Finset E} (hf : F ∈ shapes heFin) :
    ∃ S ⊂ H.vertexSet, r ∈ S ∧ boundary heFin S = F := by
  classical
  obtain ⟨hne, S, hS⟩ := shape_realized heFin hc hf
  let T := H.vertexSet \ S
  have hT : H.edgeCut T = (F : Set E) := (H.edgeCut_vertexSet_diff).trans hS
  have ex : ∃ U ⊆ H.vertexSet, r ∈ U ∧ H.edgeCut U = (F : Set E) := by
    by_cases h : r ∈ T
    · exact ⟨T, Set.sdiff_subset, h, hT⟩
    · exact ⟨H.vertexSet \ T, Set.sdiff_subset, ⟨hr,h⟩, H.edgeCut_vertexSet_diff.trans hT⟩
  obtain ⟨U, hu, hrU, hU⟩ := ex
  have ne : U ≠ H.vertexSet := by
    rintro rfl
    have := (vertex_cut_empty H).symm.trans hU
    exact hne.ne_empty (coe_injective (by simpa using this.symm))
  exact ⟨U, hu.ssubset_of_ne ne, hrU, coe_injective (by
    simpa only [Set.Finite.coe_toFinset] using hU)⟩

private theorem shapes_nonempty (hc : IsCactus H) {r : V} (hr : r ∈ H.vertexSet)
    (hV : H.vertexSet.Nontrivial) : (shapes heFin).Nonempty := by
  classical
  obtain ⟨v, hv, hvr⟩ := hV.exists_ne r
  have hs : ({r} : Set V) ⊂ H.vertexSet := (Set.singleton_subset_iff.mpr hr).ssubset_of_ne
    (fun eq ↦ hvr (Set.mem_singleton_iff.mp (eq.symm ▸ hv)))
  obtain ⟨e, he⟩ := nonempty_boundary heFin hc (Set.singleton_nonempty r) hs
  have hecut := (heFin.subset (H.edgeCut_subset_edgeSet (S := {r}))).mem_toFinset.mp he
  by_cases cy : IsCycleEdge H e
  · obtain ⟨_, C, hC, heC⟩ := cy
    obtain ⟨b, hbC, hbe, _⟩ := cycle_other hC heC hecut
    refine ⟨{e, b}, (mem_shapes heFin).mpr (.inr ⟨C, hC, ?_, card_pair hbe.symm⟩)⟩
    rw [coe_insert, coe_singleton]
    exact Set.insert_subset heC (Set.singleton_subset_iff.mpr hbC)
  · exact ⟨{e}, (mem_shapes heFin).mpr
      (.inl ⟨e, ⟨H.edgeCut_subset_edgeSet hecut, cy⟩, coe_singleton _⟩)⟩

open Classical in
/-- **Minimum cuts of a loopless weighted cactus.**
Let $H$ be a finite connected loopless multigraph on at least two vertices in which each edge
belongs to at most one simple cycle; two parallel edges form a cycle of length two. Give each
tree edge weight $\lambda>0$ and each cycle edge weight $\lambda/2$. The minimum weight among
nontrivial vertex bipartitions is $\lambda$. A nonempty proper vertex set attains this weight
exactly when its boundary is one tree edge or two edges on the same cycle. The number of
unordered minimum bipartitions is $t+\sum_C\binom{|C|}{2}$, where $t$ counts tree edges and
$C$ ranges over distinct cycle edge sets. Each bipartition is counted by its side containing a
fixed vertex.

Source: E. A. Dinitz, A. V. Karzanov and M. V. Lomonosov, *On the Structure of the System of
Minimum Edge Cuts of a Graph* (1976), [§1, p. 1 of Karzanov’s translation](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=1),
for the weighting and the classification of proper and minimum cuts of a plant. The finite
count is derived here, with looplessness explicit. -/
public theorem minimum_cuts_of_loopless_cactus (hvFin : H.vertexSet.Finite)
    [H.Loopless] (hc : IsCactus H)
    (hV : H.vertexSet.Nontrivial) (r : V) (hr : r ∈ H.vertexSet) (w : E → ℝ) {lam : ℝ}
    (hl : 0 < lam) (wt : ∀ e, IsTreeEdge H e → w e = lam)
    (wc : ∀ e, IsCycleEdge H e → w e = lam / 2) :
    let cost (S : Set V) := ∑ e ∈ (heFin.subset (H.edgeCut_subset_edgeSet (S := S))).toFinset, w e
    IsLeast (cost '' {S : Set V | S.Nonempty ∧ S ⊂ H.vertexSet}) lam ∧
    (∀ S : Set V, S.Nonempty → S ⊂ H.vertexSet → (cost S = lam ↔
      (∃ e, IsTreeEdge H e ∧ H.edgeCut S = {e}) ∨
      ∃ C, IsCycle H C ∧ H.edgeCut S ⊆ C ∧ (H.edgeCut S).ncard = 2)) ∧
    {S : Set V | S ⊂ H.vertexSet ∧ r ∈ S ∧ cost S = lam}.ncard =
      (heFin.toFinset.filter (IsTreeEdge H)).card +
        ∑ C ∈ (heFin.toFinset.powerset.filter fun C : Finset E ↦ IsCycle H (C : Set E)),
          C.card.choose 2 := by
  classical
  intro cost
  have cert (S : Set V) (hn : S.Nonempty) (hs : S ⊂ H.vertexSet) :
      lam ≤ cost S ∧ (cost S = lam ↔ boundary heFin S ∈ shapes heFin) :=
    weight_classify heFin w hl wt wc S (nonempty_boundary heFin hc hn hs)
  let Q := {S : Set V | S ⊂ H.vertexSet ∧ r ∈ S ∧ cost S = lam}
  have realize (F : Finset E) (hf : F ∈ shapes heFin) : ∃ S ∈ Q, boundary heFin S = F := by
    obtain ⟨S, hs, hrS, hSF⟩ := rooted_shape heFin hc hr hf
    exact ⟨S, ⟨hs, hrS, (cert S ⟨r, hrS⟩ hs).2.mpr (hSF ▸ hf)⟩, hSF⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨F, hf⟩ := shapes_nonempty heFin hc hr hV
    obtain ⟨S, ⟨hs, hrS, hh⟩, _⟩ := realize F hf
    exact ⟨S, ⟨⟨r, hrS⟩, hs⟩, hh⟩
  · rintro _ ⟨S, ⟨hn, hs⟩, rfl⟩
    exact (cert S hn hs).1
  · intro S hn hs
    rw [(cert S hn hs).2, mem_shapes heFin]
    rw [(H.edgeCut S).ncard_eq_toFinset_card (heFin.subset H.edgeCut_subset_edgeSet)]
    simp only [boundary, Set.Finite.coe_toFinset]
  · change Q.ncard = _
    change Q.ncard = (trees heFin).card + ∑ C ∈ cycles heFin, C.card.choose 2
    have finiteQ : Q.Finite := hvFin.powerset.subset fun S h ↦ h.1.le
    rw [Q.ncard_eq_toFinset_card finiteQ, ← shapes_card heFin hc]
    apply card_bij (fun S _ ↦ boundary heFin S)
    · intro S hS
      obtain ⟨hs, hrS, hcost⟩ := finiteQ.mem_toFinset.mp hS
      exact (cert S ⟨r, hrS⟩ hs).2.mp hcost
    · intro S hS T hT eq
      obtain ⟨hs, hrS, _⟩ := finiteQ.mem_toFinset.mp hS
      obtain ⟨ht, hrT, _⟩ := finiteQ.mem_toFinset.mp hT
      apply side_agree hc hr hs.le ht.le _ (iff_of_true hrS hrT)
      simpa only [boundary, Set.Finite.toFinset_inj] using eq
    · intro F hF
      obtain ⟨S, hS, hSF⟩ := realize F hF
      exact ⟨S, finiteQ.mem_toFinset.mpr hS, hSF⟩

end WeightedCactus
