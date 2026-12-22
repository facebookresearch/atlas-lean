/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# Integral multicommodity flow on trees belongs to NP

For each edge the certificate gives a cut crossed by exactly that entry of the edge list.
This checks simplicity and acyclicity together. The edge count then certifies connectedness.
A path uses an edge precisely when its endpoints lie on opposite sides of the edge's cut.
Two masks per cut record the crossing edges and the separated terminal pairs. The latter mask
selects the terms of a binary SUBSET-SUM check on the list of flows, so repeated terminal pairs
keep separate flow amounts. Reducing the flows to total exactly `K` bounds their bit lengths.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees

open SimpleGraph MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck ssCheck_encode)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Inst := IntegralMultiCommodityFlowTreesInstance
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Pair := ℕ × ℕ
private abbrev Bits := List Bool

private def ends (e : Edge) : Pair := (e.1, e.2.1)

private def valid (n : ℕ) (p : Pair) : Prop := p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2

private def simple (i : Inst) : Prop :=
  (edges i).Nodup ∧ ∀ e ∈ edges i, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges i

private def crosses (S : List ℕ) (p : Pair) : Bool :=
  decide (p.1 ∈ S) != decide (p.2 ∈ S)

private def Cut (i : Inst) (e : Pair) (S : List ℕ) : Prop :=
  crosses S e = true ∧ ((edges i).filter (crosses S)).length = 1

variable {i : IntegralMultiCommodityFlowTreesInstance} {e : ℕ × ℕ} {S : List ℕ}

/-! ### Single-edge cuts certify a tree -/

private theorem adj_mem {a b : Fin i.1} (h : (Graph i).Adj a b) :
    (a.val, b.val) ∈ edges i ∨ (b.val, a.val) ∈ edges i :=
  h.2

private theorem edge_adj (he : e ∈ edges i) (hv : valid i.1 e) :
    (Graph i).Adj ⟨e.1, hv.1⟩ ⟨e.2, hv.2.1⟩ :=
  ⟨fun h => hv.2.2 (congrArg Fin.val h), Or.inl he⟩

private theorem edge_count (h : simple i) : (Graph i).edgeSet.ncard = i.2.1.length := by
  classical
  let key : Pair → Sym2 ℕ := fun p => s(p.1, p.2)
  have hn : ((edges i).map key).Nodup := by
    refine h.1.map_on fun p hp q hq heq => ?_
    rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact ((h.2 p hp).2.2.2 (by rwa [h₁, h₂, Prod.mk.eta])).elim
  have him : Sym2.map Fin.val '' (Graph i).edgeSet =
      (↑((edges i).map key).toFinset : Set (Sym2 ℕ)) := by
    ext z
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Sym2.inductionOn with
      | _ a b =>
        rcases adj_mem ((Graph i).mem_edgeSet.mp hw) with hab | hba
        · exact ⟨_, hab, rfl⟩
        · exact ⟨_, hba, Sym2.eq_swap⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨ha, hb, hne, -⟩ := h.2 p hp
      exact ⟨_, (Graph i).mem_edgeSet.mpr (edge_adj hp ⟨ha, hb, hne⟩), rfl⟩
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), him,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hn, List.length_map, edges, List.length_map]

private theorem Cut.unique (hc : Cut i e S) (he : e ∈ edges i) {p : Pair}
    (hp : p ∈ edges i) (hx : crosses S p = true) : p = e := by
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hc.2
  have he' := List.mem_filter.mpr ⟨he, hc.1⟩
  have hp' := List.mem_filter.mpr ⟨hp, hx⟩
  rw [hq, List.mem_singleton] at he' hp'
  exact hp'.trans he'.symm

private theorem crosses_swap (S : List ℕ) (a b : ℕ) :
    crosses S (a, b) = crosses S (b, a) := by
  simp [crosses, bne_comm]

private theorem Cut.adj (hc : Cut i e S) (he : e ∈ edges i) {a b : Fin i.1}
    (hab : (Graph i).Adj a b) :
    crosses S (a.val, b.val) = true ↔ s(a.val, b.val) = s(e.1, e.2) := by
  rw [Sym2.eq_iff]
  constructor
  · intro hx
    rcases adj_mem hab with h | h
    · have ht := hc.unique he h hx
      exact Or.inl ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩
    · have ht := hc.unique he h (by rwa [crosses_swap])
      exact Or.inr ⟨congrArg Prod.snd ht, congrArg Prod.fst ht⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [ha, hb]; exact hc.1
    · rw [ha, hb, crosses_swap]; exact hc.1

private theorem Cut.must_cross (hc : Cut i e S) (he : e ∈ edges i) {a b : Fin i.1}
    (p : (Graph i).Walk a b) (hx : crosses S (a.val, b.val) = true) :
    s(e.1, e.2) ∈ p.edges.map (Sym2.map Fin.val) := by
  induction p with
  | nil => simp [crosses] at hx
  | @cons u v w huv p ih =>
    rw [Walk.edges_cons, List.map_cons, List.mem_cons]
    by_cases h : crosses S (u.val, v.val) = true
    · exact Or.inl ((hc.adj he huv).mp h).symm
    · right
      apply ih
      simp [crosses] at h hx ⊢
      grind

private theorem tree_of_cuts (hv : ∀ p ∈ edges i, valid i.1 p)
    (hn : i.2.1.length + 1 = i.1) (hc : ∀ p ∈ edges i, ∃ S, Cut i p S) :
    simple i ∧ (Graph i).IsTree := by
  have hs : simple i := by
    constructor
    · refine List.nodup_iff_count_le_one.mpr fun p => ?_
      by_cases hp : p ∈ edges i
      · obtain ⟨s, h⟩ := hc p hp
        rw [← List.count_filter h.1]
        exact (List.count_le_length).trans h.2.le
      · rw [List.count_eq_zero_of_not_mem hp]; exact Nat.zero_le _
    · intro p hp
      obtain ⟨ha, hb, hne⟩ := hv p hp
      obtain ⟨s, h⟩ := hc p hp
      refine ⟨ha, hb, hne, fun hr => ?_⟩
      have ht := h.unique hp hr (by rw [crosses_swap]; exact h.1)
      exact hne (congrArg Prod.snd ht)
  refine ⟨hs, isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨?_, ?_⟩⟩
  · refine isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab => ?_
    obtain ⟨p, hp, s, h⟩ : ∃ p ∈ edges i, ∃ s, Cut i p s ∧ s(a.val, b.val) = s(p.1, p.2) := by
      rcases adj_mem hab with ht | ht
      · obtain ⟨s, h⟩ := hc _ ht
        exact ⟨_, ht, s, h, rfl⟩
      · obtain ⟨s, h⟩ := hc _ ht
        exact ⟨_, ht, s, h, Sym2.eq_swap⟩
    refine isBridge_iff_forall_walk_mem_edges.mpr fun w => ?_
    have hm := h.1.must_cross hp w ((h.1.adj hp hab).mpr h.2)
    rw [← h.2] at hm
    exact (List.mem_map_of_injective (Sym2.map.injective Fin.val_injective)).mp hm
  · simpa [edge_count hs] using hn

/-! ### Cuts and paths -/

private theorem exists_cut (hw : WellFormed i) (he : e ∈ edges i) :
    ∃ S : List ℕ, Cut i e S ∧ S.length ≤ i.1 ∧ ∀ a ∈ S, a < i.1 := by
  classical
  obtain ⟨ha, hb, hne, hr⟩ := hw.1.2 _ he
  let a : Fin i.1 := ⟨e.1, ha⟩
  let b : Fin i.1 := ⟨e.2, hb⟩
  let G := (Graph i).deleteEdges {s(a, b)}
  let S := (List.range i.1).filter fun u => decide (∃ v : Fin i.1, v.val = u ∧ G.Reachable a v)
  have hs (v : Fin i.1) : v.val ∈ S ↔ G.Reachable a v := by
    simp [S, v.isLt, Fin.val_inj]
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hw.2.1.isAcyclic
    (edge_adj he ⟨ha, hb, hne⟩)
  have hx : crosses S e = true := by
    have hu : e.1 ∈ S := (hs a).mpr Reachable.rfl
    have hv : e.2 ∉ S := mt (hs b).mp (isBridge_iff.mp hbr)
    simp [crosses, hu, hv]
  refine ⟨S, ⟨hx, ?_⟩, ?_, fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).1⟩
  · suffices ((edges i).filter (crosses S)).Perm [e] from this.length_eq
    refine (List.perm_ext_iff_of_nodup (hw.1.1.filter _) (by simp)).mpr fun p => ?_
    rw [List.mem_singleton, List.mem_filter]
    refine ⟨fun ⟨hp, hxp⟩ => ?_, by rintro rfl; exact ⟨he, hx⟩⟩
    obtain ⟨hu, hv, huv, -⟩ := hw.1.2 _ hp
    let u : Fin i.1 := ⟨p.1, hu⟩
    let v : Fin i.1 := ⟨p.2, hv⟩
    by_cases h : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
      · have ht : p = (e.2, e.1) := Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
        exact (hr (ht ▸ hp)).elim
    · have hg : G.Adj u v := deleteEdges_adj.mpr ⟨edge_adj hp ⟨hu, hv, huv⟩, h⟩
      have hi : p.1 ∈ S ↔ p.2 ∈ S := (hs u).trans <| Iff.trans
        ⟨fun h => h.trans hg.reachable, fun h => h.trans hg.symm.reachable⟩ (hs v).symm
      simp [crosses, hi] at hxp
  · exact (List.length_filter_le _ _).trans List.length_range.le

private theorem Cut.of_trail (hc : Cut i e S) (he : e ∈ edges i) {a b : Fin i.1}
    {p : (Graph i).Walk a b} (ht : p.IsTrail)
    (hm : s(e.1, e.2) ∈ p.edges.map (Sym2.map Fin.val)) : crosses S (a.val, b.val) = true := by
  induction p with
  | nil => simp at hm
  | @cons u v w huv p ih =>
    obtain ⟨ht, hn⟩ := (Walk.isTrail_cons _ _).mp ht
    rw [Walk.edges_cons, List.map_cons, List.mem_cons] at hm
    by_cases h : crosses S (u.val, v.val) = true
    · have hn' : ¬crosses S (v.val, w.val) = true := by
        intro hx
        have hm' := hc.must_cross he p hx
        rw [← (hc.adj he huv).mp h] at hm'
        exact hn ((List.mem_map_of_injective (Sym2.map.injective Fin.val_injective)).mp hm')
      simp [crosses] at h hn' ⊢
      grind
    · have hx := ih ht (hm.resolve_left fun heq => h ((hc.adj he huv).mpr heq.symm))
      simp [crosses] at h hx ⊢
      grind

private theorem Cut.onPath (hc : Cut i e S) (he : e ∈ edges i) (ht : (Graph i).IsTree)
    {q : Pair} (hq : valid i.1 q) : OnPath i q.1 q.2 e.1 e.2 ↔ crosses S q = true := by
  constructor
  · rintro ⟨a, b, p, ha, hb, hp, hm⟩
    have := hc.of_trail he hp.isTrail hm
    rwa [ha, hb, Prod.mk.eta] at this
  · intro hx
    let a : Fin i.1 := ⟨q.1, hq.1⟩
    let b : Fin i.1 := ⟨q.2, hq.2.1⟩
    obtain ⟨p, hp⟩ := (ht.connected a b).exists_isPath
    exact ⟨a, b, p, rfl, rfl, hp, hc.must_cross he p hx⟩

/-! ### The certificate -/

/-- A side of the cut, the edge and pair masks, and the claimed load. -/
private abbrev Row := List ℕ × Bits × Bits × ℕ
private abbrev Cert := List ℕ × List Row

private def RowOK (i : Inst) (fs : List ℕ) (d : Edge) (r : Row) : Prop :=
  crosses r.1 (ends d) = true ∧ r.2.1 = (edges i).map (crosses r.1) ∧
  (r.2.1.filter id).length = 1 ∧ r.2.2.1 = i.2.2.1.map (crosses r.1) ∧
  (pick fs r.2.2.1).sum = r.2.2.2 ∧ r.2.2.2 ≤ d.2.2

private def Accepts (i : Inst) (c : Cert) : Prop :=
  i.2.1.length + 1 = i.1 ∧ 0 < i.2.2.2 ∧ (∀ q ∈ i.2.2.1, valid i.1 q) ∧
  i.2.2.1.length = c.1.length ∧ c.1.sum = i.2.2.2 ∧
  ∀ d ∈ i.2.1, valid i.1 (ends d) ∧ ∃ r ∈ c.2, RowOK i c.1 d r

private theorem RowOK.cut {fs : List ℕ} {d : Edge} {r : Row} (h : RowOK i fs d r) :
    Cut i (ends d) r.1 := by
  refine ⟨h.1, ?_⟩
  simpa [h.2.1, List.filter_map] using h.2.2.1

private theorem pick_ofFn {n : ℕ} (f : Fin n → ℕ) (m : Fin n → Bool) :
    (pick (List.ofFn f) (List.ofFn m)).sum = ∑ j, if m j then f j else 0 := by
  induction n with
  | zero => simp [pick]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ, ← ih]
    cases m 0 <;> simp [pick]

open Classical in
private theorem load_eq (hw : WellFormed i) (he : e ∈ edges i) (hc : Cut i e S)
    (f : Fin i.2.2.1.length → ℕ) :
    (pick (List.ofFn f) (i.2.2.1.map (crosses S))).sum =
      ∑ j, if OnPath i i.2.2.1[j].1 i.2.2.1[j].2 e.1 e.2 then f j else 0 := by
  have hm : i.2.2.1.map (crosses S) = List.ofFn (fun j : Fin i.2.2.1.length =>
      crosses S i.2.2.1[j]) := by
    change _ = List.ofFn (crosses S ∘ i.2.2.1.get)
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hm, pick_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hc.onPath he hw.2.1 (q := i.2.2.1[j]) (hw.2.2.1 _ (List.getElem_mem j.isLt))
  simp only [hj]

private theorem sound {c : Cert} (h : Accepts i c) :
    WellFormed i ∧ IntegralMultiCommodityFlowTreesFeasible i := by
  classical
  obtain ⟨hn, hk, hq, hl, hs, hd⟩ := h
  have hcut : ∀ p ∈ edges i, valid i.1 p ∧ ∃ S, Cut i p S := by
    intro p hp
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hp
    obtain ⟨hv, r, -, hr⟩ := hd d hd'
    exact ⟨hv, _, hr.cut⟩
  obtain ⟨hsim, ht⟩ := tree_of_cuts (fun p hp => (hcut p hp).1) hn
    (fun p hp => (hcut p hp).2)
  have hw : WellFormed i := ⟨hsim, ht, hq, hk⟩
  let f : Fin i.2.2.1.length → ℕ := fun j => c.1.get (j.cast hl)
  have hf : List.ofFn f = c.1 := by
    apply List.ext_getElem (by simpa using hl)
    intros; rw [List.getElem_ofFn]; rfl
  refine ⟨hw, f, ?_, by rw [← List.sum_ofFn, hf, hs]⟩
  intro d hd'
  obtain ⟨-, r, -, hr⟩ := hd d hd'
  have he : ends d ∈ edges i := List.mem_map.mpr ⟨_, hd', rfl⟩
  have hh := load_eq hw he hr.cut f
  rw [hf, ← hr.2.2.2.1, hr.2.2.2.2.1] at hh
  exact hh.ge.trans hr.2.2.2.2.2

private theorem trim {n k : ℕ} {f : Fin n → ℕ} (h : k ≤ ∑ j, f j) :
    ∃ g : Fin n → ℕ, (∀ j, g j ≤ f j) ∧ ∑ j, g j = k := by
  induction n generalizing k with
  | zero => exact ⟨f, fun _ => le_rfl, by symm; simpa using h⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨g, hg, hsum⟩ := ih (k := k - f 0) (f := fun j => f j.succ) (by omega)
    refine ⟨Fin.cons (min k (f 0)) g, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa using hg j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      omega

/-! ### Short witnesses -/

private theorem size_bound {x : Bits} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨_, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hs⟩ := decode_pair_fields hr
  obtain ⟨hp, hk⟩ := decode_pair_fields hs
  have h₁ := decoded_list_length_le he
  have h₂ := decoded_list_length_le hp
  have h₃ := length_frames x
  have h₄ := length_frames (afterFrame x)
  have h₅ := length_frames (afterFrame (afterFrame x))
  let b := afterFrame (afterFrame (afterFrame x))
  have h : normalizeNat b = bitEncode i.2.2.2 := by
    rw [normalizeNat_eq_encode_decode, (Option.some.inj hk : decodeNat b = i.2.2.2)]
    rfl
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  rw [h, BinaryNatEncoding.length_bitEncode] at hb
  exact ⟨h₁.trans (by omega), h₂.trans (by omega), hb.trans (by unfold b; omega)⟩

private theorem rows_bound (rs : List Row) (m : ℕ) (h : ∀ r ∈ rs, (bitEncode r).length ≤ m) :
    (bitEncode rs).length ≤ rs.length * (2 * m + 1) := by
  induction rs with
  | nil => simp; rfl
  | cons r rs ih =>
    have hh := h r List.mem_cons_self
    have ht := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : IntegralMultiCommodityFlowTreesFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 ∧ Accepts i c := by
  classical
  obtain ⟨f, hcap, hk⟩ := hf
  obtain ⟨g, hg, hsum⟩ := trim hk
  obtain ⟨he, hp, hK⟩ := size_bound hx
  have hn := hw.2.1.ncard_edgeSet_add_one
  rw [edge_count hw.1, Nat.card_fin] at hn
  let N := x.length + 1
  have hb (a : ℕ) (ha : a ≤ i.2.2.2) : a.size ≤ N :=
    Nat.size_le.mpr (lt_of_le_of_lt ha (Nat.size_le.mp hK))
  have hf' : (bitEncode (List.ofFn g)).length ≤ N * (2 * N + 1) := by
    refine (list_nat_encode_length_le _ N ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hgj := Finset.single_le_sum (f := g) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
      exact hb _ (hgj.trans hsum.le)
    · rw [List.length_ofFn]; exact hp.trans (Nat.le_succ _)
  have hrow (d : {d // d ∈ i.2.1}) :
      ∃ r, RowOK i (List.ofFn g) d.val r ∧ (bitEncode r).length ≤ 22 * N ^ 2 := by
    have hm : ends d.val ∈ edges i := List.mem_map.mpr ⟨_, d.property, rfl⟩
    obtain ⟨s, hc, hl, hv⟩ := exists_cut hw hm
    let M := i.2.2.1.map (crosses s)
    let L := (pick (List.ofFn g) M).sum
    have hL : L ≤ i.2.2.2 := by
      rw [show L = _ from load_eq hw hm hc g, ← hsum]
      exact Finset.sum_le_sum fun j _ => by split <;> simp
    refine ⟨(s, (edges i).map (crosses s), M, L), ?_, ?_⟩
    · refine ⟨hc.1, rfl, by simpa [List.filter_map] using hc.2, rfl, rfl, ?_⟩
      change L ≤ d.val.2.2
      rw [show L = _ from load_eq hw hm hc g]
      refine le_trans ?_ (hcap _ d.property)
      have mono (j : Fin i.2.2.1.length) (p : Prop) :
          (if p then g j else 0) ≤ if p then f j else 0 := by split <;> simp [hg]
      exact Finset.sum_le_sum fun j _ => mono j
        (OnPath i i.2.2.1[j].1 i.2.2.1[j].2 d.val.1 d.val.2.1)
    · have hsn := bounded_nat_list_encode_length_le s N (hl.trans (by unfold N; omega))
        (fun a ha => (hv a ha).trans_le (by unfold N; omega))
      have ht := hb L hL
      change (delimit (bitEncode s) ++ (delimit (bitEncode ((edges i).map (crosses s))) ++
        (delimit (bitEncode M) ++ bitEncode L))).length ≤ _
      simp only [List.length_append, length_delimit, length_bitEncode_bits, M, edges,
        List.length_map, BinaryNatEncoding.length_bitEncode]
      unfold N at *
      nlinarith
  choose row hrow using hrow
  let rs := i.2.1.attach.map row
  refine ⟨(List.ofFn g, rs), ?_, hn, hw.2.2.2, hw.2.2.1, (List.length_ofFn).symm,
    (List.sum_ofFn.trans hsum), ?_⟩
  · have hr : (bitEncode rs).length ≤ N * (2 * (22 * N ^ 2) + 1) := by
      refine (rows_bound _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro r hr
        obtain ⟨d, -, rfl⟩ := List.mem_map.mp hr
        exact (hrow d).2
      · simp only [rs, List.length_map, List.length_attach]; exact he.trans (Nat.le_succ _)
    change (delimit (bitEncode (List.ofFn g)) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit]
    unfold N at *
    nlinarith [Nat.zero_le (x.length ^ 3)]
  · intro d hd
    obtain ⟨ha, hb, hne, -⟩ := hw.1.2 (ends d) (List.mem_map.mpr ⟨_, hd, rfl⟩)
    exact ⟨⟨ha, hb, hne⟩, row ⟨d, hd⟩, List.mem_map.mpr ⟨_, List.mem_attach _ _, rfl⟩,
      (hrow ⟨d, hd⟩).1⟩

/-! ### The bit-string verifier -/

-- The scan copies each number, appending a one if the decoder supplies an implicit top bit.
private def step (_ : Option Bool) (b : Bool) : Option Bool × Bits := (some b, [b])
private def finish (q : Option Bool) : Bits := if q = some false then [true] else []

private def sumRaw (t fs m : Bits) : Bool :=
  ssCheck (frameMap step finish none (delimit t ++ fs)) m

private def ones (m : Bits) : Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true] else [])) (fun _ => []) () m

private def singletonRaw (m : Bits) : Bool :=
  !(ones m).isEmpty && (ones m).tail.isEmpty

private def memberRaw (u S : Bits) : Bool :=
  anyF (fun v w => decide (decodeNat v = decodeNat w)) u S

private def crossRaw (S u v : Bits) : Bool := memberRaw u S != memberRaw v S

private def validRaw (n u v : Bits) : Bool :=
  decide (decodeNat u < decodeNat n) && decide (decodeNat v < decodeNat n) &&
    !decide (decodeNat u = decodeNat v)

private def pairRaw (n p : Bits) : Bool := validRaw n (firstFrame p) (afterFrame p)

private def edgeBit (S d b : Bits) : Bool :=
  crossRaw S (firstFrame d) (firstFrame (afterFrame d)) == b.headD false

private def pairBit (S p b : Bits) : Bool :=
  crossRaw S (firstFrame p) (afterFrame p) == b.headD false

-- `c` packs the edge, instance and flows; `r` is a proposed row for that edge.
private def rowRaw (c r : Bits) : Bool :=
  let d := firstFrame c
  let x := firstFrame (afterFrame c)
  let fs := afterFrame (afterFrame c)
  let S := firstFrame r
  let em := firstFrame (afterFrame r)
  let pm := firstFrame (afterFrame (afterFrame r))
  let L := afterFrame (afterFrame (afterFrame r))
  crossRaw S (firstFrame d) (firstFrame (afterFrame d)) &&
    all2 edgeBit S (firstFrame (afterFrame x)) em && singletonRaw (unframeBits em) &&
    all2 pairBit S (firstFrame (afterFrame (afterFrame x))) pm && sumRaw L fs (unframeBits pm) &&
    !decide (decodeNat (afterFrame (afterFrame d)) < decodeNat L)

private def edgeRaw (c d : Bits) : Bool :=
  let x := firstFrame c
  let w := afterFrame c
  validRaw (firstFrame x) (firstFrame d) (firstFrame (afterFrame d)) &&
    anyF rowRaw (delimit d ++ (delimit x ++ firstFrame w)) (afterFrame w)

private def checkRaw (x w : Bits) : Bool :=
  let n := firstFrame x
  let E := firstFrame (afterFrame x)
  let P := firstFrame (afterFrame (afterFrame x))
  let K := afterFrame (afterFrame (afterFrame x))
  let fs := firstFrame w
  frameCountEq n (delimit [] ++ E) && decide (decodeNat [] < decodeNat K) &&
    allF pairRaw n P && all2 (fun _ _ _ => true) [] P fs &&
    sumRaw K fs (marks [true] fs) && allF edgeRaw (delimit x ++ w) E

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

/-! ### Decoding the checks -/

private theorem scan_eq (b : Bits) : scan step finish none b = normalizeNat b := by
  suffices ∀ q, scan step finish q b = b ++ finish (b.getLast?.or q) by
    rw [this, Option.or_none, finish, normalizeNat]; split <;> simp
  induction b with
  | nil => intro q; rfl
  | cons a b ih =>
    intro q
    rw [scan, ih]
    cases b with
    | nil => rfl
    | cons c cs =>
      simp only [step, List.cons_append, List.getLast?_cons_cons]
      cases h : (c :: cs).getLast? with
      | none => simp at h
      | some => rfl

private theorem sumRaw_iff {t fs : Bits} {k : ℕ} {as : List ℕ} (ht : bitDecode t = some k)
    (hf : bitDecode fs = some as) (m : Bits) : sumRaw t fs m = true ↔ (pick as m).sum = k := by
  rw [decode_list_nat] at hf
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hf
  have h : frameMap step finish none (delimit t ++ fs) = encodeSS (bs.map decodeNat) k := by
    rw [blocks_decode_sound hbs]
    change frameMap step finish none ((t :: bs).map delimit).flatten = _
    rw [frameMap_frames]
    simp only [scan_eq, List.map_cons, List.flatten_cons, ← encode_decoded_nat_blocks]
    rw [normalizeNat_eq_encode_decode, (Option.some.inj ht : decodeNat t = k), encodeSS]
    congr 1
    rw [encode_decoded_nat_blocks]
    simp only [normalizeNat_eq_encode_decode, List.flatMap_def, List.map_map, Function.comp_def]
  rw [sumRaw, h, ssCheck_encode]

private theorem total_iff {t fs : Bits} {k : ℕ} {as : List ℕ} (ht : bitDecode t = some k)
    (hf : bitDecode fs = some as) : sumRaw t fs (marks [true] fs) = true ↔ as.sum = k := by
  rw [sumRaw_iff ht hf, decode_list_nat] at *
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hf
  rw [blocks_decode_sound hbs, marks_frames, List.flatten_replicate_singleton,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)]

private theorem read_mask {m b : Bits} (h : bitDecode b = some m) : unframeBits b = m := by
  suffices b = bitEncode m by rw [this, unframeBits_encode]
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some m at h
  obtain ⟨bs, hbs, hs⟩ := Option.bind_eq_some_iff.mp h
  have he : bs = m.map bitEncode := by
    have hrel := List.mapM_eq_some_iff_forall₂.mp hs
    clear h hbs hs
    induction hrel with
    | nil => rfl
    | cons hh _ ih => rw [List.map_cons, bool_eq_of_decode hh, ih]; rfl
  rw [blocks_decode_sound hbs, he]; rfl

private theorem singleton_iff (m : Bits) : singletonRaw m = true ↔ (m.filter id).length = 1 := by
  have h : ones m = m.filter id := by
    induction m with
    | nil => rfl
    | cons b bs ih =>
      cases b with
      | false => exact ih
      | true => exact congrArg (true :: ·) ih
  rw [singletonRaw, h]
  generalize m.filter id = xs
  cases xs with
  | nil => simp
  | cons b bs => simp

private theorem member_eq {u s : Bits} {a : ℕ} (hu : bitDecode u = some a)
    (hs : bitDecode s = some S) : memberRaw u s = decide (a ∈ S) := by
  rw [memberRaw, anyF_decode (Q := fun v => decide (a = v)) hs (fun b v hv => by
    rw [(Option.some.inj hu : decodeNat u = a), (Option.some.inj hv : decodeNat b = v)])]
  rw [Bool.eq_iff_iff]
  simp

private theorem cross_eq {s u v : Bits} {a b : ℕ} (hs : bitDecode s = some S)
    (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
    crossRaw s u v = crosses S (a, b) := by
  rw [crossRaw, member_eq hu hs, member_eq hv hs]; rfl

private theorem valid_iff {n u v : Bits} {N a b : ℕ} (hn : bitDecode n = some N)
    (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
    validRaw n u v = true ↔ valid N (a, b) := by
  simp [validRaw, valid, (Option.some.inj hn : decodeNat n = N),
    (Option.some.inj hu : decodeNat u = a), (Option.some.inj hv : decodeNat v = b), and_assoc]

private theorem mask_iff {α : Type} [BitstringEncoding α] {l : List α} {m xs ys c : Bits}
    {P : Bits → Bits → Bits → Bool} {f : α → Bool}
    (hx : bitDecode xs = some l) (hy : bitDecode ys = some m)
    (hp : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → P c x y = (f a == b)) :
    all2 P c xs ys = true ↔ m = l.map f := by
  rw [all2_decode (Q := fun a b => f a == b) hx hy hp]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hl, ha⟩
    calc
      m = (l.zip m).map Prod.snd := (List.map_snd_zip hl.ge).symm
      _ = (l.zip m).map (f ∘ Prod.fst) := List.map_congr_left fun q hq => (ha q hq).symm
      _ = l.map f := by rw [← List.map_map, List.map_fst_zip hl.le]
  · rintro rfl
    refine ⟨by simp, ?_⟩
    clear hx hy
    induction l with
    | nil => simp
    | cons a l ih => simpa using ih

/-! ### Combining the checks -/

private theorem row_iff {x fw dw rw : Bits} {fs : List ℕ} {d : Edge} {r : Row}
    (hx : bitDecode x = some i) (hf : bitDecode fw = some fs)
    (hd : bitDecode dw = some d) (hr : bitDecode rw = some r) :
    rowRaw (delimit dw ++ (delimit x ++ fw)) rw = true ↔ RowOK i fs d r := by
  obtain ⟨he, ht⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hp := (decode_pair_fields ht).1
  obtain ⟨hu, hd'⟩ := decode_pair_fields hd
  obtain ⟨hv, hc⟩ := decode_pair_fields hd'
  obtain ⟨hs, hr'⟩ := decode_pair_fields hr
  obtain ⟨hem, hr''⟩ := decode_pair_fields hr'
  obtain ⟨hpm, hl⟩ := decode_pair_fields hr''
  have em := mask_iff (P := edgeBit) (c := firstFrame rw) (f := crosses r.1 ∘ ends) he hem
    (fun a b e v ha hb => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields ha
      rw [edgeBit, cross_eq hs h₁ (decode_pair_fields h₂).1, bool_eq_of_decode hb]; rfl)
  have pm := mask_iff (P := pairBit) (c := firstFrame rw) (f := crosses r.1) hp hpm
    (fun a b p v ha hb => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields ha
      rw [pairBit, cross_eq hs h₁ h₂, bool_eq_of_decode hb]; rfl)
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, em, pm,
    cross_eq hs hu hv, read_mask hem, read_mask hpm, singleton_iff, sumRaw_iff hl hf,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_assoc]
  rw [(Option.some.inj hc : decodeNat _ = d.2.2), (Option.some.inj hl : decodeNat _ = r.2.2.2)]
  simp only [RowOK, edges, List.map_map, ends]
  rfl

private theorem edge_iff {x w dw : Bits} {c : Cert} {d : Edge} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) (hd : bitDecode dw = some d) :
    edgeRaw (delimit x ++ w) dw = true ↔
      valid i.1 (ends d) ∧ ∃ r ∈ c.2, RowOK i c.1 d r := by
  classical
  obtain ⟨hf, hr⟩ := decode_pair_fields hw
  obtain ⟨hu, ht⟩ := decode_pair_fields hd
  simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    valid_iff (decode_pair_fields hx).1 hu (decode_pair_fields ht).1]
  rw [anyF_decode (Q := fun r => decide (RowOK i c.1 d r)) hr (fun b r hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, row_iff hx hf hd hb])]
  simp only [List.any_eq_true, decide_eq_true_eq, ends]

private theorem check_iff {x w : Bits} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : checkRaw x w = true ↔ Accepts i c := by
  classical
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, ht⟩ := decode_pair_fields hx'
  obtain ⟨hp, hk⟩ := decode_pair_fields ht
  have hf := (decode_pair_fields hw).1
  have hc : frameCountEq (firstFrame x) (delimit [] ++ firstFrame (afterFrame x)) = true ↔
      i.2.1.length + 1 = i.1 := by
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp he
    simp [frameCountEq, blocks_delimit, hbs, (List.mapM_eq_some_iff_forall₂.mp hm).length_eq,
      (Option.some.inj hn : decodeNat (firstFrame x) = i.1)]
  have hpair : ∀ b p, bitDecode b = some p → pairRaw (firstFrame x) b = decide (valid i.1 p) := by
    intro b p hb
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    rw [pairRaw, Bool.eq_iff_iff, valid_iff hn h₁ h₂, decide_eq_true_eq]
  have hedge : ∀ b d, bitDecode b = some d → edgeRaw (delimit x ++ w) b =
      decide (valid i.1 (ends d) ∧ ∃ r ∈ c.2, RowOK i c.1 d r) := fun b d hd => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, edge_iff hx hw hd]
  simp only [checkRaw, Bool.and_eq_true, hc, allF_decode hp hpair, allF_decode he hedge,
    all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) hp hf (fun _ _ _ _ _ _ => rfl),
    total_iff hk hf, List.all_eq_true, decide_eq_true_eq,
    (Option.some.inj hk : decodeNat _ = i.2.2.2), show decodeNat [] = 0 from rfl,
    implies_true, and_true, and_assoc, Accepts]

/-! ### Polynomial running time -/

private theorem polyCross {s u v : Bits → Bits} (hs : IsPolyTime s) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun b => crossRaw (s b) (u b) (v b) := by
  have h : IsPolyTime fun b => decide (decodeNat (firstFrame b) = decodeNat (afterFrame b)) :=
    polyNatEq polyFirstFrame polyAfterFrame
  have mem {a : Bits → Bits} (ha : IsPolyTime a) : IsPolyTime fun b => memberRaw (a b) (s b) :=
    polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y)) h ha hs
  exact combine (fun a b => a != b) (mem hu) (mem hv)

private theorem polyValid {n u v : Bits → Bits} (hn : IsPolyTime n) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun b => validRaw (n b) (u b) (v b) :=
  combine Bool.and (combine Bool.and (polyNatLt hu hn) (polyNatLt hv hn))
    (polyNotB (polyNatEq hu hv))

private theorem polySum {t fs m : Bits → Bits} (ht : IsPolyTime t) (hf : IsPolyTime fs)
    (hm : IsPolyTime m) : IsPolyTime fun b => sumRaw (t b) (fs b) (m b) :=
  (polyPair ((polyPack ht hf).comp (polyFrameMap step finish none)) hm).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyRow : IsPolyTime fun b => rowRaw (firstFrame b) (afterFrame b) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have U : IsPolyTime unframeBits := polyBlocks _ _ _
  have hd := F.comp F
  have hx := (F.comp A).comp F
  have hf := (F.comp A).comp A
  have hs := A.comp F
  have he := (A.comp A).comp F
  have hp := ((A.comp A).comp A).comp F
  have hl := ((A.comp A).comp A).comp A
  have heb : IsPolyTime fun b => edgeBit (firstFrame b) (firstFrame (afterFrame b))
      (afterFrame (afterFrame b)) :=
    combine (fun a b => a == b) (polyCross F ((A.comp F).comp F) (((A.comp F).comp A).comp F))
      (polyHead (A.comp A))
  have hpb : IsPolyTime fun b => pairBit (firstFrame b) (firstFrame (afterFrame b))
      (afterFrame (afterFrame b)) :=
    combine (fun a b => a == b) (polyCross F ((A.comp F).comp F) ((A.comp F).comp A))
      (polyHead (A.comp A))
  have hones : IsPolyTime ones := polyScan _ _ _
  have hcount := (he.comp U).comp hones
  have hc := combine Bool.and (polyNotB (hcount.comp polyIsEmpty))
    ((hcount.comp polyTail).comp polyIsEmpty)
  have h₁ := combine Bool.and (polyCross hs (hd.comp F) ((hd.comp A).comp F))
    (polyAll2 heb hs ((hx.comp A).comp F) he)
  have h₂ := combine Bool.and (combine Bool.and h₁ hc)
    (polyAll2 hpb hs (((hx.comp A).comp A).comp F) hp)
  exact combine Bool.and (combine Bool.and h₂ (polySum hl hf (hp.comp U)))
    (polyNotB (polyNatLt ((hd.comp A).comp A) hl))

private theorem polyEdge : IsPolyTime fun b => edgeRaw (firstFrame b) (afterFrame b) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hx := F.comp F
  have hw := F.comp A
  exact combine Bool.and (polyValid (hx.comp F) (A.comp F) ((A.comp A).comp F))
    (polyAnyF polyRow (polyPack A (polyPack hx (hw.comp F))) (hw.comp A))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun b => checkRaw (x b) (w b) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hn := hx.comp F
  have he := (hx.comp A).comp F
  have hp := ((hx.comp A).comp A).comp F
  have hk := ((hx.comp A).comp A).comp A
  have hf := hw.comp F
  have hpair : IsPolyTime fun b => pairRaw (firstFrame b) (afterFrame b) :=
    polyValid F (A.comp F) (A.comp A)
  have h₁ := combine Bool.and (polyFrameCountEq hn (polyPack (polyConst []) he))
    (polyNatLt (polyConst []) hk)
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyAllF hpair hn hp))
    (polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hp hf)
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  exact combine Bool.and (combine Bool.and h₂ (polySum hk hf (hf.comp hm)))
    (polyAllF polyEdge (polyPack hx hw) he)

private theorem polyVerify : IsPolyTime verify := by
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := polyFirstFrame.comp u
  have W := polyAfterFrame.comp u
  have n := polyDecodable_nat
  have p := polyDecodable_prod n n
  have m := polyDecodable_list polyDecodable_bool
  have l := polyDecodable_list n
  have hi : PolyDecodable Inst := polyDecodable_prod n (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod n p)) (polyDecodable_prod (polyDecodable_list p) n))
  have hc : PolyDecodable Cert := polyDecodable_prod l (polyDecodable_list
    (polyDecodable_prod l (polyDecodable_prod m (polyDecodable_prod m n))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ X) (hc _ W)) (polyCheck X W)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **INTEGRAL K-MULTICOMMODITY FLOW ON TREES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem integralMultiCommodityFlowTrees_mem_NP :
    integralMultiCommodityFlowTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [integralMultiCommodityFlowTreesDec, hx, verify]
  | some i =>
    simp only [integralMultiCommodityFlowTreesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, hc⟩ := complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      have hv := (check_iff hx (bitDecode_bitEncode c)).mpr hc
      simp [verify, hx, hv]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((check_iff hx hw).mp (Bool.and_eq_true_iff.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees
