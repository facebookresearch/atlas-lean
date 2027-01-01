/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Integral multicommodity flow on trees belongs to NP

A certificate consists of one flow for each terminal pair and a list of cuts, each given by the
vertices on one side. The verifier checks on the decoded instance and certificate that, for each
edge, some listed cut is crossed by exactly that entry of the edge list. This checks simplicity
and acyclicity together. The edge count then certifies connectedness.

In the tree, a path uses an edge precisely when its endpoints lie on opposite sides of the edge's
cut. So the load of the edge is the sum of the flows of the pairs that the cut separates, and the
verifier compares this sum with the capacity. Repeated terminal pairs keep separate flow amounts.

Lowering every flow above `K` to `K` keeps the capacities respected and the total at least `K`.
Hence a yes-instance whose canonical encoding has `N` bits has an accepted certificate whose
encoding has at most `4 (N + 1) ^ 3` bits (`complete`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees

open SimpleGraph MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := IntegralMultiCommodityFlowTreesInstance
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Pair := ℕ × ℕ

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

/-- The flows of the terminal pairs, and a list of cuts, each given by its vertices on one side. -/
private abbrev Cert := List ℕ × List (List ℕ)

/-- The sum of the flows of the pairs that the cut with side `S` separates, where the pairs `ps` and
their flows `fs` are listed in the same order. -/
private def load (S : List ℕ) (ps : List Pair) (fs : List ℕ) : ℕ :=
  ((ps.zip fs).map fun q => if crosses S q.1 then q.2 else 0).sum

/-- The check of a certificate: `n - 1` edges, a positive bound `K`, terminal pairs of distinct
vertices, one flow for each pair, total flow at least `K`, and for each edge, which joins distinct
vertices, a listed cut that only this entry of the edge list crosses and whose load is within the
capacity of the edge. -/
private def Accepts (i : Inst) (c : Cert) : Prop :=
  i.2.1.length + 1 = i.1 ∧ 0 < i.2.2.2 ∧ (∀ q ∈ i.2.2.1, valid i.1 q) ∧
  i.2.2.1.length = c.1.length ∧ i.2.2.2 ≤ c.1.sum ∧
  ∀ d ∈ i.2.1, valid i.1 (ends d) ∧ ∃ S ∈ c.2, Cut i (ends d) S ∧ load S i.2.2.1 c.1 ≤ d.2.2

open Classical in
private theorem load_eq (hw : WellFormed i) (he : e ∈ edges i) (hc : Cut i e S)
    (f : Fin i.2.2.1.length → ℕ) :
    load S i.2.2.1 (List.ofFn f) =
      ∑ j, if OnPath i i.2.2.1[j].1 i.2.2.1[j].2 e.1 e.2 then f j else 0 := by
  rw [load, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun j hj _ => ?_)
  have hj' : j < i.2.2.1.length := by simpa using hj
  simp [hc.onPath he hw.2.1 (hw.2.2.1 _ (List.getElem_mem hj'))]

private theorem sound {c : Cert} (h : Accepts i c) :
    WellFormed i ∧ IntegralMultiCommodityFlowTreesFeasible i := by
  classical
  obtain ⟨hn, hk, hq, hl, hs, hd⟩ := h
  have hcut : ∀ p ∈ edges i, valid i.1 p ∧ ∃ S, Cut i p S := by
    intro p hp
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hp
    obtain ⟨hv, S, -, hS, -⟩ := hd d hd'
    exact ⟨hv, S, hS⟩
  obtain ⟨hsim, ht⟩ := tree_of_cuts (fun p hp => (hcut p hp).1) hn
    (fun p hp => (hcut p hp).2)
  have hw : WellFormed i := ⟨hsim, ht, hq, hk⟩
  let f : Fin i.2.2.1.length → ℕ := fun j => c.1.get (j.cast hl)
  have hf : List.ofFn f = c.1 := List.ext_getElem (by simpa using hl) (by simp [f])
  refine ⟨hw, f, fun d hd' => ?_, by rwa [← List.sum_ofFn, hf]⟩
  obtain ⟨-, S, -, hS, hle⟩ := hd d hd'
  rw [← hf, load_eq hw (List.mem_map_of_mem hd') hS] at hle
  exact hle

private theorem complete (hw : WellFormed i) (hf : IntegralMultiCommodityFlowTreesFeasible i) :
    ∃ c : Cert, Accepts i c ∧ (bitEncode c).length ≤ 4 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨f, hcap, hk⟩ := hf
  choose! S hcut hlen hlt using fun e (he : e ∈ edges i) => exists_cut hw he
  have hn := hw.2.1.ncard_edgeSet_add_one
  rw [edge_count hw.1, Nat.card_fin] at hn
  refine ⟨(List.ofFn fun j => min (f j) i.2.2.2, (edges i).map S),
    ⟨hn, hw.2.2.2, hw.2.2.1, List.length_ofFn.symm, ?_, fun d hd => ?_⟩, ?_⟩
  · rw [List.sum_ofFn]
    by_cases h : ∃ j, i.2.2.2 ≤ f j
    · obtain ⟨j, hj⟩ := h
      exact (min_eq_right hj).ge.trans (Finset.single_le_sum
        (f := fun j => min (f j) i.2.2.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    · simpa [fun j => min_eq_left (not_le.mp (not_exists.mp h j)).le] using hk
  · have he : ends d ∈ edges i := List.mem_map_of_mem hd
    obtain ⟨ha, hb, hne, -⟩ := hw.1.2 _ he
    refine ⟨⟨ha, hb, hne⟩, S (ends d), List.mem_map_of_mem he, hcut _ he, ?_⟩
    rw [load_eq hw he (hcut _ he)]
    have h (p : Prop) (a : ℕ) : (if p then min a i.2.2.2 else 0) ≤ if p then a else 0 := by
      split <;> simp
    exact (Finset.sum_le_sum fun j _ => h _ (f j)).trans (hcap d hd)
  · have hfs := PolyRaw.length_encode_list_le (List.ofFn fun j => min (f j) i.2.2.2) _
      fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact PolyRaw.length_encode_nat_mono (min_le_right (f j) i.2.2.2)
    have hE := PolyRaw.length_le_encode_list i.2.1
    have hP := PolyRaw.length_le_encode_list i.2.2.1
    have hi := PolyRaw.length_encode_prod i
    rw [PolyRaw.length_encode_prod i.2, PolyRaw.length_encode_prod i.2.2] at hi
    have hSs := PolyRaw.length_encode_list_le ((edges i).map S)
      ((bitEncode i).length * (2 * (bitEncode i).length + 1)) fun T hT => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
        refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun a ha => ?_).trans
          (Nat.mul_le_mul_right _ ((hlen p hp).trans (by omega)))
        rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((hlt p hp a ha).le.trans (by omega))
    rw [List.length_ofFn] at hfs
    rw [List.length_map, edges, List.length_map, ← edges] at hSs
    rw [PolyRaw.length_encode_prod]
    generalize (bitEncode i).length = N at *
    have h₁ := hfs.trans (Nat.mul_le_mul (by omega : _ ≤ N) (by omega : _ ≤ 2 * N + 1))
    have h₂ := hSs.trans (Nat.mul_le_mul_right _ (by omega : _ ≤ N))
    nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

@[local fun_prop]
private theorem polyCrosses : PolyRaw fun z : List ℕ × Pair => crosses z.1 z.2 :=
  PolyRaw.boolOp (fun a b => a != b) (by fun_prop) (by fun_prop)

open Classical in
private theorem polyAccepts : PolyRaw fun z : Inst × Cert => decide (Accepts z.1 z.2) := by
  unfold Accepts Cut valid load ends edges
  simp only [Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem, ne_eq, decide_not]
  fun_prop

/-- **INTEGRAL K-MULTICOMMODITY FLOW ON TREES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem integralMultiCommodityFlowTrees_mem_NP :
    integralMultiCommodityFlowTreesDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ IntegralMultiCommodityFlowTreesFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cp))
      (polyCanonical_prod (polyCanonical_list cp) cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dp))
      (polyDecodable_prod (polyDecodable_list dp) dn)))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list (polyCanonical_list cn)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list (polyDecodable_list dn)))
    (fun x => ?_) polyAccepts (fun _ _ h => sound (of_decide_eq_true h))
    (4 * (Polynomial.X + 1) ^ 3) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [integralMultiCommodityFlowTreesDec, hx]
  · obtain ⟨c, hc, hl⟩ := complete hw hf
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees
