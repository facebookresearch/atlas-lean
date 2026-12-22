/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.MengerEdge
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# MINIMUM K-EDGE-CONNECTED SUBGRAPH belongs to NP

The certificate lists at most `B` input edges and, for each vertex other than `0`, gives `K`
edge-disjoint routes from `0` to that vertex. The verifier checks consecutive endpoints and
compares edges without regard to orientation. A deletion separating a vertex from `0` must hit
every one of its routes. Conversely, the edge form of Menger's theorem supplies simple paths,
and connectedness bounds the binary vertex count by one plus the number of listed edges.

A GRAPH COLORING certificate with `n` colours checks the input edge list. All loops run over
frames actually present in the input or certificate, not over ranges given by binary numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph

open MinimumKConnectedSubgraph (MinimumKConnectedSubgraphInstance Graph WellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted

private abbrev Edge := ℕ × ℕ
private abbrev Routes := List (ℕ × List Edge)
private abbrev Rows := List (ℕ × Routes)
private abbrev Cert := List Edge × List Edge × Rows

private def unordered (e : Edge) := s(e.1, e.2)

/-- There is one record for each index below `n`, in increasing order. -/
private def indexed {α : Type} (n : ℕ) (l : List (ℕ × List α)) : Prop :=
  l.length = n ∧ l ≠ [] ∧ (l ++ [(n, [])]).IsChain (fun a b : ℕ × List α => a.1 < b.1)

private def route (T : List Edge) (v : ℕ) (p : List Edge) : Prop :=
  ((0, 0) :: p ++ [(v, v)]).IsChain (fun a b => a.2 = b.1) ∧
    ∀ e ∈ p, ∃ f ∈ T, unordered e = unordered f

private def fan (T : List Edge) (k v : ℕ) (ps : Routes) : Prop :=
  indexed k ps ∧ (∀ p ∈ ps, route T v p.2) ∧
    ∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 ∨ ∀ e ∈ p.2, ∀ f ∈ q.2, unordered e ≠ unordered f

private def valid (i : MinimumKConnectedSubgraphInstance) (c : Cert) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 = true ∧
  0 < i.2.2.1 ∧ i.2.2.1 ≤ i.1 ∧ 0 < i.2.2.2 ∧ i.2.2.2 ≤ i.2.1.length ∧
  c.2.1.length ≤ i.2.2.2 ∧ (∀ e ∈ c.2.1, ∃ f ∈ i.2.1, e = f) ∧
  indexed i.1 c.2.2 ∧ ∀ r ∈ c.2.2, r.1 = 0 ∨ fan c.2.1 i.2.2.1 r.1 r.2

private theorem indexed.cover {α : Type} {n : ℕ} {l : List (ℕ × List α)} (h : indexed n l)
    (v : Fin n) : ∃ r ∈ l, r.1 = v.val := by
  have hs : ((l ++ [(n, [])]).map Prod.fst).IsChain (· < ·) := by
    rw [List.isChain_map]
    exact h.2.2
  rw [List.isChain_iff_pairwise, List.map_append, List.pairwise_append] at hs
  have sub : l.map Prod.fst ⊆ List.range n := fun a ha =>
    List.mem_range.mpr (hs.2.2 a ha n (by simp))
  have perm := (List.subperm_of_subset (hs.1.imp ne_of_lt) sub).perm_of_length_le
    (by simp [h.1])
  exact List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr v.isLt))

private theorem indexed.ofFn {α : Type} {n : ℕ} (hn : 0 < n) (f : Fin n → List α) :
    indexed n (List.ofFn fun i => (i.val, f i)) := by
  refine ⟨List.length_ofFn, fun h => ?_, ?_⟩
  · have := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at this
    omega
  · rw [← List.isChain_map (R := (· < ·)) Prod.fst, List.isChain_iff_pairwise,
      List.map_append, List.pairwise_append]
    refine ⟨List.pairwise_iff_get.mpr ?_, by simp, ?_⟩
    · intro i j hij
      simpa using (show i.val < j.val from hij)
    · intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      simp only [List.map_singleton, List.mem_singleton] at hb
      exact hb.symm ▸ i.isLt

/-! ### From a certificate to a spanning subgraph -/

private theorem card_edgeGraph_le (n : ℕ) (T : List Edge) :
    (edgeGraph n T).edgeSet.ncard ≤ T.length := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective (@Fin.val_injective n))]
  have sub : Sym2.map Fin.val '' (edgeGraph n T).edgeSet ⊆ ↑(T.map unordered).toFinset := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj] at he
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.map_mk]
      rcases he.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset]
  simpa only [List.length_map] using (T.map unordered).toFinset_card_le

private theorem route.hit {n : ℕ} {T : List Edge} {u v : Fin n} {p : List Edge}
    (hb : ∀ e ∈ T, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : ((u.val, u.val) :: p ++ [(v.val, v.val)]).IsChain (fun a b => a.2 = b.1))
    (hp : ∀ e ∈ p, ∃ f ∈ T, unordered e = unordered f) {S : Set (Sym2 (Fin n))}
    (hn : ¬ ((edgeGraph n T).deleteEdges S).Reachable u v) :
    ∃ e ∈ p, ∃ d ∈ S, unordered e = Sym2.map Fin.val d := by
  induction p generalizing u with
  | nil =>
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
    have huv : u = v := Fin.ext h.1
    subst v
    exact (hn .rfl).elim
  | cons e p ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨f, hf, he⟩ := hp e List.mem_cons_self
    obtain ⟨ha, hb', hne⟩ := hb f hf
    rw [unordered, unordered, Sym2.eq_iff] at he
    have hv : e.2 < n := he.elim (fun h => h.2.symm ▸ hb') (fun h => h.2.symm ▸ ha)
    let w : Fin n := ⟨e.2, hv⟩
    have hu : u.val = e.1 := h.1
    by_cases hs : s(u, w) ∈ S
    · exact ⟨e, List.mem_cons_self, _, hs, by rw [Sym2.map_mk, hu]; rfl⟩
    have hadj : (edgeGraph n T).Adj u w := by
      rw [edgeGraph, SimpleGraph.fromRel_adj, Ne, Fin.ext_iff, hu]
      change e.1 ≠ e.2 ∧ ((e.1, e.2) ∈ T ∨ (e.2, e.1) ∈ T)
      rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact ⟨hne, Or.inl hf⟩
      · rw [hx, hy]; exact ⟨Ne.symm hne, Or.inr hf⟩
    have hstep := (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hs⟩).reachable
    have htail : ((w.val, w.val) :: p ++ [(v.val, v.val)]).IsChain
        (fun a b => a.2 = b.1) := by
      cases p <;> simpa only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        w] using h.2
    obtain ⟨a, ha', he'⟩ := ih htail (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      (fun hr => hn (hstep.trans hr))
    exact ⟨a, List.mem_cons_of_mem _ ha', he'⟩

private theorem fan.reach {n k : ℕ} {T : List Edge} {v : Fin n} {ps : Routes}
    (hn : 0 < n) (hb : ∀ e ∈ T, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (h : fan T k v.val ps) :
    (edgeGraph n T).IsEdgeReachable k ⟨0, hn⟩ v := by
  classical
  intro S hs
  by_contra hr
  have hit (i : Fin k) : ∃ d : S, ∃ p ∈ ps, p.1 = i.val ∧
      ∃ e ∈ p.2, unordered e = Sym2.map Fin.val d.val := by
    obtain ⟨p, hp, hi⟩ := h.1.cover i
    obtain ⟨hc, he⟩ := h.2.1 p hp
    obtain ⟨e, hep, d, hd, hed⟩ := route.hit hb hc he hr
    exact ⟨⟨d, hd⟩, p, hp, hi, e, hep, hed⟩
  choose g hg using hit
  have inj : Function.Injective g := by
    intro i j hij
    obtain ⟨p, hp, hi, e, he, hed⟩ := hg i
    obtain ⟨q, hq, hj, f, hf, hfd⟩ := hg j
    rcases h.2.2 p hp q hq with heq | hdis
    · exact Fin.ext (hi.symm.trans (heq.trans hj))
    · exact (hdis e he f hf (by rw [hed, hfd, hij])).elim
  rw [Set.encard_eq_coe_toFinset_card] at hs
  have hle := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin, ← Set.toFinset_card] at hle
  exact hs.not_ge (by exact_mod_cast hle)

private theorem valid.sound {i : MinimumKConnectedSubgraphInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ MinimumKEdgeConnectedSubgraphFeasible i := by
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨cs, T, rows⟩ := c
  obtain ⟨hc, hk, hkn, hB, hBE, hT, hsub, hr, hf⟩ := h
  have hw := (GraphColoring.Verification.sound hc).1
  have sub : T ⊆ E := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := hsub e he
    exact hf
  have hn : 0 < n := hk.trans_le hkn
  refine ⟨⟨hw, hk, hkn, hB, hBE⟩, edgeGraph n T, ?_, (card_edgeGraph_le n T).trans hT, ?_⟩
  · intro u v huv
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj] at huv ⊢
    exact ⟨huv.1, huv.2.imp (fun h => sub h) (fun h => sub h)⟩
  · have reach (v : Fin n) : (edgeGraph n T).IsEdgeReachable k ⟨0, hn⟩ v := by
      obtain ⟨r, hmem, hv⟩ := indexed.cover hr v
      rcases hf r hmem with h0 | hfan
      · rw [show v = ⟨0, hn⟩ from Fin.ext (hv.symm.trans h0)]
      · rw [hv] at hfan
        refine fan.reach hn (fun e he => ?_) hfan
        obtain ⟨ha, hb, hne, -⟩ := hw.2 e (sub he)
        exact ⟨ha, hb, hne⟩
    exact fun u v => (reach u).symm.trans (reach v)

/-! ### Constructing a short certificate -/

private theorem select_edges {n : ℕ} {E : List Edge} {H : SimpleGraph (Fin n)}
    (h : H ≤ edgeGraph n E) : ∃ T : List Edge, T ⊆ E ∧ T.length = H.edgeSet.ncard ∧
      ∀ d ∈ H.edgeSet, ∃ e ∈ T, Sym2.map Fin.val d = unordered e := by
  classical
  have pick (d : H.edgeSet) : ∃ e ∈ E, Sym2.map Fin.val d.val = unordered e := by
    obtain ⟨d, hd⟩ := d
    induction d using Sym2.inductionOn with
    | _ a b =>
      have hab := h ((H.mem_edgeSet).mp hd)
      rw [edgeGraph, SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  choose f hf he using pick
  refine ⟨(Finset.univ : Finset H.edgeSet).toList.map f, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
    exact hf d
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  · intro d hd
    exact ⟨_, List.mem_map.mpr ⟨⟨d, hd⟩, by simp, rfl⟩, he ⟨d, hd⟩⟩

private def steps {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n} (p : H.Walk u v) : List Edge :=
  p.darts.map fun d => (d.fst.val, d.snd.val)

private theorem steps.chain {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n} (p : H.Walk u v)
    (a : ℕ) : ((a, u.val) :: steps p ++ [(v.val, v.val)]).IsChain (fun x y => x.2 = y.1) := by
  induction p generalizing a with
  | nil => simp [steps]
  | @cons u w v h p ih =>
    change ((a, u.val) :: (u.val, w.val) :: steps p ++ [(v.val, v.val)]).IsChain _
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
    exact ⟨rfl, ih _⟩

private theorem steps.mem {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n} {p : H.Walk u v}
    {e : Edge} (he : e ∈ steps p) : ∃ d ∈ p.edges, unordered e = Sym2.map Fin.val d := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ⟨d.edge, SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd, rfl⟩

/-- Bit cost of one level of the certificate: at most `m` records with indices below `m`
and payloads of at most `b` bits. -/
private def cost {R : Type} [Semiring R] (m b : R) := m * (2 * (2 * m + 1 + b) + 1)

private theorem cost_bound {α : Type} [BitstringEncoding α] {n m b : ℕ} (hn : n ≤ m)
    (f : Fin n → List α) (hf : ∀ i, (bitEncode (f i)).length ≤ b) :
    (bitEncode (List.ofFn fun i => (i.val, f i))).length ≤ cost m b := by
  suffices aux : ∀ l : List (Fin n), (bitEncode (l.map fun i => (i.val, f i))).length ≤
      l.length * (2 * (2 * m + 1 + b) + 1) by
    rw [List.ofFn_eq_map]
    refine (aux _).trans ?_
    rw [List.length_finRange]
    exact Nat.mul_le_mul_right _ hn
  intro l
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have hi := Nat.size_le.mpr ((i.isLt.trans_le hn).trans Nat.lt_two_pow_self)
    have := hf i
    change (delimit (delimit (bitEncode i.val) ++ bitEncode (f i)) ++
      bitEncode (l.map fun j => (j.val, f j))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons]
    rw [Nat.succ_mul l.length]
    omega

private theorem make_fan {n k m : ℕ} {H : SimpleGraph (Fin n)} {T : List Edge}
    (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hm : n ≤ m)
    (he : ∀ d ∈ H.edgeSet, ∃ e ∈ T, Sym2.map Fin.val d = unordered e)
    (hc : H.IsEdgeConnected k) (v : Fin n) :
    ∃ ps : Routes, (v.val = 0 ∨ fan T k v.val ps) ∧
      (bitEncode ps).length ≤ cost m (m * (6 * m + 3)) := by
  classical
  let r : Fin n := ⟨0, hn⟩
  by_cases hv : r = v
  · exact ⟨[], Or.inl (congrArg Fin.val hv.symm), Nat.zero_le _⟩
  obtain ⟨l, paths, C, hd, hcut, hcard, -⟩ := menger_edge_max_min (G := H) r v hv
  have hkl : k ≤ l := by
    by_contra! hlt
    apply hcut.2
    apply hc r v
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
    exact_mod_cast hlt
  let p (i : Fin k) := paths (i.castLE hkl)
  let f (i : Fin k) := steps (p i).val
  refine ⟨List.ofFn fun i => (i.val, f i), Or.inr ⟨indexed.ofFn hk f, ?_, ?_⟩,
    cost_bound (hkn.trans hm) f ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨steps.chain (p i).val 0, fun e he' => ?_⟩
    obtain ⟨d, hd, hde⟩ := steps.mem (p := (p i).val) he'
    obtain ⟨a, ha, hda⟩ := he d ((p i).val.edges_subset_edgeSet hd)
    exact ⟨a, ha, hde.trans hda⟩
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    by_cases hij : i = j
    · exact Or.inl (congrArg Fin.val hij)
    right
    intro e he' g hg heq
    obtain ⟨d, hdi, hed⟩ := steps.mem (p := (p i).val) he'
    obtain ⟨d', hdj, hgd⟩ := steps.mem (p := (p j).val) hg
    have heq' : d = d' := Sym2.map.injective Fin.val_injective
      (hed.symm.trans (heq.trans hgd))
    subst d'
    exact hd _ _ (fun h => hij (Fin.ext (congrArg (@Fin.val l) h))) d hdi hdj
  · intro i
    have hl : (f i).length ≤ m := by
      have hp := (p i).property.length_lt
      rw [Fintype.card_fin] at hp
      simpa [f, steps] using hp.le.trans hm
    refine (GraphColoring.Verification.witness_length_le (f i) m ?_).trans
      (Nat.mul_le_mul_right _ hl)
    intro e he'
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he'
    exact ⟨d.fst.isLt.trans_le hm, d.snd.isLt.trans_le hm⟩

private def budget {R : Type} [Semiring R] (m : R) : R :=
  2 * (m * (6 * (2 * m) + 3)) + 1 +
    (2 * (m * (6 * m + 3)) + 1 + cost m (cost m (m * (6 * m + 3))))

private theorem valid.complete {x : List Bool} {i : MinimumKConnectedSubgraphInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : MinimumKEdgeConnectedSubgraphFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ budget (x.length + 1) := by
  classical
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨hE, hk, hkn, hB, hBE⟩ := hw
  obtain ⟨H, hH, hsize, hc⟩ := hf
  dsimp only at hk hkn hB hBE hsize hc
  have hn : 0 < n := hk.trans_le hkn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard := (hc.connected (by exact_mod_cast hk.ne')).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_fin] at hcard
  let m := x.length + 1
  have hlen := decoded_middle_list_length_le hx
  have hm : n ≤ m := by unfold m; omega
  have hEm : E.length ≤ m := hlen.trans (Nat.le_succ _)
  obtain ⟨T, hsub, hl, he⟩ := select_edges hH
  have hT : T.length ≤ B := hl.trans_le hsize
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n E).colorable_of_fintype
  obtain ⟨cs, hcs, hcl, hcb⟩ := GraphColoring.Verification.complete hE hcol
  choose f hf hb using make_fan hn hk hkn hm he hc
  refine ⟨(cs, T, List.ofFn fun v => (v.val, f v)),
    ⟨hcs, hk, hkn, hB, hBE, hT, fun e h => ⟨e, hsub h, rfl⟩, indexed.ofFn hn f, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    exact hf v
  · have h₁ := GraphColoring.Verification.witness_length_le cs (2 * E.length) hcb
    rw [hcl] at h₁
    have h₂ := GraphColoring.Verification.witness_length_le T m fun e h =>
      ⟨(hE.2 e (hsub h)).1.trans_le hm, (hE.2 e (hsub h)).2.1.trans_le hm⟩
    have h₃ := cost_bound hm f hb
    have hTm := hT.trans (hBE.trans hEm)
    change (delimit (bitEncode cs) ++ (delimit (bitEncode T) ++
      bitEncode (List.ofFn fun v => (v.val, f v)))).length ≤ budget m
    simp only [List.length_append, length_delimit, budget]
    gcongr
    · exact h₁.trans (by gcongr)
    · exact h₂.trans (by gcongr)

/-! ### Polynomial checks on the actual frames

A field reader may produce any encoding decoding to the desired field. In particular no
canonicality assumption is made on binary numbers, even inside nested lists. -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Word := List Bool

section

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private def Reads (f : A → B) : Prop :=
  ∃ F : Word → Word, IsPolyTime F ∧ ∀ x a, bitDecode x = some a → bitDecode (F x) = some (f a)

private def Tests (p : A → Prop) : Prop :=
  ∃ P : Word → Bool, IsPolyTime P ∧ ∀ x a, bitDecode x = some a → (P x = true ↔ p a)

private theorem root (A : Type) [BitstringEncoding A] : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem fixed (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.left {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨_, hF.comp polyFirstFrame, fun x a hx => (decode_pair_fields (he x a hx)).1⟩

private theorem Reads.right {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨_, hF.comp polyAfterFrame, fun x a hx => (decode_pair_fields (he x a hx)).2⟩

private theorem Reads.pair {f : A → B} {g : A → D} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  refine ⟨_, polyPack hF hG, fun x a hx => ?_⟩
  simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, he x a hx, hd x a hx,
    Option.map_some]

private theorem Tests.pull {f : A → B} {p : B → Prop} (h : Tests p) (hf : Reads f) :
    Tests fun a => p (f a) := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨P, hP, hp⟩ := h
  exact ⟨_, hF.comp hP, fun x a hx => hp _ _ (he x a hx)⟩

private theorem Tests.both {p q : A → Prop} (hp : Tests p) (hq : Tests q) :
    Tests fun a => p a ∧ q a := by
  obtain ⟨P, hP, he⟩ := hp
  obtain ⟨Q, hQ, hd⟩ := hq
  refine ⟨_, combine Bool.and hP hQ, fun x a hx => ?_⟩
  rw [Bool.and_eq_true, he x a hx, hd x a hx]

private theorem Tests.either {p q : A → Prop} (hp : Tests p) (hq : Tests q) :
    Tests fun a => p a ∨ q a := by
  obtain ⟨P, hP, he⟩ := hp
  obtain ⟨Q, hQ, hd⟩ := hq
  refine ⟨_, combine Bool.or hP hQ, fun x a hx => ?_⟩
  rw [Bool.or_eq_true, he x a hx, hd x a hx]

private theorem Tests.neg {p : A → Prop} (hp : Tests p) : Tests fun a => ¬ p a := by
  obtain ⟨P, hP, he⟩ := hp
  refine ⟨_, polyNotB hP, fun x a hx => ?_⟩
  simp only [← he x a hx, Bool.not_eq_true', Bool.not_eq_true]

private theorem Tests.each {f : A → List B} (hf : Reads f) {p : A → B → Prop}
    (hp : Tests fun z : A × B => p z.1 z.2) : Tests fun a => ∀ b ∈ f a, p a b := by
  classical
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨P, hP, hd⟩ := hp
  let R := fun c b : Word => P (delimit c ++ b)
  have hi : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := R) ((polyPack polyFirstFrame polyAfterFrame).comp hP) hi hF,
    fun x a hx => ?_⟩
  have hR (y : Word) (b : B) (hy : bitDecode y = some b) : R x y = decide (p a b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hd (delimit x ++ y) (a, b) (by
      simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hx, hy, Option.map_some])
  rw [id_eq, allF_decode (he x a hx) hR, List.all_eq_true]
  simp only [decide_eq_true_eq]

private theorem Tests.someOf {f : A → List B} (hf : Reads f) {p : A → B → Prop}
    (hp : Tests fun z : A × B => p z.1 z.2) : Tests fun a => ∃ b ∈ f a, p a b := by
  simpa only [not_forall, exists_prop, not_not] using
    (Tests.each hf (p := fun a b => ¬ p a b) hp.neg).neg

private theorem Reads.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  refine ⟨_, polyNatLt hF hG, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (he x a hx), Option.some.inj (hd x a hx)]

private theorem Reads.eqNat {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  refine ⟨_, polyNatEq hF hG, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (he x a hx), Option.some.inj (hd x a hx)]

private theorem Reads.count {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => (f a).length = g a := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  refine ⟨_, polyFrameCountEq hG hF, fun x a hx => ?_⟩
  rw [frameCountEq_decode (he x a hx), decide_eq_true_eq, Option.some.inj (hd x a hx)]

private theorem Reads.atMost {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => (f a).length ≤ g a := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  refine ⟨_, polyNotB (polyFrameLt hG hF), fun x a hx => ?_⟩
  rw [frameLt_decode (he x a hx), Option.some.inj (hd x a hx), Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]

private theorem Reads.atLeast {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => g a ≤ (f a).length := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  refine ⟨_, combine Bool.or (polyFrameLt hG hF) (polyFrameCountEq hG hF), fun x a hx => ?_⟩
  rw [frameLt_decode (he x a hx), frameCountEq_decode (he x a hx), Option.some.inj (hd x a hx),
    Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- Compare successive frames by zipping the list with its tail followed by the end marker.
The length check in `all2` rejects an empty list. -/
private theorem Tests.chain {f : A → List B} {g : A → B} (hf : Reads f) (hg : Reads g)
    {r : B → B → Prop} (hr : Tests fun z : B × B => r z.1 z.2) :
    Tests fun a => f a ≠ [] ∧ (f a ++ [g a]).IsChain r := by
  classical
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  obtain ⟨P, hP, hp⟩ := hr
  let R := fun (_ y z : Word) => P (delimit y ++ z)
  have hR := (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)).comp hP
  refine ⟨_, polyAll2 (P := R) hR (polyConst []) hF (StreamScan.polyAppend
    (hF.comp polyAfterFrame) (hG.comp StreamScan.polyDelimit)), fun x a hx => ?_⟩
  have tail : bitDecode (afterFrame (F x) ++ delimit (G x)) = some ((f a).tail ++ [g a]) := by
    obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp (he x a hx)
    have shift : afterFrame (F x) ++ delimit (G x) = ((bs.tail ++ [G x]).map delimit).flatten := by
      rw [blocks_decode_sound hb]
      cases bs <;> simp [afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [shift, undelimitBlocks_flatten_delimit, Option.bind_some]
    have ht := List.forall₂_drop 1 (List.mapM_eq_some_iff_forall₂.mp hbs)
    rw [List.drop_one, List.drop_one] at ht
    exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append ht (.cons (hd x a hx) .nil))
  have step (y z : Word) (u v : B) (hy : bitDecode y = some u) (hz : bitDecode z = some v) :
      R [] y z = decide (r u v) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hp (delimit y ++ z) (u, v) (by
      simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hy, hz, Option.map_some])
  simp only [Function.comp_apply]
  rw [all2_decode (he x a hx) tail step]
  cases f a with
  | nil => simp
  | cons b bs =>
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp [List.all_eq_true]

private theorem Reads.prepend {f : A → List B} (hf : Reads f) (b : B) :
    Reads fun a => b :: f a := by
  obtain ⟨F, hF, he⟩ := hf
  refine ⟨_, polyPack (polyConst (bitEncode b)) hF, fun x a hx => ?_⟩
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (he x a hx)
  change (undelimitBlocks (delimit (bitEncode b) ++ F x)).bind (List.mapM bitDecode) = _
  rw [blocks_delimit, hb, Option.map_some, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr
    (.cons (bitDecode_bitEncode _) (List.mapM_eq_some_iff_forall₂.mp hm))

private theorem testIndexed {f : A → ℕ} {g : A → List (ℕ × List B)}
    (hf : Reads f) (hg : Reads g) : Tests fun a => indexed (f a) (g a) := by
  have z := root ((ℕ × List B) × (ℕ × List B))
  exact (hg.count hf).both (Tests.chain hg (hf.pair (fixed ([] : List B)))
    (r := fun a b => a.1 < b.1) (z.left.left.lt z.right.left))

private theorem testUnordered {f g : A → Edge} (hf : Reads f) (hg : Reads g) :
    Tests fun a => unordered (f a) = unordered (g a) := by
  simp only [unordered, Sym2.eq_iff]
  exact ((hf.left.eqNat hg.left).both (hf.right.eqNat hg.right)).either
    ((hf.left.eqNat hg.right).both (hf.right.eqNat hg.left))

end

private theorem testRoute : Tests fun z : List Edge × ℕ × List Edge =>
    route z.1 z.2.1 z.2.2 := by
  have a := root (List Edge × ℕ × List Edge)
  have b := root (Edge × Edge)
  apply Tests.both
  · simpa only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_and] using
      Tests.chain (a.right.right.prepend (0, 0)) (a.right.left.pair a.right.left)
        (r := fun e f => e.2 = f.1) (b.left.right.eqNat b.right.left)
  · apply Tests.each a.right.right
    have c := root ((List Edge × ℕ × List Edge) × Edge)
    apply Tests.someOf c.left.left
    have d := root (((List Edge × ℕ × List Edge) × Edge) × Edge)
    exact testUnordered d.left.right d.right

private theorem testApart : Tests fun z : List Edge × List Edge =>
    ∀ e ∈ z.1, ∀ f ∈ z.2, unordered e ≠ unordered f := by
  apply Tests.each (root (List Edge × List Edge)).left
  apply Tests.each (root ((List Edge × List Edge) × Edge)).left.right
  have d := root (((List Edge × List Edge) × Edge) × Edge)
  exact (testUnordered d.left.right d.right).neg

private theorem testDisjoint : Tests fun ps : Routes =>
    ∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 ∨ ∀ e ∈ p.2, ∀ f ∈ q.2, unordered e ≠ unordered f := by
  apply Tests.each (root Routes)
  apply Tests.each (root (Routes × (ℕ × List Edge))).left
  have d := root ((Routes × (ℕ × List Edge)) × (ℕ × List Edge))
  exact (d.left.right.left.eqNat d.right.left).either
    (testApart.pull (d.left.right.right.pair d.right.right))

private theorem testFan : Tests fun z : List Edge × ℕ × ℕ × Routes =>
    fan z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have a := root (List Edge × ℕ × ℕ × Routes)
  refine (testIndexed a.right.left a.right.right.right).both
    (Tests.both ?_ (testDisjoint.pull a.right.right.right))
  apply Tests.each a.right.right.right
  have b := root ((List Edge × ℕ × ℕ × Routes) × (ℕ × List Edge))
  exact testRoute.pull (b.left.left.pair (b.left.right.right.left.pair b.right.right))

private abbrev Input := MinimumKConnectedSubgraphInstance × Cert

private theorem testGraph : Tests fun z : Input =>
    GraphColoring.Verification.ok z.1.1 z.1.1 z.1.2.1 z.2.1 = true := by
  have a := root Input
  obtain ⟨F, hF, he⟩ := a.left.left.pair (a.left.right.left.pair a.left.left)
  obtain ⟨G, hG, hd⟩ := a.right.left
  refine ⟨_, (StreamScan.polyPair hF hG).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun x z hx => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, he x z hx, hd x z hx]

private theorem testSubset : Tests fun z : List Edge × List Edge =>
    ∀ e ∈ z.1, ∃ f ∈ z.2, e = f := by
  apply Tests.each (root (List Edge × List Edge)).left
  apply Tests.someOf (root ((List Edge × List Edge) × Edge)).left.right
  have d := root (((List Edge × List Edge) × Edge) × Edge)
  simp only [Prod.ext_iff]
  exact (d.left.right.left.eqNat d.right.left).both (d.left.right.right.eqNat d.right.right)

private theorem testValid : Tests fun z : Input => valid z.1 z.2 := by
  have a := root Input
  have n := a.left.left
  have E := a.left.right.left
  have k := a.left.right.right.left
  have B := a.left.right.right.right
  have T := a.right.right.left
  have rows := a.right.right.right
  have hkn : Tests fun z : Input => z.1.2.2.1 ≤ z.1.1 := by
    simpa only [not_lt] using (n.lt k).neg
  refine testGraph.both (((fixed 0).lt k).both (hkn.both (((fixed 0).lt B).both
    ((E.atLeast B).both ((T.atMost B).both ((testSubset.pull (T.pair E)).both
      ((testIndexed n rows).both ?_)))))))
  apply Tests.each rows
  have b := root (Input × (ℕ × Routes))
  exact (b.right.left.eqNat (fixed 0)).either (testFan.pull (b.left.right.right.left.pair
    (b.left.left.right.right.left.pair b.right)))

/-- The two guards reject malformed input words and malformed certificates before the test
on the pair of raw words contributes to acceptance. -/
private theorem verifier : ∃ V : Word × Word → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  obtain ⟨P, hP, he⟩ := testValid
  let V := fun q : Word × Word => (bitDecode (α := MinimumKConnectedSubgraphInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && P (delimit q.1 ++ q.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have edges := polyDecodable_list pair
    have routes := polyDecodable_list (polyDecodable_prod polyDecodable_nat edges)
    have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat routes)
    have input := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges pair)
    have cert := polyDecodable_prod edges (polyDecodable_prod edges rows)
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have ht := combine Bool.and (combine Bool.and (input _ hx) (cert _ hw))
      ((polyPack hx hw).comp hP)
    refine polyFromRaw ht ?_
    rintro ⟨x, w⟩
    have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · cases hx : bitDecode (α := MinimumKConnectedSubgraphInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c =>
        have hh : bitDecode (delimit x ++ w) = some (i, c) := by
          rw [bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
          simp only [hx, hw, Option.bind_some, Option.map_some]
        simp [V, hx, hw, he _ _ hh]

/-- **MINIMUM K-EDGE-CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumKEdgeConnectedSubgraph_mem_NP :
    minimumKEdgeConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, htest⟩ := verifier
  refine ⟨budget (Polynomial.X + 1), V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumKConnectedSubgraphInstance) x with
  | none => simp [minimumKEdgeConnectedSubgraphDec, hx, htest]
  | some i =>
    simp only [minimumKEdgeConnectedSubgraphDec, hx, decide_eq_true_eq, htest]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := valid.complete hx hw hf
      exact ⟨bitEncode c, by simpa [budget, cost] using hb, i, c, rfl, bitDecode_bitEncode c, hc⟩
    · rintro ⟨w, -, j, c, hij, -, hc⟩
      cases Option.some.inj hij
      exact valid.sound hc

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
