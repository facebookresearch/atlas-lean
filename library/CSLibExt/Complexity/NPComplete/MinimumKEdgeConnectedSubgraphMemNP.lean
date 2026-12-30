/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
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
  refine Decoded.list_bound (m := m) (a := 2 * m + 1 + b) (by simpa) ?_
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  refine Decoded.pair_bound ?_ (hf i)
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Cslib.Complexity.PolyTimeKit.size_le_self i.val).trans (i.isLt.le.trans hn)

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

open DecodedInputTests

private abbrev Word := List Bool

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

/-- Compare successive frames by zipping the list with its tail followed by the end marker.
The length check in `all2` rejects an empty list. -/
private theorem Checks.chain {f : A → List B} {g : A → B} (hf : Reads f) (hg : Reads g)
    {r : B → B → Prop} (hr : Checks fun z : B × B => r z.1 z.2) :
    Checks fun a => f a ≠ [] ∧ (f a ++ [g a]).IsChain r := by
  classical
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hd⟩ := hg
  obtain ⟨P, hP, hp⟩ := Decoded.Tests.pair hr
  let R := fun (_ y z : Word) => P (delimit y ++ z)
  have hR := (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)).comp hP
  refine ⟨_, polyAll2 (P := R) hR (PolyTime.const []) hF (StreamScan.polyAppend
    (hF.comp polyAfterFrame) (hG.comp StreamScan.polyDelimit)), ?_⟩
  intro x a hx
  have tail : bitDecode (afterFrame (F x) ++ delimit (G x)) = some ((f a).tail ++ [g a]) := by
    obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp (he hx)
    have shift : afterFrame (F x) ++ delimit (G x) = ((bs.tail ++ [G x]).map delimit).flatten := by
      rw [blocks_decode_sound hb]
      cases bs <;> simp [afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [shift, undelimitBlocks_flatten_delimit, Option.bind_some]
    have ht := List.forall₂_drop 1 (List.mapM_eq_some_iff_forall₂.mp hbs)
    rw [List.drop_one, List.drop_one] at ht
    exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append ht (.cons (hd hx) .nil))
  have step (y z : Word) (u v : B) (hy : bitDecode y = some u) (hz : bitDecode z = some v) :
      R [] y z = decide (r u v) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hp hy hz
  simp only [Function.comp_apply]
  rw [all2_decode (he hx) tail step]
  cases f a with
  | nil => simp
  | cons b bs =>
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp [List.all_eq_true]

private theorem testIndexed {f : A → ℕ} {g : A → List (ℕ × List B)}
    (hf : Reads f) (hg : Reads g) : Checks fun a => indexed (f a) (g a) := by
  refine (Checks.lengthEq hg hf).and (Checks.chain hg (hf.pair (Reads.const ([] : List B)))
    (r := fun a b => a.1 < b.1) ?_)
  exact Checks.lt Reads.self.fst.fst Reads.self.snd.fst

private theorem testUnordered {f g : A → Edge} (hf : Reads f) (hg : Reads g) :
    Checks fun a => unordered (f a) = unordered (g a) := by
  simp only [unordered, Sym2.eq_iff]
  exact ((Checks.eq hf.fst hg.fst).and (Checks.eq hf.snd hg.snd)).or
    ((Checks.eq hf.fst hg.snd).and (Checks.eq hf.snd hg.fst))

private theorem testRoute {T p : A → List Edge} {v : A → ℕ}
    (hT : Reads T) (hv : Reads v) (hp : Reads p) : Checks fun a => route (T a) (v a) (p a) := by
  apply Checks.and
  · have start : Reads fun a => ((0, 0) : Edge) :: p a := by
      obtain ⟨F, hF, he⟩ := hp
      refine ⟨_, polyPack (PolyTime.const (bitEncode ((0, 0) : Edge))) hF, fun h => ?_⟩
      simp [decode_list_delimit, he h]
    simpa only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_and] using
      Checks.chain start (hv.pair hv) (r := fun e f => e.2 = f.1)
        (Checks.eq Reads.self.fst.snd Reads.self.snd.fst)
  · apply Checks.all hp
    apply Checks.any hT.lift
    exact testUnordered Reads.self.fst.snd Reads.self.snd

private theorem testFan {T : A → List Edge} {k v : A → ℕ} {ps : A → Routes}
    (hT : Reads T) (hk : Reads k) (hv : Reads v) (hp : Reads ps) :
    Checks fun a => fan (T a) (k a) (v a) (ps a) := by
  apply Checks.and (testIndexed hk hp)
  apply Checks.and
  · apply Checks.all hp
    exact testRoute hT.lift hv.lift Reads.self.snd.snd
  · apply Checks.all hp
    apply Checks.all hp.lift
    have p := (Reads.self (α := (A × (ℕ × List Edge)) × (ℕ × List Edge))).fst.snd
    have q := (Reads.self (α := (A × (ℕ × List Edge)) × (ℕ × List Edge))).snd
    apply Checks.or (Checks.eq p.fst q.fst)
    apply Checks.all p.snd
    apply Checks.all q.snd.lift
    exact (testUnordered Reads.self.fst.snd Reads.self.snd).not

end

private abbrev Input := MinimumKConnectedSubgraphInstance × Cert

private theorem testValid : Checks fun z : Input => valid z.1 z.2 := by
  have a := Reads.self (α := Input)
  have n := a.fst.fst
  have E := a.fst.snd.fst
  have k := a.fst.snd.snd.fst
  have B := a.fst.snd.snd.snd
  have T := a.snd.snd.fst
  have rows := a.snd.snd.snd
  unfold valid
  apply Checks.and (Checks.colour n E a.snd.fst)
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (Decoded.Test.le k n)
  apply Checks.and (Checks.lt (Reads.const 0) B)
  apply Checks.and (Decoded.Test.le B (Decoded.Readable.len E))
  apply Checks.and (Checks.lengthLe T B)
  apply Checks.and
  · apply Checks.all T
    have e := (Reads.self (α := Input × Edge)).snd
    simpa using Checks.edge E.lift e.fst e.snd
  apply Checks.and (testIndexed n rows)
  apply Checks.all rows
  apply Checks.or (Checks.eq Reads.self.snd.fst (Reads.const 0))
  exact testFan T.lift k.lift Reads.self.snd.fst Reads.self.snd.snd

/-- **MINIMUM K-EDGE-CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumKEdgeConnectedSubgraph_mem_NP :
    minimumKEdgeConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have edges := polyDecodable_list pair
  have routes := polyDecodable_list (polyDecodable_prod polyDecodable_nat edges)
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat routes)
  have input := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges pair)
  have cert := polyDecodable_prod edges (polyDecodable_prod edges rows)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinimumKEdgeConnectedSubgraphFeasible i)
    (check := valid) input cert (budget (Polynomial.X + 1)) (fun x => ?_)
    testValid (fun _ _ h => valid.sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := MinimumKConnectedSubgraphInstance) x <;>
      simp [minimumKEdgeConnectedSubgraphDec, hx]
  · obtain ⟨c, hc, hb⟩ := valid.complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa [budget, cost] using hb⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
