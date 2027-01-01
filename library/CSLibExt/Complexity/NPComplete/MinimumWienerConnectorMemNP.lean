/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# MINIMUM WIENER CONNECTOR belongs to NP

A certificate supplies two distance tables: one for the whole graph and one for the chosen
vertices. A record `(u, v, d)` with `u ≠ v` must point to a record `(u, p, d')` with `p` adjacent
to `v` and `d' < d`. Thus every record bounds a distance from above. The tables need only cover
all ordered pairs: duplicate records cannot decrease the sum of the charges for `u < v`.
Conversely, exact distances give passing tables by taking a step along a shortest path.

The verifier also checks a GRAPH COLORING certificate with `n` colours for the edge-list
conditions and a sorted copy of the queries for distinctness. It compares the itemised charges
with the connector table row by row and checks their sum against the supplied total. All loops
run over supplied frames, not binary bounds. Connectivity bounds `n` by twice the number of edges
plus one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ

private def charge (r : Row) : ℕ := if r.1 < r.2.1 then r.2.2 else 0

private def link (E : Edges) (a b : ℕ) : Bool :=
  !decide (a = b) && E.any fun e => decide (e = (a, b)) || decide (e = (b, a))

private def lower (E : Edges) (r t : Row) : Bool :=
  decide (r.1 = t.1) && decide (t.2.2 < r.2.2) && link E r.2.1 t.2.1

private def valid (E : Edges) (L : List ℕ) (R : List Row) (r : Row) : Bool :=
  L.any (fun a => decide (r.2.1 = a)) && (decide (r.1 = r.2.1) || R.any (lower E r))

private def covers (R : List Row) (u v : ℕ) : Bool :=
  R.any fun r => decide (r.1 = u) && decide (r.2.1 = v)

private def table (E : Edges) (L : List ℕ) (R : List Row) : Bool :=
  R.all (valid E L R) && L.all fun u => L.all (covers R u)

private theorem link_iff {n : ℕ} {E : Edges} {u v : Fin n} :
    link E u v = true ↔ (Cslib.Complexity.Karp.edgeGraph n E).Adj u v := by
  simp [link, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff,
    List.any_eq_true, exists_or, and_or_left]

section Tables

variable {V : Type} {G : SimpleGraph V} {E : Edges} {L : List ℕ} {R : List Row}
  {f : V → ℕ}

/-- Following strictly decreasing bounds proves reachability even before connectivity is known. -/
private theorem table_sound (inj : Function.Injective f)
    (vertices : ∀ a, a ∈ L ↔ ∃ v, f v = a)
    (edges : ∀ a b, link E (f a) (f b) = true ↔ G.Adj a b)
    (h : table E L R = true) [Nonempty V] :
    G.Connected ∧ ∀ u v, ∃ d, (f u, f v, d) ∈ R ∧ G.dist u v ≤ d := by
  simp only [table, valid, lower, covers, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq] at h
  have bound (d : ℕ) (u v : V) (hr : (f u, f v, d) ∈ R) :
      G.Reachable u v ∧ G.dist u v ≤ d := by
    induction d using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      rcases (h.1 _ hr).2 with he | ⟨⟨a, b, k⟩, ht, ⟨ha, hk⟩, hb⟩
      · have huv : u = v := inj he
        subst v
        exact ⟨.refl _, by simp⟩
      · obtain ⟨c, hc, hbc⟩ := (h.1 _ ht).1
        obtain ⟨p, rfl⟩ := (vertices c).mp hc
        change f u = a at ha
        change b = f p at hbc
        subst a b
        have hadj := (edges v p).mp hb
        obtain ⟨hup, hdist⟩ := ih k hk p ht
        refine ⟨hup.trans hadj.symm.reachable, ?_⟩
        have htri := hup.dist_triangle_left v
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at htri
        exact htri.trans (Nat.succ_le_of_lt (hdist.trans_lt hk))
  have pair (u v : V) : ∃ d, (f u, f v, d) ∈ R ∧ G.Reachable u v ∧ G.dist u v ≤ d := by
    obtain ⟨⟨a, b, d⟩, hr, ha, hb⟩ := h.2 (f u) ((vertices _).mpr ⟨u, rfl⟩)
      (f v) ((vertices _).mpr ⟨v, rfl⟩)
    change a = f u at ha
    change b = f v at hb
    subst a b
    exact ⟨d, hr, bound d u v hr⟩
  exact ⟨⟨fun u v => (pair u v).choose_spec.2.1⟩, fun u v =>
    ⟨_, (pair u v).choose_spec.1, (pair u v).choose_spec.2.2⟩⟩

variable [Fintype V]

private noncomputable def exactRows (G : SimpleGraph V) (f : V → ℕ) : List Row :=
  (Finset.univ : Finset (V × V)).toList.map fun p => (f p.1, f p.2, G.dist p.1 p.2)

private theorem table_complete (vertices : ∀ a, a ∈ L ↔ ∃ v, f v = a)
    (edges : ∀ a b, link E (f a) (f b) = true ↔ G.Adj a b) (hG : G.Connected) :
    table E L (exactRows G f) = true := by
  have row (u v : V) : (f u, f v, G.dist u v) ∈ exactRows G f :=
    List.mem_map.mpr ⟨(u, v), by simp, rfl⟩
  simp only [table, valid, lower, covers, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro r hr
    obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨⟨f v, (vertices _).mpr ⟨v, rfl⟩, rfl⟩, ?_⟩
    by_cases hv : v = u
    · exact Or.inl (congrArg f hv.symm)
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hG hv
    exact Or.inr ⟨_, row u p, ⟨rfl, Nat.lt_of_succ_le hd.le⟩, (edges _ _).mpr hp⟩
  · intro a ha b hb
    obtain ⟨u, rfl⟩ := (vertices _).mp ha
    obtain ⟨v, rfl⟩ := (vertices _).mp hb
    exact ⟨_, row u v, rfl, rfl⟩

/-- Choose one record per ordered pair. Different pairs choose distinct records, and each
selected record contributes at least once to the sum over the list. -/
private theorem charge_bound (inj : Function.Injective f)
    (h : ∀ u v, ∃ d, (f u, f v, d) ∈ R ∧ G.dist u v ≤ d) :
    (∑ u, ∑ v, if f u < f v then G.dist u v else 0) ≤ (R.map charge).sum := by
  classical
  choose d hd using h
  let g : V × V → Row := fun p => (f p.1, f p.2, d p.1 p.2)
  have hg : Function.Injective g := fun _ _ he =>
    Prod.ext (inj (congrArg Prod.fst he)) (inj (congrArg (fun r : Row => r.2.1) he))
  rw [← Finset.sum_product', Finset.sum_list_map_count]
  refine Finset.sum_le_sum_of_injOn g hg.injOn ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · intro r hr
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
    exact List.mem_toFinset.mpr (hd p.1 p.2).1
  · intro p _
    have hpos : 0 < R.count (g p) := List.count_pos_iff.mpr (hd p.1 p.2).1
    rw [smul_eq_mul]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ hpos)
    simp only [charge, g]
    split
    · exact (hd _ _).2
    · exact le_rfl

private theorem exact_charge (G : SimpleGraph V) (f : V → ℕ) :
    ((exactRows G f).map charge).sum = ∑ u, ∑ v, if f u < f v then G.dist u v else 0 := by
  classical
  rw [exactRows, List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, ← Finset.univ_product_univ, Finset.sum_product]
  rfl

end Tables

-- Colours, the full vertex list, sorted queries, connector vertices, two distance tables,
-- and the total with its itemised charges.
private abbrev Cert := Edges × List ℕ × List ℕ × List ℕ × List Row × List Row × ℕ × List ℕ

private def subset (A B : List ℕ) : Bool := A.all fun a => B.any fun b => decide (a = b)

private theorem subset_iff {A B : List ℕ} : subset A B = true ↔ A ⊆ B := by
  simp [subset, List.any_eq_true, List.all_eq_true, List.subset_def]

private def check (i : MinimumWienerConnectorInstance) (c : Cert) : Bool :=
  let (n, E, Q, K) := i
  let (C, V, P, L, A, R, t, B) := c
  GraphColoring.Verification.ok n n E C && ascending id V n && decide (V.length = n) &&
    (P.isEmpty || ascending id P n) && decide (P.length = Q.length) && subset P Q &&
    ascending id L n && subset Q L && table E V A && table E L R &&
    decide (R.map charge = B) && !decide (K < t) && !decide (K = 0)

private theorem ascending_spec {L : List ℕ} {n : ℕ} : ascending id L n = true ↔
    L ≠ [] ∧ L.Pairwise (· < ·) ∧ ∀ a ∈ L, a < n := by
  simp only [ascending_iff, List.map_id, id_eq]

private theorem sound {n K t : ℕ} {E C : Edges} {Q V P L B : List ℕ} {A R : List Row}
    (hc : check (n, E, Q, K) (C, V, P, L, A, R, t, B) = true) (ht : B.sum = t) :
    WellFormed (n, E, Q, K) ∧ MinimumWienerConnectorFeasible (n, E, Q, K) := by
  classical
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, ascending_spec, subset_iff, List.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, ⟨hv, hvp, hvb⟩⟩, hvn⟩, hp⟩, hpq⟩, hsub⟩, ⟨hl, -, hlb⟩⟩, hq⟩, ha⟩,
    hr⟩, hb⟩, hk⟩, hk0⟩ := hc
  have hnd : P.Nodup := by
    rcases hp with rfl | hp
    · simp
    · exact hp.2.1.imp ne_of_lt
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le hpq.ge
  have hn : 0 < n := hvn ▸ List.length_pos_iff.mpr hv
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hV (a : ℕ) : a ∈ V ↔ ∃ v : Fin n, v.val = a := by
    constructor
    · exact fun h => ⟨⟨a, hvb a h⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact mem_of_pairwise hvp hvb hvn v.isLt
  have hG := (table_sound Fin.val_injective hV (fun _ _ => link_iff) ha).1
  refine ⟨⟨(GraphColoring.Verification.sound hg).1, hG, hperm.nodup_iff.mp hnd,
    fun q h => hlb q (hq h), Nat.pos_of_ne_zero hk0⟩, ?_⟩
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ L
  let f : S → ℕ := fun v => v.val.val
  have hinj : Function.Injective f := fun _ _ e => Subtype.ext (Fin.ext e)
  have hS (a : ℕ) : a ∈ L ↔ ∃ v : S, f v = a := by
    constructor
    · exact fun h => ⟨⟨⟨a, hlb a h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact (Finset.mem_filter.mp v.property).2
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L hl
  obtain ⟨v, -⟩ := (hS a).mp ha
  let : Nonempty S := ⟨v⟩
  let H := (Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))
  obtain ⟨hconn, hbound⟩ := table_sound (G := H) hinj hS (fun _ _ => link_iff) hr
  refine ⟨S, fun q h => ?_, hconn, ?_⟩
  · obtain ⟨u, he⟩ := (hS q).mp (hq h)
    exact ⟨u.val, u.property, he⟩
  · have hw := charge_bound hinj hbound
    rw [hb, ht] at hw
    change wienerIndex _ S ≤ K
    rw [wienerIndex, SimpleGraph.wienerIndex, Finset.attach_eq_univ]
    exact hw.trans (le_of_not_gt hk)

/-- The root and all edge endpoints cover every vertex. This also handles the edgeless singleton. -/
private theorem vertex_bound {n : ℕ} {E : Edges}
    (h : (Cslib.Complexity.Karp.edgeGraph n E).Connected) : n ≤ 2 * E.length + 1 := by
  obtain ⟨r⟩ := h.nonempty
  let W := r.val :: (E.map Prod.fst ++ E.map Prod.snd)
  have hs : List.range n ⊆ W := by
    intro a ha
    let v : Fin n := ⟨a, List.mem_range.mp ha⟩
    by_cases he : v = r
    · exact List.mem_cons.mpr (Or.inl (congrArg Fin.val he))
    obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent h he
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hp
    apply List.mem_cons.mpr
    right
    apply List.mem_append.mpr
    rcases hp.2 with h₁ | h₂
    · exact Or.inl (List.mem_map.mpr ⟨_, h₁, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h₂, rfl⟩)
  simpa [W, two_mul] using (List.subperm_of_subset List.nodup_range hs).length_le

private theorem exactRows_bounds {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hv : Fintype.card V ≤ m) {f : V → ℕ} (hf : ∀ v, f v < m) :
    (exactRows G f).length ≤ m * m ∧
    (bitEncode (exactRows G f)).length ≤ m * m * (10 * m + 5) ∧
    ∀ d ∈ (exactRows G f).map charge, d < m := by
  have hl : (exactRows G f).length ≤ m * m := by
    simp only [exactRows, List.length_map, Finset.length_toList, Finset.card_univ,
      Fintype.card_prod]
    exact Nat.mul_le_mul hv hv
  have hd (r : Row) (hr : r ∈ exactRows G f) : r.1 < m ∧ r.2.1 < m ∧ r.2.2 < m := by
    obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p, hp, he⟩ := hG.exists_path_of_dist u v
    exact ⟨hf u, hf v, he ▸ hp.length_lt.trans_le hv⟩
  refine ⟨hl, ?_, ?_⟩
  · refine (length_bitEncode_list_le (m := 5 * m + 2) ?_).trans (Nat.mul_le_mul hl (by omega))
    rintro ⟨u, v, d⟩ hr
    obtain ⟨hu, hv, hd⟩ := hd _ hr
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := (size_le_self u).trans hu.le
    have := (size_le_self v).trans hv.le
    have := (size_le_self d).trans hd.le
    omega
  · intro d h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact lt_of_le_of_lt (by unfold charge; split <;> simp) (hd r hr).2.2

private theorem cert_length {m : ℕ} {C : Edges} {V P L : List ℕ} {A R : List Row}
    (hc : (bitEncode C).length ≤ m * (6 * m + 3))
    (hv : (bitEncode V).length ≤ m * (2 * m + 1))
    (hp : (bitEncode P).length ≤ m * (2 * m + 1))
    (hl : (bitEncode L).length ≤ m * (2 * m + 1))
    (ha : (bitEncode A).length ≤ m * m * (10 * m + 5)) (hr : R.length ≤ m * m)
    (he : (bitEncode R).length ≤ m * m * (10 * m + 5)) (hd : ∀ d ∈ R.map charge, d < m) :
    (bitEncode (C, V, P, L, A, R, (R.map charge).sum, R.map charge)).length ≤
      100 * (m + 1) ^ 3 := by
  let B := R.map charge
  have hbl : B.length ≤ m * m := by simpa [B] using hr
  have hb : (bitEncode B).length ≤ m * m * (2 * m + 1) :=
    (list_nat_encode_length_le B m fun d h => (size_le_self d).trans (hd d h).le).trans
      (Nat.mul_le_mul_right _ hbl)
  have hs : B.sum ≤ m * m * m := by
    have h := B.sum_le_length_nsmul m fun d h => (hd d h).le
    rw [smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hbl)
  have ht := (size_le_self B.sum).trans hs
  change (bitEncode (C, V, P, L, A, R, B.sum, B)).length ≤ _
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  linarith [Nat.zero_le m, Nat.zero_le (m * m), Nat.zero_le (m * m * m)]

private theorem complete {x : List Bool} {n K : ℕ} {E : Edges} {Q : List ℕ}
    (hx : bitDecode x = some (n, E, Q, K)) (hw : WellFormed (n, E, Q, K))
    (hf : MinimumWienerConnectorFeasible (n, E, Q, K)) :
    ∃ c : Cert, check (n, E, Q, K) c = true ∧ c.2.2.2.2.2.2.2.sum = c.2.2.2.2.2.2.1 ∧
      (bitEncode c).length ≤ 100 * (2 * x.length + 1 + 1) ^ 3 := by
  classical
  obtain ⟨he, hg, hnd, hq, hk⟩ := hw
  obtain ⟨S, hqs, hs, hi⟩ := hf
  dsimp only [Graph] at hg hnd hq hk S hqs hs hi
  let G := Cslib.Complexity.Karp.edgeGraph n E
  let H := G.induce (S : Set (Fin n))
  let f : S → ℕ := fun v => v.val.val
  let P := Q.toFinset.sort (· ≤ ·)
  let L := (S.image Fin.val).sort (· ≤ ·)
  let A := exactRows G Fin.val
  let R := exactRows H f
  have hp (a : ℕ) : a ∈ P ↔ a ∈ Q := by simp [P]
  have hl (a : ℕ) : a ∈ L ↔ ∃ v, f v = a := by simp [L, f]
  have hlb (a : ℕ) (ha : a ∈ L) : a < n := by
    obtain ⟨v, rfl⟩ := (hl a).mp ha
    exact v.val.isLt
  have hpl : P.length = Q.length := by simp [P, List.toFinset_card_of_nodup hnd]
  have hV (a : ℕ) : a ∈ List.range n ↔ ∃ v : Fin n, v.val = a := by
    rw [List.mem_range]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact v.isLt⟩
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using G.colorable_of_fintype
  obtain ⟨C, hc, hcl, hcb⟩ := GraphColoring.Verification.complete (K := n) he hcol
  refine ⟨(C, List.range n, P, L, A, R, (R.map charge).sum, R.map charge), ?_, rfl, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, ascending_spec, subset_iff, List.isEmpty_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, ?_⟩, List.length_range⟩, ?_⟩, hpl⟩, fun a ha => (hp a).mp ha⟩,
      ?_⟩, ?_⟩, table_complete hV (fun _ _ => link_iff) hg⟩,
      table_complete hl (fun _ _ => link_iff) hs⟩, trivial⟩, ?_⟩, hk.ne'⟩
    · obtain ⟨u⟩ := hg.nonempty
      exact ⟨List.ne_nil_of_mem (List.mem_range.mpr u.isLt), List.pairwise_lt_range,
        fun _ ha => List.mem_range.mp ha⟩
    · by_cases h : P = []
      · exact Or.inl h
      exact Or.inr ⟨h, Q.toFinset.sortedLT_sort.pairwise, fun a ha => hq a ((hp a).mp ha)⟩
    · obtain ⟨v⟩ := hs.nonempty
      exact ⟨List.ne_nil_of_mem ((hl _).mpr ⟨v, rfl⟩), (S.image Fin.val).sortedLT_sort.pairwise,
        hlb⟩
    · intro a ha
      obtain ⟨v, hv, heq⟩ := hqs a ha
      exact (hl _).mpr ⟨⟨v, hv⟩, heq⟩
    · unfold R
      rw [exact_charge, not_lt]
      rw [wienerIndex, SimpleGraph.wienerIndex, Finset.attach_eq_univ] at hi
      exact hi
  · let m := 2 * x.length + 1
    have hE := decoded_middle_list_length_le hx
    have hn : n ≤ m := (vertex_bound hg).trans (by unfold m; omega)
    have hsm : S.card ≤ m := (S.card_le_univ.trans (Fintype.card_fin n).le).trans hn
    have hQ : Q.length ≤ n := by
      have hsub : Q ⊆ List.range n := fun a ha => List.mem_range.mpr (hq a ha)
      simpa using (List.subperm_of_subset hnd hsub).length_le
    have hL : L.length ≤ m := by
      unfold L
      rw [Finset.length_sort]
      exact Finset.card_image_le.trans hsm
    have hC := GraphColoring.Verification.witness_length_le C m fun c h => by
      obtain ⟨h₁, h₂⟩ := hcb c h
      unfold m
      omega
    have ha := exactRows_bounds hg (by simpa using hn : Fintype.card (Fin n) ≤ m)
      (f := Fin.val) fun v => v.isLt.trans_le hn
    have hr := exactRows_bounds hs (by simpa using hsm : Fintype.card S ≤ m)
      (f := f) fun v => v.val.isLt.trans_le hn
    exact cert_length (hC.trans (Nat.mul_le_mul_right _ (by omega)))
      (bounded_nat_list_encode_length_le _ m (by simpa using hn) fun _ h =>
        (List.mem_range.mp h).trans_le hn)
      (bounded_nat_list_encode_length_le P m (hpl.le.trans (hQ.trans hn)) fun a h =>
        (hq a ((hp a).mp h)).trans_le hn)
      (bounded_nat_list_encode_length_le L m hL fun a h => (hlb a h).trans_le hn)
      ha.2.1 hr.1 hr.2.1 hr.2.2

/-! ### Polynomial time on decoded inputs -/

open DecodedInputTests (Reads Checks mem_NP_of_checks)

section

variable {α : Type} [enc : BitstringEncoding α]

-- Compare each entry with its successor, using the vertex count as the last successor.
private theorem checkAscending {L : α → List ℕ} {n : α → ℕ} (hl : Reads L) (hn : Reads n) :
    Checks (fun x => ascending id (L x) (n x) = true) := by
  have shift : Reads (fun x => (L x).tail ++ [n x]) := by
    obtain ⟨_, hL, eL⟩ := hl
    obtain ⟨_, hN, eN⟩ := hn
    exact ⟨_, StreamScan.polyAppend (hL.comp polyAfterFrame) (hN.comp StreamScan.polyDelimit),
      fun h => MaximumLeafSpanningTree.decode_shift (eL h) (eN h)⟩
  have h := BusRouting.Reads.zip (p := fun _ a b => a < b) hl shift
    (Checks.lt Reads.self.snd.fst Reads.self.snd.snd)
  simpa [ascending, List.forall₂_iff_zip, List.all_eq_true] using! h

private theorem checkSubset {A B : α → List ℕ} (ha : Reads A) (hb : Reads B) :
    Checks (fun x => subset (A x) (B x) = true) := by
  simp only [subset_iff, List.subset_def]
  apply Checks.all ha
  exact Checks.mem Reads.self.snd hb.lift

private theorem checkTable {E : α → Edges} {L : α → List ℕ} {R : α → List Row}
    (he : Reads E) (hl : Reads L) (hr : Reads R) :
    Checks (fun x => table (E x) (L x) (R x) = true) := by
  have hlink (e : Edges) (a b : ℕ) : link e a b = true ↔ DecodedInputTests.joins e a b := by
    simp [link, DecodedInputTests.joins, List.any_eq_true, exists_or, and_or_left]
  simp only [table, valid, lower, covers, hlink, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  apply Checks.and
  · apply Checks.all hr
    apply Checks.and
    · exact Checks.any hl.lift (Checks.eq Reads.self.fst.snd.snd.fst Reads.self.snd)
    apply Checks.or (Checks.eq Reads.self.snd.fst Reads.self.snd.snd.fst)
    apply Checks.any hr.lift
    exact ((Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).and
      (Checks.lt Reads.self.snd.snd.snd Reads.self.fst.snd.snd.snd)).and
      (Checks.joins he.lift.lift Reads.self.fst.snd.snd.fst Reads.self.snd.snd.fst)
  · apply Checks.all hl
    apply Checks.all hl.lift
    apply Checks.any hr.lift.lift
    exact (Checks.eq Reads.self.snd.fst Reads.self.fst.fst.snd).and
      (Checks.eq Reads.self.snd.snd.fst Reads.self.fst.snd)

private theorem checkCharges {R : α → List Row} {B : α → List ℕ} (hr : Reads R) (hb : Reads B) :
    Checks (fun x => (R x).map charge = B x) := by
  have he (rs : List Row) (bs : List ℕ) : rs.map charge = bs ↔
      List.Forall₂ (fun r b => charge r = b) rs bs := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  simp only [he]
  refine BusRouting.Reads.zip (p := fun _ r b => charge r = b) hr hb ?_
  have h : Reads (fun z : α × Row × ℕ => z) := Reads.self
  have r := h.snd.fst
  have lt := Checks.lt r.fst r.snd.fst
  simp only [charge, ite_eq_iff]
  exact (lt.and (Checks.eq r.snd.snd h.snd.snd)).or
    (lt.not.and (Checks.eq (Reads.const 0) h.snd.snd))

end

private theorem checkPoly : Checks (fun z : MinimumWienerConnectorInstance × Cert =>
    check z.1 z.2 = true ∧ z.2.2.2.2.2.2.2.2.sum = z.2.2.2.2.2.2.2.1) := by
  have h : Reads (fun z : MinimumWienerConnectorInstance × Cert => z) := Reads.self
  have hn := h.fst.fst
  have he := h.fst.snd.fst
  have hq := h.fst.snd.snd.fst
  have hk := h.fst.snd.snd.snd
  have hc := h.snd.fst
  have hv := h.snd.snd.fst
  have hp := h.snd.snd.snd.fst
  have hl := h.snd.snd.snd.snd.fst
  have tables := h.snd.snd.snd.snd.snd
  have ha := tables.fst
  have hr := tables.snd.fst
  have total := tables.snd.snd
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.isEmpty_iff, ← List.length_eq_zero_iff, and_assoc]
  apply Checks.and (Checks.colour hn he hc)
  apply Checks.and (checkAscending hv hn)
  apply Checks.and (Checks.lengthEq hv hn)
  apply Checks.and ((Checks.lengthEq hp (Reads.const 0)).or (checkAscending hp hn))
  apply Checks.and (Checks.lengthEq hp (Decoded.Readable.len hq))
  apply Checks.and (checkSubset hp hq)
  apply Checks.and (checkAscending hl hn)
  apply Checks.and (checkSubset hq hl)
  apply Checks.and (checkTable he hv ha)
  apply Checks.and (checkTable he hl hr)
  apply Checks.and (checkCharges hr total.snd)
  apply Checks.and (Checks.lt hk total.fst).not
  exact (Checks.eq hk (Reads.const 0)).not.and
    (Checks.eq (Decoded.Readable.sum total.snd) total.fst)

/-- **MINIMUM WIENER CONNECTOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumWienerConnector_mem_NP :
    minimumWienerConnectorDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have p := polyDecodable_prod n n
  have e := polyDecodable_list p
  have r := polyDecodable_list (polyDecodable_prod n p)
  have hi : PolyDecodable MinimumWienerConnectorInstance :=
    polyDecodable_prod n (polyDecodable_prod e (polyDecodable_prod l n))
  have hc : PolyDecodable Cert := polyDecodable_prod e (polyDecodable_prod l (polyDecodable_prod l
    (polyDecodable_prod l (polyDecodable_prod r (polyDecodable_prod r (polyDecodable_prod n l))))))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinimumWienerConnectorFeasible i)
    (check := fun i c => check i c = true ∧ c.2.2.2.2.2.2.2.sum = c.2.2.2.2.2.2.1) hi hc
    (Polynomial.C 100 * (Polynomial.C 2 * Polynomial.X + 1 + 1) ^ 3) (fun x => ?_)
    checkPoly (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := MinimumWienerConnectorInstance) x <;>
      simp [minimumWienerConnectorDec, hx]
  · exact sound h.1 h.2
  · obtain ⟨c, hcheck, ht, hlen⟩ := complete hx hg.1 hg.2
    exact ⟨c, ⟨hcheck, ht⟩, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector
