/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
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
conditions, a sorted copy of the queries for distinctness, and the charges and their total
using the SUBSET SUM verifier with every item selected. All loops run over supplied frames,
not binary bounds. Connectivity bounds `n` by twice the number of edges plus one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le
  gcInst natLtRaw natLtRaw_eq)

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
  · have hsize (a : ℕ) (ha : a < m) : a.size ≤ m :=
      Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
    refine (length_encode_list_le _ (B := 5 * m + 2) ?_).trans
      (Nat.mul_le_mul hl (by omega))
    rintro ⟨u, v, d⟩ hr
    obtain ⟨hu, hv, hd⟩ := hd _ hr
    change (delimit (bitEncode u) ++ (delimit (bitEncode v) ++ bitEncode d)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hsize u hu
    have := hsize v hv
    have := hsize d hd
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
    (list_nat_encode_length_le B m fun d h => Nat.size_le.mpr
      ((hd d h).trans Nat.lt_two_pow_self)).trans (Nat.mul_le_mul_right _ hbl)
  have hs : B.sum ≤ m * m * m := by
    have h := B.sum_le_length_nsmul m fun d h => (hd d h).le
    rw [smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hbl)
  have ht : B.sum.size ≤ m * m * m := Nat.size_le.mpr (hs.trans_lt Nat.lt_two_pow_self)
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  change (bitEncode (C, V, P, L, A, R, B.sum, B)).length ≤ _
  simp only [pair, BinaryNatEncoding.length_bitEncode]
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

/-! ### Checks on framed strings -/

private abbrev Bits := List Bool

-- In a packed pair `delimit a ++ b`, the two fields are `firstFrame` and `afterFrame`.
private def second (r : Bits) := firstFrame (afterFrame r)
private def third (r : Bits) := afterFrame (afterFrame r)

private def matchesEdge (c e : Bits) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

private def lowerBits (c t : Bits) : Bool :=
  let r := afterFrame c
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame t)) &&
    decide (decodeNat (third t) < decodeNat (third r)) &&
    (!decide (decodeNat (second r) = decodeNat (second t)) &&
      anyF matchesEdge (delimit (second r) ++ second t) (firstFrame c))

private def eqBits (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def validBits (c r : Bits) : Bool :=
  anyF eqBits (second r) (second c) && (eqBits (firstFrame r) (second r) ||
    anyF lowerBits (delimit (firstFrame c) ++ r) (third c))

private def coversBits (c r : Bits) : Bool :=
  eqBits (firstFrame r) (firstFrame c) && eqBits (second r) (afterFrame c)

private def colBits (c v : Bits) : Bool :=
  anyF coversBits (delimit (afterFrame c) ++ v) (firstFrame c)

private def rowBits (c u : Bits) : Bool :=
  allF colBits (delimit (firstFrame c) ++ u) (afterFrame c)

private def tableBits (E L R : Bits) : Bool :=
  allF validBits (delimit E ++ (delimit L ++ R)) R && allF rowBits (delimit R ++ L) L

private theorem row_fields {r : Bits} {p : Row} (h : bitDecode r = some p) :
    decodeNat (firstFrame r) = p.1 ∧ decodeNat (second r) = p.2.1 ∧
      decodeNat (third r) = p.2.2 := by
  obtain ⟨hu, h'⟩ := decode_pair_fields h
  obtain ⟨hv, hd⟩ := decode_pair_fields h'
  exact ⟨Option.some.inj hu, Option.some.inj hv, Option.some.inj hd⟩

private theorem lowerBits_eq {ew r t : Bits} {E : Edges} {p q : Row}
    (he : bitDecode ew = some E) (hr : bitDecode r = some p) (ht : bitDecode t = some q) :
    lowerBits (delimit ew ++ r) t = lower E p q := by
  obtain ⟨ha, hb, hc⟩ := row_fields hr
  obtain ⟨hd, hf, hg⟩ := row_fields ht
  simp only [lowerBits, lower, link, firstFrame_delimit, afterFrame_delimit, ha, hb, hc, hd, hf, hg]
  congr 2
  refine anyF_decode he fun e a h => ?_
  obtain ⟨x, y⟩ := a
  obtain ⟨hx, hy⟩ := decode_pair_fields h
  simp [matchesEdge, firstFrame_delimit, afterFrame_delimit, hb, hf, Option.some.inj hx,
    Option.some.inj hy]

private theorem tableBits_eq {ew l w : Bits} {E : Edges} {L : List ℕ} {R : List Row}
    (he : bitDecode ew = some E) (hl : bitDecode l = some L) (hw : bitDecode w = some R) :
    tableBits ew l w = table E L R := by
  unfold tableBits table
  congr 1
  · refine allF_decode hw fun r p hr => ?_
    obtain ⟨ha, hb, -⟩ := row_fields hr
    simp only [validBits, valid, show second (delimit ew ++ (delimit l ++ w)) = l by
      simp [second], show third (delimit ew ++ (delimit l ++ w)) = w by simp [third],
      firstFrame_delimit, anyF_decode hw (fun t q ht => lowerBits_eq he hr ht)]
    rw [anyF_decode (Q := fun a => decide (p.2.1 = a)) hl fun b a h => by
      simp only [eqBits, hb, Option.some.inj h]]
    simp only [eqBits, ha, hb]
  · refine allF_decode hl fun u a hu => ?_
    simp only [rowBits, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hl fun v b hv => ?_
    simp only [colBits, covers, firstFrame_delimit, afterFrame_delimit]
    refine anyF_decode hw fun r p hr => ?_
    obtain ⟨ha, hb, -⟩ := row_fields hr
    simp only [coversBits, eqBits, firstFrame_delimit, afterFrame_delimit, ha, hb,
      Option.some.inj hu, Option.some.inj hv]

private def ascBits (n l : Bits) : Bool := all2 natLtRaw [] l (afterFrame l ++ delimit n)

private theorem ascBits_eq {l N : Bits} {L : List ℕ} {n : ℕ} (hl : bitDecode l = some L)
    (hn : bitDecode N = some n) : ascBits N l = ascending id L n ∧ l.isEmpty = L.isEmpty := by
  have h := hl
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := blocks_decode_sound hb
  have hshift : afterFrame l ++ delimit N = ((bs.tail ++ [N]).map delimit).flatten := by
    rw [he]
    cases bs <;> simp [afterFrame_delimit]
  have hs : bitDecode (α := List ℕ) (afterFrame l ++ delimit N) =
      some ((bs.map decodeNat).tail ++ [n]) := by
    rw [hshift, decode_list_nat, undelimitBlocks_flatten_delimit]
    cases bs <;> simp [Option.some.inj hn]
  constructor
  · unfold ascBits ascending
    exact all2_decode hl hs fun _ _ _ _ hu hv => natLtRaw_eq [] hu hv
  · have hne (p : Bits) : delimit p ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [length_delimit] at this
    rw [he]
    cases bs <;> simp [hne]

private def subBits (A B : Bits) : Bool := allF (fun c a => anyF eqBits a c) B A

private theorem subBits_eq {a b : Bits} {A B : List ℕ} (ha : bitDecode a = some A)
    (hb : bitDecode b = some B) : subBits a b = subset A B := by
  refine allF_decode ha fun u x hu => anyF_decode hb fun v y hv => ?_
  simp only [eqBits, Option.some.inj hu, Option.some.inj hv]

private def chargeBits (_c r b : Bits) : Bool :=
  if decodeNat (firstFrame r) < decodeNat (second r) then eqBits (third r) b else b.isEmpty

private theorem charges_eq {w b : Bits} {R : List Row} {B : List ℕ}
    (hw : bitDecode w = some R) (hb : bitDecode b = some B) :
    all2 chargeBits [] w b = decide (R.map charge = B) := by
  rw [all2_decode (Q := fun p a => decide (charge p = a)) hw hb (by
    intro r v p a hr hv
    obtain ⟨h₁, h₂, h₃⟩ := row_fields hr
    have hz : v.isEmpty = decide (0 = a) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, show 0 = a ↔ a = 0 from eq_comm,
        ← Option.some.inj hv, decodeNat_eq_zero_iff]
    simp only [chargeBits, charge, h₁, h₂, eqBits, h₃, hz, Option.some.inj hv]
    split <;> rfl)]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
    List.forall₂_iff_zip]
  simp [List.all_eq_true]

private def fields (N E Q K C V P L A R T B : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && ascBits N V && frameCountEq N V &&
    (P.isEmpty || ascBits N P) && all2 (fun _ _ _ => true) [] P Q && subBits P Q &&
    ascBits N L && subBits Q L && tableBits E V A && tableBits E L R &&
    all2 chargeBits [] R B && !decide (decodeNat K < decodeNat T) && !K.isEmpty

private def raw (x w : Bits) : Bool :=
  fields (firstFrame x) (second x) (firstFrame (third x)) (afterFrame (third x))
    (firstFrame w) (second w) (firstFrame (third w)) (second (third w))
    (firstFrame (third (third w))) (second (third (third w)))
    (firstFrame (third (third (third w)))) (afterFrame (third (third (third w))))

private theorem raw_eq {x w : Bits} {i : MinimumWienerConnectorInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨n, E, Q, K⟩ := i
  obtain ⟨C, V, P, L, A, R, t, B⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hQ, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hV, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hP, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hL, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨hA, hw₅⟩ := decode_pair_fields hw₄
  obtain ⟨hR, hw₆⟩ := decode_pair_fields hw₅
  obtain ⟨hT, hB⟩ := decode_pair_fields hw₆
  have hgc : GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (second x))
      (firstFrame w) = GraphColoring.Verification.ok n n E C := by
    simp only [GraphColoring.Verification.gcCheck, gcInst, List.append_assoc, second,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hE, hC, Option.map_some]
  have hz : (afterFrame (third x)).isEmpty = decide (K = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← Option.some.inj hK,
      decodeNat_eq_zero_iff, third]
  unfold raw fields
  rw [hgc, hz]
  simp only [second, third, check, (ascBits_eq hV hN).1, (ascBits_eq hP hN).1,
    (ascBits_eq hP hN).2, (ascBits_eq hL hN).1, frameCountEq_decode hV, Option.some.inj hN,
    subBits_eq hP hQ, subBits_eq hQ hL, tableBits_eq hE hV hA, tableBits_eq hE hL hR,
    charges_eq hR hB, Option.some.inj hK, Option.some.inj hT]
  have hall : (P.zip Q).all (fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  rw [all2_decode (Q := fun _ _ => true) hP hQ fun _ _ _ _ _ _ => rfl, hall, Bool.and_true]

open Cslib.Complexity.Karp

-- The last two fields are themselves a SUBSET SUM instance. Unlike the input, they are
-- supplied by the prover, so we can require a canonical encoding of this suffix.
private def totalBits (z : Bits) : Bool :=
  SSVerify.ssCheck z (StreamScan.marks [true] (afterFrame z))

private theorem totalBits_iff {z : Bits} {t : ℕ} {B : List ℕ}
    (hz : bitDecode z = some (t, B)) :
    totalBits z = true ↔ z = bitEncode (t, B) ∧ B.sum = t := by
  have enc (a : ℕ) (l : List ℕ) : encodeSS l a = bitEncode (a, l) := by
    change _ = delimit (encodeNat a) ++ bitEncode l
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, encodeSS]
    rfl
  have hm : StreamScan.marks [true] (afterFrame z) = List.replicate B.length true := by
    have hb := (decode_pair_fields hz).2
    rw [decode_list_nat] at hb
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [blocks_decode_sound hbs, StreamScan.marks_frames, List.flatten_replicate_singleton,
      List.length_map]
  rw [totalBits, hm]
  by_cases he : z = bitEncode (t, B)
  · rw [he, ← enc, SSVerify.ssCheck_encode, Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]
    simp
  · have hn : SSVerify.decodeSS z = none := by
      cases h : SSVerify.decodeSS z with
      | none => rfl
      | some p =>
        obtain ⟨l, a⟩ := p
        have eq := SSVerify.decodeSS_eq_some.mp h
        rw [enc] at eq
        rw [← eq, bitDecode_bitEncode, Option.some.injEq] at hz
        exact (he (eq.symm.trans (congrArg bitEncode hz))).elim
    simp [SSVerify.ssCheck, hn, he]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MinimumWienerConnectorInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && raw q.1 q.2 && totalBits (third (third (third q.2)))

private theorem verify_iff {x w : Bits} {i : MinimumWienerConnectorInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ check i c = true ∧
      third (third (third w)) = bitEncode c.2.2.2.2.2.2 ∧
      c.2.2.2.2.2.2.2.sum = c.2.2.2.2.2.2.1 := by
  have hz : bitDecode (third (third (third w))) = some c.2.2.2.2.2.2 := by
    have h₁ := (decode_pair_fields hw).2
    have h₂ := (decode_pair_fields h₁).2
    have h₃ := (decode_pair_fields h₂).2
    have h₄ := (decode_pair_fields h₃).2
    have h₅ := (decode_pair_fields h₄).2
    exact (decode_pair_fields h₅).2
  simp only [verify, hx, hw, raw_eq hx hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    totalBits_iff hz]

/-! ### Polynomial time -/

private theorem polyTable {E L R : Bits → Bits} (he : IsPolyTime E) (hl : IsPolyTime L)
    (hr : IsPolyTime R) : IsPolyTime fun s => tableBits (E s) (L s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have S : IsPolyTime second := A.comp F
  have D : IsPolyTime third := A.comp A
  have hEdge : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A)))
      (combine Bool.and (polyNatEq (A.comp F) (F.comp A)) (polyNatEq (A.comp A) (F.comp F)))
  have J := F.comp A
  have hLower : IsPolyTime fun s => lowerBits (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (J.comp F) (A.comp F))
      (polyNatLt (A.comp D) (J.comp D)))
      (combine Bool.and (polyNotB (polyNatEq (J.comp S) (A.comp S)))
        (polyAnyF hEdge (polyPack (J.comp S) (A.comp S)) (F.comp F)))
  have hEq : IsPolyTime fun s => eqBits (firstFrame s) (afterFrame s) := polyNatEq F A
  have hValid : IsPolyTime fun s => validBits (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hEq (A.comp S) (F.comp S))
      (combine Bool.or (polyNatEq (A.comp F) (A.comp S))
        (polyAnyF hLower (polyPack (F.comp F) A) (F.comp D)))
  have hCover : IsPolyTime fun s => coversBits (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp S) J)
  have hCol : IsPolyTime fun s => colBits (firstFrame s) (afterFrame s) :=
    polyAnyF hCover (polyPack J A) (F.comp F)
  have hRow : IsPolyTime fun s => rowBits (firstFrame s) (afterFrame s) :=
    polyAllF hCol (polyPack (F.comp F) A) J
  exact combine Bool.and (polyAllF hValid (polyPack he (polyPack hl hr)) hr)
    (polyAllF hRow (polyPack hr hl) hl)

private theorem polyFields {N E Q K C V P L A R T B : Bits → Bits}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hq : IsPolyTime Q) (hk : IsPolyTime K)
    (hc : IsPolyTime C) (hv : IsPolyTime V) (hp : IsPolyTime P) (hl : IsPolyTime L)
    (ha : IsPolyTime A) (hr : IsPolyTime R) (ht : IsPolyTime T) (hb : IsPolyTime B) :
    IsPolyTime fun s => fields (N s) (E s) (Q s) (K s) (C s) (V s) (P s) (L s)
      (A s) (R s) (T s) (B s) := by
  have F := polyFirstFrame
  have U := polyAfterFrame
  have S : IsPolyTime second := U.comp F
  have D : IsPolyTime third := U.comp U
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hgc := (StreamScan.polyPair (StreamScan.polyAppend
    (StreamScan.polyAppend (hn.comp StreamScan.polyDelimit) (he.comp StreamScan.polyDelimit)) hn)
    hc).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hlt : IsPolyTime fun s => natLtRaw (firstFrame s) (second s) (third s) := polyNatLt S D
  have asc {X : Bits → Bits} (h : IsPolyTime X) : IsPolyTime fun s => ascBits (N s) (X s) :=
    polyAll2 hlt hnil h (StreamScan.polyAppend (h.comp U) (hn.comp StreamScan.polyDelimit))
  have hEq : IsPolyTime fun s => eqBits (firstFrame s) (afterFrame s) := polyNatEq F U
  have sub {X Y : Bits → Bits} (h : IsPolyTime X) (h' : IsPolyTime Y) :
      IsPolyTime fun s => subBits (X s) (Y s) :=
    polyAllF (P := fun c a => anyF eqBits a c) (polyAnyF hEq U F) h' h
  have hCharge : IsPolyTime fun s => chargeBits (firstFrame s) (second s) (third s) := by
    simpa only [chargeBits, eqBits, Function.comp_apply, decide_eq_true_eq] using
      polyIteB (polyNatLt (S.comp F) (S.comp S)) (polyNatEq (S.comp D) D) (D.comp polyIsEmpty)
  have hLen := polyAll2 (P := fun _ _ _ => true) (hnil.comp polyIsEmpty) hnil hp hq
  have h₁ := combine Bool.and (combine Bool.and hgc (asc hv)) (polyFrameCountEq hn hv)
  have h₂ := combine Bool.and (combine Bool.and (combine Bool.and h₁
    (combine Bool.or (hp.comp polyIsEmpty) (asc hp))) hLen) (sub hp hq)
  have h₃ := combine Bool.and (combine Bool.and h₂ (asc hl)) (sub hq hl)
  have h₄ := combine Bool.and (combine Bool.and h₃ (polyTable he hv ha)) (polyTable he hl hr)
  exact combine Bool.and (combine Bool.and (combine Bool.and h₄ (polyAll2 hCharge hnil hr hb))
    (polyNotB (polyNatLt hk ht))) (polyNotB (hk.comp polyIsEmpty))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have X := polyFirstFrame.comp hu
  have W := polyAfterFrame.comp hu
  have F := polyFirstFrame
  have U := polyAfterFrame
  have S : IsPolyTime second := U.comp F
  have D : IsPolyTime third := U.comp U
  have Z := ((W.comp D).comp D).comp D
  have hraw := polyFields (X.comp F) (X.comp S) ((X.comp D).comp F) ((X.comp D).comp U)
    (W.comp F) (W.comp S) ((W.comp D).comp F) ((W.comp D).comp S)
    (((W.comp D).comp D).comp F) (((W.comp D).comp D).comp S) (Z.comp F) (Z.comp U)
  have hsum : IsPolyTime fun s => totalBits (third (third (third
      (StreamScan.unframeBits (afterFrame s))))) :=
    (StreamScan.polyPair Z ((Z.comp U).comp (StreamScan.polyBlocks _ _ _))).comp
      isPolyTime_ssCheck
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have p := polyDecodable_prod n n
  have e := polyDecodable_list p
  have r := polyDecodable_list (polyDecodable_prod n p)
  have hi : PolyDecodable MinimumWienerConnectorInstance :=
    polyDecodable_prod n (polyDecodable_prod e (polyDecodable_prod l n))
  have hc : PolyDecodable Cert := polyDecodable_prod e (polyDecodable_prod l (polyDecodable_prod l
    (polyDecodable_prod l (polyDecodable_prod r (polyDecodable_prod r (polyDecodable_prod n l))))))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ X) (hc _ W)) hraw) hsum
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, raw]

/-- **MINIMUM WIENER CONNECTOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumWienerConnector_mem_NP :
    minimumWienerConnectorDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.C 2 * Polynomial.X + 1 + 1) ^ 3,
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumWienerConnectorInstance) x with
  | none => simp [minimumWienerConnectorDec, hx, verify]
  | some i =>
    obtain ⟨n, E, Q, K⟩ := i
    simp only [minimumWienerConnectorDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, ht, hlen⟩ := complete hx hw hf
      refine ⟨bitEncode c, by simpa using hlen, (verify_iff hx (bitDecode_bitEncode c)).mpr
        ⟨hc, ?_, ht⟩⟩
      have snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
          afterFrame (bitEncode (a, b)) = bitEncode b := afterFrame_delimit _ _
      obtain ⟨C, V, P, L, A, R, t, B⟩ := c
      simp only [third, snd]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨hc, -, ht⟩ := (verify_iff hx hw).mp hv
        exact sound hc ht

end MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector
