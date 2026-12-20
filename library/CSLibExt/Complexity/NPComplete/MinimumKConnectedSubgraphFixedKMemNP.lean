/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# MINIMUM K-CONNECTED SUBGRAPH belongs to NP for fixed K ≥ 2

A certificate supplies a GRAPH COLORING witness with `n` colours to validate the input edges,
a list of selected edges, a strictly increasing enumeration of the vertices and a pool of
rooted distance tables. For every list of fewer than `K` deleted vertices the verifier looks
for a table in the pool covering the survivors, with a strictly descending edge from each
nonroot record. Repeated deletions do no harm. The verifier runs nested loops over the supplied
lists, never over a binary input number. The nesting depth depends only on `K`.

For completeness, connectivity with no deletions bounds `n` by the edge budget plus one.
This makes it affordable to supply one table for every deletion list. The remaining checks
operate directly on frames, allowing noncanonical encodings of the input numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le)
open MinimumKConnectedSubgraph (WellFormed MinimumKConnectedSubgraphFeasible)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-- Lists of ordered pairs of natural numbers used for input edges and selected edges. -/
public abbrev Pairs := List (ℕ × ℕ)
private abbrev Table := ℕ × Pairs
private abbrev Cert := Pairs × Pairs × List ℕ × List Table

/-! ### Edge lists and spanning subgraphs -/

private theorem edge_bound (n : ℕ) (T : Pairs) : (edgeGraph n T).edgeSet.ncard ≤ T.length := by
  let U := T.toFinset.image fun e => s(e.1, e.2)
  have hu : U.card ≤ T.length := Finset.card_image_le.trans T.toFinset_card_le
  rw [← Set.ncard_coe_finset] at hu
  refine le_trans (Set.ncard_le_ncard_of_injOn (Sym2.map Fin.val) ?_
    (Sym2.map.injective Fin.val_injective).injOn) hu
  rintro ⟨u, v⟩ h
  change (edgeGraph n T).Adj u v at h
  rw [edgeGraph, SimpleGraph.fromRel_adj] at h
  apply Finset.mem_image.mpr
  rcases h.2 with h | h
  · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
  · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

/-- Choose one input orientation per edge. The resulting graph need only contain `H`. -/
private theorem select_edges {n : ℕ} {E : Pairs} {H : SimpleGraph (Fin n)}
    (h : H ≤ edgeGraph n E) :
    ∃ T : Pairs, T ⊆ E ∧ T.length = H.edgeSet.ncard ∧ H ≤ edgeGraph n T := by
  classical
  have pick : ∀ e : H.edgeSet, ∃ p ∈ E, s(p.1, p.2) = Sym2.map Fin.val e.val := by
    rintro ⟨⟨u, v⟩, he⟩
    have ha := h (show H.Adj u v from he)
    rw [edgeGraph, SimpleGraph.fromRel_adj] at ha
    rcases ha.2 with hp | hp
    · exact ⟨_, hp, rfl⟩
    · exact ⟨_, hp, Sym2.eq_swap⟩
  choose f hf hsym using pick
  let T := (Finset.univ : Finset H.edgeSet).toList.map f
  refine ⟨T, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    exact hf e
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  · intro u v huv
    let e : H.edgeSet := ⟨s(u, v), huv⟩
    have hm : f e ∈ T := List.mem_map.mpr ⟨e, by simp, rfl⟩
    have he : s((f e).1, (f e).2) = s(u.val, v.val) := hsym e
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨huv.ne, ?_⟩
    rcases Sym2.eq_iff.mp he with h | h
    · exact Or.inl ((show f e = (u.val, v.val) from Prod.ext h.1 h.2) ▸ hm)
    · exact Or.inr ((show f e = (v.val, u.val) from Prod.ext h.1 h.2) ▸ hm)

/-! ### One distance table after deletions -/

private def Valid (n : ℕ) (T : Pairs) (L D : List ℕ) (t : Table) : Prop :=
  t.1 < n ∧ t.1 ∉ D ∧
  (∀ v ∈ L, v ∈ D ∨ ∃ p ∈ t.2, p.1 = v) ∧
  ∀ p ∈ t.2, p.1 < n ∧ p.1 ∉ D ∧ (p.1 = t.1 ∨ ∃ q ∈ t.2, q.2 < p.2 ∧
    ((p.1, q.1) ∈ T ∨ (q.1, p.1) ∈ T))

private theorem valid_connected {n : ℕ} {T : Pairs} {L D : List ℕ} {t : Table}
    {S : Finset (Fin n)} (hD : ∀ v : Fin n, v ∈ S ↔ v.val ∈ D)
    (hL : ∀ v : Fin n, v.val ∈ L) (hne : ∀ e ∈ T, e.1 ≠ e.2) (h : Valid n T L D t) :
    ((edgeGraph n T).induce (S : Set (Fin n))ᶜ).Connected := by
  let U := (S : Set (Fin n))ᶜ
  let G := (edgeGraph n T).induce U
  obtain ⟨hr, hrD, hcov, hstep⟩ := h
  let r : U := ⟨⟨t.1, hr⟩, fun h => hrD ((hD _).mp h)⟩
  have reach : ∀ d, ∀ p ∈ t.2, p.2 = d → ∀ v : U, p.1 = v.val.val → G.Reachable r v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hp hd v hv
      rcases (hstep p hp).2.2 with hroot | ⟨q, hq, hlt, he⟩
      · have : v = r := Subtype.ext (Fin.ext (hv.symm.trans hroot))
        rw [this]
      obtain ⟨hqv, hqD, -⟩ := hstep q hq
      let w : U := ⟨⟨q.1, hqv⟩, fun h => hqD ((hD _).mp h)⟩
      have ha : G.Adj v w := by
        rw [SimpleGraph.induce_adj, edgeGraph, SimpleGraph.fromRel_adj]
        have hn : p.1 ≠ q.1 := he.elim (fun a => hne _ a) (fun a => (hne _ a).symm)
        refine ⟨fun h => hn (hv.trans (congrArg Fin.val h)), ?_⟩
        change (v.val.val, q.1) ∈ T ∨ (q.1, v.val.val) ∈ T
        rwa [← hv]
      exact (ih q.2 (hlt.trans_eq hd) q hq rfl w rfl).trans ha.symm.reachable
  have allReach : ∀ v : U, G.Reachable r v := by
    intro v
    rcases hcov _ (hL v.val) with h | ⟨p, hp, hv⟩
    · exact (v.property ((hD _).mpr h)).elim
    · exact reach _ p hp rfl v hv
  have : Nonempty U := ⟨r⟩
  exact ⟨fun u v => (allReach u).symm.trans (allReach v)⟩

private theorem table_exists {n : ℕ} {T : Pairs} {D : List ℕ} {S : Finset (Fin n)}
    (hD : ∀ v : Fin n, v ∈ S ↔ v.val ∈ D)
    (hc : ((edgeGraph n T).induce (S : Set (Fin n))ᶜ).Connected) :
    ∃ t : Table, Valid n T (List.range n) D t ∧ (bitEncode t).length ≤ 12 * (n + 1) ^ 2 := by
  classical
  let U := (S : Set (Fin n))ᶜ
  let G := (edgeGraph n T).induce U
  obtain ⟨r⟩ := hc.nonempty
  let f : U → ℕ × ℕ := fun v => (v.val.val, G.dist r v)
  let R := (Finset.univ : Finset U).toList.map f
  have mem (v : U) : f v ∈ R := List.mem_map.mpr ⟨v, by simp, rfl⟩
  have live (v : U) : v.val.val ∉ D := fun h => v.property ((hD _).mpr h)
  have hcard : Fintype.card U ≤ n := by
    simpa using Fintype.card_le_of_injective (fun v : U => v.val) Subtype.val_injective
  refine ⟨(r.val.val, R), ⟨r.val.isLt, live r, ?_, ?_⟩, ?_⟩
  · intro v hv
    by_cases hd : v ∈ D
    · exact Or.inl hd
    let w : U := ⟨⟨v, List.mem_range.mp hv⟩, fun h => hd ((hD _).mp h)⟩
    exact Or.inr ⟨f w, mem w, rfl⟩
  · intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    refine ⟨v.val.isLt, live v, ?_⟩
    by_cases hv : v = r
    · exact Or.inl (by rw [hv])
    obtain ⟨w, ha, he⟩ := SimpleGraph.exists_parent hc hv
    rw [SimpleGraph.induce_adj, edgeGraph, SimpleGraph.fromRel_adj] at ha
    exact Or.inr ⟨f w, mem w, (Nat.lt_succ_self _).trans_eq he, ha.2⟩
  · have hb := GraphColoring.Verification.witness_length_le R n (by
      intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist r v
      exact ⟨v.val.isLt, he.symm.trans_lt (hp.length_lt.trans_le hcard)⟩)
    have hl : R.length ≤ n := by simpa [R] using hcard
    have hs : r.val.val.size ≤ n := Nat.size_le.mpr (r.val.isLt.trans Nat.lt_two_pow_self)
    change (delimit (bitEncode r.val.val) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith

/-! ### Enumerating deletions only to fixed depth -/

private def trials (L : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, D => [D]
  | k + 1, D => D :: L.flatMap fun v => trials L k (v :: D)

private theorem trials_length (L : List ℕ) (k : ℕ) (D : List ℕ) :
    (trials L k D).length ≤ (L.length + 1) ^ k := by
  induction k generalizing D with
  | zero => simp [trials]
  | succ k ih =>
    rw [trials, List.length_cons, List.length_flatMap, pow_succ]
    have h : ∀ l : List ℕ, (l.map fun v => (trials L k (v :: D)).length).sum ≤
        l.length * (L.length + 1) ^ k := by
      intro l
      induction l with
      | nil => simp
      | cons a l hl =>
        rw [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul, add_comm]
        exact Nat.add_le_add hl (ih _)
    have hp : 1 ≤ (L.length + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [mul_add, mul_one, mul_comm _ L.length]
    exact Nat.add_le_add (h L) hp

private theorem trials_short {L D W : List ℕ} {k : ℕ} (h : W ∈ trials L k D) :
    W.length ≤ D.length + k := by
  induction k generalizing D with
  | zero =>
    rw [trials, List.mem_singleton] at h
    simp [h]
  | succ k ih =>
    rw [trials, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨v, -, hv⟩
    · omega
    · have := ih hv
      rw [List.length_cons] at this
      omega

private theorem trials_cover {L W : List ℕ} (hw : W ⊆ L) {k : ℕ} (hk : W.length ≤ k)
    (D : List ℕ) : W ++ D ∈ trials L k D := by
  induction W using List.reverseRecOn generalizing k D with
  | nil => cases k <;> simp [trials]
  | append_singleton w v ih =>
    simp only [List.length_append, List.length_singleton] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [trials, List.mem_cons, List.mem_flatMap, List.append_assoc, List.singleton_append]
      exact Or.inr ⟨v, hw (by simp), ih (fun _ h => hw (List.mem_append_left _ h)) (by omega) _⟩

private def Check (K : ℕ) (i : MinimumKConnectedSubgraphFixedKInstance) (c : Cert) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 = true ∧
  K ≤ i.1 ∧ 0 < i.2.2 ∧ i.2.2 < i.2.1.length + 1 ∧ c.2.1.length ≤ i.2.2 ∧
  (∀ e ∈ c.2.1, e ∈ i.2.1) ∧ c.2.2.1.length = i.1 ∧ ascending id c.2.2.1 i.1 = true ∧
  ∀ D ∈ trials c.2.2.1 (K - 1) [], ∃ t ∈ c.2.2.2, Valid i.1 c.2.1 c.2.2.1 D t

private theorem sound {K : ℕ} (hK : 2 ≤ K) {i : MinimumKConnectedSubgraphFixedKInstance}
    {c : Cert} (h : Check K i c) :
    WellFormed (withK K i) ∧ MinimumKConnectedSubgraphFeasible (withK K i) := by
  obtain ⟨n, E, B⟩ := i
  obtain ⟨C, T, L, R⟩ := c
  simp only [Check] at h
  obtain ⟨hgc, hKn, hB, hBE, hT, hs, hl, ha, hall⟩ := h
  have hw := (GraphColoring.Verification.sound hgc).1
  have ha' : L.Pairwise (· < ·) ∧ ∀ v ∈ L, v < n := by simpa using (ascending_iff.mp ha).2
  have hL (v : Fin n) : v.val ∈ L := mem_of_pairwise ha'.1 ha'.2 hl v.isLt
  simp only [WellFormed, MinimumKConnectedSubgraphFeasible, MinimumKConnectedSubgraph.Graph, withK]
  refine ⟨⟨hw, by omega, hKn, hB,
    Nat.lt_succ_iff.mp hBE⟩, edgeGraph n T, ?_, (edge_bound n T).trans hT, ?_⟩
  · change edgeGraph n T ≤ edgeGraph n E
    intro u v huv
    rw [edgeGraph, SimpleGraph.fromRel_adj] at huv ⊢
    exact ⟨huv.1, huv.2.imp (hs _) (hs _)⟩
  · intro S hS
    change S.card < K at hS
    let D := S.toList.map Fin.val
    have hd : D ⊆ L := by
      intro v hv
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      exact hL w
    have hm : D ∈ trials L (K - 1) [] := by
      simpa using trials_cover hd (k := K - 1) (by simp [D]; omega) []
    obtain ⟨t, -, ht⟩ := hall D hm
    apply valid_connected _ hL (fun e he => (hw.2 e (hs e he)).2.2.1) ht
    intro v
    simp [D, Fin.val_inj]

private theorem pool_exists {n K : ℕ} {T : Pairs}
    (hK : 2 ≤ K) (hc : ∀ S : Finset (Fin n), S.card < K →
      ((edgeGraph n T).induce (S : Set (Fin n))ᶜ).Connected) :
    ∃ R : List Table, (∀ D ∈ trials (List.range n) (K - 1) [],
      ∃ t ∈ R, Valid n T (List.range n) D t) ∧
      (bitEncode R).length ≤ (n + 1) ^ (K - 1) * (2 * (12 * (n + 1) ^ 2) + 1) := by
  classical
  let W := trials (List.range n) (K - 1) []
  have row (D : {D // D ∈ W}) : ∃ t : Table, Valid n T (List.range n) D.val t ∧
      (bitEncode t).length ≤ 12 * (n + 1) ^ 2 := by
    let S := Finset.univ.filter fun v : Fin n => v.val ∈ D.val
    have hD : ∀ v : Fin n, v ∈ S ↔ v.val ∈ D.val := by simp [S]
    have hs : S.card ≤ D.val.toFinset.card := by
      rw [← Finset.card_map Fin.valEmbedding]
      apply Finset.card_le_card
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr ((hD v).mp hv)
    have hl := trials_short D.property
    simp only [List.length_nil] at hl
    have := hs.trans D.val.toFinset_card_le
    exact table_exists hD (hc S (by omega))
  choose f hf hb using row
  refine ⟨W.attach.map f, ?_, ?_⟩
  · intro D hD
    exact ⟨_, List.mem_map.mpr ⟨⟨D, hD⟩, List.mem_attach _ _, rfl⟩, hf ⟨D, hD⟩⟩
  · refine (length_encode_list_le _ (B := 12 * (n + 1) ^ 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro t ht
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp ht
      exact hb d
    · simpa [W] using trials_length (List.range n) (K - 1) []

private theorem complete {K : ℕ} (hK : 2 ≤ K) {x : List Bool} {n B : ℕ} {E : Pairs}
    (hx : bitDecode x = some ((n, E, B) : MinimumKConnectedSubgraphFixedKInstance))
    (hw : WellFormed (withK K (n, E, B)))
    (hf : MinimumKConnectedSubgraphFeasible (withK K (n, E, B))) :
    ∃ c : Cert, Check K (n, E, B) c ∧ (bitEncode c).length ≤
      100 * (x.length + 2) ^ 2 +
        (x.length + 2) ^ (K - 1) * (2 * (12 * (x.length + 2) ^ 2) + 1) := by
  classical
  simp only [WellFormed, MinimumKConnectedSubgraphFeasible, MinimumKConnectedSubgraph.Graph,
    withK] at hw hf
  obtain ⟨hg, -, hKn, hB, hBE⟩ := hw
  change ∃ H : SimpleGraph (Fin n), H ≤ edgeGraph n E ∧ H.edgeSet.ncard ≤ B ∧
    ∀ S : Finset (Fin n), S.card < K → (H.induce (S : Set (Fin n))ᶜ).Connected at hf
  obtain ⟨H, hsub, hsize, hc⟩ := hf
  obtain ⟨T, ht, hl, hle⟩ := select_edges (E := E) hsub
  have hconn : H.Connected := by
    apply H.induceUnivIso.connected_iff.mp
    have he := hc ∅ (by simp; omega)
    rw [Finset.coe_empty, Set.compl_empty] at he
    exact he
  have hn := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hn
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hC, hCl, hCb⟩ := GraphColoring.Verification.complete hg hcol
  obtain ⟨R, hR, hRb⟩ := pool_exists (T := T) hK fun S hS =>
    (hc S hS).mono (fun _ _ ha => hle ha)
  refine ⟨(C, T, List.range n, R), ⟨hC, hKn, hB, Nat.lt_succ_of_le hBE,
    hl.le.trans hsize, fun _ h => ht h, List.length_range, ?_, hR⟩, ?_⟩
  · apply ascending_iff.mpr
    exact ⟨by simp; omega, by simpa using (List.pairwise_lt_range (n := n)),
      fun _ h => List.mem_range.mp h⟩
  · have he : E.length ≤ x.length := decoded_middle_list_length_le hx
    have hn' : n + 1 ≤ x.length + 2 := by omega
    have bC := GraphColoring.Verification.witness_length_le C (2 * E.length) hCb
    rw [hCl] at bC
    have bT := GraphColoring.Verification.witness_length_le T n fun e h =>
      ⟨(hg.2 e (ht h)).1, (hg.2 e (ht h)).2.1⟩
    have bL := bounded_nat_list_encode_length_le (List.range n) n List.length_range.le
      fun _ h => List.mem_range.mp h
    have ht' : T.length ≤ x.length := by omega
    have h₁ : E.length * (6 * (2 * E.length) + 3) ≤ 15 * (x.length + 2) ^ 2 := by nlinarith
    have h₂ : T.length * (6 * n + 3) ≤ 9 * (x.length + 2) ^ 2 := by nlinarith
    have h₃ : n * (2 * n + 1) ≤ 3 * (x.length + 2) ^ 2 := by nlinarith
    have h₄ : (bitEncode R).length ≤
        (x.length + 2) ^ (K - 1) * (2 * (12 * (x.length + 2) ^ 2) + 1) := by
      apply hRb.trans
      gcongr
    change (delimit (bitEncode C) ++ (delimit (bitEncode T) ++
      (delimit (bitEncode (List.range n)) ++ bitEncode R))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

/-! ### Compiling bounded predicates to checks on raw frames

`Field` and `Test` carry polynomial-time implementations that must work on *every* encoding
of the input value. In particular, the variable bound by a list quantifier is the frame as
read, not a re-encoding. The final verifier separately checks that its inputs decode.
-/

/-- A bit string represented by a list of Booleans. -/
public abbrev Bits := List Bool

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

/-- For types with bit-string encodings, `Field f` means that a polynomial-time function on
bit strings maps every string decoding to `a` to a string decoding to `f a`. -/
public def Field (f : A → B) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s a, bitDecode s = some a → bitDecode (F s) = some (f a)

/-- For a type with a bit-string encoding, `Test p` means that a polynomial-time Boolean test
on bit strings accepts each string decoding to `a` exactly when `p a` holds. Its behaviour on
undecodable strings is unrestricted. -/
public def Test (p : A → Prop) : Prop :=
  ∃ P : Bits → Bool, IsPolyTime P ∧ ∀ s a, bitDecode s = some a → (P s = true ↔ p a)

private theorem rawId : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

/-- The identity on any type with a bit-string encoding is a field. -/
public theorem fieldId : Field (fun a : A => a) := ⟨_, rawId, fun _ _ h => h⟩

/-- For types with bit-string encodings and any fixed output `b`, the function with constant
value `b` is a field. -/
public theorem fieldConst (b : B) : Field (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

/-- The first projection of a pair-valued field is a field. -/
public theorem Field.fst {f : A → B × C} (h : Field f) : Field fun a => (f a).1 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, hF.comp polyFirstFrame, fun s a ha => (decode_pair_fields (hf s a ha)).1⟩

/-- The second projection of a pair-valued field is a field. -/
public theorem Field.snd {f : A → B × C} (h : Field f) : Field fun a => (f a).2 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, hF.comp polyAfterFrame, fun s a ha => (decode_pair_fields (hf s a ha)).2⟩

private theorem Field.lift {f : A → B} (h : Field f) : Field fun a : A × C => f a.1 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, polyFirstFrame.comp hF, fun _ _ ha => hf _ _ (decode_pair_fields ha).1⟩

public theorem rawPair {s t : Bits} {a : A} {b : B} (ha : bitDecode s = some a)
    (hb : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, ha, hb]

public theorem Field.pair {f : A → B} {g : A → C} (h : Field f) (k : Field g) :
    Field fun a => (f a, g a) := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyPack hF hG, fun _ _ ha => rawPair (hf _ _ ha) (hg _ _ ha)⟩

private theorem Field.cons {f : A → B} {g : A → List B} (h : Field f) (k : Field g) :
    Field fun a => f a :: g a := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  refine ⟨_, polyPack hF hG, fun s a ha => ?_⟩
  simp [decode_list_delimit, hf s a ha, hg s a ha]

variable {p q : A → Prop}

/-- If two predicates on the same encoded type have polynomial-time tests on successful
decodes, so does their conjunction. -/
public theorem Test.and (h : Test p) (k : Test q) : Test fun a => p a ∧ q a := by
  obtain ⟨P, hP, hp⟩ := h
  obtain ⟨Q, hQ, hq⟩ := k
  exact ⟨_, combine Bool.and hP hQ, fun s a ha => by simp [hp s a ha, hq s a ha]⟩

/-- If two predicates on the same encoded type have polynomial-time tests on successful
decodes, so does their disjunction. -/
public theorem Test.or (h : Test p) (k : Test q) : Test fun a => p a ∨ q a := by
  obtain ⟨P, hP, hp⟩ := h
  obtain ⟨Q, hQ, hq⟩ := k
  exact ⟨_, combine Bool.or hP hQ, fun s a ha => by simp [hp s a ha, hq s a ha]⟩

/-- If a predicate has a polynomial-time test on successful decodes, so does its negation. -/
public theorem Test.not (h : Test p) : Test fun a => ¬p a := by
  obtain ⟨P, hP, hp⟩ := h
  exact ⟨_, polyNotB hP, fun s a ha => by simp [← hp s a ha]⟩

/-- Given a list-valued field `f` and a polynomial-time test for `r` on decoded pairs,
there is a polynomial-time test on decoded inputs `a` for `r (a, b)` holding for every `b` in
`f a`. -/
public theorem Field.all {f : A → List B} (h : Field f) {r : A × B → Prop} (k : Test r) :
    Test fun a => ∀ b ∈ f a, r (a, b) := by
  classical
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨P, hP, hp⟩ := k
  refine ⟨_, polyAllF (P := fun s t => P (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hP) rawId hF, fun s a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (r (a, b))) (hf s a ha) (fun t b hb =>
    Bool.eq_iff_iff.mpr ((hp _ _ (rawPair ha hb)).trans (by simp)))]
  simp

public theorem Field.any {f : A → List B} (h : Field f) {r : A × B → Prop} (k : Test r) :
    Test fun a => ∃ b ∈ f a, r (a, b) := by
  classical
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨P, hP, hp⟩ := k
  refine ⟨_, polyAnyF (P := fun s t => P (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hP) rawId hF, fun s a ha => ?_⟩
  rw [anyF_decode (Q := fun b => decide (r (a, b))) (hf s a ha) (fun t b hb =>
    Bool.eq_iff_iff.mpr ((hp _ _ (rawPair ha hb)).trans (by simp)))]
  simp

variable {m n : A → ℕ}

/-- Equality of two natural-number fields can be tested in polynomial time on decoded inputs. -/
public theorem Field.eq (h : Field m) (k : Field n) : Test fun a => m a = n a := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyNatEq hF hG, fun s a ha => by
    simp [Option.some.inj (hf s a ha), Option.some.inj (hg s a ha)]⟩

/-- For two natural-number fields, whether the first is strictly less than the second can be
tested in polynomial time on decoded inputs. -/
public theorem Field.lt (h : Field m) (k : Field n) : Test fun a => m a < n a := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyNatLt hF hG, fun s a ha => by
    simp [Option.some.inj (hf s a ha), Option.some.inj (hg s a ha)]⟩

public theorem Field.le (h : Field m) (k : Field n) : Test fun a => m a ≤ n a := by
  simpa only [not_lt] using (k.lt h).not

private theorem Field.mem {l : A → List ℕ} (h : Field m) (k : Field l) :
    Test fun a => m a ∈ l a := by
  simpa only [exists_eq_right] using k.any (fieldId.snd.eq h.lift)

/-- For two natural-number fields and a field of lists of ordered pairs of natural numbers,
membership of the ordered pair of field values in the list can be tested in polynomial time on
decoded inputs. -/
public theorem Field.edge {l : A → Pairs} (h : Field m) (k : Field n) (hl : Field l) :
    Test fun a => (m a, n a) ∈ l a := by
  have hh := hl.any ((fieldId.snd.fst.eq h.lift).and (fieldId.snd.snd.eq k.lift))
  have he (e : ℕ × ℕ) (x y : ℕ) : (e.1 = x ∧ e.2 = y) ↔ e = (x, y) := by
    rw [Prod.ext_iff]
  simpa only [he, exists_eq_right] using hh

/-- Given a list-valued field and a natural-number field, equality of the list length and
the number can be tested in polynomial time on decoded inputs. -/
public theorem Field.count {l : A → List B} (h : Field l) (k : Field n) :
    Test fun a => (l a).length = n a := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyFrameCountEq hG hF, fun s a ha => by
    simp [frameCountEq_decode (hf s a ha), Option.some.inj (hg s a ha)]⟩

private theorem Field.shorter {l : A → List B} (h : Field n) (k : Field l) :
    Test fun a => n a < (l a).length := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := k
  exact ⟨_, polyFrameLt hF hG, fun s a ha => by
    simp [frameLt_decode (hg s a ha), Option.some.inj (hf s a ha)]⟩

private theorem Field.graph {e c : A → Pairs} (hn : Field n) (he : Field e) (hc : Field c) :
    Test fun a => GraphColoring.Verification.ok (n a) (n a) (e a) (c a) = true := by
  obtain ⟨F, hF, hf⟩ := hn.pair (he.pair hn)
  obtain ⟨G, hG, hg⟩ := hc
  refine ⟨_, (StreamScan.polyPair hF hG).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun s a ha => ?_⟩
  simp [Function.comp_apply, GraphColoring.Verification.gcCheck, hf s a ha, hg s a ha]

/-- Compare adjacent frames, with `n` as the upper sentinel. -/
private theorem Field.asc {l : A → List ℕ} (hl : Field l) (hn : Field n) :
    Test fun a => ascending id (l a) (n a) = true := by
  obtain ⟨L, hL, hl⟩ := hl
  obtain ⟨N, hN, hn⟩ := hn
  let cmp := fun (_ u v : Bits) => decide (decodeNat u < decodeNat v)
  have hcmp : IsPolyTime fun s => cmp (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  refine ⟨_, polyAll2 hcmp (polyConst []) hL (StreamScan.polyAppend (hL.comp polyAfterFrame)
    (hN.comp StreamScan.polyDelimit)), fun s a ha => ?_⟩
  have decode (bs : List Bits) : bitDecode (α := List ℕ) (bs.map delimit).flatten =
      some (bs.map decodeNat) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons, List.flatten_cons, decode_list_delimit, ih]
      rfl
  have hs := hl s a ha
  obtain ⟨bs, hb, -⟩ := Option.bind_eq_some_iff.mp hs
  have hraw := blocks_decode_sound hb
  have hval : l a = bs.map decodeNat := Option.some.inj (hs.symm.trans (hraw ▸ decode bs))
  have hnext : bitDecode (α := List ℕ) (afterFrame (L s) ++ delimit (N s)) =
      some ((l a).tail ++ [n a]) := by
    rw [hraw, hval, ← Option.some.inj (hn s a ha)]
    cases bs with
    | nil => simpa using decode [N s]
    | cons b bs => simpa [afterFrame_delimit] using decode (bs ++ [N s])
  simp only [Function.comp_apply]
  rw [all2_decode (P := cmp) (Q := fun x y : ℕ => decide (x < y)) hs hnext
    (fun _ _ _ _ hu hv => by simp [cmp, Option.some.inj hu, Option.some.inj hv])]
  rfl

private theorem testValid {T : A → Pairs} {L D : A → List ℕ} {t : A → Table}
    (hn : Field n) (ht : Field T) (hl : Field L) (hd : Field D) (hr : Field t) :
    Test fun a => Valid (n a) (T a) (L a) (D a) (t a) := by
  have cov := hl.all ((fieldId.snd.mem hd.lift).or
    (hr.snd.lift.any (fieldId.snd.fst.eq fieldId.fst.snd)))
  have p := (fieldId (A := A × (ℕ × ℕ))).snd
  have q := (fieldId (A := (A × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  have adj := (p.fst.lift.edge q.fst ht.lift.lift).or (q.fst.edge p.fst.lift ht.lift.lift)
  have parent := hr.snd.lift.any ((q.snd.lt p.snd.lift).and adj)
  have step := hr.snd.all ((p.fst.lt hn.lift).and ((p.fst.mem hd.lift).not.and
    ((p.fst.eq hr.fst.lift).or parent)))
  exact (hr.fst.lt hn).and ((hr.fst.mem hd).not.and (cov.and step))

end

/-- The induction is on the fixed depth, not on any field read from the input. -/
private theorem testTrials (k : ℕ) {A : Type} [BitstringEncoding A] {n : A → ℕ}
    {T : A → Pairs} {L D : A → List ℕ} {R : A → List Table}
    (hn : Field n) (ht : Field T) (hl : Field L) (hd : Field D) (hr : Field R) :
    Test fun a => ∀ W ∈ trials (L a) k (D a), ∃ t ∈ R a, Valid (n a) (T a) (L a) W t := by
  induction k generalizing A with
  | zero =>
    simpa only [trials, List.mem_singleton, forall_eq] using
      hr.any (testValid hn.lift ht.lift hl.lift hd.lift fieldId.snd)
  | succ k ih =>
    have here := hr.any (testValid hn.lift ht.lift hl.lift hd.lift fieldId.snd)
    have child := hl.all (ih hn.lift ht.lift hl.lift (fieldId.snd.cons hd.lift) hr.lift)
    simpa only [trials, List.forall_mem_cons, List.forall_mem_flatMap] using here.and child

private theorem testCheck (K : ℕ) : Test fun a : MinimumKConnectedSubgraphFixedKInstance × Cert =>
    Check K a.1 a.2 := by
  have x := fieldId (A := MinimumKConnectedSubgraphFixedKInstance × Cert)
  have hn := x.fst.fst
  have he := x.fst.snd.fst
  have hb := x.fst.snd.snd
  have ht := x.snd.snd.fst
  have hl := x.snd.snd.snd.fst
  have hr := x.snd.snd.snd.snd
  have sub := ht.all (fieldId.snd.fst.edge fieldId.snd.snd he.lift)
  have bound := hb.shorter ((fieldConst ((0, 0) : ℕ × ℕ)).cons he)
  have budget := (hb.shorter ht).not
  simp only [not_lt] at budget
  exact (hn.graph he x.snd.fst).and (((fieldConst K).le hn).and (((fieldConst 0).lt hb).and
    (bound.and (budget.and (sub.and ((hl.count hn).and ((hl.asc hn).and
      (testTrials (K - 1) hn ht hl (fieldConst []) hr))))))))

private theorem verifier (K : ℕ) : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check K i c := by
  obtain ⟨P, hP, hp⟩ := testCheck K
  let V := fun q : Bits × Bits => (bitDecode (α := MinimumKConnectedSubgraphFixedKInstance)
    q.1).isSome && (bitDecode (α := Cert) q.2).isSome && P (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have nat := polyDecodable_nat
    have pairs := polyDecodable_list (polyDecodable_prod nat nat)
    have hi : PolyDecodable MinimumKConnectedSubgraphFixedKInstance :=
      polyDecodable_prod nat (polyDecodable_prod pairs nat)
    have hc : PolyDecodable Cert := polyDecodable_prod pairs (polyDecodable_prod pairs
      (polyDecodable_prod (polyDecodable_list nat)
        (polyDecodable_list (polyDecodable_prod nat pairs))))
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hP)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := MinimumKConnectedSubgraphFixedKInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, hp _ _ (rawPair hx hw)]

/-- **MINIMUM K-CONNECTED SUBGRAPH belongs to NP for every fixed `K ≥ 2`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumKConnectedSubgraphFixedK_mem_NP (K : ℕ) (hK : 2 ≤ K) :
    minimumKConnectedSubgraphFixedKDec K ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier K
  let p : Polynomial ℕ := Polynomial.X + 2
  refine ⟨100 * p ^ 2 + p ^ (K - 1) * (2 * (12 * p ^ 2) + 1), V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumKConnectedSubgraphFixedKInstance) x with
  | none => simp [minimumKConnectedSubgraphFixedKDec, hx, hv]
  | some i =>
    obtain ⟨n, E, B⟩ := i
    simp only [minimumKConnectedSubgraphFixedKDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := complete hK hx hw hf
      exact ⟨bitEncode c, by simpa [p] using hb, (hv _ _).mpr
        ⟨_, c, hx, bitDecode_bitEncode c, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i, c, hi, -, hc⟩ := (hv x w).mp h
      rw [hx, Option.some.injEq] at hi
      subst i
      exact sound hK hc

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK
