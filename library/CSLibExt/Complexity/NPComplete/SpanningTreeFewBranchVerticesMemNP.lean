/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.List.FinRange

/-!
# SPANNING TREE WITH AT MOST K BRANCH VERTICES belongs to NP

A certificate lists at most `K` exceptions and one record `(v, d, a, b)` per vertex, in order.
Vertex `v` allows only neighbours `a` and `b`, unless it is an exception. Keep exactly the input
edges that both endpoints allow. Each nonzero vertex must have a kept edge to a record of smaller
depth `d`. This makes the kept graph connected. Taking a spanning tree can only decrease degrees,
so every branch vertex belongs to the exception list. Conversely, a solution supplies the
exceptions, the two neighbour slots at each non-branch vertex and depths given by distance to `0`.

As in MAXIMUM LEAF SPANNING TREE, a GRAPH COLORING certificate with `n` colours checks the edge
list. All loops run over supplied lists, not over the values of binary numbers. On a yes-instance,
every vertex except `0` occurs in the edge list, so even the full table of records is short.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (VRec ascending ascending_iff mem_of_pairwise length_encode_list_le
  length_encode_vrec_le)

private abbrev Certificate := List (ℕ × ℕ) × List ℕ × List VRec

private def allows (B : List ℕ) (r : VRec) (u : ℕ) : Bool :=
  B.any (fun b => decide (r.1 = b)) || decide (u = r.2.2.1) || decide (u = r.2.2.2)

private def joins (v u : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e = (v, u)) || decide (e = (u, v))

private def parentStep (E : List (ℕ × ℕ)) (B : List ℕ) (r s : VRec) : Bool :=
  decide (s.2.1 < r.2.1) && allows B r s.1 && allows B s r.1 && E.any (joins r.1 s.1)

private def branchCheck (i : SpanningTreeFewBranchVerticesInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && !(decide (i.2.2 < c.2.1.length)) &&
    decide (c.2.2.length = i.1) && ascending Prod.fst c.2.2 (i.1, 0, 0, 0) &&
    c.2.2.all fun r => decide (r.1 = 0) || c.2.2.any (parentStep i.2.1 c.2.1 r)

private theorem allows_iff {B : List ℕ} {r : VRec} {u : ℕ} :
    allows B r u = true ↔ r.1 ∈ B ∨ u = r.2.2.1 ∨ u = r.2.2.2 := by
  simp [allows, List.any_eq_true, or_assoc]

private theorem joins_iff {E : List (ℕ × ℕ)} {v u : ℕ} :
    E.any (joins v u) = true ↔ (v, u) ∈ E ∨ (u, v) ∈ E := by
  simp [joins, List.any_eq_true, and_or_left, exists_or]

private theorem sound {n K : ℕ} {E C : List (ℕ × ℕ)} {B : List ℕ} {R : List VRec}
    (h : branchCheck (n, E, K) (C, B, R) = true) :
    WellFormed (n, E, K) ∧ SpanningTreeFewBranchVerticesFeasible (n, E, K) := by
  classical
  simp only [branchCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hk⟩, hlen⟩, ha⟩, hp⟩ := h
  have hw : WellFormed (n, E, K) := (GraphColoring.Verification.sound hc).1
  obtain ⟨hne, hord, hlt⟩ := ascending_iff.mp ha
  have hn : 0 < n := hlen ▸ List.length_pos_iff.mpr hne
  let root : Fin n := ⟨0, hn⟩
  have hrows : ∀ v : Fin n, ∃ r ∈ R, r.1 = v.val := fun v =>
    List.mem_map.mp (mem_of_pairwise hord (by simpa only [List.forall_mem_map] using hlt)
      (by rw [List.length_map, hlen]) v.isLt)
  choose row hrow hkey using hrows
  -- Keep only edges allowed by both endpoints.
  let H : SimpleGraph (Fin n) := {
    Adj := fun v u => (Graph (n, E, K)).Adj v u ∧ allows B (row v) u ∧ allows B (row u) v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hstep (v : Fin n) (hv : v ≠ root) :
      ∃ u, H.Adj v u ∧ (row u).2.1 < (row v).2.1 := by
    obtain h0 | ⟨s, hs, hpar⟩ := hp _ (hrow v)
    · exact (hv (Fin.ext ((hkey v).symm.trans h0))).elim
    let u : Fin n := ⟨s.1, hlt s hs⟩
    have heq : row u = s := List.inj_on_of_nodup_map (hord.imp ne_of_lt) (hrow u) hs (hkey u)
    rw [← heq] at hpar
    simp only [parentStep, Bool.and_eq_true, joins_iff, decide_eq_true_eq, hkey] at hpar
    obtain ⟨⟨⟨hd, hvu⟩, huv⟩, he⟩ := hpar
    have hne' : v ≠ u := by rintro rfl; exact (lt_irrefl _ hd)
    exact ⟨u, ⟨⟨hne', he⟩, hvu, huv⟩, hd⟩
  have reach (v : Fin n) : H.Reachable v root := by
    induction v using (measure fun v => (row v).2.1).wf.induction with
    | h v ih =>
      by_cases hv : v = root
      · rw [hv]
      obtain ⟨u, ha', hd⟩ := hstep v hv
      exact ha'.reachable.trans (ih u hd)
  have : Nonempty (Fin n) := ⟨root⟩
  have hconn : H.Connected := ⟨fun u v => (reach u).trans (reach v).symm⟩
  obtain ⟨T, hTH, ht⟩ := hconn.exists_isTree_le
  refine ⟨hw, T, fun _ _ h => (hTH h).1, ht, ?_⟩
  change (Finset.univ.filter fun v => 2 < T.degree v).card ≤ K
  rw [← Finset.card_map Fin.valEmbedding]
  refine le_trans (Finset.card_le_card ?_) ((List.toFinset_card_le B).trans (not_lt.mp hk))
  intro a ha'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha'
  apply List.mem_toFinset.mpr
  by_contra hnot
  have hsub : (T.neighborFinset v).map Fin.valEmbedding ⊆ {(row v).2.2.1, (row v).2.2.2} := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hb
    have hok := allows_iff.mp (hTH ((T.mem_neighborFinset v _).mp hu)).2.1
    rw [hkey] at hok
    simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.valEmbedding_apply] using
      hok.resolve_left hnot
  have hd := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hd
  exact (not_lt.mpr hd) (Finset.mem_filter.mp hv).2

-- At most two neighbours can be recorded in two slots, with repetitions or padding if necessary.
open Classical in
private theorem slots {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ a b : Fin n, ∀ u, T.Adj v u → 2 < T.degree v ∨ u = a ∨ u = b := by
  classical
  by_cases h : 2 < T.degree v
  · exact ⟨v, v, fun _ _ => Or.inl h⟩
  have : Nonempty (Fin n) := ⟨v⟩
  have hsmall : (T.neighborFinset v).card ≤ 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact not_lt.mp h
  obtain he | hl := hsmall.eq_or_lt
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp he
    refine ⟨a, b, fun u hu => Or.inr ?_⟩
    simpa only [hab, Finset.mem_insert, Finset.mem_singleton] using
      (T.mem_neighborFinset v _).mpr hu
  · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (Nat.le_of_lt_succ hl)
    exact ⟨a, a, fun _ hu => Or.inr (Or.inl (Finset.mem_singleton.mp
      (ha ((T.mem_neighborFinset v _).mpr hu))))⟩

-- All vertices except the root occur among the endpoints in the input.
private theorem vertex_bound {n K : ℕ} {E : List (ℕ × ℕ)} {T : SimpleGraph (Fin n)}
    (hle : T ≤ Graph (n, E, K)) (hc : T.Connected) (root : Fin n) : n ≤ 2 * E.length + 1 := by
  let vs := root.val :: (E.map Prod.fst ++ E.map Prod.snd)
  have hsub : List.range n ⊆ vs := by
    intro a ha
    let v : Fin n := ⟨a, List.mem_range.mp ha⟩
    by_cases hv : v = root
    · exact List.mem_cons.mpr (Or.inl (congrArg Fin.val hv))
    obtain ⟨u, hu, -⟩ := SimpleGraph.exists_parent hc hv
    apply List.mem_cons.mpr
    right
    rcases (hle hu).2 with he | he
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
  simpa [vs, two_mul] using (List.subperm_of_subset List.nodup_range hsub).length_le

private theorem complete {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, E, K) : SpanningTreeFewBranchVerticesInstance))
    (hw : WellFormed (n, E, K)) (hf : SpanningTreeFewBranchVerticesFeasible (n, E, K)) :
    ∃ c : Certificate, branchCheck (n, E, K) c = true ∧
      (bitEncode c).length ≤ 150 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨T, hle, ht, hk⟩ := hf
  change SimpleGraph (Fin n) at T
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr ht.connected.nonempty
  let root : Fin n := ⟨0, hn⟩
  let S := Finset.univ.filter fun v => 2 < T.degree v
  let B := (S.map Fin.valEmbedding).toList
  have hB : B.length = S.card := by simp [B]
  have hmem (v : Fin n) : v.val ∈ B ↔ 2 < T.degree v := by
    simp [B, S, ← Fin.ext_iff]
  choose a b hslots using slots T
  let row (v : Fin n) : VRec := (v.val, T.dist root v, (a v).val, (b v).val)
  let R := (List.finRange n).map row
  have hR : R.length = n := by simp [R]
  have allow {v u : Fin n} (h : T.Adj v u) : allows B (row v) u = true := by
    apply allows_iff.mpr
    rcases hslots v u h with hd | rfl | rfl
    · exact Or.inl ((hmem v).mpr hd)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hc, hcl, hcb⟩ := GraphColoring.Verification.complete (K := n) hw hcol
  refine ⟨(C, B, R), ?_, ?_⟩
  · simp only [branchCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨hc, not_lt.mpr (hB.le.trans hk)⟩, hR⟩, ascending_iff.mpr ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · exact List.length_pos_iff.mp (hR.symm ▸ hn)
    · rw [show R.map Prod.fst = List.range n by
        simp only [R, List.map_map, ← List.map_coe_finRange_eq_range]; rfl]
      exact List.pairwise_lt_range
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact v.isLt
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      by_cases hv : v = root
      · exact Or.inl (congrArg Fin.val hv)
      obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent ht.connected hv
      refine Or.inr ⟨row u, List.mem_map.mpr ⟨u, List.mem_finRange _, rfl⟩, ?_⟩
      simp only [parentStep, Bool.and_eq_true, decide_eq_true_eq, joins_iff]
      exact ⟨⟨⟨Nat.succ_le_iff.mp hd.le, allow hu⟩, allow hu.symm⟩, (hle hu).2⟩
  · have hl := decoded_middle_list_length_le hx
    have hv := vertex_bound hle ht.connected root
    have hn' : n ≤ 2 * (x.length + 1) := by omega
    have eC := GraphColoring.Verification.witness_length_le C _ hcb
    rw [hcl] at eC
    have eB : (bitEncode B).length ≤ n * (2 * n + 1) := by
      apply bounded_nat_list_encode_length_le B n
      · rw [hB]; simpa using S.card_le_univ
      · intro j hj
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_toList.mp hj)
        exact v.isLt
    have eR : (bitEncode R).length ≤ n * (2 * (7 * n + 3) + 1) := by
      conv_rhs => lhs; rw [← hR]
      refine length_encode_list_le R fun r hr => ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      refine length_encode_vrec_le _ v.isLt ?_ (a v).isLt (b v).isLt
      obtain ⟨p, hp, hd⟩ := ht.connected.exists_path_of_dist root v
      simpa only [hd, Fintype.card_fin] using hp.length_lt
    change (delimit (bitEncode C) ++ (delimit (bitEncode B) ++ bitEncode R)).length ≤ _
    simp only [List.length_append, length_delimit]
    have h₁ : E.length * (6 * (2 * E.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
    have h₂ : n * (2 * n + 1) ≤ 10 * (x.length + 1) ^ 2 := by nlinarith
    have h₃ : n * (2 * (7 * n + 3) + 1) ≤ 70 * (x.length + 1) ^ 2 := by nlinarith
    have h₄ : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    linarith

/-! ### Reading the certificate on raw bits -/

private def sameVertex (x y : List Bool) := decide (decodeNat x = decodeNat y)

private def allowsRaw (B r u : List Bool) : Bool :=
  anyF sameVertex (firstFrame r) B || sameVertex u (firstFrame (afterFrame (afterFrame r))) ||
    sameVertex u (afterFrame (afterFrame (afterFrame r)))

-- The context is the pair of vertices to be joined, in either order.
private def joinsRaw (c e : List Bool) : Bool :=
  sameVertex (firstFrame e) (firstFrame c) && sameVertex (afterFrame e) (afterFrame c) ||
    sameVertex (firstFrame e) (afterFrame c) && sameVertex (afterFrame e) (firstFrame c)

-- The context contains the edges, the exception list and the child record.
private def stepRaw (c s : List Bool) : Bool :=
  let r := afterFrame (afterFrame c)
  let B := firstFrame (afterFrame c)
  decide (decodeNat (firstFrame (afterFrame s)) < decodeNat (firstFrame (afterFrame r))) &&
    allowsRaw B r (firstFrame s) && allowsRaw B s (firstFrame r) &&
    anyF joinsRaw (delimit (firstFrame r) ++ firstFrame s) (firstFrame c)

private def rowRaw (c r : List Bool) : Bool :=
  (firstFrame r).isEmpty || anyF stepRaw
    (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++ r))
    (afterFrame (afterFrame c))

-- Compare successive keys, with one extra record of key `n` after the last.
private def orderedRows (N R : List Bool) : Bool :=
  all2 (fun _ r s => decide (decodeNat (firstFrame r) < decodeNat (firstFrame s))) []
    R (afterFrame R ++ delimit (delimit N ++ [false, false]))

private def rawFields (N E K C B R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C && !frameLt K B &&
    frameCountEq N R && orderedRows N R && allF rowRaw (delimit E ++ (delimit B ++ R)) R

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SpanningTreeFewBranchVerticesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    rawFields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem allowsRaw_eq {B r u : List Bool} {bs : List ℕ} {a : VRec} {v : ℕ}
    (hb : bitDecode B = some bs) (hr : bitDecode r = some a) (hu : bitDecode u = some v) :
    allowsRaw B r u = allows bs a v := by
  obtain ⟨hv, ht⟩ := decode_pair_fields hr
  obtain ⟨-, hp⟩ := decode_pair_fields ht
  obtain ⟨hi, hj⟩ := decode_pair_fields hp
  have h : anyF sameVertex (firstFrame r) B = bs.any (fun b => decide (a.1 = b)) := by
    apply anyF_decode hb
    intro w b hw
    simp only [sameVertex, Option.some.inj hv, Option.some.inj hw]
  simp only [allowsRaw, h, allows, sameVertex, Option.some.inj hu, Option.some.inj hi,
    Option.some.inj hj]

private theorem rowRaw_eq {E B R r : List Bool} {es : List (ℕ × ℕ)} {bs : List ℕ}
    {rs : List VRec} {a : VRec} (he : bitDecode E = some es) (hb : bitDecode B = some bs)
    (ht : bitDecode R = some rs) (hr : bitDecode r = some a) :
    rowRaw (delimit E ++ (delimit B ++ R)) r =
      (decide (a.1 = 0) || rs.any (parentStep es bs a)) := by
  obtain ⟨hv, hr'⟩ := decode_pair_fields hr
  have hzero : (firstFrame r).isEmpty = decide (a.1 = 0) := by
    rw [← Option.some.inj hv, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq,
      decodeNat_eq_zero_iff]
  simp only [rowRaw, hzero, firstFrame_delimit, afterFrame_delimit]
  congr 1
  refine anyF_decode ht fun s b hs => ?_
  obtain ⟨hw, hs'⟩ := decode_pair_fields hs
  simp only [stepRaw, afterFrame_delimit, firstFrame_delimit, allowsRaw_eq hb hr hw,
    allowsRaw_eq hb hs hv, Option.some.inj (decode_pair_fields hs').1,
    Option.some.inj (decode_pair_fields hr').1, parentStep]
  congr 1
  refine anyF_decode he fun e p hp => ?_
  obtain ⟨hi, hj⟩ := decode_pair_fields hp
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, joins, sameVertex,
    Option.some.inj hi, Option.some.inj hj, Option.some.inj hv, Option.some.inj hw,
    Prod.ext_iff, Bool.decide_and]

private theorem orderedRows_eq {N R : List Bool} {n : ℕ} {rs : List VRec}
    (hn : bitDecode N = some n) (hr : bitDecode R = some rs) :
    orderedRows N R = ascending Prod.fst rs (n, 0, 0, 0) := by
  let last := delimit N ++ [false, false]
  have hl : bitDecode (α := VRec) last = some (n, 0, 0, 0) := by
    unfold last
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn]
    rfl
  have hshift : bitDecode (α := List VRec) (afterFrame R ++ delimit last) =
      some (rs.tail ++ [(n, 0, 0, 0)]) := by
    obtain ⟨xs, hx, hm⟩ := Option.bind_eq_some_iff.mp hr
    have heq : R = (xs.map delimit).flatten := blocks_decode_sound hx
    rw [heq, show afterFrame (xs.map delimit).flatten ++ delimit last =
        ((xs.tail ++ [last]).map delimit).flatten by cases xs <;> simp [afterFrame_delimit]]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    apply List.mapM_eq_some_iff_forall₂.mpr
    have hs : List.Forall₂ (fun w a => bitDecode (α := VRec) w = some a) [last]
        [(n, 0, 0, 0)] := List.Forall₂.cons hl List.Forall₂.nil
    cases List.mapM_eq_some_iff_forall₂.mp hm with
    | nil => exact hs
    | cons _ ht => exact List.rel_append ht hs
  refine all2_decode (Q := fun a b => decide (a.1 < b.1)) hr hshift fun r s a b ha hb => ?_
  simp only [Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields hb).1]

private theorem verify_eq {x w : List Bool} {i : SpanningTreeFewBranchVerticesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = branchCheck i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, bs, rs⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hx'
  obtain ⟨hc, hw'⟩ := decode_pair_fields hw
  obtain ⟨hb, hr⟩ := decode_pair_fields hw'
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, rawFields,
    GraphColoring.Verification.gcCheck, hgc, hc, frameLt_decode hb, frameCountEq_decode hr,
    Option.some.inj hk, Option.some.inj hn, orderedRows_eq hn hr, branchCheck]
  congr 1
  exact allF_decode hr fun r a ha => rowRaw_eq he hb hr ha

/-! ### Polynomial time on all inputs, including malformed strings -/

private theorem polyAllows {B r u : List Bool → List Bool} (hb : IsPolyTime B)
    (hr : IsPolyTime r) (hu : IsPolyTime u) :
    IsPolyTime fun x => allowsRaw (B x) (r x) (u x) := by
  have heq : IsPolyTime fun x => sameVertex (firstFrame x) (afterFrame x) :=
    polyNatEq polyFirstFrame polyAfterFrame
  have hp := (hr.comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.or (combine Bool.or (polyAnyF heq (hr.comp polyFirstFrame) hb)
    (polyNatEq hu (hp.comp polyFirstFrame))) (polyNatEq hu (hp.comp polyAfterFrame))

private theorem polyRow : IsPolyTime fun x => rowRaw (firstFrame x) (afterFrame x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hj : IsPolyTime fun x => joinsRaw (firstFrame x) (afterFrame x) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g)))
      (combine Bool.and (polyNatEq (g.comp f) (f.comp g)) (polyNatEq (g.comp g) (f.comp f)))
  have hb := (f.comp g).comp f
  have hr := (f.comp g).comp g
  have hs : IsPolyTime fun x => stepRaw (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt ((g.comp g).comp f) ((hr.comp g).comp f)) (polyAllows hb hr (g.comp f)))
      (polyAllows hb g (hr.comp f))) (polyAnyF hj (polyPack (hr.comp f) (g.comp f)) (f.comp f))
  exact combine Bool.or ((g.comp f).comp polyIsEmpty)
    (polyAnyF hs (polyPack (f.comp f) (polyPack hb g)) hr)

private theorem polyFields {N E K C B R : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C) (hb : IsPolyTime B)
    (hr : IsPolyTime R) :
    IsPolyTime fun x => rawFields (N x) (E x) (K x) (C x) (B x) (R x) := by
  have hgc := (StreamScan.polyPair (polyPack hn (polyPack he hn)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have f := polyFirstFrame
  have g := polyAfterFrame
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hord : IsPolyTime fun x => orderedRows (N x) (R x) := by
    unfold orderedRows
    refine polyAll2 ?_ (const []) hr (StreamScan.polyAppend (hr.comp g)
      ((polyPack hn (const [false, false])).comp StreamScan.polyDelimit))
    exact polyNatLt ((g.comp f).comp f) ((g.comp g).comp f)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hgc (polyNotB (polyFrameLt hk hb))) (polyFrameCountEq hn hr)) hord)
    (polyAllF polyRow (polyPack he (polyPack hb hr)) hr)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp hu
  have w := g.comp hu
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have edges := polyDecodable_list pair
  have inst : PolyDecodable SpanningTreeFewBranchVerticesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have rows : PolyDecodable (List VRec) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat pair))
  have cert : PolyDecodable Certificate := polyDecodable_prod edges
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) rows)
  have fields := polyFields (x.comp f) ((x.comp g).comp f) ((x.comp g).comp g)
    (w.comp f) ((w.comp g).comp f) ((w.comp g).comp g)
  have raw := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) fields
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw raw ?_
  rintro ⟨s, t⟩
  have h : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **SPANNING TREE WITH AT MOST K BRANCH VERTICES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem spanningTreeFewBranchVertices_mem_NP :
    spanningTreeFewBranchVerticesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 150 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SpanningTreeFewBranchVerticesInstance) x with
  | none => simp [spanningTreeFewBranchVerticesDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [spanningTreeFewBranchVerticesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨C, B, R⟩ := c
        exact sound ((verify_eq hx hw).symm.trans h)

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
