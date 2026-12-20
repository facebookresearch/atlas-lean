/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Batteries.Data.List.Lemmas
import Mathlib.Tactic.Linarith
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# STEINER PROBLEM IN PHYLOGENY belongs to NP

A certificate lists a root and one record (depth, sequence) per other vertex. Edges are
implicit: each record must have a neighbour at the root or at a smaller depth. Choosing such
parents gives paths to the root. Even with repeated labels, the induced graph on the distinct
vertices is connected, so it has a spanning tree with at most one edge per record.

The budget is binary. To bound the certificate independently of its value, connect the species
to one of them by walks flipping one bit at a time. Use this connected set when the budget
allows it, and the vertices of a feasible tree otherwise. In either case the number of records
is at most the total length of the input sequences.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny

open SimpleGraph MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Entry := ℕ × Bits
private abbrev Certificate := Bits × List Entry

/-! ### Connected vertex sets in the cube -/

private theorem tree_size {V : Type} [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    (ht : T.coe.IsTree) : T.edgeSet.ncard + 1 = T.verts.ncard := by
  rw [← T.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), ht.ncard_edgeSet_add_one, Nat.card_coe_set_eq]

private theorem span {V : Type} {G : SimpleGraph V} {s : Set V} (hs : (G.induce s).Connected) :
    ∃ T : G.Subgraph, T.verts = s ∧ T.coe.IsTree := by
  obtain ⟨t, hle, ht⟩ := hs.exists_isTree_le
  let T : G.Subgraph := {
    verts := s
    Adj := t.spanningCoe.Adj
    adj_sub := fun h => (show t.spanningCoe ≤ G from map_le_iff_le_comap.mpr hle) h
    edge_vert := Subgraph.mem_of_adj_spanningCoe t
    symm := t.spanningCoe.symm }
  refine ⟨T, rfl, ?_⟩
  change (t.spanningCoe.induce s).IsTree
  rwa [induce_spanningCoe]

private theorem cube_walk {m : ℕ} (u v : Fin m → Bool) (D : Finset (Fin m))
    (h : ∀ j ∉ D, u j = v j) : ∃ p : (hypercubeGraph m).Walk u v, p.length ≤ D.card := by
  induction D using Finset.induction_on generalizing u with
  | empty =>
    have : u = v := funext fun j => h j (by simp)
    subst v
    exact ⟨.nil, le_rfl⟩
  | @insert i D hi ih =>
    let w := Function.update u i (v i)
    obtain ⟨p, hp⟩ := ih w fun j hj => by
      by_cases e : j = i
      · simp [w, e]
      · simpa [w, e] using h j (by simp [e, hj])
    rw [Finset.card_insert_of_notMem hi]
    by_cases e : u i = v i
    · have he : w = u := by simp [w, ← e]
      rw [← he]
      exact ⟨p, Nat.le_succ_of_le hp⟩
    · have ha : (hypercubeGraph m).Adj u w := by
        rw [hypercubeGraph_adj]
        refine ⟨i, by simpa [w] using e, fun j hj => ?_⟩
        by_contra hne
        simp [w, hne] at hj
      exact ⟨.cons ha p, Nat.succ_le_succ hp⟩

private theorem list_card {V : Type} (l : List V) : {v | v ∈ l}.ncard ≤ l.length := by
  classical
  rw [show {v | v ∈ l} = (l.toFinset : Set V) by ext; simp, Set.ncard_coe_finset]
  exact l.toFinset_card_le

private theorem cover {m : ℕ} (r : Fin m → Bool) (ss : List Bits) :
    ∃ S : Set (Fin m → Bool), ((hypercubeGraph m).induce S).Connected ∧ r ∈ S ∧
      (∀ s ∈ ss, toVertex m s ∈ S) ∧ S.ncard ≤ ss.length * m + 1 := by
  induction ss with
  | nil =>
    refine ⟨{r}, ?_, by simp, by simp, by simp⟩
    simp
  | cons s ss ih =>
    obtain ⟨S, hc, hr, hs, hn⟩ := ih
    obtain ⟨p, hp⟩ := cube_walk r (toVertex m s) Finset.univ (by simp)
    let P := {v | v ∈ p.support}
    have hi : (S ∩ P).Nonempty := ⟨r, hr, p.start_mem_support⟩
    refine ⟨S ∪ P, induce_union_connected hc.preconnected p.connected_induce_support.preconnected
      hi, Or.inl hr, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr p.end_mem_support
      · exact Or.inl (hs _ ha)
    · have hu := Set.ncard_union_add_ncard_inter S P
      have hpos := (Set.ncard_pos (s := S ∩ P)).mpr hi
      have hP : P.ncard ≤ p.length + 1 := p.length_support ▸ list_card p.support
      simp only [Finset.card_univ, Fintype.card_fin] at hp
      rw [List.length_cons, Nat.succ_mul]
      omega

private theorem small_set {m K : ℕ} {ss : List Bits} (hw : WellFormed (m, ss, K))
    (hf : SteinerProblemInPhylogenyFeasible (m, ss, K)) :
    ∃ S : Set (Fin m → Bool), ((hypercubeGraph m).induce S).Connected ∧
      (∀ s ∈ ss, toVertex m s ∈ S) ∧ S.ncard ≤ K + 1 ∧ S.ncard ≤ ss.length * m + 1 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show ss ≠ [] from hw.1)
  by_cases h : l.length * m ≤ K
  · obtain ⟨S, hc, ha, hs, hn⟩ := cover (toVertex m a) l
    refine ⟨S, hc, List.forall_mem_cons.mpr ⟨ha, hs⟩, by omega, ?_⟩
    rw [List.length_cons, Nat.succ_mul]
    omega
  · obtain ⟨T, ht, hs, hk⟩ := hf
    refine ⟨T.verts, (Subgraph.connected_iff'.mpr ht.connected).induce_verts, hs, ?_, ?_⟩
    all_goals
      change T.edgeSet.ncard ≤ K at hk
      rw [← tree_size ht]
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-! ### Counting differing coordinates -/

private def mismatches (a b : Bits) := (List.zipWith xor a b).filter id

private theorem diff_card {m : ℕ} {a b : Bits} (ha : a.length = m) (hb : b.length = m) :
    (mismatches a b).length =
      (Finset.univ.filter fun i => toVertex m a i ≠ toVertex m b i).card := by
  let f := fun i => xor (toVertex m a i) (toVertex m b i)
  have he : List.zipWith xor a b = List.ofFn f := by
    apply List.ext_getElem (by simp [ha, hb])
    intro i hi hj
    have him : i < m := by simpa using hj
    simp only [List.getElem_zipWith, List.getElem_ofFn, f, toVertex,
      List.getD_eq_getElem _ _ (show i < a.length by omega),
      List.getD_eq_getElem _ _ (show i < b.length by omega)]
  have hx (x y : Bool) : xor x y = true ↔ x ≠ y := by cases x <;> cases y <;> decide
  rw [mismatches, he, List.ofFn_eq_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp [f, hx]

private theorem same_iff {m : ℕ} {a b : Bits} (ha : a.length = m) (hb : b.length = m) :
    (mismatches a b).length = 0 ↔ toVertex m a = toVertex m b := by
  rw [diff_card ha hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]
  simp

private theorem near_iff {m : ℕ} {a b : Bits} (ha : a.length = m) (hb : b.length = m) :
    (mismatches a b).length = 1 ↔ (hypercubeGraph m).Adj (toVertex m a) (toVertex m b) := by
  rw [diff_card ha hb, Finset.card_eq_one, hypercubeGraph_adj]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨i, h⟩ => ⟨i, (h i).mpr rfl, fun j => (h j).mp⟩,
    fun ⟨i, hi, h⟩ => ⟨i, fun j => ⟨h j, by rintro rfl; exact hi⟩⟩⟩

/-! ### The check on decoded data -/

private def present (c : Certificate) (s : Bits) : Bool :=
  decide ((mismatches s c.1).length = 0) ||
    c.2.any fun e => decide ((mismatches s e.2).length = 0)

private def parent (c : Certificate) (e : Entry) : Bool :=
  decide ((mismatches e.2 c.1).length = 1) ||
    c.2.any fun p => decide (p.1 < e.1) && decide ((mismatches e.2 p.2).length = 1)

private def check (i : SteinerProblemInPhylogenyInstance) (c : Certificate) : Bool :=
  !i.2.1.isEmpty && i.2.1.all (fun s => decide (s.length = i.1)) &&
    decide (c.1.length = i.1) && c.2.all (fun e => decide (e.2.length = i.1)) &&
    !decide (i.2.2 < c.2.length) && i.2.1.all (present c) && c.2.all (parent c)

private theorem check_iff {m K : ℕ} {ss : List Bits} {r : Bits} {l : List Entry} :
    check (m, ss, K) (r, l) = true ↔
      WellFormed (m, ss, K) ∧ r.length = m ∧ (∀ e ∈ l, e.2.length = m) ∧ l.length ≤ K ∧
      (∀ s ∈ ss, (mismatches s r).length = 0 ∨ ∃ e ∈ l, (mismatches s e.2).length = 0) ∧
      ∀ e ∈ l, (mismatches e.2 r).length = 1 ∨
        ∃ p ∈ l, p.1 < e.1 ∧ (mismatches e.2 p.2).length = 1 := by
  simp [check, WellFormed, present, parent, and_assoc]

private theorem sound {m K : ℕ} {ss : List Bits} {r : Bits} {l : List Entry}
    (h : check (m, ss, K) (r, l) = true) :
    WellFormed (m, ss, K) ∧ SteinerProblemInPhylogenyFeasible (m, ss, K) := by
  obtain ⟨hw, hr, hl, hk, hs, hp⟩ := check_iff.mp h
  let label := fun e : Entry => toVertex m e.2
  let S := insert (toVertex m r) {v | v ∈ l.map label}
  let root : S := ⟨toVertex m r, Set.mem_insert _ _⟩
  have hmem (e : Entry) (he : e ∈ l) : label e ∈ S :=
    Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩)
  let G := (hypercubeGraph m).induce S
  have reach (d : ℕ) : ∀ e, ∀ he : e ∈ l, e.1 = d → G.Reachable root ⟨label e, hmem e he⟩ := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro e he hd
      rcases hp e he with ha | ⟨p, hp', hlt, ha⟩
      · have hadj : G.Adj ⟨label e, hmem e he⟩ root := (near_iff (hl e he) hr).mp ha
        exact hadj.symm.reachable
      · have hadj : G.Adj ⟨label e, hmem e he⟩ ⟨label p, hmem p hp'⟩ :=
          (near_iff (hl e he) (hl p hp')).mp ha
        exact (ih _ (hd ▸ hlt) p hp' rfl).trans hadj.symm.reachable
  have hc : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨root, ?_⟩
    rintro ⟨v, hv⟩
    rcases hv with hv | hv
    · subst v
      exact Reachable.refl _
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      exact reach _ e he rfl
  obtain ⟨T, hT, ht⟩ := span hc
  refine ⟨hw, T, ht, ?_, ?_⟩
  · intro s hs'
    change toVertex m s ∈ T.verts
    rw [hT]
    rcases hs s hs' with ha | ⟨e, he, ha⟩
    · exact Or.inl ((same_iff (hw.2 s hs') hr).mp ha)
    · rw [(same_iff (hw.2 s hs') (hl e he)).mp ha]
      exact hmem _ he
  · have hn := tree_size ht
    rw [hT] at hn
    have hsize : S.ncard ≤ l.length + 1 := (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right (by simpa using list_card (l.map label)) 1)
    change T.edgeSet.ncard ≤ K
    omega

private theorem toVertex_ofFn {m : ℕ} (v : Fin m → Bool) : toVertex m (List.ofFn v) = v := by
  funext i
  simp [toVertex]

private theorem complete {m K : ℕ} {ss : List Bits} (hw : WellFormed (m, ss, K))
    (hf : SteinerProblemInPhylogenyFeasible (m, ss, K)) :
    ∃ c : Certificate, check (m, ss, K) c = true ∧ c.2.length ≤ ss.length * m ∧
      ∀ e ∈ c.2, e.1 ≤ ss.length * m := by
  classical
  obtain ⟨S, hc, hs, hk, hn⟩ := small_set hw hf
  let G := (hypercubeGraph m).induce S
  obtain ⟨r⟩ := hc.nonempty
  let row := fun v : S => (G.dist r v, List.ofFn v.val)
  let l := (Finset.univ.erase r).toList.map row
  have hsize : l.length = S.ncard - 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simp [l]
  have hmem (v : S) (hv : v ≠ r) : row v ∈ l := List.mem_map.mpr ⟨v, by simp [hv], rfl⟩
  have hrow (e : Entry) (he : e ∈ l) : ∃ v : S, v ≠ r ∧ row v = e := by
    simpa [l] using he
  have hlen (e : Entry) (he : e ∈ l) : e.2.length = m := by
    obtain ⟨v, _, rfl⟩ := hrow e he
    simp [row]
  refine ⟨(List.ofFn r.val, l), check_iff.mpr ⟨hw, by simp, hlen, by omega, ?_, ?_⟩,
    show l.length ≤ _ by omega, ?_⟩
  · intro s ha
    let v : S := ⟨toVertex m s, hs s ha⟩
    by_cases h : v = r
    · left
      rw [same_iff (hw.2 s ha) (by simp), toVertex_ofFn]
      exact congrArg Subtype.val h
    · right
      refine ⟨row v, hmem v h, ?_⟩
      rw [same_iff (hw.2 s ha) (hlen _ (hmem v h))]
      exact (toVertex_ofFn v.val).symm
  · intro e he
    obtain ⟨v, hv, rfl⟩ := hrow e he
    obtain ⟨p, ha, hd⟩ := exists_parent hc hv
    have hadj : (mismatches (row v).2 (List.ofFn p.val)).length = 1 := by
      rw [near_iff (hlen _ he) (by simp)]
      simpa only [row, toVertex_ofFn] using (show (hypercubeGraph m).Adj v.val p.val from ha)
    by_cases h : p = r
    · exact Or.inl (h ▸ hadj)
    · exact Or.inr ⟨row p, hmem p h, Nat.lt_of_succ_le hd.le, hadj⟩
  · intro e he
    obtain ⟨v, _, rfl⟩ := hrow e he
    obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist r v
    have hlt := hp.length_lt
    rw [hd, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hlt
    change (induce S (hypercubeGraph m)).dist r v ≤ ss.length * m
    omega

/-! ### Certificate size -/

private theorem input_bound {x : Bits} {m K : ℕ} {ss : List Bits}
    (hx : bitDecode x = some (m, ss, K)) (hw : WellFormed (m, ss, K)) :
    m ≤ x.length ∧ ss.length * m ≤ x.length := by
  obtain ⟨a, b, rfl, _, hb⟩ := decoded_pair_parts hx
  obtain ⟨c, d, rfl, hc, _⟩ := decoded_pair_parts hb
  have hsum := sum_le_of_decode (α := Bits) List.length (fun _ _ => decoded_list_length_le) hc
  have he : ss.map List.length = ss.map (fun _ => m) := List.map_congr_left hw.2
  rw [he, List.map_const', List.sum_replicate_nat] at hsum
  have hm : m ≤ ss.length * m := Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hw.1)
  simp only [List.length_append, length_delimit]
  omega

private theorem rows_length {n : ℕ} (l : List Entry)
    (h : ∀ e ∈ l, e.1 ≤ n ∧ e.2.length ≤ n) :
    (bitEncode l).length ≤ l.length * (10 * n + 3) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    obtain ⟨⟨hd, hl⟩, ht⟩ := List.forall_mem_cons.mp h
    have hs : e.1.size ≤ n := Nat.size_le.mpr (hd.trans_lt Nat.lt_two_pow_self)
    have := ih ht
    change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode l).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits]
    omega

private theorem short_certificate {x : Bits} {m K : ℕ} {ss : List Bits}
    (hx : bitDecode x = some (m, ss, K)) (hw : WellFormed (m, ss, K))
    (hf : SteinerProblemInPhylogenyFeasible (m, ss, K)) :
    ∃ c : Certificate, check (m, ss, K) c = true ∧
      (bitEncode c).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨r, l⟩, hc, hl, hd⟩ := complete hw hf
  obtain ⟨hm, hn⟩ := input_bound hx hw
  obtain ⟨_, hr, he, _⟩ := check_iff.mp hc
  have hb := (rows_length l (n := x.length) (fun e h =>
    ⟨(hd e h).trans hn, (he e h).le.trans hm⟩)).trans (Nat.mul_le_mul_right _ (hl.trans hn))
  refine ⟨(r, l), hc, ?_⟩
  change (delimit (bitEncode r) ++ bitEncode l).length ≤ _
  rw [List.length_append, length_delimit, length_bitEncode_bits, hr]
  nlinarith

/-! ### Reading the frames of an arbitrary input and certificate -/

private def diffRaw (x y : Bits) := mismatches (unframeBits x) (unframeBits y)

private def presentRaw (w s : Bits) : Bool :=
  decide ((diffRaw s (firstFrame w)).length = 0) ||
    anyF (fun a e => decide ((diffRaw a (afterFrame e)).length = 0)) s (afterFrame w)

private def parentRaw (w e : Bits) : Bool :=
  decide ((diffRaw (afterFrame e) (firstFrame w)).length = 1) ||
    anyF (fun a p => decide (decodeNat (firstFrame p) < decodeNat (firstFrame a)) &&
      decide ((diffRaw (afterFrame a) (afterFrame p)).length = 1)) e (afterFrame w)

private def checkRaw (x w : Bits) : Bool :=
  let ss := firstFrame (afterFrame x)
  let m := firstFrame x
  let k := afterFrame (afterFrame x)
  frameLt [] ss && allF frameCountEq m ss && frameCountEq m (firstFrame w) &&
    allF (fun d e => frameCountEq d (afterFrame e)) m (afterFrame w) &&
    !frameLt k (afterFrame w) && allF presentRaw w ss && allF parentRaw w (afterFrame w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := SteinerProblemInPhylogenyInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem unframe_decode {x s : Bits} (h : bitDecode x = some s) : unframeBits x = s := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some s at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, ← unframeBits_encode s]
  congr 1
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons ha _ ih =>
    rw [bool_eq_of_decode ha, List.map_cons, List.flatten_cons, ih]
    rfl

private theorem nat_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem checkRaw_eq {x w : Bits} {m K : ℕ} {ss : List Bits} {r : Bits} {l : List Entry}
    (hx : bitDecode x = some (m, ss, K)) (hw : bitDecode w = some (r, l)) :
    checkRaw x w = check (m, ss, K) (r, l) := by
  obtain ⟨hm, hsk⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hsk
  obtain ⟨hr, hl⟩ := decode_pair_fields hw
  have hpos : frameLt [] (firstFrame (afterFrame x)) = !ss.isEmpty := by
    rw [frameLt_decode hs]
    change decide (0 < ss.length) = _
    cases ss <;> simp
  have hss : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      ss.all (fun s => decide (s.length = m)) := allF_decode hs fun b s hb => by
    rw [frameCountEq_decode hb, nat_decode hm]
  have hrows : allF (fun d e => frameCountEq d (afterFrame e)) (firstFrame x) (afterFrame w) =
      l.all (fun e => decide (e.2.length = m)) := allF_decode hl fun b e hb => by
    rw [frameCountEq_decode (decode_pair_fields hb).2, nat_decode hm]
  have hspecies : allF presentRaw w (firstFrame (afterFrame x)) = ss.all (present (r, l)) := by
    refine allF_decode hs fun b s hb => ?_
    unfold presentRaw present
    simp only [diffRaw, unframe_decode hb, unframe_decode hr]
    congr 1
    exact anyF_decode hl fun y e hy => by
      simp only [unframe_decode hb, unframe_decode (decode_pair_fields hy).2]
  have hparents : allF parentRaw w (afterFrame w) = l.all (parent (r, l)) := by
    refine allF_decode hl fun b e hb => ?_
    obtain ⟨hd, he⟩ := decode_pair_fields hb
    unfold parentRaw parent
    simp only [diffRaw, unframe_decode he, unframe_decode hr]
    congr 1
    refine anyF_decode hl fun y p hy => ?_
    obtain ⟨hd', hp⟩ := decode_pair_fields hy
    simp only [nat_decode hd', nat_decode hd, unframe_decode he, unframe_decode hp]
  simp only [checkRaw, check, hpos, hss, frameCountEq_decode hr, nat_decode hm, hrows,
    frameLt_decode hl, nat_decode hk, hspecies, hparents]

/-! ### Polynomial running time -/

private theorem polyDiff {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => diffRaw (a x) (b x) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  let step (_ : Unit) (z : Bool) : Unit × Bits := ((), if z then [true] else [])
  have hf : (fun x : Bits => x.filter id) = scan step (fun _ => []) () := by
    funext x
    induction x with
    | nil => rfl
    | cons z xs ih => cases z <;> simp [scan, step, ih]
  have hp : IsPolyTime fun x : Bits => x.filter id := hf ▸ polyScan step (fun _ => []) ()
  exact ((polyPair (ha.comp hu) (hb.comp hu)).comp ZipXor.isPolyTime_zipWith_xor).comp hp

private theorem polyZero {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => decide ((f s).length = 0) := by
  convert hf.comp polyIsEmpty using 2 with s
  simp only [Function.comp_apply]
  cases f s <;> rfl

private theorem polyOne {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => decide ((f s).length = 1) := by
  convert combine Bool.and (polyNotB (hf.comp polyIsEmpty))
    ((hf.comp polyTail).comp polyIsEmpty) using 2 with s
  simp only [Function.comp_apply]
  match f s with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hspecies : IsPolyTime fun s => presentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyZero (polyDiff A (F.comp F)))
      (polyAnyF (P := fun a e => decide ((diffRaw a (afterFrame e)).length = 0))
        (polyZero (polyDiff F (A.comp A))) A (F.comp A))
  have hparents : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyOne (polyDiff (A.comp A) (F.comp F)))
      (polyAnyF (P := fun e p => decide (decodeNat (firstFrame p) < decodeNat (firstFrame e)) &&
        decide ((diffRaw (afterFrame e) (afterFrame p)).length = 1))
        (combine Bool.and (polyNatLt (A.comp F) (F.comp F))
          (polyOne (polyDiff (F.comp A) (A.comp A)))) A (F.comp A))
  have hm := hx.comp F
  have hs := (hx.comp A).comp F
  have hl := hw.comp A
  have hpos := polyFrameLt (Complexity.KeyTheorems.PHCollapse.polyConst []) hs
  have hss := polyAllF (P := frameCountEq) (polyFrameCountEq F A) hm hs
  have hrows := polyAllF (P := fun d e => frameCountEq d (afterFrame e))
    (polyFrameCountEq F (A.comp A)) hm hl
  have hbudget := polyNotB (polyFrameLt ((hx.comp A).comp A) hl)
  have hsize := combine Bool.and (combine Bool.and (combine Bool.and hpos hss)
    (polyFrameCountEq hm (hw.comp F))) hrows
  exact combine Bool.and (combine Bool.and (combine Bool.and hsize hbudget)
    (polyAllF hspecies hw hs)) (polyAllF hparents hw hl)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hb := polyDecodable_list polyDecodable_bool
  have hi := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hb) polyDecodable_nat)
  have hc := polyDecodable_prod hb (polyDecodable_list (polyDecodable_prod polyDecodable_nat hb))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hx hw)
  refine Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **STEINER PROBLEM IN PHYLOGENY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem steinerProblemInPhylogeny_mem_NP :
    steinerProblemInPhylogenyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SteinerProblemInPhylogenyInstance) x with
  | none => simp [steinerProblemInPhylogenyDec, hx, verify]
  | some i =>
    obtain ⟨m, ss, K⟩ := i
    simp only [steinerProblemInPhylogenyDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨⟨r, l⟩, hc, hlen⟩ := short_certificate hx hw hf
      refine ⟨bitEncode (r, l), by simpa using hlen, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode (r, l)), hc]
    · rintro ⟨w, _, h⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hd] at h
      | some c =>
        obtain ⟨r, l⟩ := c
        apply sound (r := r) (l := l)
        simpa [verify, hx, hd, checkRaw_eq hx hd] using h

end MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny
