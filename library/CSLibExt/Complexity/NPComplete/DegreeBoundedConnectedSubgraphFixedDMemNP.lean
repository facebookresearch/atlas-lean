/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership of DEGREE-BOUNDED CONNECTED SUBGRAPH for fixed degree bound

The certificate gives the selected edges and one row per vertex, in vertex order. A row
lists a depth and at most `d` possible neighbours. Every selected edge must be covered at
both ends, and each nonzero vertex must have a selected edge to a vertex of smaller depth.
Thus the lists need not be exact, and the depths need not be shortest-path distances.

We check simplicity by using each edge list as its own certificate for GRAPH COLORING
(the identity colouring). The verifier scans the supplied frames instead of iterating
up to the binary vertex count. On yes-instances every vertex occurs as an
endpoint, which bounds the size of the table in terms of the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD

open DegreeBoundedConnectedSubgraph
  (DegreeBoundedConnectedSubgraphInstance DegreeBoundedConnectedSubgraphFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le gcInst)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × List ℕ
private abbrev Witness := Edges × List Row

private def Fits (d : ℕ) (T : Edges) (R : List Row) (r : Row) : Prop :=
  r.2.2.length ≤ d ∧
  (∀ e ∈ T, (e.1 = r.1 → e.2 ∈ r.2.2) ∧ (e.2 = r.1 → e.1 ∈ r.2.2)) ∧
  (r.1 = 0 ∨ ∃ s ∈ R, s.2.1 < r.2.1 ∧ ((r.1, s.1) ∈ T ∨ (s.1, r.1) ∈ T))

private def Valid (d : ℕ) (i : DegreeBoundedConnectedSubgraphInstance) (T : Edges)
    (R : List Row) : Prop :=
  WellFormed d i ∧ GraphColoring.WellFormed (i.1, T, i.1) ∧ T ⊆ i.2.1 ∧
  i.2.2.2 ≤ T.length ∧ R.length = i.1 ∧ ascending Prod.fst R (i.1, 0, []) = true ∧
  ∀ r ∈ R, Fits d T R r

private theorem sound {d n k : ℕ} {E T : Edges} {R : List Row}
    (h : Valid d (n, E, d, k) T R) : DegreeBoundedConnectedSubgraphFeasible (n, E, d, k) := by
  classical
  obtain ⟨-, ht, hsub, hk, hlen, ha, hrows⟩ := h
  obtain ⟨hne, hlt, hb⟩ := ascending_iff.mp ha
  change R.length = n at hlen
  have hn : 0 < n := hlen ▸ List.length_pos_of_ne_nil hne
  let root : Fin n := ⟨0, hn⟩
  have hc : ∀ v : Fin n, ∃ r ∈ R, r.1 = v.val := by
    intro v
    refine (List.mem_map (f := Prod.fst) (l := R)).mp ?_
    exact mem_of_pairwise hlt (by simpa only [List.forall_mem_map] using hb)
      (by simpa only [List.length_map] using hlen) v.isLt
  obtain ⟨S, hp, hs⟩ := List.subperm_of_subset ht.1 hsub
  have hg : edgeGraph n S = edgeGraph n T := by
    ext u v
    simp only [edgeGraph, SimpleGraph.fromRel_adj, hp.mem_iff]
  refine ⟨S, hs, hp.length_eq.symm ▸ hk, ?_⟩
  change (edgeGraph n S).Connected ∧ ∀ v, (edgeGraph n S).degree v ≤ d
  rw [hg]
  constructor
  · have reach (r : Row) (hr : r ∈ R) :
        (edgeGraph n T).Reachable ⟨r.1, hb r hr⟩ root := by
      induction he : r.2.1 using Nat.strong_induction_on generalizing r with
      | _ depth ih =>
        rcases (hrows r hr).2.2 with hz | ⟨s, hs', hdec, hedge⟩
        · exact (Fin.ext hz : (⟨r.1, hb r hr⟩ : Fin n) = root) ▸ .refl _
        have hadj : (edgeGraph n T).Adj ⟨r.1, hb r hr⟩ ⟨s.1, hb s hs'⟩ := by
          refine ⟨fun heq => ?_, hedge⟩
          have hv : r.1 = s.1 := congrArg Fin.val heq
          rcases hedge with h₁ | h₂
          · exact (ht.2 _ h₁).2.2.1 hv
          · exact (ht.2 _ h₂).2.2.1 hv.symm
        exact hadj.reachable.trans (ih _ (he ▸ hdec) s hs' rfl)
    have all (v : Fin n) : (edgeGraph n T).Reachable v root := by
      obtain ⟨r, hr, hv⟩ := hc v
      exact (Fin.ext hv : (⟨r.1, hb r hr⟩ : Fin n) = v) ▸ reach r hr
    exact (SimpleGraph.connected_iff _).mpr ⟨fun u v => (all u).trans (all v).symm, ⟨root⟩⟩
  · intro v
    obtain ⟨r, hr, hv⟩ := hc v
    obtain ⟨hlen', hcover, -⟩ := hrows r hr
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
    refine (Finset.card_le_card ?_).trans ((List.toFinset_card_le r.2.2).trans hlen')
    intro a ha'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha'
    apply List.mem_toFinset.mpr
    rcases ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2 with h₁ | h₂
    · exact (hcover _ h₁).1 hv.symm
    · exact (hcover _ h₂).2 hv.symm

-- A binary vertex count can be large, but a connected graph with at least two vertices
-- has no isolated vertex. Count the available endpoint positions, allowing repetitions.
private theorem vertices_le {n : ℕ} {T : Edges} (hn : 2 ≤ n)
    (hc : (edgeGraph n T).Connected) : n ≤ 2 * T.length := by
  let ends := T.map Prod.fst ++ T.map Prod.snd
  have h : List.range n ⊆ ends := by
    intro v hv
    let x : Fin n := ⟨v, List.mem_range.mp hv⟩
    let y : Fin n := if v = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hxy : x ≠ y := by
      intro he
      have := congrArg Fin.val he
      dsimp only [x, y] at this
      split at this <;> simp_all
    obtain ⟨p, ha, -⟩ := SimpleGraph.exists_parent hc hxy
    rcases ha.2 with h₁ | h₂
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h₁, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h₂, rfl⟩)
  simpa [ends, two_mul] using (List.subperm_of_subset List.nodup_range h).length_le

-- Use the actual neighbour sets and distances to zero. There are at most twice as many
-- rows as input edges, and the list of neighbours in each row has quadratic bit length.
private theorem complete {d n k : ℕ} {E : Edges} {x : List Bool}
    (hd : 2 ≤ d) (hx : bitDecode x = some (n, E, d, k)) (hw : WellFormed d (n, E, d, k))
    (hf : DegreeBoundedConnectedSubgraphFeasible (n, E, d, k)) :
    ∃ w : Witness, Valid d (n, E, d, k) w.1 w.2 ∧
      (bitEncode w).length ≤ 200 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨T, hsub, hk, hc, hdeg⟩ := hf
  have hdn : d ≤ n := hw.1.2.1
  have hn := hd.trans hdn
  let G := edgeGraph n T
  let root : Fin n := ⟨0, by omega⟩
  let row : Fin n → Row := fun v =>
    (v.val, G.dist root v, (G.neighborFinset v).toList.map Fin.val)
  let R := (List.finRange n).map row
  have hr (v : Fin n) : row v ∈ R := List.mem_map_of_mem (List.mem_finRange v)
  have ht : GraphColoring.WellFormed (n, T, n) := by
    refine ⟨hw.1.1.1.sublist hsub, fun e he => ?_⟩
    obtain ⟨a, b, c, f⟩ := hw.1.1.2 e (hsub.subset he)
    exact ⟨a, b, c, fun h => f (hsub.subset h)⟩
  have count (v : Fin n) : (row v).2.2.length ≤ d := by
    simp only [row, List.length_map, Finset.length_toList,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v
  have hlen : R.length = n := by simp [R]
  refine ⟨(T, R), ⟨hw, ht, hsub.subset, hk, hlen, ?_, ?_⟩, ?_⟩
  · refine ascending_iff.mpr ⟨List.ne_nil_of_mem (hr root), ?_, ?_⟩
    · rw [List.pairwise_map, List.pairwise_map]
      exact List.pairwise_lt_finRange n
    · intro r hr'
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr'
      exact v.isLt
  · intro r hr'
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr'
    refine ⟨count v, ?_, ?_⟩
    · intro e he
      obtain ⟨ha, hb, hne, -⟩ := ht.2 e he
      have adj : G.Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ := ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
      have mem (u w : Fin n) (h : G.Adj u w) : w.val ∈ (row u).2.2 :=
        List.mem_map.mpr ⟨w, Finset.mem_toList.mpr ((G.mem_neighborFinset _ _).mpr h), rfl⟩
      constructor
      · intro h
        exact mem v ⟨e.2, hb⟩ ((Fin.ext h : (⟨e.1, ha⟩ : Fin n) = v) ▸ adj)
      · intro h
        exact mem v ⟨e.1, ha⟩ ((Fin.ext h : (⟨e.2, hb⟩ : Fin n) = v) ▸ adj.symm)
    · by_cases h : v = root
      · exact Or.inl (congrArg Fin.val h)
      obtain ⟨p, ha, hp⟩ := SimpleGraph.exists_parent hc h
      exact Or.inr ⟨row p, hr p, Nat.lt_of_succ_le hp.le, ha.2⟩
  · have hT : T.length ≤ x.length := hsub.length_le.trans (decoded_middle_list_length_le hx)
    have hn' := (vertices_le hn hc).trans (Nat.mul_le_mul_left 2 hT)
    have hencT := GraphColoring.Verification.witness_length_le T n fun e he =>
      ⟨(ht.2 e he).1, (ht.2 e he).2.1⟩
    have hencR : (bitEncode R).length ≤ n * (2 * (4 * n + 2 + n * (2 * n + 1)) + 1) := by
      refine (length_encode_list_le R (B := 4 * n + 2 + n * (2 * n + 1)) ?_).trans_eq
        (by rw [hlen])
      intro r hr'
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr'
      have hv := Nat.size_le.mpr (v.isLt.trans Nat.lt_two_pow_self)
      obtain ⟨p, hpath, he⟩ := hc.exists_path_of_dist root v
      have hdist : G.dist root v < n := by simpa only [he, Fintype.card_fin] using hpath.length_lt
      have hd' := Nat.size_le.mpr (hdist.trans Nat.lt_two_pow_self)
      have hl := bounded_nat_list_encode_length_le (row v).2.2 n ((count v).trans hdn) (by
        intro a ha
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
        exact w.isLt)
      change (delimit (bitEncode v.val) ++ (delimit (bitEncode (G.dist root v)) ++
        bitEncode (row v).2.2)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    change (delimit (bitEncode T) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    apply le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hencT) 1) hencR)
    calc
      _ ≤ 2 * (x.length * (6 * (2 * x.length) + 3)) + 1 +
          2 * x.length * (2 * (4 * (2 * x.length) + 2 +
            2 * x.length * (2 * (2 * x.length) + 1)) + 1) := by
        gcongr
      _ ≤ _ := by ring_nf; omega

/-! ### Reading the certificate on binary frames -/

private abbrev Word := List Bool

private theorem all_iff {α : Type} [BitstringEncoding α] {P : Word → Word → Bool}
    {c x : Word} {l : List α} (h : bitDecode x = some l) (Q : α → Prop)
    (hq : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h fun b a hb =>
    Bool.eq_iff_iff.mpr ((hq b a hb).trans decide_eq_true_iff.symm)]
  simp

private theorem any_iff {α : Type} [BitstringEncoding α] {P : Word → Word → Bool}
    {c x : Word} {l : List α} (h : bitDecode x = some l) (Q : α → Prop)
    (hq : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ l, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) h fun b a hb =>
    Bool.eq_iff_iff.mpr ((hq b a hb).trans decide_eq_true_iff.symm)]
  simp

-- No extra witness is needed for simplicity: use the endpoints themselves as colours.
open GraphColoring.Verification in
private theorem simple_iff {N E : Word} {n : ℕ} {es : Edges} (hn : bitDecode N = some n)
    (he : bitDecode E = some es) :
    gcCheck (gcInst N E) E = true ↔ GraphColoring.WellFormed (n, es, n) := by
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst N E) =
      some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  rw [gcCheck, hg, he]
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun h => ?_⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, beq_self_eq_true, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    true_and, hr, List.all_eq_true, List.forall_mem_map, single_iff, id_eq, allPairs_iff,
    List.pairwise_map]
  refine ⟨⟨em _, fun e he' => ?_⟩, h.1.imp_of_mem fun {e f} hem _ hne => ?_⟩
  · obtain ⟨a, b, c, -⟩ := h.2 e he'
    exact ⟨a, b, a, b, c, c⟩
  · rw [pairOk_iff]
    exact ⟨fun hh => hne (Prod.ext hh.1 hh.2), fun hh =>
      (h.2 e hem).2.2.2 (by rwa [show (e.2, e.1) = f from Prod.ext hh.2 hh.1]),
      id, id, id, id⟩

private def hasArc (t a b : Word) : Bool :=
  anyF (fun p q => decide (decodeNat (firstFrame q) = decodeNat (firstFrame p) ∧
    decodeNat (afterFrame q) = decodeNat (afterFrame p))) (delimit a ++ b) t

private theorem arc_iff {t : Word} {T : Edges} (ht : bitDecode t = some T) (a b : Word) :
    hasArc t a b = true ↔ (decodeNat a, decodeNat b) ∈ T := by
  unfold hasArc
  rw [any_iff ht (fun e => e = (decodeNat a, decodeNat b))]
  · simp
  · intro q e he
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    simp only [firstFrame_delimit, afterFrame_delimit, decide_eq_true_eq,
      Option.some.inj hu, Option.some.inj hv, Prod.ext_iff]

private def hasNumber (l a : Word) : Bool :=
  anyF (fun u v => decide (decodeNat v = decodeNat u)) a l

private theorem number_iff {l : Word} {L : List ℕ} (hl : bitDecode l = some L) (a : Word) :
    hasNumber l a = true ↔ decodeNat a ∈ L := by
  unfold hasNumber
  rw [any_iff hl (fun v => v = decodeNat a)]
  · simp
  · intro q v hv
    rw [decide_eq_true_eq, Option.some.inj hv]

private def covers (r e : Word) : Bool :=
  (!decide (decodeNat (firstFrame e) = decodeNat (firstFrame r)) ||
    hasNumber (afterFrame (afterFrame r)) (afterFrame e)) &&
  (!decide (decodeNat (afterFrame e) = decodeNat (firstFrame r)) ||
    hasNumber (afterFrame (afterFrame r)) (firstFrame e))

-- The context contains the selected edges and the row looking for a parent.
private def isParent (ctx s : Word) : Bool :=
  let r := afterFrame ctx
  let t := firstFrame ctx
  decide (decodeNat (firstFrame (afterFrame s)) < decodeNat (firstFrame (afterFrame r))) &&
    (hasArc t (firstFrame r) (firstFrame s) || hasArc t (firstFrame s) (firstFrame r))

private def testRow (d : ℕ) (ctx r : Word) : Bool :=
  let t := firstFrame ctx
  !frameLt (bitEncode d) (afterFrame (afterFrame r)) &&
    (allF covers r t && (decide (decodeNat (firstFrame r) = 0) ||
      anyF isParent (delimit t ++ r) (afterFrame ctx)))

private theorem testRow_iff {t rs b : Word} {T : Edges} {R : List Row} {r : Row}
    (ht : bitDecode t = some T) (hrs : bitDecode rs = some R) (hb : bitDecode b = some r) (d : ℕ) :
    testRow d (delimit t ++ rs) b = true ↔ Fits d T R r := by
  obtain ⟨hv, hrest⟩ := decode_pair_fields hb
  obtain ⟨hd, hl⟩ := decode_pair_fields hrest
  have hd' : decodeNat (bitEncode d) = d := Option.some.inj (bitDecode_bitEncode d)
  simp only [testRow, Fits, firstFrame_delimit, afterFrame_delimit, frameLt_decode hl, hd',
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Bool.or_eq_true,
    decide_eq_true_eq, Option.some.inj hv]
  refine and_congr_right fun _ => and_congr (all_iff ht _ ?_) (or_congr_right (any_iff hrs _ ?_))
  · intro w e he
    obtain ⟨ha, hb'⟩ := decode_pair_fields he
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, number_iff hl, Option.some.inj ha, Option.some.inj hb',
      Option.some.inj hv, imp_iff_not_or]
  · intro w s hs
    obtain ⟨hu, htail⟩ := decode_pair_fields hs
    simp only [isParent, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.or_eq_true, arc_iff ht, decide_eq_true_eq, Option.some.inj hu, Option.some.inj hv,
      Option.some.inj hd, Option.some.inj (decode_pair_fields htail).1]

-- Compare consecutive keys, with a final upper bound supplied by the instance.
private def ordered (N rs : Word) : Bool :=
  all2 (fun _ a b => decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))) [] rs
    (afterFrame rs ++ delimit (delimit N ++ [false]))

private theorem ordered_eq {N rs : Word} {n : ℕ} {R : List Row}
    (hn : bitDecode N = some n) (hr : bitDecode rs = some R) :
    ordered N rs = ascending Prod.fst R (n, 0, []) := by
  let last := delimit N ++ [false]
  have hlast : bitDecode (α := Row) last = some (n, 0, []) := by
    unfold last
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn]
    rfl
  have hnext : bitDecode (α := List Row) (afterFrame rs ++ delimit last) =
      some (R.tail ++ [(n, 0, [])]) := by
    obtain ⟨blocks, hblocks, hm⟩ := Option.bind_eq_some_iff.mp hr
    have htail : List.mapM (bitDecode (α := Row)) blocks.tail = some R.tail := by
      cases List.mapM_eq_some_iff_forall₂.mp hm with
      | nil => rfl
      | cons _ h => exact List.mapM_eq_some_iff_forall₂.mpr h
    have hb : undelimitBlocks (afterFrame rs ++ delimit last) = some (blocks.tail ++ [last]) := by
      rw [blocks_decode_sound hblocks, ← undelimitBlocks_flatten_delimit (blocks.tail ++ [last])]
      cases blocks <;> simp [afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [hb, Option.bind_some, List.mapM_append, htail, List.mapM_cons, hlast]
    rfl
  unfold ordered ascending
  refine all2_decode (Q := fun a b : Row => decide (a.1 < b.1)) hr hnext fun x y a b ha hb => ?_
  rw [Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields hb).1]

private def enough (k t : Word) : Bool := frameLt k t || frameCountEq k t

private theorem enough_iff {k t : Word} {K : ℕ} {T : Edges} (hk : bitDecode k = some K)
    (ht : bitDecode t = some T) : enough k t = true ↔ K ≤ T.length := by
  simp only [enough, frameLt_decode ht, frameCountEq_decode ht, Option.some.inj hk,
    Bool.or_eq_true, decide_eq_true_eq]
  omega

private def check (d : ℕ) (N E D K t rs : Word) : Bool :=
  ((GraphColoring.Verification.gcCheck (gcInst N E) E &&
    (!decide (decodeNat N < decodeNat D) && (!K.isEmpty && enough K E))) &&
    decide (decodeNat D = decodeNat (bitEncode d))) &&
  (GraphColoring.Verification.gcCheck (gcInst N t) t &&
    (allF (fun es e => hasArc es (firstFrame e) (afterFrame e)) E t &&
    (enough K t && (frameCountEq N rs &&
    (ordered N rs && allF (testRow d) (delimit t ++ rs) rs)))))

private def verify (d : ℕ) (p : Word × Word) : Bool :=
  let x := p.1
  let w := p.2
  let rest := afterFrame (afterFrame x)
  (bitDecode (α := DegreeBoundedConnectedSubgraphInstance) x).isSome &&
    ((bitDecode (α := Witness) w).isSome &&
    check d (firstFrame x) (firstFrame (afterFrame x)) (firstFrame rest) (afterFrame rest)
      (firstFrame w) (afterFrame w))

private theorem verify_iff {x w : Word} {i : DegreeBoundedConnectedSubgraphInstance} {c : Witness}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) (d : ℕ) :
    verify d (x, w) = true ↔ Valid d i c.1 c.2 := by
  obtain ⟨n, E, D, K⟩ := i
  obtain ⟨T, R⟩ := c
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hd, hk⟩ := decode_pair_fields h₂
  obtain ⟨ht, hr⟩ := decode_pair_fields hw
  have hpos : (afterFrame (afterFrame (afterFrame x))).isEmpty = false ↔ 0 < K := by
    rw [List.isEmpty_eq_false_iff, Nat.pos_iff_ne_zero, ← Option.some.inj hk, ne_eq, ne_eq,
      decodeNat_eq_zero_iff]
  have hsub : allF (fun es e => hasArc es (firstFrame e) (afterFrame e))
      (firstFrame (afterFrame x)) (firstFrame w) = true ↔ T ⊆ E := by
    refine all_iff ht (fun e => e ∈ E) fun b e hb => ?_
    rw [arc_iff he, Option.some.inj (decode_pair_fields hb).1,
      Option.some.inj (decode_pair_fields hb).2]
  have hrows := all_iff (P := testRow d) (c := delimit (firstFrame w) ++ afterFrame w) hr
    (Fits d T R) (fun _ _ hb => testRow_iff ht hr hb d)
  have hconst : decodeNat (bitEncode d) = d := Option.some.inj (bitDecode_bitEncode d)
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    simple_iff hn he, simple_iff hn ht, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    hpos, enough_iff hk he, enough_iff hk ht, decide_eq_true_eq, hconst, hsub, hrows,
    frameCountEq_decode hr, ordered_eq hn hr, Option.some.inj hn, Option.some.inj hd]
  rfl

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyArc {t a b : Word → Word} (ht : IsPolyTime t) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => hasArc (t x) (a x) (b x) := by
  unfold hasArc
  refine polyAnyF ?_ (polyPack ha hb) ht
  simp only [Bool.decide_and]
  exact combine Bool.and
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))

private theorem polyNumber {l a : Word → Word} (hl : IsPolyTime l) (ha : IsPolyTime a) :
    IsPolyTime fun x => hasNumber (l x) (a x) := by
  unfold hasNumber
  refine polyAnyF ?_ ha hl
  exact polyNatEq polyAfterFrame polyFirstFrame

private theorem polyRow (d : ℕ) :
    IsPolyTime fun x => testRow d (firstFrame x) (afterFrame x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hlist := (f.comp a).comp a
  have hcov : IsPolyTime fun x => covers (firstFrame x) (afterFrame x) :=
    combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq (a.comp f) (f.comp f))) (polyNumber hlist (a.comp a)))
      (combine Bool.or (polyNotB (polyNatEq (a.comp a) (f.comp f))) (polyNumber hlist (a.comp f)))
  have hpar : IsPolyTime fun x => isParent (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatLt ((a.comp a).comp f) (hlist.comp f))
      (combine Bool.or (polyArc (f.comp f) ((f.comp a).comp f) (a.comp f))
        (polyArc (f.comp f) (a.comp f) ((f.comp a).comp f)))
  exact combine Bool.and (polyNotB (polyFrameLt (polyConst (bitEncode d)) ((a.comp a).comp a)))
    (combine Bool.and (polyAllF hcov a (f.comp f))
      (combine Bool.or (polyNatEq (a.comp f) (polyConst []))
        (polyAnyF hpar (polyPack (f.comp f) a) (f.comp a))))

private theorem polyOrdered {N rs : Word → Word} (hn : IsPolyTime N) (hr : IsPolyTime rs) :
    IsPolyTime fun x => ordered (N x) (rs x) := by
  unfold ordered
  refine polyAll2 ?_ (polyConst []) hr (StreamScan.polyAppend (hr.comp polyAfterFrame)
    ((polyPack hn (polyConst [false])).comp StreamScan.polyDelimit))
  exact polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem polyCheck (d : ℕ) {N E D K t rs : Word → Word} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hd : IsPolyTime D) (hk : IsPolyTime K) (ht : IsPolyTime t)
    (hr : IsPolyTime rs) : IsPolyTime fun x => check d (N x) (E x) (D x) (K x) (t x) (rs x) := by
  have simple {l : Word → Word} (hl : IsPolyTime l) : IsPolyTime fun x =>
      GraphColoring.Verification.gcCheck (gcInst (N x) (l x)) (l x) :=
    (StreamScan.polyPair (StreamScan.polyAppend (StreamScan.polyAppend
      (hn.comp StreamScan.polyDelimit) (hl.comp StreamScan.polyDelimit)) hn) hl).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have size {l : Word → Word} (hl : IsPolyTime l) : IsPolyTime fun x => enough (K x) (l x) :=
    combine Bool.or (polyFrameLt hk hl) (polyFrameCountEq hk hl)
  have wf := combine Bool.and (combine Bool.and (simple he)
    (combine Bool.and (polyNotB (polyNatLt hn hd))
      (combine Bool.and (polyNotB (hk.comp polyIsEmpty)) (size he))))
    (polyNatEq hd (polyConst (bitEncode d)))
  have sub := polyAllF (P := fun es e => hasArc es (firstFrame e) (afterFrame e))
    (polyArc polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)) he ht
  have rows := combine Bool.and (polyFrameCountEq hn hr) (combine Bool.and (polyOrdered hn hr)
    (polyAllF (polyRow d) (polyPack ht hr) hr))
  exact combine Bool.and wf (combine Bool.and (simple ht)
    (combine Bool.and sub (combine Bool.and (size ht) rows)))

private theorem polyVerify (d : ℕ) : IsPolyTime (verify d) := by
  have u : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp u
  have w := polyAfterFrame.comp u
  have a := polyAfterFrame
  have f := polyFirstFrame
  have rest := (x.comp a).comp a
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have edges := polyDecodable_list pair
  have inst : PolyDecodable DegreeBoundedConnectedSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges pair)
  have cert : PolyDecodable Witness := polyDecodable_prod edges (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_nat))))
  have test := polyCheck d (x.comp f) ((x.comp a).comp f) (rest.comp f) (rest.comp a)
    (w.comp f) (w.comp a)
  refine polyFromRaw (combine Bool.and (inst _ x) (combine Bool.and (cert _ w) test)) ?_
  rintro ⟨i, c⟩
  rw [show bitEncode (i, c) = delimit (bitEncode i) ++ bitEncode c from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP for every fixed degree bound `d ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem degreeBoundedConnectedSubgraphFixedD_mem_NP (d : ℕ) (hd : 2 ≤ d) :
    degreeBoundedConnectedSubgraphFixedDDec d ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify d, polyVerify d, fun x => ?_⟩
  cases hx : bitDecode (α := DegreeBoundedConnectedSubgraphInstance) x with
  | none => simp [degreeBoundedConnectedSubgraphFixedDDec, hx, verify]
  | some i =>
    obtain ⟨n, E, D, K⟩ := i
    simp only [degreeBoundedConnectedSubgraphFixedDDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hD : D = d := hw.2
      subst D
      obtain ⟨c, hc, hl⟩ := complete hd hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (verify_iff hx (bitDecode_bitEncode c) d).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      have hw : (bitDecode (α := Witness) w).isSome = true := by
        have h := hv
        simp only [verify, Bool.and_eq_true] at h
        exact h.2.1
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw
      have h := (verify_iff hx hc d).mp hv
      have hD : D = d := h.1.2
      subst D
      exact ⟨h.1, sound h⟩

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD
