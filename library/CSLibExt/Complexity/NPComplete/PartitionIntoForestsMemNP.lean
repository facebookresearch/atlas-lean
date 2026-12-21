/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoForestsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ForestAdjMatrixRank

/-!
# PARTITION INTO FORESTS belongs to NP

Label each vertex with a block, a rank and a parent. Within a block, every edge must go
from a higher-ranked vertex to its parent. A highest-ranked vertex of a cycle would then
have two different parents. Conversely, repeatedly removing leaves supplies such labels.

The vertex count is binary, so only edge endpoints are listed. Isolated vertices may join
block zero. A separate GRAPH COLORING certificate with as many colours as vertices checks
that the input edge list is well formed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (gcInst length_encode_list_le)

/-! ### Ranked parents -/

private theorem rankedParents {V : Type} [Finite V] {G : SimpleGraph V} (h : G.IsAcyclic) :
    ∃ (d : V → ℕ) (p : V → V), (∀ v, d v ≤ G.edgeSet.ncard) ∧
      ∀ v w, G.Adj v w → (d w < d v ∧ p v = w) ∨ (d v < d w ∧ p w = v) := by
  classical
  induction hm : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ m ih =>
  by_cases he : G = ⊥
  · exact ⟨fun _ => 0, id, fun _ => Nat.zero_le _, fun v w a => by simp [he] at a⟩
  obtain ⟨u, v, hv⟩ := h.exists_leaf he
  have hlt : G.deleteIncidenceSet v < G := by
    refine lt_of_le_not_ge (G.deleteIncidenceSet_le v) fun hle => ?_
    exact (SimpleGraph.deleteIncidenceSet_adj.mp (hle ((hv u).mpr rfl))).2.1 rfl
  have hn := Set.ncard_lt_ncard (SimpleGraph.edgeSet_ssubset_edgeSet.mpr hlt) (Set.toFinite _)
  rw [hm] at hn
  obtain ⟨d, p, hd, hp⟩ := ih _ hn (h.anti hlt.le) rfl
  refine ⟨fun x => if x = v then m else d x, fun x => if x = v then u else p x,
    fun x => ?_, fun x y a => ?_⟩
  · by_cases e : x = v <;> simp [e, (hd x).trans hn.le]
  · by_cases hx : x = v
    · subst x
      left
      simpa [a.ne.symm] using And.intro ((hd y).trans_lt hn) ((hv y).mp a).symm
    by_cases hy : y = v
    · subst y
      right
      simpa [hx] using And.intro ((hd x).trans_lt hn) ((hv x).mp a.symm).symm
    simpa [hx, hy] using hp x y (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨a, hx, hy⟩)

private theorem forestOfRanks {V : Type} {G : SimpleGraph V} (d : V → ℕ)
    (unique : ∀ v w z, G.Adj v w → G.Adj v z → d w ≤ d v → d z ≤ d v → w = z) :
    G.IsAcyclic := by
  classical
  intro a c hc
  obtain ⟨v, hv, hmax⟩ := c.support.toFinset.exists_max_image d
    ⟨a, List.mem_toFinset.mpr c.start_mem_support⟩
  have hmem := List.mem_toFinset.mp hv
  let q := c.rotate v hmem
  have hq : q.IsCycle := hc.rotate hmem
  have le (i : ℕ) : d (q.getVert i) ≤ d v :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff v hmem).mp (q.getVert_mem_support i)))
  exact hq.snd_ne_penultimate (unique v _ _ (q.adj_snd hq.not_nil)
    (q.adj_penultimate hq.not_nil).symm (le 1) (le (q.length - 1)))

/-! ### The certificate on decoded data -/

/-- `((vertex, block), rank, parent)`. Multiple occurrences must agree. -/
private abbrev Row := (ℕ × ℕ) × ℕ × ℕ

private abbrev Certificate := List (ℕ × ℕ) × List Row

private def agree (a b : Row) : Bool :=
  !decide (a.1.1 = b.1.1) || (decide (a.1.2 = b.1.2) && decide (a.2.1 = b.2.1) &&
    decide (a.2.2 = b.2.2))

private def link (a b : Row) : Bool :=
  !decide (a.1.2 = b.1.2) ||
    (decide (b.2.1 < a.2.1) && decide (a.2.2 = b.1.1) ||
      decide (a.2.1 < b.2.1) && decide (b.2.2 = a.1.1))

private def check (i : PartitionIntoForestsInstance) (w : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 w.1 &&
    (!decide (i.2.2 = 0) && !decide (i.1 < i.2.2)) &&
    w.2.all (fun a => decide (a.1.2 < i.2.2) && w.2.all (agree a)) &&
    i.2.1.all fun e => w.2.any fun a => decide (a.1.1 = e.1) &&
      w.2.any fun b => decide (b.1.1 = e.2) && link a b

private theorem sound {n K : ℕ} {es cs : List (ℕ × ℕ)} {rs : List Row}
    (h : check (n, es, K) (cs, rs) = true) :
    WellFormed (n, es, K) ∧ PartitionIntoForestsFeasible (n, es, K) := by
  classical
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨hg, hK, hn⟩, hr⟩, he⟩ := h
  have hpos := Nat.pos_of_ne_zero hK
  refine ⟨⟨(GraphColoring.Verification.sound hg).1, hpos, le_of_not_gt hn⟩, ?_⟩
  have pick (v : ℕ) : ∃ r : Row, r.1.2 < K ∧ ∀ a ∈ rs, a.1.1 = v → a = r := by
    by_cases hv : ∃ b ∈ rs, b.1.1 = v
    · obtain ⟨b, hb, rfl⟩ := hv
      refine ⟨b, (hr b hb).1, fun a ha hab => ?_⟩
      have eq := (hr a ha).2 b hb
      simp only [agree, hab, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at eq
      exact Prod.ext (Prod.ext hab eq.1.1) (Prod.ext eq.1.2 eq.2)
    exact ⟨((v, 0), 0, 0), hpos, fun a ha e => (hv ⟨a, ha, e⟩).elim⟩
  choose r bound get using pick
  let c : Fin n → Fin K := fun v => ⟨(r v).1.2, bound v⟩
  have down (u v : Fin n) (huv : (u.val, v.val) ∈ es) (hc : c u = c v) :
      ((r v).2.1 < (r u).2.1 ∧ (r u).2.2 = v.val) ∨
      ((r u).2.1 < (r v).2.1 ∧ (r v).2.2 = u.val) := by
    obtain ⟨a, ha, ea, b, hb, eb, l⟩ := he _ huv
    have hcol : (a.1.2 = b.1.2) := by
      rw [get _ a ha ea, get _ b hb eb]
      exact congrArg Fin.val hc
    simp only [link, hcol, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ea, eb] at l
    rw [← get u a ha ea, ← get v b hb eb]
    exact l
  refine ⟨K, le_rfl, c, fun j => forestOfRanks (fun u => (r u.val.val).2.1) ?_⟩
  have parent (u v : {v | c v = j}) (a : (Graph (n, es, K)).Adj u.val v.val)
      (hle : (r v.val).2.1 ≤ (r u.val).2.1) : (r u.val).2.2 = v.val.val := by
    have eq : c u.val = c v.val := u.property.trans v.property.symm
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at a
    rcases a.2 with h | h
    · exact ((down u.val v.val h eq).resolve_right fun e => hle.not_gt e.1).2
    · exact ((down v.val u.val h eq.symm).resolve_left fun e => hle.not_gt e.1).2
  intro u v w hv hw lv lw
  exact Subtype.ext (Fin.ext ((parent u v hv lv).symm.trans (parent u w hw lw)))

private theorem complete {n K : ℕ} {es : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode x = some ((n, es, K) : PartitionIntoForestsInstance))
    (hw : WellFormed (n, es, K)) (hf : PartitionIntoForestsFeasible (n, es, K)) :
    ∃ w, check (n, es, K) w = true ∧ (bitEncode w).length ≤ 120 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨hg, hpos, hkn⟩ := hw
  obtain ⟨k, hk, c, hc⟩ := hf
  dsimp only at hg hpos hkn hk c hc
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨cs, hcs, hl, hb⟩ := GraphColoring.Verification.complete hg hcol
  choose d p hd hp using fun j => rankedParents (hc j)
  let label (v : Fin n) : Row := ((v.val, (c v).val), d (c v) ⟨v, rfl⟩,
    (p (c v) ⟨v, rfl⟩).val.val)
  have label_eq (v : Fin n) (j : Fin k) (e : c v = j) :
      label v = ((v.val, j.val), d j ⟨v, e⟩, (p j ⟨v, e⟩).val.val) := by
    subst j
    rfl
  have linked (u v : Fin n) (a : (Graph (n, es, K)).Adj u v) : link (label u) (label v) = true := by
    by_cases e : c u = c v
    · rw [label_eq u (c v) e, label_eq v (c v) rfl]
      simp only [link, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      rcases hp (c v) ⟨u, e⟩ ⟨v, rfl⟩ a with ⟨lt, eq⟩ | ⟨lt, eq⟩
      · exact Or.inl ⟨lt, congrArg (fun w => w.val.val) eq⟩
      · exact Or.inr ⟨lt, congrArg (fun w => w.val.val) eq⟩
    simp [link, label, show (c u).val ≠ (c v).val from fun h => e (Fin.ext h)]
  let row (v : ℕ) : Row := if h : v < n then label ⟨v, h⟩ else ((v, 0), 0, 0)
  let ends := es.map Prod.fst ++ es.map Prod.snd
  let rs := ends.map row
  have inRange (v : ℕ) (hv : v ∈ ends) : v < n := by
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hg.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hg.2 e he).2.1
  have rows (a : Row) (ha : a ∈ rs) : ∃ v : Fin n, a = label v := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨v, inRange v hv⟩, dite_eq_left (inRange v hv)⟩
  refine ⟨(cs, rs), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨hcs, hpos.ne', not_lt.mpr hkn⟩, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨v, rfl⟩ := rows a ha
      refine ⟨(c v).isLt.trans_le hk, fun b hb' => ?_⟩
      obtain ⟨u, rfl⟩ := rows b hb'
      by_cases e : v.val = u.val
      · rw [Fin.ext e]; simp [agree]
      simp [agree, label, e]
    · rintro ⟨u, v⟩ he
      obtain ⟨hu, hv, hne, -⟩ := hg.2 (u, v) he
      let a : Fin n := ⟨u, hu⟩
      let b : Fin n := ⟨v, hv⟩
      have adj : (Graph (n, es, K)).Adj a b := by
        simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun e => hne (congrArg Fin.val e), Or.inl he⟩
      refine ⟨label a, List.mem_map.mpr ⟨u, ?_, dite_eq_left hu⟩, rfl,
        label b, List.mem_map.mpr ⟨v, ?_, dite_eq_left hv⟩, rfl, linked a b adj⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨(u, v), he, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(u, v), he, rfl⟩)
  · have hr : (bitEncode rs).length ≤ rs.length * (2 * (9 * n.size + 4) + 1) := by
      apply length_encode_list_le
      intro a ha
      obtain ⟨v, rfl⟩ := rows a ha
      have hcard : Nat.card {u : Fin n | c u = c v} ≤ n := by
        simpa using Nat.card_le_card_of_injective
          (fun u : {u : Fin n | c u = c v} => u.val) Subtype.val_injective
      have hdepth := (hd (c v) ⟨v, rfl⟩).trans
        ((Nat.le.intro (hc (c v)).ncard_edgeSet_add_card_connectedComponent).trans hcard)
      have hv := Nat.size_le_size v.isLt.le
      have hblock := Nat.size_le_size ((c v).isLt.le.trans (hk.trans hkn))
      have hd' := Nat.size_le_size hdepth
      have hp' := Nat.size_le_size (p (c v) ⟨v, rfl⟩).val.isLt.le
      change (delimit (bitEncode (label v).1) ++ bitEncode (label v).2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only [label]
      omega
    have he := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hs : n.size ≤ x.length + 1 := by
      have hN : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
      have hlen := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hN,
        BinaryNatEncoding.length_encodeNat] at hlen
      have := length_frames x
      omega
    have hc' := GraphColoring.Verification.witness_length_le cs _ hb
    rw [hl] at hc'
    simp only [rs, ends, List.length_map, List.length_append] at hr
    change (delimit (bitEncode cs) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith [Nat.mul_le_mul he hs, Nat.mul_self_le_mul_self he]

/-! ### Reading the certificate from frames -/

private def readRow (a : List Bool) : Row :=
  ((decodeNat (firstFrame (firstFrame a)), decodeNat (afterFrame (firstFrame a))),
    decodeNat (firstFrame (afterFrame a)), decodeNat (afterFrame (afterFrame a)))

private theorem readRow_eq {a : List Bool} {r : Row} (h : bitDecode a = some r) :
    readRow a = r := by
  obtain ⟨⟨v, j⟩, d, p⟩ := r
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨hv, hj⟩ := decode_pair_fields h₁
  obtain ⟨hd, hp⟩ := decode_pair_fields h₂
  simp only [readRow, Option.some.inj hv, Option.some.inj hj, Option.some.inj hd,
    Option.some.inj hp]

-- Check the block bound and consistency against all other rows.
private def rowCheck (c a : List Bool) : Bool :=
  decide ((readRow a).1.2 < decodeNat (firstFrame c)) &&
    allF (fun b r => agree (readRow b) (readRow r)) a (afterFrame c)

-- Once a first endpoint row has been chosen, find a compatible second endpoint row.
private def secondCheck (c b : List Bool) : Bool :=
  decide ((readRow b).1.1 = decodeNat (firstFrame c)) && link (readRow (afterFrame c)) (readRow b)

private def firstCheck (c a : List Bool) : Bool :=
  decide ((readRow a).1.1 = decodeNat (firstFrame (firstFrame c))) &&
    anyF secondCheck (delimit (afterFrame (firstFrame c)) ++ a) (afterFrame c)

private def edgeCheck (rs e : List Bool) : Bool := anyF firstCheck (delimit e ++ rs) rs

private def fields (N E K C R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C &&
    (!decide (decodeNat K = 0) && !decide (decodeNat N < decodeNat K)) &&
    allF rowCheck (delimit K ++ R) R && allF edgeCheck R E

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoForestsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_eq {x w : List Bool} {i : PartitionIntoForestsInstance} {z : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some z) : verify (x, w) = check i z := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, rs⟩ := z
  obtain ⟨hN, ht⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields ht
  obtain ⟨hC, hR⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, check,
    GraphColoring.Verification.gcCheck, gcInst, List.append_assoc,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hN, hE, hC, Option.map_some, Option.some.inj hK, Option.some.inj hN]
  congr 1
  · congr 1
    refine allF_decode hR fun a r ha => ?_
    simp only [rowCheck, firstFrame_delimit, afterFrame_delimit, Option.some.inj hK, readRow_eq ha]
    congr 1
    exact allF_decode hR fun b s hb => by rw [readRow_eq ha, readRow_eq hb]
  · refine allF_decode hE fun e p he => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    unfold edgeCheck
    refine anyF_decode hR fun a r ha => ?_
    simp only [firstCheck, firstFrame_delimit, afterFrame_delimit, readRow_eq ha,
      Option.some.inj hu]
    congr 1
    refine anyF_decode hR fun b s hb => ?_
    simp only [secondCheck, firstFrame_delimit, afterFrame_delimit, readRow_eq ha, readRow_eq hb,
      Option.some.inj hv]

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyRowCheck : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have v := f.comp f
  have j := f.comp a
  have d := a.comp f
  have p := a.comp a
  have ha : IsPolyTime fun s => agree (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq (f.comp v) (a.comp v)))
      (combine Bool.and (combine Bool.and (polyNatEq (f.comp j) (a.comp j))
        (polyNatEq (f.comp d) (a.comp d))) (polyNatEq (f.comp p) (a.comp p)))
  exact combine Bool.and (polyNatLt (a.comp j) v)
    (polyAllF (P := fun b r => agree (readRow b) (readRow r)) ha a j)

private theorem polyEdgeCheck : IsPolyTime fun s => edgeCheck (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have v := f.comp f
  have j := f.comp a
  have d := a.comp f
  have p := a.comp a
  have hs : IsPolyTime fun s => secondCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (a.comp v) v)
      (combine Bool.or (polyNotB (polyNatEq (j.comp j) (a.comp j)))
        (combine Bool.or
          (combine Bool.and (polyNatLt (a.comp d) (j.comp d)) (polyNatEq (j.comp p) (a.comp v)))
          (combine Bool.and (polyNatLt (j.comp d) (a.comp d)) (polyNatEq (a.comp p) (j.comp v)))))
  have ht : IsPolyTime fun s => firstCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (a.comp v) (v.comp f)) (polyAnyF hs (polyPack (v.comp a) a) j)
  exact polyAnyF ht (polyPack a f) f

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem polyFields {N E K C R : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K)
    (hc : IsPolyTime C) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (R s) := by
  have hg := (polyPair (polyAppend (polyPack hn (he.comp polyDelimit)) hn) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hz := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hb := combine Bool.and (polyNotB (polyNatEq hk hz)) (polyNotB (polyNatLt hn hk))
  exact combine Bool.and (combine Bool.and (combine Bool.and hg hb)
    (polyAllF polyRowCheck (polyPack hk hr) hr)) (polyAllF polyEdgeCheck hr he)

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem polyVerify : IsPolyTime verify := by
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have t := x.comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable PartitionIntoForestsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pair)
      polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list pair)
    (polyDecodable_list (polyDecodable_prod pair pair))
  have hf := polyFields (x.comp polyFirstFrame) (t.comp polyFirstFrame) (t.comp polyAfterFrame)
    (w.comp polyFirstFrame) (w.comp polyAfterFrame)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) hf)
  rintro ⟨s, z⟩
  rw [show bitEncode (s, z) = delimit (bitEncode s) ++ bitEncode z from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **PARTITION INTO FORESTS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoForests_mem_NP :
    partitionIntoForestsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 120 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoForestsInstance) x with
  | none => simp [partitionIntoForestsDec, verify, hx]
  | some i =>
    simp only [partitionIntoForestsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, hz, hl⟩ := complete hx hw hf
      exact ⟨bitEncode z, by simpa using hl, (verify_eq hx (bitDecode_bitEncode z)).trans hz⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some z => exact sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests
