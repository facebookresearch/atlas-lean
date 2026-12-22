/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BChromaticNumberDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# B-CHROMATIC NUMBER belongs to NP

Guess the palette size `k`, the colours on the endpoints of each edge, and a list of
`(colour, representative)` pairs in increasing colour order. The sparse GRAPH COLORING
verifier checks the edge list and consistency of the colours. For each two distinct colours
we look for an edge from the first representative, in its claimed colour, to the second
colour. With only one colour there need not be such an edge, so we also check that each
representative is a vertex.

Every nonzero colour has an edge to colour zero. Thus at most `2 |E| + 1` representatives
are needed even when the binary vertex count is large. The verifier scans only explicit
lists, never an interval given by a binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le)
open GraphColoring.Verification (Rec recs ok single_iff colorOf colorOf_rec)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := ℕ × Pairs × Pairs

/-- An edge carrying the two required colours, incident to the first representative. -/
private def hit (p q : ℕ × ℕ) (r : Rec) : Bool :=
  (decide (r.1 = p.2) && decide (r.2.2.1 = p.1) && decide (r.2.2.2 = q.1)) ||
    (decide (r.2.1 = p.2) && decide (r.2.2.2 = p.1) && decide (r.2.2.1 = q.1))

/-- The inner scan is the negation of a universal scan over aligned lists. -/
private def sees (es cs : Pairs) (p q : ℕ × ℕ) : Bool :=
  decide (p.1 = q.1) ||
    !(decide (es.length = cs.length) && (recs es cs).all fun r => !hit p q r)

private def check (i : BChromaticNumberInstance) (c : Certificate) : Bool :=
  ok i.1 c.1 i.2.1 c.2.1 && !decide (c.1 < i.2.2) && decide (c.2.2.length = c.1) &&
    (decide (c.1 = 0) || ascending Prod.fst c.2.2 (c.1, 0)) &&
    c.2.2.all fun p => decide (p.2 < i.1) && c.2.2.all (sees i.2.1 c.2.1 p)

private theorem sees_iff {es cs : Pairs} (hl : es.length = cs.length) (p q : ℕ × ℕ) :
    sees es cs p q = true ↔ p.1 = q.1 ∨ ∃ r ∈ recs es cs, hit p q r = true := by
  simp [sees, hl]

private theorem check_iff (n K k : ℕ) (es cs rs : Pairs) :
    check (n, es, K) (k, cs, rs) = true ↔
      ok n k es cs = true ∧ K ≤ k ∧ rs.length = k ∧
      (k = 0 ∨ ascending Prod.fst rs (k, 0) = true) ∧
      ∀ p ∈ rs, p.2 < n ∧ ∀ q ∈ rs, sees es cs p q = true := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, List.all_eq_true, and_assoc]

/-! ## Recovering a colouring -/

private theorem sound {n K k : ℕ} {es cs rs : Pairs} (h : check (n, es, K) (k, cs, rs) = true) :
    WellFormed (n, es, K) ∧ BChromaticNumberFeasible (n, es, K) := by
  obtain ⟨hg, hk, hlen, ha, hs⟩ := (check_iff ..).mp h
  refine ⟨(GraphColoring.Verification.sound hg).1, k, hk, ?_⟩
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true] at hg
  obtain ⟨⟨⟨hl, hn⟩, hr⟩, hp⟩ := hg
  let f := colorOf (recs es cs)
  have hne : ∀ u v, (u, v) ∈ es → f u ≠ f v := by
    intro u v he
    obtain ⟨r, hmem, hu, hv⟩ := GraphColoring.Verification.mem_es hl he
    obtain ⟨h₁, h₂⟩ := colorOf_rec hr hp hmem
    change r.1 = u at hu
    change r.2.1 = v at hv
    unfold f
    rw [← hu, ← hv, h₁, h₂]
    exact ((single_iff ..).mp (hr r hmem)).2.2.2.2.2
  let c : (Graph (n, es, K)).Coloring (Fin k) := SimpleGraph.Coloring.mk
    (fun v => ⟨f v, GraphColoring.Verification.colorOf_lt hr
      (Nat.pos_of_ne_zero (hn.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt v.isLt)))) _⟩)
    (by
      intro u v huv heq
      change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at huv
      exact huv.2.elim (fun e => hne _ _ e (congrArg Fin.val heq))
        (fun e => hne _ _ e (congrArg Fin.val heq.symm)))
  have cover (a : Fin k) : ∃ v, (a.val, v) ∈ rs := by
    have hk0 := Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)
    obtain ⟨-, hinc, hb⟩ := ascending_iff.mp (ha.resolve_left hk0)
    have hm := mem_of_pairwise hinc (n := k) (by simpa using hb) (by simp [hlen]) a.isLt
    obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm
    exact ⟨v, (show b = a.val from he) ▸ hv⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨v, hv⟩ := cover a
  obtain ⟨hvn, hsee⟩ := hs _ hv
  let u : Fin n := ⟨v, hvn⟩
  have other (b : Fin k) (hb : b ≠ a) : c u = a ∧ ∃ w, (Graph (n, es, K)).Adj u w ∧ c w = b := by
    obtain ⟨y, hy⟩ := cover b
    obtain ⟨r, hmem, hh⟩ := ((sees_iff hl _ _).mp (hsee _ hy)).resolve_left
      (fun he => hb (Fin.ext he.symm))
    obtain ⟨hu, hw, -, -, hd, -⟩ := (single_iff ..).mp (hr r hmem)
    obtain ⟨h₁, h₂⟩ := colorOf_rec hr hp hmem
    have he : (r.1, r.2.1) ∈ es := by
      rw [← GraphColoring.Verification.map_recs es cs hl]
      exact List.mem_map_of_mem hmem
    simp only [hit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
    rcases hh with ⟨⟨heq, hc⟩, hd'⟩ | ⟨⟨heq, hc⟩, hd'⟩
    · refine ⟨Fin.ext ?_, ⟨r.2.1, hw⟩, ?_, Fin.ext (h₂.trans hd')⟩
      · change colorOf (recs es cs) v = a.val
        rw [← heq, h₁, hc]
      · change u ≠ ⟨r.2.1, hw⟩ ∧ ((v, r.2.1) ∈ es ∨ (r.2.1, v) ∈ es)
        exact ⟨fun h' => hd (heq.trans (congrArg Fin.val h')), Or.inl (heq ▸ he)⟩
    · refine ⟨Fin.ext ?_, ⟨r.1, hu⟩, ?_, Fin.ext (h₁.trans hd')⟩
      · change colorOf (recs es cs) v = a.val
        rw [← heq, h₂, hc]
      · change u ≠ ⟨r.1, hu⟩ ∧ ((v, r.1) ∈ es ∨ (r.1, v) ∈ es)
        exact ⟨fun h' => hd ((congrArg Fin.val h').symm.trans heq.symm), Or.inr (heq ▸ he)⟩
  exact ⟨u, Classical.byContradiction fun h' => h' (other (c u) h').1, fun b hb => (other b hb).2⟩

/-! ## Constructing a short certificate -/

/-- Use the given colours themselves, without compressing or renaming the palette. -/
private theorem edge_check {n K k : ℕ} {es : Pairs} (hw : WellFormed (n, es, K))
    (c : (Graph (n, es, K)).Coloring (Fin k)) {f : ℕ → ℕ}
    (hf : ∀ v : Fin n, f v = (c v).val) :
    ok n k es (es.map fun e => (f e.1, f e.2)) = true := by
  simp only [ok, List.length_map, beq_self_eq_true, true_and, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true,
    GraphColoring.Verification.recs_map, List.forall_mem_map,
    GraphColoring.Verification.allPairs_iff, List.pairwise_map]
  refine ⟨⟨or_iff_not_imp_left.mpr fun hn => ?_, ?_⟩, ?_⟩
  · exact Nat.ne_of_gt (Nat.zero_lt_of_lt (c ⟨0, Nat.pos_of_ne_zero hn⟩).isLt)
  · intro e he
    obtain ⟨hu, hv, hd, -⟩ := hw.2 e he
    have hadj : (Graph (n, es, K)).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ :=
      ⟨fun h => hd (congrArg Fin.val h), Or.inl he⟩
    rw [single_iff]
    dsimp only
    rw [show f e.1 = _ from hf ⟨e.1, hu⟩, show f e.2 = _ from hf ⟨e.2, hv⟩]
    exact ⟨hu, hv, Fin.isLt _, Fin.isLt _, hd, fun h => c.valid hadj (Fin.ext h)⟩
  · refine hw.1.imp_of_mem fun {e d} he _ hne => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    dsimp only
    exact ⟨fun h => hne (Prod.ext h.1 h.2),
      fun h => (hw.2 e he).2.2.2 (by rwa [show (e.2, e.1) = d from Prod.ext h.2 h.1]),
      congrArg f, congrArg f, congrArg f, congrArg f⟩

/-- Every colour except possibly zero occurs on an edge, in one orientation or the other. -/
private theorem palette_bound {n K k : ℕ} {es : Pairs}
    {c : (Graph (n, es, K)).Coloring (Fin k)} (hc : IsBColoring c) {f : ℕ → ℕ}
    (hf : ∀ v : Fin n, f v = (c v).val) : k ≤ 2 * es.length + 1 := by
  let l := 0 :: ((es.map fun e => f e.1) ++ (es.map fun e => f e.2))
  have hsub : Finset.range k ⊆ l.toFinset := by
    intro a ha
    have h := Finset.mem_range.mp ha
    simp only [l, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_map]
    by_cases h0 : a = 0
    · exact Or.inl h0
    obtain ⟨v, hv, hs⟩ := hc ⟨a, h⟩
    obtain ⟨w, hadj, -⟩ := hs ⟨0, Nat.zero_lt_of_lt h⟩ (fun he => h0 (congrArg Fin.val he.symm))
    have he : f v = a := (hf v).trans (congrArg Fin.val hv)
    change v ≠ w ∧ ((v.val, w.val) ∈ es ∨ (w.val, v.val) ∈ es) at hadj
    exact Or.inr (hadj.2.imp (fun hm => ⟨_, hm, he⟩) (fun hm => ⟨_, hm, he⟩))
  simpa [l, two_mul] using (Finset.card_le_card hsub).trans (List.toFinset_card_le l)

private theorem short {n K k : ℕ} {es cs rs : Pairs} {x : List Bool}
    (hx : bitDecode x = some ((n, es, K) : BChromaticNumberInstance))
    (hk : k ≤ 2 * es.length + 1) (hl : cs.length = es.length)
    (hb : ∀ p ∈ cs, p.1 < k ∧ p.2 < k) (hr : rs.length = k)
    (hrep : ∀ p ∈ rs, p.1 < k ∧ p.2 < n) :
    (bitEncode (k, cs, rs)).length ≤ 80 * (x.length + 1) ^ 2 := by
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length := by
    obtain ⟨p, t, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← Option.some.inj hp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
      length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    omega
  have hs : k.size ≤ 2 * x.length + 2 := Nat.size_le.mpr
    (lt_trans (by omega : k < 2 * x.length + 2) Nat.lt_two_pow_self)
  have hc := GraphColoring.Verification.witness_length_le cs k hb
  rw [hl] at hc
  have hR : (bitEncode rs).length ≤ rs.length * (2 * (5 * x.length + 5) + 1) := by
    apply length_encode_list_le
    intro p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (hrep p hp).1.le
    have := Nat.size_le_size (hrep p hp).2.le
    omega
  rw [hr] at hR
  change (delimit (bitEncode k) ++ (delimit (bitEncode cs) ++ bitEncode rs)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have h₁ := Nat.mul_le_mul hm (show 6 * k + 3 ≤ 12 * x.length + 9 by omega)
  have h₂ := Nat.mul_le_mul_right (2 * (5 * x.length + 5) + 1)
    (show k ≤ 2 * x.length + 1 by omega)
  nlinarith

private theorem complete {x : List Bool} {n K : ℕ} {es : Pairs}
    (hx : bitDecode x = some ((n, es, K) : BChromaticNumberInstance))
    (hw : WellFormed (n, es, K)) (h : BChromaticNumberFeasible (n, es, K)) :
    ∃ d : Certificate, check (n, es, K) d = true ∧
      (bitEncode d).length ≤ 80 * (x.length + 1) ^ 2 := by
  obtain ⟨k, hk, c, hc⟩ := h
  let f := fun v : ℕ => if hv : v < n then (c ⟨v, hv⟩).val else 0
  have hf (v : Fin n) : f v = (c v).val := by simp [f, v.isLt]
  let g := fun e : ℕ × ℕ => (f e.1, f e.2)
  have hsize := palette_bound hc hf
  choose rep hcol hadj using hc
  let rs := List.ofFn fun a : Fin k => (a.val, (rep a).val)
  have hmap : rs.map Prod.fst = List.range k := by
    apply List.ext_getElem <;> simp [rs]
  have hlen : rs.length = k := by simp [rs]
  have hb : ∀ p ∈ rs, p.1 < k ∧ p.2 < n := by
    intro p hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨a.isLt, (rep a).isLt⟩
  refine ⟨(k, es.map g, rs), (check_iff ..).mpr
    ⟨edge_check hw c hf, hk, hlen, ?_, ?_⟩,
    short hx hsize (List.length_map ..) ?_ hlen hb⟩
  · refine or_iff_not_imp_left.mpr fun hk0 => ascending_iff.mpr
      ⟨fun he => hk0 (by simpa [he] using hlen.symm), hmap ▸ List.pairwise_lt_range, ?_⟩
    exact fun p hp => (hb p hp).1
  · intro p hp
    refine ⟨(hb p hp).2, fun q hq => ?_⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hq
    apply (sees_iff (List.length_map ..).symm _ _).mpr
    by_cases hba : b = a
    · exact Or.inl (congrArg Fin.val hba.symm)
    obtain ⟨w, he, hw'⟩ := hadj a b hba
    change rep a ≠ w ∧ (((rep a).val, w.val) ∈ es ∨ (w.val, (rep a).val) ∈ es) at he
    right
    rw [GraphColoring.Verification.recs_map]
    rcases he.2 with h' | h'
    · exact ⟨_, List.mem_map_of_mem h', by simp [hit, g, hf, hcol, hw']⟩
    · exact ⟨_, List.mem_map_of_mem h', by simp [hit, g, hf, hcol, hw']⟩
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu, hv, -⟩ := hw.2 e he
    simp [g, f, hu, hv]

/-! ## Checking the raw bit strings -/

private def readPair (x : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame x), decodeNat (afterFrame x))

/-- Compare one edge and its colour pair with the two representative records in `s`. -/
private def missRaw (s e d : List Bool) : Bool :=
  !hit (readPair (firstFrame s)) (readPair (afterFrame s))
    ((readPair e).1, (readPair e).2, readPair d)

/-- The context holds the first representative followed by the edge and colour lists. -/
private def seesRaw (s q : List Bool) : Bool :=
  decide ((readPair (firstFrame s)).1 = (readPair q).1) ||
    !all2 missRaw (delimit (firstFrame s) ++ q) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))

/-- The context holds the vertex count, representatives, edges and colours. -/
private def rowRaw (s p : List Bool) : Bool :=
  decide ((readPair p).2 < decodeNat (firstFrame s)) &&
    allF seesRaw (delimit p ++ afterFrame (afterFrame s)) (firstFrame (afterFrame s))

private def increasingRaw (_s p q : List Bool) : Bool :=
  decide ((readPair p).1 < (readPair q).1)

private def fields (N E K D C R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ D)) C &&
    !decide (decodeNat D < decodeNat K) && frameCountEq D R &&
    (D.isEmpty || all2 increasingRaw [] R (afterFrame R ++ delimit (delimit D))) &&
    allF rowRaw (delimit N ++ (delimit R ++ (delimit E ++ C))) R

private def raw (x w : List Bool) : Bool :=
  fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BChromaticNumberInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem readPair_eq {x : List Bool} {p : ℕ × ℕ} (h : bitDecode x = some p) :
    readPair x = p :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem seesRaw_eq {E C P Q : List Bool} {es cs : Pairs} {p q : ℕ × ℕ}
    (he : bitDecode E = some es) (hc : bitDecode C = some cs) (hp : bitDecode P = some p)
    (hq : bitDecode Q = some q) :
    seesRaw (delimit P ++ (delimit E ++ C)) Q = sees es cs p q := by
  simp only [seesRaw, firstFrame_delimit, afterFrame_delimit, readPair_eq hp, readPair_eq hq, sees]
  rw [all2_decode (Q := fun e d => !hit p q (e.1, e.2, d)) he hc (by
    intro e d a b ha hb
    simp only [missRaw, firstFrame_delimit, afterFrame_delimit, readPair_eq hp, readPair_eq hq,
      readPair_eq ha, readPair_eq hb])]
  suffices ∀ l m : Pairs,
      ((l.zip m).all fun x => !hit p q (x.1.1, x.1.2, x.2)) =
        ((recs l m).all fun r => !hit p q r) by rw [this]
  intro l
  induction l with
  | nil => intro m; rfl
  | cons e l ih =>
    rintro (_ | ⟨d, m⟩)
    · rfl
    · simp only [List.zip_cons_cons, recs, List.zipWith_cons_cons, List.all_cons, ih m]

/-- The final comparison uses a sentinel of colour `k`, encoded by the raw palette size
followed (after framing) by the empty encoding of vertex zero. -/
private theorem increasing_eq {R D : List Bool} {rs : Pairs} (hr : bitDecode R = some rs) :
    all2 increasingRaw [] R (afterFrame R ++ delimit (delimit D)) =
      ascending Prod.fst rs (decodeNat D, 0) := by
  have hs : bitDecode (α := ℕ × ℕ) (delimit D) = some (decodeNat D, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      show undelimit (delimit D) = some (D, []) by simpa using undelimit_delimit D []]
    rfl
  have ht : bitDecode (α := Pairs) (afterFrame R ++ delimit (delimit D)) =
      some (rs.tail ++ [(decodeNat D, 0)]) := by
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hr
    have htail : bs.tail.mapM (bitDecode (α := ℕ × ℕ)) = some rs.tail := by
      apply List.mapM_eq_some_iff_forall₂.mpr
      cases List.mapM_eq_some_iff_forall₂.mp hm with
      | nil => exact .nil
      | cons _ h => exact h
    have he : afterFrame R ++ delimit (delimit D) =
        ((bs.tail ++ [delimit D]).map delimit).flatten := by
      rw [blocks_decode_sound hb]
      cases bs <;> simp
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, htail]
    simp [List.mapM_cons, hs]
  unfold ascending
  refine all2_decode (Q := fun a b => decide (a.1 < b.1)) hr ht fun p q a b ha hb => ?_
  simp only [increasingRaw, readPair_eq ha, readPair_eq hb]

private theorem raw_eq {x w : List Bool} {i : BChromaticNumberInstance} {d : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some d) : raw x w = check i d := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨k, cs, rs⟩ := d
  obtain ⟨N, t, rfl, hn, ht⟩ := decoded_pair_parts hx
  obtain ⟨E, A, rfl, he, ha⟩ := decoded_pair_parts ht
  obtain ⟨D, u, rfl, hd, hu⟩ := decoded_pair_parts hw
  obtain ⟨C, R, rfl, hc, hr⟩ := decoded_pair_parts hu
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit E ++ D)) = some (n, es, k) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, hd, Option.map_some]
  have hz : D.isEmpty = decide (k = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← Option.some.inj hd,
      decodeNat_eq_zero_iff]
  simp only [raw, firstFrame_delimit, afterFrame_delimit, fields, check,
    GraphColoring.Verification.gcCheck, hg, hc, frameCountEq_decode hr, increasing_eq hr,
    Option.some.inj hd, Option.some.inj ha, hz]
  congr 1
  refine allF_decode hr fun p a hpa => ?_
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, readPair_eq hpa, Option.some.inj hn]
  congr 1
  exact allF_decode hr fun q b hqb => seesRaw_eq he hc hpa hqb

/-! ## Polynomial running time and membership -/

private theorem polyRows : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP := hF.comp hF
  have hQ := hF.comp hA
  have hE := hA.comp hF
  have hC := hA.comp hA
  have hm : IsPolyTime fun s => missRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (combine Bool.or
      (combine Bool.and (combine Bool.and (polyNatEq (hE.comp hF) (hP.comp hA))
        (polyNatEq (hC.comp hF) (hP.comp hF))) (polyNatEq (hC.comp hA) (hQ.comp hF)))
      (combine Bool.and (combine Bool.and (polyNatEq (hE.comp hA) (hP.comp hA))
        (polyNatEq (hC.comp hA) (hP.comp hF))) (polyNatEq (hC.comp hF) (hQ.comp hF))))
  have hs : IsPolyTime fun s => seesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hP.comp hF) hE)
      (polyNotB (polyAll2 hm (polyPack hP hA) (hQ.comp hF) (hQ.comp hA)))
  exact combine Bool.and (polyNatLt hC hP) (polyAllF hs (polyPack hA (hQ.comp hA)) (hQ.comp hF))

private theorem polyFields {N E K D C R : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (ha : IsPolyTime K)
    (hd : IsPolyTime D) (hc : IsPolyTime C) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (D s) (C s) (R s) := by
  have hg := (polyPair (polyPack hn (polyPack he hd)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hinc : IsPolyTime fun s => increasingRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hsort := polyAll2 hinc (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hr
    (polyAppend (hr.comp polyAfterFrame) ((hd.comp polyDelimit).comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hg (polyNotB (polyNatLt hd ha))) (polyFrameCountEq hd hr))
    (combine Bool.or (hd.comp polyIsEmpty) hsort))
    (polyAllF polyRows (polyPack hn (polyPack hr (polyPack he hc))) hr)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ht := hx.comp polyAfterFrame
  have hu' := hw.comp polyAfterFrame
  have hraw : IsPolyTime fun s => raw (unframeBits (firstFrame s)) (unframeBits (afterFrame s)) :=
    polyFields (hx.comp polyFirstFrame) (ht.comp polyFirstFrame) (ht.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hu'.comp polyFirstFrame) (hu'.comp polyAfterFrame)
  have hp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable BChromaticNumberInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have hd : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp hp)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hd _ hw)) hraw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **B-CHROMATIC NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bChromaticNumber_mem_NP :
    bChromaticNumberDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BChromaticNumberInstance) x with
  | none => simp [bChromaticNumberDec, hx, verify]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [bChromaticNumberDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨d, hd, hl⟩ := complete hx hw hf
      exact ⟨bitEncode d, by simpa using hl, by
        simp [verify, hx, raw_eq hx (bitDecode_bitEncode d), hd]⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some d =>
        obtain ⟨k, cs, rs⟩ := d
        apply sound (k := k) (cs := cs) (rs := rs)
        simpa [verify, hx, hw, raw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.BChromaticNumber
