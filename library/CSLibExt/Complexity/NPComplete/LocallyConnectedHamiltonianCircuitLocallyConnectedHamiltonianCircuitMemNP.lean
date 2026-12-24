/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuitDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7 belongs to NP

This module proves `locallyConnectedHamiltonianCircuit_mem_NP`. The certificate lists all
vertices in cyclic order. The verifier searches that list for eight increasing neighbors
and tests each pair of neighbors for a walk of length at most six inside the neighborhood.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BanksWinner (nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)

section Helpers

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

private def edgeIn (E a b : Bits) : Bool :=
  anyF (fun p e => decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))) (delimit a ++ b) E

private theorem edgeIn_iff {E a b : Bits} {es : Edges} (hE : bitDecode E = some es) :
    edgeIn E a b = true ↔ (decodeNat a, decodeNat b) ∈ es := by
  unfold edgeIn
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b))) hE]
  · simp [List.any_eq_true]
  · intro e p hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp [Option.some.inj ha, Option.some.inj hb, Prod.ext_iff, eq_comm, Bool.decide_and]

private theorem polyEdgeIn {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => edgeIn (E s) (a s) (b s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  exact polyAnyF (combine Bool.and (polyNatEq (f.comp f) (t.comp f))
    (polyNatEq (f.comp t) (t.comp t))) (polyPack ha hb) he

private def adjacent (E a b : Bits) : Bool :=
  !decide (decodeNat a = decodeNat b) && (edgeIn E a b || edgeIn E b a)

private theorem adj_iff {n : ℕ} {es : Edges} {E a b : Bits} {u v : Fin n}
    (hE : bitDecode E = some es) (ha : decodeNat a = u.val) (hb : decodeNat b = v.val) :
    adjacent E a b = true ↔ (Graph (n, es)).Adj u v := by
  simp only [adjacent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, edgeIn_iff hE, ha, hb, Fin.val_inj]
  rfl

private theorem polyAdjacent {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => adjacent (E s) (a s) (b s) :=
  combine Bool.and (polyNotB (polyNatEq ha hb))
    (combine Bool.or (polyEdgeIn he ha hb) (polyEdgeIn he hb ha))

private def validEdge (c e : Bits) : Bool :=
  let a := firstFrame e
  let b := afterFrame e
  decide (decodeNat a < decodeNat (firstFrame c)) &&
    decide (decodeNat b < decodeNat (firstFrame c)) &&
    !decide (decodeNat a = decodeNat b) && !edgeIn (afterFrame c) b a

private def validEdges (N E : Bits) : Bool :=
  nodupRaw false E && allF validEdge (delimit N ++ E) E

private theorem validEdges_iff {n : ℕ} {es : Edges} {N E : Bits} (hn : decodeNat N = n)
    (hE : bitDecode E = some es) :
    validEdges N E = true ↔
      es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  unfold validEdges
  rw [nodupRaw_pair hE, allF_decode (Q := fun e => decide
    (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)) hE]
  · simp
  · intro w e h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    rw [Bool.eq_iff_iff]
    simp only [validEdge, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, Option.some.inj ha,
      Option.some.inj hb, hn, edgeIn_iff hE, and_assoc]

private theorem polyValidEdges {N E : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E) :
    IsPolyTime fun s => validEdges (N s) (E s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  exact combine Bool.and (polyNodupRaw false he) (polyAllF
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (t.comp f) (f.comp f)) (polyNatLt (t.comp t) (f.comp f)))
      (polyNotB (polyNatEq (t.comp f) (t.comp t))))
      (polyNotB (polyEdgeIn (f.comp t) (t.comp t) (t.comp f)))) (polyPack hn he) he)

private def enumerates (N V : Bits) : Bool :=
  nodupRaw true V && frameCountEq N V &&
    allF (fun n v => decide (decodeNat v < decodeNat n)) N V

private theorem enumerates_iff {n : ℕ} {vs : List ℕ} {N V : Bits}
    (hn : decodeNat N = n) (hv : bitDecode V = some vs) :
    enumerates N V = true ↔ vs.Perm (List.range n) := by
  unfold enumerates
  rw [nodupRaw_nat hv, frameCountEq_decode hv, hn,
    allF_decode (Q := fun v => decide (v < n)) hv]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨fun ⟨⟨hd, hl⟩, hb⟩ => ?_, fun hp => ?_⟩
    · apply (List.subperm_of_subset hd (fun v h => List.mem_range.2 (hb v h))).perm_of_length_le
      simp [hl]
    · exact ⟨⟨hp.nodup_iff.2 List.nodup_range, by simpa using hp.length_eq⟩,
        fun v h => List.mem_range.1 (hp.mem_iff.1 h)⟩
  · intro w v hw
    rw [Option.some.inj hw, hn]

private theorem polyEnumerates {N V : Bits → Bits} (hn : IsPolyTime N) (hv : IsPolyTime V) :
    IsPolyTime fun s => enumerates (N s) (V s) :=
  combine Bool.and (combine Bool.and (polyNodupRaw true hv) (polyFrameCountEq hn hv))
    (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) hn hv)

private theorem allVertices {n : ℕ} {V c : Bits} {vs : List ℕ}
    {P : Bits → Bits → Bool} {Q : Fin n → Prop}
    (hv : bitDecode V = some vs) (hp : vs.Perm (List.range n))
    (h : ∀ w (v : Fin n), decodeNat w = v.val → (P c w = true ↔ Q v)) :
    allF P c V = true ↔ ∀ v, Q v := by
  rw [decode_list_nat] at hv
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hv
  simp only [allF, hbs, List.all_eq_true]
  constructor
  · intro hc v
    obtain ⟨w, hw, he⟩ := List.mem_map.1 (hp.mem_iff.2 (List.mem_range.2 v.isLt))
    exact (h w v he).1 (hc w hw)
  · intro hc w hw
    have hb := List.mem_range.1 (hp.mem_iff.1 (List.mem_map_of_mem hw))
    exact (h w ⟨decodeNat w, hb⟩ rfl).2 (hc _)

private theorem someVertex {n : ℕ} {V c : Bits} {vs : List ℕ}
    {P : Bits → Bits → Bool} {Q : Fin n → Prop}
    (hv : bitDecode V = some vs) (hp : vs.Perm (List.range n))
    (h : ∀ w (v : Fin n), decodeNat w = v.val → (P c w = true ↔ Q v)) :
    anyF P c V = true ↔ ∃ v, Q v := by
  classical
  have eq : anyF P c V = !allF (fun t w => !P t w) c V := by
    change (undelimitBlocks V).bind (List.mapM bitDecode) = some vs at hv
    obtain ⟨bs, hbs, -⟩ := Option.bind_eq_some_iff.mp hv
    simp [anyF, allF, hbs, List.all_eq_not_any_not]
  rw [eq, Bool.not_eq_true', ← Bool.not_eq_true,
    allVertices hv hp (Q := fun v => ¬ Q v)]
  · simp
  · intro w v hw
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h w v hw]

private def pack (a b : Bits) : Bits := delimit a ++ b

-- Select increasing neighbors, with an optional lower bound on the first one.
private def increasing (E V c : Bits) : ℕ → Bool → Bits → Bool
  | 0, _, _ => true
  | k + 1, bounded, low =>
    anyF (fun s v => (if bounded then decide (decodeNat (afterFrame (afterFrame (afterFrame s))) <
        decodeNat v) else true) &&
      adjacent (firstFrame s) (firstFrame (afterFrame (afterFrame s))) v &&
      increasing (firstFrame s) (firstFrame (afterFrame s))
        (firstFrame (afterFrame (afterFrame s))) k true v)
      (pack E (pack V (pack c low))) V

private theorem polyIncreasing (k : ℕ) (bounded : Bool) {E V C A : Bits → Bits}
    (he : IsPolyTime E) (hv : IsPolyTime V) (hc : IsPolyTime C) (ha : IsPolyTime A) :
    IsPolyTime fun s => increasing (E s) (V s) (C s) k bounded (A s) := by
  induction k generalizing bounded E V C A with
  | zero => exact polyNatEq (polyConst []) (polyConst [])
  | succ k ih =>
    let f := polyFirstFrame
    let t := polyAfterFrame
    have hlow : IsPolyTime fun s =>
        if bounded then decide (decodeNat (afterFrame (afterFrame (afterFrame (firstFrame s)))) <
          decodeNat (afterFrame s)) else true := by
      cases bounded
      · exact polyNatEq (polyConst []) (polyConst [])
      · exact polyNatLt (f.comp (t.comp (t.comp t))) t
    exact polyAnyF (combine Bool.and (combine Bool.and hlow
      (polyAdjacent (f.comp f) (f.comp (t.comp (t.comp f))) t))
      (ih true (f.comp f) (f.comp (t.comp f)) (f.comp (t.comp (t.comp f))) t))
      (polyPack he (polyPack hv (polyPack hc ha))) hv

private theorem increasing_iff {n : ℕ} {es : Edges} {E V c : Bits} {vs : List ℕ} {center : Fin n}
    (he : bitDecode E = some es) (hv : bitDecode V = some vs) (hp : vs.Perm (List.range n))
    (hc : decodeNat c = center.val) (k : ℕ) (bounded : Bool) (low : Bits) :
    increasing E V c k bounded low = true ↔
      ∃ l : List (Fin n), l.length = k ∧ l.Pairwise (· < ·) ∧
        ∀ v ∈ l, (Graph (n, es)).Adj center v ∧ (bounded = true → decodeNat low < v.val) := by
  induction k generalizing bounded low with
  | zero =>
    simp only [increasing, true_iff]
    exact ⟨[], rfl, .nil, by simp⟩
  | succ k ih =>
    rw [increasing, someVertex hv hp (Q := fun v =>
      (bounded = true → decodeNat low < v.val) ∧ (Graph (n, es)).Adj center v ∧
        ∃ l : List (Fin n), l.length = k ∧ l.Pairwise (· < ·) ∧
          ∀ u ∈ l, (Graph (n, es)).Adj center u ∧ v < u)]
    · constructor
      · rintro ⟨v, hb, ha, l, hl, hsorted, hmem⟩
        refine ⟨v :: l, by simp [hl], List.pairwise_cons.2
          ⟨fun u hu => (hmem u hu).2, hsorted⟩, ?_⟩
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨ha, hb⟩
        · exact ⟨(hmem u hu).1, fun h => lt_trans (hb h) (hmem u hu).2⟩
      · rintro ⟨l, hl, hs, ha⟩
        cases l with
        | nil => simp at hl
        | cons v l =>
          obtain ⟨hvl, hsorted⟩ := List.pairwise_cons.1 hs
          have head := ha v (by simp)
          exact ⟨v, head.2, head.1, l, by simpa using hl, hsorted,
            fun u hu => ⟨(ha u (by simp [hu])).1, hvl u hu⟩⟩
    · intro w v hw
      simp only [pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        adj_iff he hc hw, ih true w, hw, true_implies, and_assoc]
      cases bounded <;> simp

open Classical in
private theorem degreeCheck {n : ℕ} {es : Edges} {E V c : Bits} {vs : List ℕ} {center : Fin n}
    (he : bitDecode E = some es) (hv : bitDecode V = some vs) (hp : vs.Perm (List.range n))
    (hc : decodeNat c = center.val) :
    (!increasing E V c 8 false []) = true ↔ (Graph (n, es)).degree center ≤ 7 := by
  classical
  rw [Bool.not_eq_true', ← Bool.not_eq_true, increasing_iff he hv hp hc]
  have h : (∃ l : List (Fin n), l.length = 8 ∧ l.Pairwise (· < ·) ∧
      ∀ v ∈ l, (Graph (n, es)).Adj center v ∧ (false = true → decodeNat [] < v.val)) ↔
      8 ≤ (Graph (n, es)).degree center := by
    constructor
    · rintro ⟨l, hl, hs, hm⟩
      have hs' : l.Nodup := hs.imp ne_of_lt
      have hsub : l.toFinset ⊆ (Graph (n, es)).neighborFinset center := by
        intro v hv
        exact (SimpleGraph.mem_neighborFinset _ _ _).2 (hm v (List.mem_toFinset.1 hv)).1
      simpa [← SimpleGraph.card_neighborFinset_eq_degree, List.toFinset_card_of_nodup hs', hl]
        using Finset.card_le_card hsub
    · intro hcard
      obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq
        (show 8 ≤ ((Graph (n, es)).neighborFinset center).card from hcard)
      refine ⟨s.sort (· ≤ ·), by simp [hs], ?_, ?_⟩
      · exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
          fun h => lt_of_le_of_ne h.1 h.2
      · intro v hv
        exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 (hsub ((Finset.mem_sort _).1 hv)), by simp⟩
  rw [h]
  omega

-- Each step stays inside the neighborhood of c. Equality represents a walk of length zero.
private def walkWithin (E V c z : Bits) : ℕ → Bits → Bool
  | 0, a => decide (decodeNat a = decodeNat z)
  | k + 1, a => decide (decodeNat a = decodeNat z) ||
    anyF (fun s b => adjacent (firstFrame s) (firstFrame (afterFrame (afterFrame s))) b &&
      adjacent (firstFrame s) (afterFrame (afterFrame (afterFrame (afterFrame s)))) b &&
      walkWithin (firstFrame s) (firstFrame (afterFrame s))
        (firstFrame (afterFrame (afterFrame s)))
        (firstFrame (afterFrame (afterFrame (afterFrame s)))) k b)
      (pack E (pack V (pack c (pack z a)))) V

private theorem polyWalkWithin (k : ℕ) {E V C Z A : Bits → Bits} (he : IsPolyTime E)
    (hv : IsPolyTime V) (hc : IsPolyTime C) (hz : IsPolyTime Z) (ha : IsPolyTime A) :
    IsPolyTime fun s => walkWithin (E s) (V s) (C s) (Z s) k (A s) := by
  induction k generalizing E V C Z A with
  | zero => exact polyNatEq ha hz
  | succ k ih =>
    let f := polyFirstFrame
    let t := polyAfterFrame
    let e := f.comp f
    let v := f.comp (t.comp f)
    let c := f.comp (t.comp (t.comp f))
    let z := f.comp (t.comp (t.comp (t.comp f)))
    let a := f.comp (t.comp (t.comp (t.comp t)))
    exact combine Bool.or (polyNatEq ha hz)
      (polyAnyF (combine Bool.and (combine Bool.and (polyAdjacent e c t) (polyAdjacent e a t))
        (ih e v c z t)) (polyPack he (polyPack hv (polyPack hc (polyPack hz ha)))) hv)

private theorem walkWithin_iff {n : ℕ} {es : Edges} {E V c z : Bits} {vs : List ℕ}
    {center : Fin n} {target : (Graph (n, es)).neighborSet center}
    (he : bitDecode E = some es) (hv : bitDecode V = some vs) (hp : vs.Perm (List.range n))
    (hc : decodeNat c = center.val) (hz : decodeNat z = target.val.val) (k : ℕ) (a : Bits)
    (start : (Graph (n, es)).neighborSet center) (ha : decodeNat a = start.val.val) :
    walkWithin E V c z k a = true ↔
      ∃ p : ((Graph (n, es)).induce ((Graph (n, es)).neighborSet center)).Walk start target,
        p.length ≤ k := by
  induction k generalizing a start with
  | zero =>
    simp only [walkWithin, decide_eq_true_eq, ha, hz, Fin.val_inj, Subtype.val_inj]
    constructor
    · rintro rfl
      exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, h⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at h
  | succ k ih =>
    rw [walkWithin, Bool.or_eq_true, decide_eq_true_eq, ha, hz, Fin.val_inj, Subtype.val_inj,
      someVertex hv hp (Q := fun b => ∃ hb : (Graph (n, es)).Adj center b,
        (Graph (n, es)).Adj start.val b ∧
        ∃ p : ((Graph (n, es)).induce ((Graph (n, es)).neighborSet center)).Walk ⟨b, hb⟩ target,
          p.length ≤ k)]
    · constructor
      · rintro (rfl | ⟨b, hb, hs, p, hl⟩)
        · exact ⟨.nil, Nat.zero_le _⟩
        · exact ⟨.cons (SimpleGraph.induce_adj.2 hs) p, by
            simpa only [SimpleGraph.Walk.length_cons] using Nat.add_le_add_right hl 1⟩
      · rintro ⟨p, hl⟩
        cases p with
        | nil => exact Or.inl rfl
        | @cons _ b _ h p =>
          exact Or.inr ⟨b.val, b.property, SimpleGraph.induce_adj.1 h, p,
            Nat.le_of_succ_le_succ hl⟩
    · intro w b hw
      simp only [pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        adj_iff he hc hw, adj_iff he ha hw]
      constructor
      · rintro ⟨⟨hb, hs⟩, h⟩
        exact ⟨hb, hs, (ih w ⟨b, hb⟩ hw).1 h⟩
      · rintro ⟨hb, hs, h⟩
        exact ⟨⟨hb, hs⟩, (ih w ⟨b, hb⟩ hw).2 h⟩

private def testPair (s b : Bits) : Bool :=
  let E := firstFrame s
  let V := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  !(adjacent E c a && adjacent E c b) || walkWithin E V c b 6 a

private def testNeighbor (s a : Bits) : Bool :=
  allF testPair (pack (firstFrame s) (pack (firstFrame (afterFrame s))
    (pack (afterFrame (afterFrame s)) a))) (firstFrame (afterFrame s))

private def testCenter (s c : Bits) : Bool :=
  let E := firstFrame s
  let V := afterFrame s
  !increasing E V c 8 false [] &&
    anyF (fun t b => adjacent (firstFrame t) (afterFrame t) b) (pack E c) V &&
    allF testNeighbor (pack E (pack V c)) V

private def localCheck (E V : Bits) : Bool :=
  allF testCenter (pack E V) V

open Classical in
private theorem localCheck_iff {n : ℕ} {es : Edges} {vs : List ℕ} {E V : Bits}
    (he : bitDecode E = some es) (hv : bitDecode V = some vs) (hp : vs.Perm (List.range n)) :
    localCheck E V = true ↔ (∀ c, (Graph (n, es)).degree c ≤ 7) ∧
      ∀ c, ((Graph (n, es)).induce ((Graph (n, es)).neighborSet c)).Connected := by
  classical
  rw [localCheck, allVertices hv hp (Q := fun c => (Graph (n, es)).degree c ≤ 7 ∧
    ((Graph (n, es)).induce ((Graph (n, es)).neighborSet c)).Connected), forall_and]
  intro c center hc
  simp only [testCenter, pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true]
  rw [degreeCheck he hv hp hc,
    someVertex hv hp (Q := fun b => (Graph (n, es)).Adj center b)]
  · rw [allVertices hv hp (Q := fun start => ∀ target,
        ∀ (ha : (Graph (n, es)).Adj center start) (hb : (Graph (n, es)).Adj center target),
        ∃ p : ((Graph (n, es)).induce ((Graph (n, es)).neighborSet center)).Walk ⟨start, ha⟩
          ⟨target, hb⟩, p.length ≤ 6)]
    · constructor
      · rintro ⟨⟨hd, ⟨v, hv'⟩⟩, h⟩
        have : Nonempty ((Graph (n, es)).neighborSet center) := ⟨⟨v, hv'⟩⟩
        exact ⟨hd, ⟨fun a b => ⟨(h a.val b.val a.property b.property).choose⟩⟩⟩
      · rintro ⟨hd, conn⟩
        obtain ⟨⟨v, hv'⟩⟩ := conn.nonempty
        refine ⟨⟨hd, v, hv'⟩, fun a b ha hb => ?_⟩
        obtain ⟨p, hp'⟩ := (conn.preconnected ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
        have hcard := hp'.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, SimpleGraph.card_neighborSet_eq_degree] at hcard
        exact ⟨p, by omega⟩
    · intro a start ha
      simp only [testNeighbor, pack, firstFrame_delimit, afterFrame_delimit]
      apply allVertices hv hp
      intro b target hb
      unfold testPair
      simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.not_eq_true',
        ← Bool.not_eq_true, Bool.and_eq_true, adj_iff he hc ha, adj_iff he hc hb]
      constructor
      · rintro (h | h) hadj hbdj
        · exact (h ⟨hadj, hbdj⟩).elim
        · exact (walkWithin_iff he hv hp hc hb 6 a ⟨start, hadj⟩ ha).1 h
      · intro h
        by_cases hh : (Graph (n, es)).Adj center start ∧ (Graph (n, es)).Adj center target
        · exact Or.inr ((walkWithin_iff he hv hp hc hb 6 a ⟨start, hh.1⟩ ha).2 (h hh.1 hh.2))
        · exact Or.inl hh
  · intro w b hb
    simp only [firstFrame_delimit, afterFrame_delimit, adj_iff he hc hb]

private theorem polyLocal {E V : Bits → Bits} (he : IsPolyTime E) (hv : IsPolyTime V) :
    IsPolyTime fun s => localCheck (E s) (V s) := by
  let f := polyFirstFrame
  let t := polyAfterFrame
  have pair : IsPolyTime fun s => testPair (firstFrame s) (afterFrame s) := by
    let e := f.comp f
    let v := f.comp (t.comp f)
    let c := f.comp (t.comp (t.comp f))
    let a := f.comp (t.comp (t.comp t))
    exact combine Bool.or (polyNotB (combine Bool.and (polyAdjacent e c a) (polyAdjacent e c t)))
      (polyWalkWithin 6 e v c t a)
  have neighbor : IsPolyTime fun s => testNeighbor (firstFrame s) (afterFrame s) :=
    polyAllF pair (polyPack (f.comp f) (polyPack (f.comp (t.comp f))
      (polyPack (f.comp (t.comp t)) t))) (f.comp (t.comp f))
  have center : IsPolyTime fun s => testCenter (firstFrame s) (afterFrame s) := by
    let e := f.comp f
    let v := f.comp t
    exact combine Bool.and (combine Bool.and
      (polyNotB (polyIncreasing 8 false e v t (polyConst [])))
      (polyAnyF (P := fun ctx b => adjacent (firstFrame ctx) (afterFrame ctx) b)
        (polyAdjacent (f.comp f) (f.comp t) t) (polyPack e t) v))
      (polyAllF neighbor (polyPack e (polyPack v t)) v)
  exact polyAllF center (polyPack he hv) hv

private def cycle (E V : Bits) : Bool :=
  all2 adjacent E V (afterFrame V ++ delimit (firstFrame V))

private theorem cycle_iff {n : ℕ} {es : Edges} {E V : Bits} (he : bitDecode E = some es)
    (v : Fin n) (l : List (Fin n)) (hv : bitDecode V = some ((v :: l).map Fin.val)) :
    cycle E V = true ↔ (v :: l ++ [v]).IsChain (Graph (n, es)).Adj := by
  have hstart : bitDecode (α := ℕ) (firstFrame V) = some v.val := by
    rw [decode_list_nat] at hv
    obtain ⟨ps, hs, hp⟩ := Option.map_eq_some_iff.mp hv
    rw [blocks_decode_sound hs]
    cases ps with
    | nil => simp at hp
    | cons x xs =>
      simp only [List.map_cons, List.flatten_cons, firstFrame_delimit]
      exact congrArg some (List.cons.inj (by simpa using hp)).1
  have hnext : bitDecode (afterFrame V ++ delimit (firstFrame V)) =
      some ((l ++ [v]).map Fin.val) := by
    rw [decode_list_nat] at hv ⊢
    obtain ⟨ps, hs, hp⟩ := Option.map_eq_some_iff.mp hv
    rw [blocks_decode_sound hs]
    cases ps with
    | nil => simp at hp
    | cons x xs =>
      have ht := (List.cons.inj (by simpa using hp : decodeNat x :: xs.map decodeNat =
        v.val :: l.map Fin.val)).2
      simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
      rw [show (xs.map delimit).flatten ++ delimit x = ((xs ++ [x]).map delimit).flatten by simp,
        undelimitBlocks_flatten_delimit]
      have hh := Option.some.inj hstart
      rw [blocks_decode_sound hs, List.map_cons, List.flatten_cons, firstFrame_delimit] at hh
      simp [ht, hh]
  let near (a b : ℕ) := a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es)
  rw [cycle, all2_decode (Q := fun a b => decide (near a b)) hv hnext]
  · have mapped : (((v :: l) ++ [v]).map Fin.val).IsChain near ↔
        ((v :: l) ++ [v]).IsChain (Graph (n, es)).Adj := by
      rw [List.isChain_map]
      have rel : (fun a b : Fin n => near a.val b.val) = (Graph (n, es)).Adj := by
        funext a b
        apply propext
        simp only [near, ne_eq, Fin.val_inj]
        rfl
      rw [rel]
    rw [← mapped]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp
  · intro a b u w ha hb
    rw [Bool.eq_iff_iff]
    simp [adjacent, edgeIn_iff he, Option.some.inj ha, Option.some.inj hb, near]

private def checks (N E V : Bits) : Bool :=
  decide (2 < decodeNat N) && validEdges N E && enumerates N V && cycle E V && localCheck E V

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && checks (firstFrame q.1) (afterFrame q.1) q.2

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have v := polyAfterFrame.comp unframe
  have n := x.comp polyFirstFrame
  have e := x.comp polyAfterFrame
  have cyclePoly := polyAll2 (P := adjacent)
    (polyAdjacent polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)) e v
    (polyAppend (v.comp polyAfterFrame) ((v.comp polyFirstFrame).comp polyDelimit))
  have valid := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst (bitEncode (2 : ℕ))) n) (polyValidEdges n e))
    (polyEnumerates n v)) cyclePoly) (polyLocal e v)
  have input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have decoded := combine Bool.and (input _ x) (polyDecodable_list polyDecodable_nat _ v)
  refine polyFromRaw (combine Bool.and decoded valid) (fun ⟨x, w⟩ => ?_)
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, checks]
  rfl

private theorem check_iff {x w : Bits} {n : ℕ} {es : Edges} {l : List ℕ}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some l) :
    verify (x, w) = true ↔
      (3 ≤ n ∧ es.Nodup ∧
        (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)) ∧
      l.Perm (List.range n) ∧ cycle (afterFrame x) w = true ∧
      localCheck (afterFrame x) w = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checks, Bool.and_eq_true,
    decide_eq_true_eq, Option.some.inj hn, validEdges_iff (Option.some.inj hn) he,
    enumerates_iff (Option.some.inj hn) hw]
  tauto

private theorem sound {x w : Bits} {n : ℕ} {es : Edges} {l : List ℕ}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some l) (h : verify (x, w) = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  classical
  obtain ⟨⟨hn, hd, hb⟩, hp, ht, hlocal⟩ := (check_iff hx hw).1 h
  have he := (decode_pair_fields hx).2
  have hg := (localCheck_iff he hw hp).1 hlocal
  refine ⟨⟨⟨by change 0 < n; omega, hd, hb⟩, hg⟩, hn, ?_⟩
  let vs : List (Fin n) := l.attach.map fun a => ⟨a.val, List.mem_range.1 (hp.mem_iff.1 a.2)⟩
  have hmap : vs.map Fin.val = l := by simp [vs, Function.comp_def]
  have hlen : vs.length = n := by
    rw [← List.length_map Fin.val, hmap, hp.length_eq, List.length_range]
  have hnodup : vs.Nodup := List.Nodup.of_map Fin.val (hmap ▸ hp.nodup_iff.2 List.nodup_range)
  have hall (v : Fin n) : v ∈ vs := by
    rw [← List.mem_map_of_injective Fin.val_injective, hmap, hp.mem_iff]
    exact List.mem_range.2 v.isLt
  cases hvs : vs with
  | nil => simp [hvs] at hlen; omega
  | cons v tail =>
    have ht' := (cycle_iff he v tail (by rwa [← hvs, hmap])).1 ht
    let p := SimpleGraph.Walk.ofSupport (v :: tail) (by simp) (ht'.left_of_append)
    have hs : p.support = v :: tail := SimpleGraph.Walk.support_ofSupport ..
    have ham : p.IsHamiltonian := by
      apply SimpleGraph.Walk.IsPath.isHamiltonian_of_mem
      · rw [SimpleGraph.Walk.isPath_def, hs, ← hvs]
        exact hnodup
      · rwa [hs, ← hvs]
    apply ham.isHamiltonian_of_adj
    · exact (ht'.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).symm
    · rw [ham.length_eq, Fintype.card_fin]
      omega

-- The count is binary, but a yes-instance has every vertex represented among the endpoints.
private theorem vertexBound {n : ℕ} {es : Edges}
    (hl : ∀ v, ((Graph (n, es)).induce ((Graph (n, es)).neighborSet v)).Connected) :
    n ≤ 2 * es.length := by
  let ends := es.flatMap fun e => [e.1, e.2]
  have hsub : List.range n ⊆ ends := by
    intro a ha
    let v : Fin n := ⟨a, List.mem_range.1 ha⟩
    obtain ⟨⟨b, hb⟩⟩ := (hl v).nonempty
    change v ≠ b ∧ ((a, b.val) ∈ es ∨ (b.val, a) ∈ es) at hb
    rcases hb.2 with h | h
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
    · exact List.mem_flatMap.2 ⟨_, h, by simp⟩
  have hc := (List.nodup_range.subperm hsub).length_le
  simpa [ends, List.length_flatMap, Nat.mul_comm] using hc

private theorem complete {x : Bits} {n : ℕ} {es : Edges} (hx : bitDecode x = some (n, es))
    (hw : WellFormed (n, es)) (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ w : Bits, w.length ≤ 10 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hn, hg⟩ := hf
  have hn' : 3 ≤ n := hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.1 hg
  let l := p.support.map Fin.val
  have hlen : l.length = n := by simp [l, hp.length_support]
  have hmem (i : ℕ) : i ∈ l ↔ i < n := by
    constructor
    · intro hi
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hi
      exact v.isLt
    · intro hi
      exact List.mem_map.2 ⟨⟨i, hi⟩, hp.mem_support _, rfl⟩
  have hp' : l.Perm (List.range n) := by
    apply (List.subperm_of_subset (hp.isPath.support_nodup.map Fin.val_injective)
      (fun i hi => List.mem_range.2 ((hmem i).1 hi))).perm_of_length_le
    change (List.range n).length ≤ l.length
    simp [hlen]
  let w := bitEncode l
  have hdecode : bitDecode w = some l := bitDecode_bitEncode l
  have he := (decode_pair_fields hx).2
  refine ⟨w, ?_, (check_iff hx hdecode).2 ⟨⟨hn', hw.1.2⟩, hp', ?_,
    (localCheck_iff he hdecode hp').2 hw.2⟩⟩
  · have hsize := bounded_nat_list_encode_length_le l n hlen.le (fun i hi => (hmem i).1 hi)
    have hvertices := vertexBound hw.2.2
    have hedges := decoded_snd_list_length_le hx
    have : n ≤ 2 * x.length := by omega
    change (bitEncode l).length ≤ _
    calc
      _ ≤ n * (2 * n + 1) := hsize
      _ ≤ (2 * (x.length + 1)) * (5 * (x.length + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [Nat.mul_mul_mul_comm, ← pow_two]
  · cases hs : p.support with
    | nil => exact (p.support_ne_nil hs).elim
    | cons v tail =>
      have hc := p.isChain_adj_support
      have hv : v = a := by
        simpa [hs] using p.head_support
      have hlast := p.getLast_support
      apply (cycle_iff he v tail (by simpa [l, hs] using hdecode)).2
      rw [← hs, hv]
      refine List.isChain_append.2 ⟨hc, .singleton _, ?_⟩
      simpa [List.getLast?_eq_some_getLast p.support_ne_nil, hlast] using hab.symm

end Helpers

/-- **HAMILTONIAN CIRCUIT on locally connected graphs of maximum degree 7 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem locallyConnectedHamiltonianCircuit_mem_NP :
    locallyConnectedHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [locallyConnectedHamiltonianCircuitDec, hx, verify]
  | some i =>
    rcases i with ⟨n, es⟩
    simp only [locallyConnectedHamiltonianCircuitDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hb, hc⟩ := complete hx hw hf
      exact ⟨w, by simpa using hb, hc⟩
    · rintro ⟨w, -, hc⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hc
      | some l => exact sound hx hw hc

end MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit
