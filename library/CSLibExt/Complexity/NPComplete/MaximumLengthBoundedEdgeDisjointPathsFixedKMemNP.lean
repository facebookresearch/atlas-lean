/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierSpec
import Mathlib.Data.List.FinRange
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Short edge-disjoint paths: membership in NP

A certificate lists the internal vertices of each walk. Zipping the list prefixed by the
source with the list suffixed by the target gives all steps, including the single step of a
direct walk. The verifier compares unordered edges across different walks. Erasing cycles
preserves disjointness and the length bound. Edge-disjoint walks between distinct vertices
use distinct first edges. This bounds the number of lists by the size of the edge list,
without enumerating the vertices whose count is given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open Cslib.Complexity.Karp (edgeGraph)
open MaximumLengthBoundedDisjointPaths
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted

private abbrev Word := List Bool
private abbrev Edges := List (ℕ × ℕ)

/-! ### Comparisons between distinct frames

Count raw frames to reject duplicates, then compare every two unequal payloads. This tests an
irreflexive relation even when different bit strings decode to the same value.
-/

private def distinctPairs (R : Word → Word → Word → Bool) (c w : Word) : Bool :=
  countCheck false w [true, true] &&
    allF (fun cw a => allF (fun ca b => decide (afterFrame ca = b) ||
      R (firstFrame ca) (afterFrame ca) b) (delimit (firstFrame cw) ++ a) (afterFrame cw))
      (delimit c ++ w) w

private theorem distinctPairs_iff {α : Type} [BitstringEncoding α] {w c : Word} {l : List α}
    (hw : bitDecode w = some l) {R : Word → Word → Word → Bool} {Q : α → α → Prop}
    (hirr : ∀ a, ¬ Q a a)
    (hr : ∀ a b x y, bitDecode a = some x → bitDecode b = some y → (R c a b = true ↔ Q x y)) :
    distinctPairs R c w = true ↔ ∀ i j : Fin l.length, i ≠ j → Q (l.get i) (l.get j) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some l at hw
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hc : countCheck false w [true, true] = true ↔ Function.Injective ps.get := by
    rw [← List.nodup_iff_injective_get, List.nodup_iff_count_eq_one]
    simp only [countCheck, hp, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil]
    exact forall_congr' fun a => forall_congr' fun ha => by
      have := List.count_pos_iff.mpr ha
      omega
  simp only [distinctPairs, Bool.and_eq_true, hc, allF, hp, firstFrame_delimit,
    afterFrame_delimit, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hinj, hall⟩ i j hij
    let u := i.cast hf.length_eq.symm
    let v := j.cast hf.length_eq.symm
    have hne : ps.get u ≠ ps.get v := fun h =>
      hij (Fin.ext (show u.val = v.val from congrArg Fin.val (hinj h)))
    exact (hr _ _ _ _ (hf.get u.isLt i.isLt) (hf.get v.isLt j.isLt)).mp
      ((hall _ (ps.get_mem u) _ (ps.get_mem v)).resolve_left hne)
  · intro h
    have hrel (u v : Fin ps.length) (huv : u ≠ v) : R c (ps.get u) (ps.get v) = true := by
      let i := u.cast hf.length_eq
      let j := v.cast hf.length_eq
      exact (hr _ _ _ _ (hf.get u.isLt i.isLt) (hf.get v.isLt j.isLt)).mpr
        (h i j fun he => huv (Fin.ext (show i.val = j.val from congrArg Fin.val he)))
    constructor
    · intro u v he
      by_contra hne
      have hu := hf.get u.isLt (u.cast hf.length_eq).isLt
      have hbad := hrel u v hne
      rw [← he] at hbad
      exact hirr _ ((hr _ _ _ _ hu hu).mp hbad)
    · intro a ha b hb
      obtain ⟨u, rfl⟩ := List.get_of_mem ha
      obtain ⟨v, rfl⟩ := List.get_of_mem hb
      exact or_iff_not_imp_left.mpr fun hn => hrel u v (fun h' => hn (congrArg ps.get h'))

-- Appending a terminal one makes both payloads canonical before comparison as naturals.
private theorem polyWordEq {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun z => decide (a z = b z) := by
  have he (x : Word) : encodeNat (decodeNat (x ++ [true])) = x ++ [true] :=
    (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (.inr List.getLast?_concat)
  have h (x y : Word) : decodeNat (x ++ [true]) = decodeNat (y ++ [true]) ↔ x = y := by
    refine ⟨fun hxy => List.append_cancel_right (bs := [true]) ?_, by rintro rfl; rfl⟩
    rw [← he x, hxy, he]
  simpa only [h] using polyNatEq (polyAppend ha (polyConst [true]))
    (polyAppend hb (polyConst [true]))

private theorem polyDistinctPairs {R : Word → Word → Word → Bool}
    (hR : IsPolyTime fun z => R (firstFrame (firstFrame z)) (afterFrame (firstFrame z))
      (afterFrame z)) {c w : Word → Word} (hc : IsPolyTime c) (hw : IsPolyTime w) :
    IsPolyTime fun z => distinctPairs R (c z) (w z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hcount := (polyPair hw (polyConst [true, true])).comp (isPolyTime_countCheck false)
  let inner := fun (ca b : Word) =>
    decide (afterFrame ca = b) || R (firstFrame ca) (afterFrame ca) b
  have hi : IsPolyTime fun z => inner (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyWordEq (hf.comp ha) ha) hR
  let outer := fun (cw a : Word) => allF inner (delimit (firstFrame cw) ++ a) (afterFrame cw)
  have ho : IsPolyTime fun z => outer (firstFrame z) (afterFrame z) :=
    polyAllF (P := inner) hi (polyPack (hf.comp hf) ha) (hf.comp ha)
  exact combine Bool.and hcount (polyAllF (P := outer) ho (polyPack hc hw) hw)

/-! ### Walks and their steps -/

private def steps (s t : ℕ) (p : List ℕ) : Edges := (s :: p).zip (p ++ [t])

private def label (e : ℕ × ℕ) : Sym2 ℕ := s(e.1, e.2)

private def Uses (E : Edges) (e : ℕ × ℕ) : Prop := e ∈ E ∨ e.swap ∈ E

private def Apart (s t : ℕ) (p q : List ℕ) : Prop :=
  ∀ e ∈ steps s t p, ∀ f ∈ steps s t q, label e ≠ label f

private theorem first_step (s t : ℕ) (p : List ℕ) : (s, p.headD t) ∈ steps s t p := by
  cases p <;> simp [steps]

private theorem trace_of_walk {n : ℕ} {E : Edges} {s t : Fin n}
    (w : (edgeGraph n E).Walk s t) (hne : ¬ w.Nil) :
    ∃ p : List ℕ, p.length + 1 = w.length ∧ (∀ v ∈ p, v < n) ∧
      (∀ e ∈ steps s t p, Uses E e) ∧
      (steps s t p).map label = w.edges.map (Sym2.map Fin.val) := by
  induction w with
  | nil => exact (hne .nil).elim
  | @cons u v z h w ih =>
    have hu : Uses E (u.val, v.val) := (SimpleGraph.fromRel_adj _ _ _).mp h |>.2
    by_cases hw : w.Nil
    · cases hw
      exact ⟨[], rfl, by simp, by simpa [steps] using hu, rfl⟩
    obtain ⟨p, hp, hv, he, hm⟩ := ih hw
    refine ⟨v.val :: p, by simp [hp], ?_, ?_, ?_⟩
    · simpa using And.intro v.isLt hv
    · change ∀ e ∈ (u.val, v.val) :: steps v z p, Uses E e
      simpa only [List.forall_mem_cons] using And.intro hu he
    · change label (u.val, v.val) :: (steps v z p).map label = _
      rw [hm]
      rfl

private theorem walk_of_trace {n : ℕ} {E : Edges}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)
    {s t : Fin n} (p : List ℕ) (hp : ∀ e ∈ steps s t p, Uses E e) :
    ∃ w : (edgeGraph n E).Walk s t, w.length = p.length + 1 ∧
      w.edges.map (Sym2.map Fin.val) = (steps s t p).map label := by
  have next {u : Fin n} {v : ℕ} (h : Uses E (u.val, v)) :
      ∃ hv : v < n, (edgeGraph n E).Adj u ⟨v, hv⟩ := by
    rcases h with h | h
    · have he := hE _ h
      exact ⟨he.2.1, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun h' => he.2.2.1 (congrArg Fin.val h'), .inl h⟩⟩
    · have he := hE _ h
      exact ⟨he.1, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun h' => he.2.2.1 (congrArg Fin.val h'.symm), .inr h⟩⟩
  induction p generalizing s with
  | nil =>
    obtain ⟨_, hadj⟩ := next (u := s) (v := t.val) (hp _ (first_step _ _ []))
    exact ⟨.cons hadj .nil, rfl, rfl⟩
  | cons v p ih =>
    obtain ⟨hv, hadj⟩ := next (u := s) (v := v) (hp _ (first_step _ _ (v :: p)))
    obtain ⟨w, hw, hm⟩ := ih (s := ⟨v, hv⟩) fun e he => hp e (List.mem_cons_of_mem _ he)
    refine ⟨.cons hadj w, by simp [hw], ?_⟩
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, hm]
    rfl

/-! ### Framed checks -/

private def readEdge (e : Word) := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private theorem readEdge_eq {e : Word} {a : ℕ × ℕ} (h : bitDecode e = some a) : readEdge e = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private def containsArc (E a b : Word) : Bool :=
  anyF (fun k e => decide (readEdge e = readEdge k)) (delimit a ++ b) E

private theorem containsArc_iff {r : Word} {E : Edges} (h : bitDecode r = some E) (a b : Word) :
    containsArc r a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold containsArc
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b))) h
    (fun p e he => by rw [readEdge_eq he]; simp [readEdge])]
  simp

private def arcGuard (c e : Word) : Bool :=
  decide ((readEdge e).1 < decodeNat (firstFrame c)) &&
    decide ((readEdge e).2 < decodeNat (firstFrame c)) &&
    !decide ((readEdge e).1 = (readEdge e).2) &&
    !containsArc (afterFrame c) (afterFrame e) (firstFrame e)

private def simple (N r : Word) : Bool :=
  distinctPairs (fun _ a b => !decide (readEdge a = readEdge b)) [] r &&
    allF arcGuard (delimit N ++ r) r

private theorem simple_iff {r : Word} {E : Edges} (h : bitDecode r = some E) (N : Word) :
    simple N r = true ↔ E.Nodup ∧ ∀ e ∈ E, e.1 < decodeNat N ∧ e.2 < decodeNat N ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  rw [simple, Bool.and_eq_true, distinctPairs_iff (Q := (· ≠ ·)) h (fun _ => not_not.mpr rfl)
    (fun a b e f ha hb => by simp [readEdge_eq ha, readEdge_eq hb]),
    List.nodup_iff_injective_get]
  have ha : ∀ p e, bitDecode p = some e → (arcGuard (delimit N ++ r) p = true ↔
      (e : ℕ × ℕ).1 < decodeNat N ∧ e.2 < decodeNat N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) := by
    intro p e hp
    have he := readEdge_eq hp
    subst e
    have hrev : (!containsArc r (afterFrame p) (firstFrame p)) = true ↔
        (decodeNat (afterFrame p), decodeNat (firstFrame p)) ∉ E := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, containsArc_iff h]
    simp only [arcGuard, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      hrev, Bool.not_eq_true', decide_eq_true_eq, readEdge, and_assoc, ne_eq]
    exact and_congr_right' (and_congr_right' (and_congr_left' decide_eq_false_iff_not))
  rw [allF_decode (Q := fun e => decide (e.1 < decodeNat N ∧ e.2 < decodeNat N ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)) h (fun p e hp => by
        rw [Bool.eq_iff_iff, ha p e hp, decide_eq_true_eq])]
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact and_congr_left' ⟨fun hs i j he => by_contra fun hn => hs i j hn he,
    fun hi _ _ hn he => hn (hi he)⟩

private def onSteps (P : Word → Word → Word → Bool) (c S T p : Word) : Bool :=
  all2 P c (delimit S ++ p) (p ++ delimit T)

private theorem onSteps_iff {p : Word} {l : List ℕ} (hp : bitDecode p = some l)
    {P : Word → Word → Word → Bool} {c S T : Word} {Q : ℕ × ℕ → Prop}
    (h : ∀ a b, P c a b = true ↔ Q (decodeNat a, decodeNat b)) :
    onSteps P c S T p = true ↔ ∀ e ∈ steps (decodeNat S) (decodeNat T) l, Q e := by
  classical
  rw [decode_list_nat] at hp
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hp
  have he := blocks_decode_sound hps
  have h₁ : bitDecode (delimit S ++ p) = some (decodeNat S :: ps.map decodeNat) := by
    rw [decode_list_nat, he, show delimit S ++ (ps.map delimit).flatten =
      ((S :: ps).map delimit).flatten from rfl, undelimitBlocks_flatten_delimit]
    rfl
  have h₂ : bitDecode (p ++ delimit T) = some (ps.map decodeNat ++ [decodeNat T]) := by
    rw [decode_list_nat, he, show (ps.map delimit).flatten ++ delimit T =
      ((ps ++ [T]).map delimit).flatten by simp, undelimitBlocks_flatten_delimit]
    simp
  rw [onSteps, all2_decode (Q := fun x y => decide (Q (x, y))) h₁ h₂ (fun a b x y ha hb => by
    rw [Bool.eq_iff_iff, h, decide_eq_true_eq, Option.some.inj ha, Option.some.inj hb])]
  simp [steps]

private def src (x : Word) := firstFrame (afterFrame (afterFrame x))
private def dst (x : Word) := firstFrame (afterFrame (afterFrame (afterFrame x)))
private def edgeBits (x : Word) := firstFrame (afterFrame x)
private def demand (x : Word) := afterFrame (afterFrame (afterFrame (afterFrame x)))

private def shortWalk (K : ℕ) (x p : Word) : Bool :=
  !frameLt (encodeNat (K - 1)) p && onSteps
    (fun r a b => containsArc r a b || containsArc r b a) (edgeBits x) (src x) (dst x) p

private theorem shortWalk_iff {x p : Word} {E : Edges} {l : List ℕ} {K : ℕ} (hk : 0 < K)
    (he : bitDecode (edgeBits x) = some E) (hp : bitDecode p = some l) :
    shortWalk K x p = true ↔ l.length < K ∧
      ∀ e ∈ steps (decodeNat (src x)) (decodeNat (dst x)) l, Uses E e := by
  rw [shortWalk, Bool.and_eq_true, frameLt_decode hp, decode_encodeNat,
    onSteps_iff (Q := Uses E) hp (fun a b => by simp [Uses, containsArc_iff he])]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  exact and_congr_left' (by omega)

private def avoids (ab u v : Word) : Bool :=
  !(decide (decodeNat (firstFrame ab) = decodeNat u) &&
    decide (decodeNat (afterFrame ab) = decodeNat v)) &&
    !(decide (decodeNat (firstFrame ab) = decodeNat v) &&
      decide (decodeNat (afterFrame ab) = decodeNat u))

private def misses (xq a b : Word) : Bool :=
  onSteps avoids (delimit a ++ b) (src (firstFrame xq)) (dst (firstFrame xq)) (afterFrame xq)

private def apartRaw (x p q : Word) : Bool :=
  onSteps misses (delimit x ++ q) (src x) (dst x) p

private theorem apartRaw_iff {x p q : Word} {l m : List ℕ}
    (hp : bitDecode p = some l) (hq : bitDecode q = some m) :
    apartRaw x p q = true ↔ Apart (decodeNat (src x)) (decodeNat (dst x)) l m := by
  unfold apartRaw Apart
  apply onSteps_iff hp
  intro a b
  rw [misses, firstFrame_delimit, afterFrame_delimit]
  apply onSteps_iff hq
  intro u v
  simp [avoids, label, Prod.mk.injEq, not_or, imp_iff_not_or]

-- For positive K, check the instance, the number of walks, their steps and lengths,
-- and pairwise edge-disjointness. Only the fixed bound, not the input, is hard-coded.
private def verify (K : ℕ) (z : Word × Word) : Bool :=
  let x := z.1
  let w := z.2
  let N := firstFrame x
  (bitDecode (α := FixedBoundInstance) x).isSome &&
    (bitDecode (α := List (List ℕ)) w).isSome &&
    simple N (edgeBits x) &&
    decide (decodeNat (src x) < decodeNat N) && decide (decodeNat (dst x) < decodeNat N) &&
    !decide (decodeNat (src x) = decodeNat (dst x)) &&
    decide (decodeNat [] < decodeNat (demand x)) && !decide (decodeNat N < decodeNat (demand x)) &&
    !decide (decodeNat N < decodeNat (encodeNat K)) &&
    frameCountEq (demand x) w && allF (shortWalk K) x w && distinctPairs apartRaw x w

private theorem verify_iff {x w : Word} {n s t J K : ℕ} {E : Edges} {c : List (List ℕ)}
    (hk : 0 < K) (hx : bitDecode x = some (n, E, s, t, J)) (hw : bitDecode w = some c) :
    verify K (x, w) = true ↔ WellFormed (n, E, s, t, J, K) ∧ c.length = J ∧
      (∀ p ∈ c, p.length < K ∧ ∀ e ∈ steps s t p, Uses E e) ∧
      ∀ i j : Fin c.length, i ≠ j → Apart s t (c.get i) (c.get j) := by
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, h₃⟩ := decode_pair_fields h₂
  obtain ⟨ht, hj⟩ := decode_pair_fields h₃
  have hs' : decodeNat (src x) = s := Option.some.inj hs
  have ht' : decodeNat (dst x) = t := Option.some.inj ht
  have hj' : decodeNat (demand x) = J := Option.some.inj hj
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hall : allF (shortWalk K) x w = true ↔
      ∀ p ∈ c, p.length < K ∧ ∀ e ∈ steps s t p, Uses E e := by
    classical
    rw [allF_decode (Q := fun p => decide (p.length < K ∧ ∀ e ∈ steps s t p, Uses E e)) hw
      (fun a p ha => by rw [Bool.eq_iff_iff, shortWalk_iff hk he ha, hs', ht', decide_eq_true_eq])]
    simp
  have hd := distinctPairs_iff (R := apartRaw) (c := x) (Q := Apart s t) hw
    (fun p h => h _ (first_step s t p) _ (first_step s t p) rfl)
    (fun a b p q ha hb => by rw [apartRaw_iff ha hb, hs', ht'])
  have he' : bitDecode (edgeBits x) = some E := he
  simp only [verify, Bool.and_eq_true, hx, hw, Option.isSome_some, true_and, simple_iff he',
    frameCountEq_decode hw, hall, hd, hs', ht', hj', hn', decode_encodeNat,
    show decodeNat [] = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, WellFormed, hk, and_assoc, ne_eq]

/-! ### Polynomial time -/

private theorem polyEdgeEq {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun z => decide (readEdge (a z) = readEdge (b z)) := by
  have h (p q : Word) : decide (readEdge p = readEdge q) =
      (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
        decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) := by
    rw [Bool.eq_iff_iff]
    simp [readEdge]
  simp only [h]
  exact combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyContainsArc {r a b : Word → Word} (hr : IsPolyTime r) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun z => containsArc (r z) (a z) (b z) :=
  polyAnyF (P := fun k e => decide (readEdge e = readEdge k))
    (polyEdgeEq polyAfterFrame polyFirstFrame) (polyPack ha hb) hr

private theorem polySimple {N r : Word → Word} (hn : IsPolyTime N) (hr : IsPolyTime r) :
    IsPolyTime fun z => simple (N z) (r z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hg : IsPolyTime fun z => arcGuard (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (a.comp f) (f.comp f)) (polyNatLt (a.comp a) (f.comp f)))
      (polyNotB (polyNatEq (a.comp f) (a.comp a))))
      (polyNotB (polyContainsArc (f.comp a) (a.comp a) (a.comp f)))
  exact combine Bool.and
    (polyDistinctPairs (R := fun _ u v => !decide (readEdge u = readEdge v))
      (polyNotB (polyEdgeEq (f.comp a) a)) (polyConst []) hr)
    (polyAllF hg (polyPack hn hr) hr)

private theorem polyOnSteps {P : Word → Word → Word → Bool}
    (hP : IsPolyTime fun z => P (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z))) {c x p : Word → Word}
    (hc : IsPolyTime c) (hx : IsPolyTime x) (hp : IsPolyTime p) :
    IsPolyTime fun z => onSteps P (c z) (src (x z)) (dst (x z)) (p z) := by
  have h := (hx.comp polyAfterFrame).comp polyAfterFrame
  exact polyAll2 hP hc (polyPack (h.comp polyFirstFrame) hp)
    (polyAppend hp (((h.comp polyAfterFrame).comp polyFirstFrame).comp polyDelimit))

private theorem polyVerify (K : ℕ) : IsPolyTime (verify K) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hshort : IsPolyTime fun z => shortWalk K (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat (K - 1))) a))
      (polyOnSteps (P := fun r u v => containsArc r u v || containsArc r v u)
        (combine Bool.or (polyContainsArc f (a.comp f) (a.comp a))
          (polyContainsArc f (a.comp a) (a.comp f))) ((f.comp a).comp f) f a)
  have hav : IsPolyTime fun z => avoids (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    combine Bool.and (polyNotB (combine Bool.and (polyNatEq (f.comp f) (a.comp f))
      (polyNatEq (f.comp a) (a.comp a)))) (polyNotB (combine Bool.and
        (polyNatEq (f.comp f) (a.comp a)) (polyNatEq (f.comp a) (a.comp f))))
  have hm : IsPolyTime fun z => misses (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    polyOnSteps hav (polyPack (a.comp f) (a.comp a)) (f.comp f) (f.comp a)
  have hd : IsPolyTime fun z => apartRaw (firstFrame (firstFrame z))
      (afterFrame (firstFrame z)) (afterFrame z) :=
    polyOnSteps hm (polyPack (f.comp f) a) (f.comp f) (f.comp a)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have n := x.comp f
  have e := (x.comp a).comp f
  have st := (x.comp a).comp a
  have s := st.comp f
  have t := (st.comp a).comp f
  have j := (st.comp a).comp a
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have inst : PolyDecodable FixedBoundInstance := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_prod nat pair))
  have cert := polyDecodable_list (polyDecodable_list nat)
  have h₁ := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (polySimple n e)
  have h₂ := combine Bool.and (combine Bool.and (combine Bool.and h₁ (polyNatLt s n))
    (polyNatLt t n)) (polyNotB (polyNatEq s t))
  have h₃ := combine Bool.and (combine Bool.and (combine Bool.and h₂ (polyNatLt (polyConst []) j))
    (polyNotB (polyNatLt n j))) (polyNotB (polyNatLt n (polyConst (encodeNat K))))
  have h := combine Bool.and (combine Bool.and (combine Bool.and h₃ (polyFrameCountEq j w))
    (polyAllF hshort x w)) (polyDistinctPairs hd x w)
  refine polyFromRaw h ?_
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Correctness and certificate length -/

private theorem sound {x w : Word} {n s t J K : ℕ} {E : Edges} {c : List (List ℕ)}
    (hk : 0 < K) (hx : bitDecode x = some (n, E, s, t, J)) (hc : bitDecode w = some c)
    (hv : verify K (x, w) = true) :
    WellFormed (n, E, s, t, J, K) ∧ EdgeDisjointFeasible (n, E, s, t, J, K) := by
  obtain ⟨hw, rfl, hall, hd⟩ := (verify_iff hk hx hc).mp hv
  let u : Fin n := ⟨s, hw.2.1⟩
  let v : Fin n := ⟨t, hw.2.2.1⟩
  choose walks hlen hmap using fun i : Fin c.length =>
    walk_of_trace (s := u) (t := v) hw.1.2 (c.get i) (hall _ (c.get_mem i)).2
  refine ⟨hw, hw.2.1, hw.2.2.1, fun i => (walks i).toPath, ?_, ?_⟩
  · have hmem (i : Fin c.length) (e : Sym2 (Fin n)) (he : e ∈ (walks i).toPath.val.edges) :
        Sym2.map Fin.val e ∈ (steps s t (c.get i)).map label := by
      rw [← hmap i]
      exact List.mem_map_of_mem ((walks i).edges_toPath_subset_edges he)
    intro i j hij e hi hj
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (hmem i e hi)
    obtain ⟨b, hb, hf⟩ := List.mem_map.mp (hmem j e hj)
    exact hd i j hij a ha b hb (he.trans hf.symm)
  · intro i
    exact (walks i).length_bypass_le_length.trans ((hlen i).le.trans (hall _ (c.get_mem i)).1)

private theorem number_le_edges {s t J : ℕ} {E : Edges} {p : Fin J → List ℕ}
    (hu : ∀ i, ∀ e ∈ steps s t (p i), Uses E e)
    (hd : ∀ i j, i ≠ j → Apart s t (p i) (p j)) : J ≤ E.length := by
  let f := fun i => label (s, (p i).headD t)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    exact hd i j hij _ (first_step _ _ _) _ (first_step _ _ _) he
  have hsub : List.ofFn f ⊆ E.map label := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rcases hu i _ (first_step _ _ _) with h | h
    · exact List.mem_map_of_mem h
    · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩
  simpa using ((List.nodup_ofFn.mpr hinj).subperm hsub).length_le

private theorem certificate_length {x : Word} {n s t J K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, s, t, J)) (hj : J ≤ E.length) (p : Fin J → List ℕ)
    (hlen : ∀ i, (p i).length < K) (hval : ∀ i, ∀ v ∈ p i, v < n) :
    (bitEncode (List.ofFn p)).length ≤ x.length * (2 * (K * (2 * x.length + 1)) + 1) := by
  obtain ⟨N, r, hx', hn, hr⟩ := decoded_pair_parts hx
  obtain ⟨es, rest, hr', he, _⟩ := decoded_pair_parts hr
  have hn' : n.size ≤ x.length := by
    have h := MinimumEquivalentDigraph.size_decodeNat_le N
    rw [Option.some.inj hn] at h
    rw [hx', List.length_append, length_delimit]
    omega
  have hj' : J ≤ x.length := by
    have h := hj.trans (decoded_list_length_le he)
    simp only [hx', hr', List.length_append, length_delimit]
    omega
  refine (MinimumEquivalentDigraph.length_encode_list_le _ (K * (2 * x.length + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hj'))
  rw [List.forall_mem_ofFn_iff]
  intro i
  exact (list_nat_encode_length_le _ x.length fun v hv =>
    (Nat.size_le_size (hval i v hv).le).trans hn').trans (Nat.mul_le_mul_right _ (hlen i).le)

private theorem complete {x : Word} {n s t J K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, s, t, J)) (hw : WellFormed (n, E, s, t, J, K))
    (hf : EdgeDisjointFeasible (n, E, s, t, J, K)) :
    ∃ w : Word, w.length ≤ x.length * (2 * (K * (2 * x.length + 1)) + 1) ∧
      verify K (x, w) = true := by
  obtain ⟨hs, ht, paths, hd, hk⟩ := hf
  have hne : (⟨s, hs⟩ : Fin n) ≠ ⟨t, ht⟩ := fun h => hw.2.2.2.1 (congrArg Fin.val h)
  choose p hl hv hu hm using fun i : Fin J =>
    trace_of_walk (E := E) (paths i).val (SimpleGraph.Walk.not_nil_of_ne hne)
  have hlen (i) : (p i).length < K := (hl i).le.trans (hk i)
  have hsep (i j) (hne' : i ≠ j) : Apart s t (p i) (p j) := by
    intro e he f hf heq
    have hmem (k : Fin J) (a : ℕ × ℕ) (ha : a ∈ steps s t (p k)) :
        label a ∈ (paths k).val.edges.map (Sym2.map Fin.val) := by
      erw [← hm k]
      exact List.mem_map_of_mem ha
    obtain ⟨a, ha, hea⟩ := List.mem_map.mp (hmem i e he)
    obtain ⟨b, hb, heb⟩ := List.mem_map.mp (hmem j f hf)
    have hab : a = b := Sym2.map.injective Fin.val_injective (hea.trans (heq.trans heb.symm))
    exact hd i j hne' a ha (hab.symm ▸ hb)
  refine ⟨bitEncode (List.ofFn p), certificate_length hx (number_le_edges hu hsep) p hlen hv,
    (verify_iff hw.2.2.2.2.2.2.1 hx (bitDecode_bitEncode _)).mpr ?_⟩
  refine ⟨hw, List.length_ofFn, List.forall_mem_ofFn_iff.mpr fun i => ⟨hlen i, hu i⟩, ?_⟩
  intro i j hij
  rw [List.get_ofFn, List.get_ofFn]
  exact hsep _ _ fun he => hij (Fin.ext (show (i.cast List.length_ofFn).val =
    (j.cast List.length_ofFn).val from congrArg Fin.val he))

/-- **MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS belongs to NP for every fixed `K ≥ 5`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedEdgeDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 5 ≤ K) :
    fixedBoundDec K ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (2 * (Polynomial.C K * (2 * Polynomial.X + 1)) + 1),
    verify K, polyVerify K, fun x => ?_⟩
  cases hx : bitDecode (α := FixedBoundInstance) x with
  | none => simp [fixedBoundDec, hx, verify]
  | some i =>
    obtain ⟨n, E, s, t, J⟩ := i
    simp only [fixedBoundDec, hx, decide_eq_true_eq, withBound]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hl, hv⟩ := complete hx hw hf
      exact ⟨w, by simpa using hl, hv⟩
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := List (List ℕ)) w with
      | none => simp [verify, hc] at hv
      | some c => exact sound (by omega : 0 < K) hx hc hv

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
