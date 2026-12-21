/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Rotate
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# RECTILINEAR TRAVELING SALESMAN belongs to NP

The certificate gives the number of points and a tour of their indices. Each visit carries the
remaining distance plus the number of edges left, including the return edge. Thus even a zero-cost
edge strictly decreases the label. Requiring equal points to have equal labels checks both that
the indices are a permutation and that the input points are distinct as integer points.

For coordinates `a - b` and `c - d`, the absolute difference is the larger of `a + d` and `b + c`
minus the smaller. Moving the smaller terms to the other side of the label comparison leaves
only binary addition and comparison. A bounded loop computes the SUBSET SUM ripple-carry sum.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GeometricTravelingSalesman (GeometricTravelingSalesmanInstance point toInt)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.SSVerify (carry incB addB addB_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Pair := ℕ × ℕ
private abbrev Site := Pair × Pair

/-! ### Binary addition on payloads -/

-- Unread operands, carry, and the low bits already written.
private def state (a b : Bits) (c : Bool) (out : Bits) : Bits :=
  delimit a ++ (delimit b ++ (c :: out))

private def digit (a b : Bits) (c : Bool) : Bits :=
  if a.isEmpty && b.isEmpty && !c then [] else [a.headD false ^^ b.headD false ^^ c]

private def advance (s : Bits) : Bits :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let r := afterFrame (afterFrame s)
  state a.tail b.tail (carry (a.headD false) (b.headD false) (r.headD false))
    (r.tail ++ digit a b (r.headD false))

private theorem add_digit (a b : Bits) (c : Bool) :
    digit a b c ++ addB (carry (a.headD false) (b.headD false) c) a.tail b.tail = addB c a b := by
  cases b with
  | cons => simp [digit, addB]
  | nil =>
    cases a with
    | nil => cases c <;> rfl
    | cons x xs => cases x <;> cases c <;> rfl

private theorem advance_iterate (k : ℕ) (a b : Bits) (c : Bool) (out : Bits)
    (ha : a.length < k) (hb : b.length < k) :
    advance^[k] (state a b c out) = state [] [] false (out ++ addB c a b) := by
  induction k generalizing a b c out with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hs : advance (state a b c out) = state a.tail b.tail
        (carry (a.headD false) (b.headD false) c) (out ++ digit a b c) := by
      simp [advance, state]
    rw [hs]
    by_cases hk : k = 0
    · subst k
      rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]
      cases c <;> rfl
    rw [ih _ _ _ _ (by simp; omega) (by simp; omega), List.append_assoc, add_digit]

private theorem polyAdvance : IsPolyTime advance := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hx := polyHead ha
  have hy := polyHead hb
  have hc := polyHead hr
  have hxy := combine Bool.xor hx hy
  have hd := polyIte (combine Bool.and (combine Bool.and (ha.comp polyIsEmpty)
    (hb.comp polyIsEmpty)) (polyNotB hc)) (polyConst [])
    ((combine Bool.xor hxy hc).comp isPolyTime_singleton)
  have hcarry := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hc hxy)
  exact polyPack (ha.comp polyTail) (polyPack (hb.comp polyTail)
    (polyAppend (hcarry.comp isPolyTime_singleton) (polyAppend (hr.comp polyTail) hd)))

-- Track polynomial time for a natural-valued function via its canonical binary digits.
private def Fast (f : Bits → ℕ) : Prop := IsPolyTime fun s => encodeNat (f s)

private theorem fastRead {a : Bits → Bits} (ha : IsPolyTime a) : Fast fun s => decodeNat (a s) := by
  simpa only [Fast, Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem Fast.add {a b : Bits → ℕ} (ha : Fast a) (hb : Fast b) :
    Fast fun s => a s + b s := by
  have hiter := IsPolyTime.iterate polyAdvance 12 (fun s => by
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have hd (u v : Bits) (c : Bool) : (digit u v c).length ≤ 1 := by
      unfold digit
      split <;> simp
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [advance, state, List.length_append, length_delimit, List.length_tail,
      List.length_cons]
    have := hd (firstFrame s) (firstFrame (afterFrame s)) ((afterFrame (afterFrame s)).headD false)
    omega)
  have hinit : IsPolyTime fun s => state (encodeNat (a s)) (encodeNat (b s)) false [] :=
    polyPack ha (polyPack hb (polyConst [false]))
  unfold Fast
  convert (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyTail)
    using 2 with s
  simp only [Function.comp_apply]
  rw [advance_iterate]
  · simp [state, addB_encodeNat]
  all_goals rw [length_bitEncode_bits]; simp only [state, List.length_append, length_delimit]; omega

private theorem Fast.lt {a b : Bits → ℕ} (ha : Fast a) (hb : Fast b) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [decode_encodeNat] using polyNatLt ha hb

private theorem Fast.max {a b : Bits → ℕ} (ha : Fast a) (hb : Fast b) :
    Fast fun s => max (a s) (b s) := by
  simpa only [Fast, decide_eq_true_eq, max_def, apply_ite encodeNat, ← not_lt, ite_not] using
    polyIte (hb.lt ha) ha hb

private theorem Fast.min {a b : Bits → ℕ} (ha : Fast a) (hb : Fast b) :
    Fast fun s => min (a s) (b s) := by
  simpa only [Fast, decide_eq_true_eq, min_def, apply_ite encodeNat, ← not_lt, ite_not] using
    polyIte (hb.lt ha) hb ha

/-! ### The labelled tour -/

private def visit (P : List Site) (v : ℕ) := point (P.getD v default)

private def dist (P : List Site) (u v : ℕ) := rectilinearDist (visit P u) (visit P v)

-- The final edge goes back to r, even for a one-point tour.
private def path (P : List Site) (r : ℕ) (t : List ℕ) : ℕ :=
  (List.zipWith (dist P) t (t.tail ++ [r])).sum

private theorem path_eq (P : List Site) (B r : ℕ) (t : List ℕ)
    (h : ∀ v ∈ r :: t, v < P.length) :
    path P r (r :: t) = Tsp.TourLength (toTspInstance (P, B)).2.1 (r :: t) := by
  have rot : (r :: t).tail ++ [r] = (r :: t).rotate 1 := by
    rw [List.rotate_cons_succ, List.rotate_zero]; rfl
  rw [path, rot, Tsp.TourLength]
  congr 1
  generalize r :: t = l at *
  refine List.ext_getElem (by simp) fun j hj hj' => ?_
  have h₁ : j < l.length := by simpa using hj'
  have h₂ := Nat.mod_lt (j + 1) (Nat.zero_lt_of_lt h₁)
  have hu := h _ (List.getElem_mem h₁)
  have hv := h _ (List.getElem_mem h₂)
  simp only [List.getElem_zipWith, List.getElem_rotate, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, toTspInstance, dist, visit,
    List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
  rw [List.getD_eq_getElem _ [] (by simpa using hu), List.getElem_map, List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_map]

private theorem visits_perm {P : List Site} {t : List ℕ} (ht : t.Perm (List.range P.length)) :
    (t.map (visit P)).Perm (P.map point) := by
  have he : (List.range P.length).map (visit P) = P.map point := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < P.length := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, visit, List.getD_eq_getElem _ _ hj']
  exact he ▸ ht.map (visit P)

private def steps (P : List Site) (r : ℕ) (e : Pair) (L : List Pair) : Bool :=
  ((e :: L).zip (L ++ [(r, 0)])).all fun (a, b) => decide (dist P a.1 b.1 + b.2 < a.2)

private theorem steps_cons (P : List Site) (r : ℕ) (e f : Pair) (L : List Pair) :
    steps P r e (f :: L) = (decide (dist P e.1 f.1 + f.2 < e.2) && steps P r f L) := by
  simp only [steps, List.cons_append, List.zip_cons_cons, List.all_cons]

private theorem path_cons (P : List Site) (r u v : ℕ) (t : List ℕ) :
    path P r (u :: v :: t) = dist P u v + path P r (v :: t) := by
  simp [path]

private theorem steps_sound {P : List Site} {r : ℕ} {e : Pair} {L : List Pair}
    (hs : steps P r e L = true) :
    path P r (e.1 :: L.map Prod.fst) + (L.length + 1) ≤ e.2 ∧
    ((e :: L).map Prod.snd).Nodup ∧ ∀ f ∈ L, f.2 < e.2 := by
  induction L generalizing e with
  | nil =>
    simp [steps] at hs
    simp [path, hs]
  | cons f L ih =>
    rw [steps_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hp, hn, hb⟩ := ih hs.2
    have lt : ∀ a ∈ f :: L, a.2 < e.2 := by
      rintro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · exact lt_trans (hb _ ha) (by omega)
    refine ⟨?_, List.nodup_cons.2 ⟨?_, hn⟩, lt⟩
    · rw [List.map_cons, path_cons, List.length_cons]; omega
    · intro h
      obtain ⟨a, ha, he⟩ := List.mem_map.1 h
      exact (lt a ha).ne he

private theorem label (P : List Site) (r u : ℕ) (t : List ℕ) :
    ∃ (b : ℕ) (L : List Pair), L.map Prod.fst = t ∧ steps P r (u, b) L = true ∧
      b = path P r (u :: t) + (t.length + 1) := by
  induction t generalizing u with
  | nil => exact ⟨dist P u r + 1, [], rfl, by simp [steps], by simp [path]⟩
  | cons v t ih =>
    obtain ⟨b, L, he, hs, hb⟩ := ih v
    refine ⟨dist P u v + b + 1, (v, b) :: L, by simp [he], ?_, ?_⟩
    · simp [steps_cons, hs]
    · rw [path_cons, List.length_cons]; omega

private def valid (P : List Site) (C : List Pair) (a : Pair) : Bool :=
  decide (a.1 < P.length) && C.all fun b =>
    !decide (visit P a.1 = visit P b.1) || decide (a.2 = b.2)

private def check (P : List Site) (B n : ℕ) (e : Pair) (L : List Pair) : Bool :=
  decide (P.length = n) && decide ((e :: L).length = n) && decide (0 < B) &&
    !decide (B + n < e.2) && (e :: L).all (valid P (e :: L)) && steps P e.1 e L

private theorem check_sound {P : List Site} {B n : ℕ} {e : Pair} {L : List Pair}
    (hc : check P B n e L = true) :
    GeometricTravelingSalesman.WellFormed (P, B) ∧ RectilinearTravelingSalesmanFeasible (P, B) := by
  simp only [check, valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hn, hl⟩, hB⟩, hcost⟩, hv⟩, hs⟩ := hc
  obtain ⟨hp, hd, -⟩ := steps_sound hs
  have hinj : ((e :: L).map (fun a => visit P a.1)).Nodup := by
    refine (hd.of_map _).map_on fun a ha b hb he => ?_
    have hh := ((hv a ha).2 b hb).resolve_left (not_not.mpr he)
    exact List.inj_on_of_nodup_map hd ha hb hh
  change ((e :: L).map (visit P ∘ Prod.fst)).Nodup at hinj
  rw [← List.map_map] at hinj
  have ht := hinj.of_map (visit P)
  have hlt : ∀ v ∈ (e :: L).map Prod.fst, v < P.length := by
    intro v hv'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv'
    exact (hv a ha).1
  have hperm := (ht.subperm (l₂ := List.range P.length)
    (fun _ h => List.mem_range.2 (hlt _ h))).perm_of_length_le (by rw [List.length_range,
      List.length_map, hl, hn])
  rw [List.length_cons] at hl
  refine ⟨⟨show 0 < P.length by omega, (visits_perm hperm).nodup_iff.mp hinj, hB⟩,
    (e :: L).map Prod.fst, ht, by simp [toTspInstance, hl, hn],
    fun v h => hperm.mem_iff.mpr (List.mem_range.mpr h), ?_⟩
  rw [List.map_cons, ← path_eq P B e.1 _ hlt]
  change _ ≤ B
  omega

private theorem check_complete {P : List Site} {B : ℕ}
    (hw : GeometricTravelingSalesman.WellFormed (P, B))
    (hf : RectilinearTravelingSalesmanFeasible (P, B)) :
    ∃ e L, check P B P.length e L = true := by
  obtain ⟨hP, hd, hB⟩ := hw
  obtain ⟨t, ht, hl, hmem, hcost⟩ := hf
  change t.length = P.length at hl
  change 0 < P.length at hP
  have hperm := ((List.nodup_range (n := P.length)).subperm
    (l₂ := t) (fun v hv => hmem v (List.mem_range.mp hv))).perm_of_length_le
      (by rw [List.length_range, hl])
  cases t with
  | nil => simp at hl; omega
  | cons r t =>
    have hlt : ∀ v ∈ r :: t, v < P.length := fun _ hv => List.mem_range.mp (hperm.mem_iff.mpr hv)
    rw [← path_eq P B r t hlt] at hcost
    change _ ≤ B at hcost
    obtain ⟨b, L, he, hs, hb⟩ := label P r r t
    have hmap : ((r, b) :: L).map Prod.fst = r :: t := by simp [he]
    have hlen := congrArg List.length hmap
    rw [List.length_map, hl] at hlen
    rw [List.length_cons] at hl
    refine ⟨(r, b), L, ?_⟩
    simp only [check, hlen, decide_true, hB, Bool.true_and, hs, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, valid, Bool.or_eq_true,
      decide_eq_true_eq]
    refine ⟨by omega, fun a ha => ⟨hlt a.1 (hmap ▸ List.mem_map_of_mem ha), fun d hd' => ?_⟩⟩
    have hn : (((r, b) :: L).map Prod.fst).Nodup := hmap.symm ▸ ht
    have hv : ((((r, b) :: L).map Prod.fst).map (visit P)).Nodup := by
      rw [hmap]; exact (visits_perm hperm.symm).nodup_iff.mpr hd
    apply or_iff_not_imp_left.mpr
    intro hne
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hn ha hd'
      (List.inj_on_of_nodup_map hv (List.mem_map_of_mem ha) (List.mem_map_of_mem hd')
        (not_not.mp hne)))

/-! ### Reading arbitrary encodings -/

private def readPair (p : Bits) : Pair := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readSite (p : Bits) : Site := (readPair (firstFrame p), readPair (afterFrame p))

private def atIndex (p a : Bits) := point (readSite (frameAt (firstFrame a) p))

private def edge (p a b : Bits) : Bool :=
  decide (rectilinearDist (atIndex p a) (atIndex p b) + (readPair b).2 < (readPair a).2)

private def same (c b : Bits) : Bool :=
  !decide (atIndex (firstFrame c) (afterFrame c) = atIndex (firstFrame c) b) ||
    decide ((readPair (afterFrame c)).2 = (readPair b).2)

private def validRaw (c a : Bits) : Bool :=
  frameLt (firstFrame a) (firstFrame c) && allF same (delimit (firstFrame c) ++ a) (afterFrame c)

-- Shift the list one visit to the left, appending the first index with label zero.
private def successors (w : Bits) : Bits :=
  afterFrame w ++ delimit (bitEncode ((readPair (firstFrame w)).1, (0 : ℕ)))

private def raw (p b n w : Bits) : Bool :=
  frameCountEq n p && frameCountEq n w && decide (0 < decodeNat b) &&
    !decide (decodeNat b + decodeNat n < (readPair (firstFrame w)).2) &&
    allF validRaw (delimit p ++ w) w && all2 edge p w (successors w)

private abbrev Certificate := ℕ × List Pair

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GeometricTravelingSalesmanInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    raw (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (afterFrame q.2)

private theorem readPair_eq {p : Bits} {a : Pair} (h : bitDecode p = some a) : readPair p = a := by
  obtain ⟨a, b⟩ := a
  exact Prod.ext (Option.some.inj (decode_pair_fields h).1)
    (Option.some.inj (decode_pair_fields h).2)

private theorem atIndex_eq {p a : Bits} {P : List Site} {e : Pair}
    (hp : bitDecode p = some P) (ha : bitDecode a = some e) : atIndex p a = visit P e.1 := by
  rw [← readPair_eq ha]
  unfold atIndex visit
  change _ = point (P.getD (decodeNat (firstFrame a)) default)
  by_cases h : decodeNat (firstFrame a) < P.length
  · rw [List.getD_eq_getElem _ _ h]
    have hd := decode_pair_fields (frameAt_decode hp h)
    rw [readSite, readPair_eq hd.1, readPair_eq hd.2]
    rfl
  · have hf : frameAt (firstFrame a) p = [] := by
      change (undelimitBlocks p).bind (List.mapM bitDecode) = some P at hp
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hp
      have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
      simp only [frameAt, hb]
      exact List.getD_eq_default _ _ (by omega)
    rw [hf, List.getD_eq_default _ _ (by omega)]
    rfl

private theorem validRaw_eq {p w a : Bits} {P : List Site} {C : List Pair} {e : Pair}
    (hp : bitDecode p = some P) (hw : bitDecode w = some C) (ha : bitDecode a = some e) :
    validRaw (delimit p ++ w) a = valid P C e := by
  have he : decodeNat (firstFrame a) = e.1 := congrArg Prod.fst (readPair_eq ha)
  simp only [validRaw, valid, firstFrame_delimit, afterFrame_delimit, frameLt_decode hp, he]
  congr 1
  apply allF_decode hw
  intro b f hb
  simp only [same, firstFrame_delimit, afterFrame_delimit, atIndex_eq hp ha, atIndex_eq hp hb,
    readPair_eq ha, readPair_eq hb]

private theorem successors_eq {w : Bits} {e : Pair} {L : List Pair}
    (hw : bitDecode w = some (e :: L)) :
    readPair (firstFrame w) = e ∧ bitDecode (successors w) = some (L ++ [(e.1, 0)]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some (e :: L) at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => simp at hm
  | cons b bs =>
    obtain ⟨hbe, hbs⟩ := List.forall₂_cons.1 (List.mapM_eq_some_iff_forall₂.mp hm)
    have he := readPair_eq hbe
    have ht := List.mapM_eq_some_iff_forall₂.mpr hbs
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, he, successors,
      afterFrame_delimit, true_and]
    have hcat (x : Bits) : (bs.map delimit).flatten ++ delimit x =
        ((bs ++ [x]).map delimit).flatten := by simp
    rw [hcat]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    simp [List.mapM_append, ht]

private theorem verify_eq {x w : Bits} {P : List Site} {B n : ℕ} {e : Pair} {L : List Pair}
    (hx : bitDecode x = some (P, B)) (hw : bitDecode w = some (n, e :: L)) :
    verify (x, w) = check P B n e L := by
  obtain ⟨hp, hb⟩ := decode_pair_fields hx
  obtain ⟨hn, hc⟩ := decode_pair_fields hw
  obtain ⟨he, hnext⟩ := successors_eq hc
  have hstep := all2_decode (P := edge) (c := firstFrame x)
    (Q := fun a b => decide (dist P a.1 b.1 + b.2 < a.2)) hc hnext (by
      intro a b i j ha hb
      rw [edge, atIndex_eq hp ha, atIndex_eq hp hb, readPair_eq ha, readPair_eq hb, dist])
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, frameCountEq_decode hp,
    frameCountEq_decode hc, Option.some.inj hb, Option.some.inj hn, he, hstep,
    allF_decode hc (fun _ _ ha => validRaw_eq hp hc ha), check, steps, List.length_append,
    List.length_nil, List.length_cons, Nat.zero_add, decide_true]

private theorem verify_empty {x w : Bits} {n : ℕ} (hw : bitDecode w = some (n, ([] : List Pair))) :
    verify (x, w) = false := by
  have hc := (decode_pair_fields hw).2
  change (undelimitBlocks (afterFrame w)).bind (List.mapM bitDecode) = some ([] : List Pair) at hc
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hc
  have he := List.eq_nil_of_length_eq_zero (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  subst bs
  have hnil : afterFrame w = [] := blocks_decode_sound hb
  have hs : successors [] = (([bitEncode ((readPair (firstFrame [])).1, (0 : ℕ))]).map
      delimit).flatten := by simp [successors]
  simp only [verify, raw, hnil, hs, all2, undelimitBlocks_flatten_delimit,
    show undelimitBlocks [] = some [] from rfl]
  simp

/-! ### Complexity of the checks -/

private def hi (a b : Pair) := max (a.1 + b.2) (a.2 + b.1)
private def lo (a b : Pair) := min (a.1 + b.2) (a.2 + b.1)

private theorem balance (a b : Pair) : (toInt a - toInt b).natAbs + lo a b = hi a b := by
  unfold toInt lo hi
  omega

private theorem fastParts {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    (Fast fun s => hi (readPair (a s)) (readPair (b s))) ∧
    (Fast fun s => lo (readPair (a s)) (readPair (b s))) := by
  have hx := (fastRead (ha.comp polyFirstFrame)).add (fastRead (hb.comp polyAfterFrame))
  have hy := (fastRead (ha.comp polyAfterFrame)).add (fastRead (hb.comp polyFirstFrame))
  exact ⟨hx.max hy, hx.min hy⟩

private theorem polyCost {a b : Bits → Bits} {u v : Bits → ℕ} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hu : Fast u) (hv : Fast v) : IsPolyTime fun s =>
    decide (rectilinearDist (point (readSite (a s))) (point (readSite (b s))) + u s < v s) := by
  obtain ⟨hx, hx'⟩ := fastParts (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)
  obtain ⟨hy, hy'⟩ := fastParts (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)
  convert ((hx.add hy).add hu).lt ((hx'.add hy').add hv) using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Function.comp_apply, rectilinearDist, point, readSite, ← balance]
  omega

private theorem polySame : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP := hF.comp hF
  have ha := hF.comp hA
  have ht := polyCost (polyFrameAt (ha.comp hF) hP) (polyFrameAt (hA.comp hF) hP)
    (u := fun _ => 0) (v := fun _ => 1) (polyConst []) (polyConst (encodeNat 1))
  have he : ∀ p q, decide (rectilinearDist p q + 0 < 1) = decide (p = q) := by
    intro p q
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Prod.ext_iff, rectilinearDist]
    omega
  simp only [he] at ht
  exact combine Bool.or (polyNotB ht) (polyNatEq (ha.comp hA) (hA.comp hA))

private theorem polyRaw {p b n w : Bits → Bits} (hp : IsPolyTime p) (hb : IsPolyTime b)
    (hn : IsPolyTime n) (hw : IsPolyTime w) : IsPolyTime fun s => raw (p s) (b s) (n s) (w s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hv : IsPolyTime fun s => validRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (hA.comp hF) (hF.comp hF))
      (polyAllF polySame (polyPack (hF.comp hF) hA) (hF.comp hA))
  have h₁ := hA.comp hF
  have h₂ := hA.comp hA
  have he : IsPolyTime fun s => edge (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyCost (polyFrameAt (h₁.comp hF) hF) (polyFrameAt (h₂.comp hF) hF)
      (fastRead (h₂.comp hA)) (fastRead (h₁.comp hA))
  have hret : IsPolyTime fun s => bitEncode ((readPair (firstFrame (w s))).1, (0 : ℕ)) :=
    polyPack (fastRead ((hw.comp hF).comp hF)) (polyConst [])
  have hs : IsPolyTime fun s => successors (w s) :=
    polyAppend (hw.comp hA) (hret.comp polyDelimit)
  have hz : Fast fun _ => 0 := polyConst []
  have hcost := ((fastRead hb).add (fastRead hn)).lt (fastRead ((hw.comp hF).comp hA))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameCountEq hn hp) (polyFrameCountEq hn hw)) (hz.lt (fastRead hb)))
    (polyNotB hcost)) (polyAllF hv (polyPack hp hw) hw)) (polyAll2 he hp hw hs)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable GeometricTravelingSalesmanInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hpair hpair)) polyDecodable_nat
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hpair)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyRaw (hx.comp polyFirstFrame) (hx.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### A quadratic bound and membership -/

private theorem short {x : Bits} {P : List Site} {B : ℕ} {e : Pair} {L : List Pair}
    (hx : bitDecode x = some (P, B)) (hc : check P B P.length e L = true) :
    (bitEncode (P.length, e :: L)).length ≤ 10 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  have hn' : P.length.size ≤ x.length := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have hB : B.size ≤ x.length + 1 := by
    have hb : decodeNat (afterFrame x) = B := Option.some.inj (decode_pair_fields hx).2
    rw [← hb, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.succ_le_succ (length_afterFrame_le x))
  have hsum : (B + P.length).size ≤ x.length + 2 := by
    apply Nat.size_le.mpr
    have hb := Nat.size_le.mp hB
    have hp := Nat.size_le.mp (hn'.trans (Nat.le_succ _))
    rw [pow_succ]
    omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, valid] at hc
  obtain ⟨⟨⟨⟨⟨-, hl⟩, -⟩, he⟩, hv⟩, hs⟩ := hc
  have hlist : (bitEncode (e :: L)).length ≤ (e :: L).length * (2 * (3 * x.length + 3) + 1) := by
    apply MaximumLeafSpanningTree.length_encode_list_le
    intro a ha
    have hi := (Nat.size_le_size (hv a ha).1.le).trans hn'
    have hab : a.2 ≤ e.2 := by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_rfl
      · exact ((steps_sound hs).2.2 a ha).le
    have hb := (Nat.size_le_size (hab.trans (not_lt.mp he))).trans hsum
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  rw [hl] at hlist
  have hlen := hlist.trans (Nat.mul_le_mul_right _ hn)
  change (delimit (bitEncode P.length) ++ bitEncode (e :: L)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  ring_nf at hlen ⊢
  omega

/-- **RECTILINEAR TRAVELING SALESMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem rectilinearTravelingSalesman_mem_NP :
    rectilinearTravelingSalesmanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GeometricTravelingSalesmanInstance) x with
  | none => simp [rectilinearTravelingSalesmanDec, hx, verify]
  | some i =>
    obtain ⟨P, B⟩ := i
    simp only [rectilinearTravelingSalesmanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨e, L, hc⟩ := check_complete hw hf
      exact ⟨bitEncode (P.length, e :: L), by simpa using short hx hc,
        (verify_eq hx (bitDecode_bitEncode (P.length, e :: L))).trans hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨n, _ | ⟨e, L⟩⟩ := c
        · rw [verify_empty hw] at hv; contradiction
        · exact check_sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
