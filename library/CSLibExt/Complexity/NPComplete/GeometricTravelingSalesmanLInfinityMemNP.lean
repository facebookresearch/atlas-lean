/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GEOMETRIC TRAVELING SALESMAN in the L∞ metric belongs to NP

The certificate lists pairs `(v, t)` of a point index and an arrival time. Consecutive times
must increase strictly, by at least the distance travelled. For the return edge the verifier
appends the first index with time `B`. This allows a singleton tour since `B` is positive.
Two visits to the same geometric point must have equal times. Thus all visits are distinct,
and checking the number of visits suffices to show that every point is visited.

The bit-string verifier compares sums of binary naturals, moving the negative parts of signed
coordinates across the inequality. It obtains the sums from the target field of the PARTITION
to SUBSET-SUM reduction. Neither coordinates nor the time bound are enumerated.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GeometricTravelingSalesman
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Points := List ((ℕ × ℕ) × (ℕ × ℕ))
private abbrev Visit := ℕ × ℕ

private def loc (P : Points) (v : ℕ) := point (P.getD v default)

private def leg (P : Points) (t : List ℕ) (j : ℕ) :=
  chebyshevDist (loc P (t.getD j 0)) (loc P (t.getD ((j + 1) % t.length) 0))

private def elapsed (P : Points) (t : List ℕ) (k : ℕ) := ((List.range k).map (leg P t)).sum

private theorem elapsed_succ (P : Points) (t : List ℕ) (k : ℕ) :
    elapsed P t (k + 1) = elapsed P t k + leg P t k := List.sum_range_succ _ _

private theorem elapsed_total (P : Points) (B : ℕ) (t : List ℕ)
    (hv : ∀ v ∈ t, v < P.length) :
    elapsed P t t.length = Tsp.TourLength (toTspInstance (P, B)).2.1 t := by
  unfold elapsed Tsp.TourLength
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.mp hj
  have hq := Nat.mod_lt (j + 1) (show 0 < t.length by omega)
  have ha := hv _ (List.getElem_mem hj)
  have hb := hv _ (List.getElem_mem hq)
  simp only [leg, loc, toTspInstance, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hq,
    List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  rw [List.getD_eq_getElem _ [] (n := t[j]) (by simpa using ha), List.getElem_map,
    List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map,
    List.getElem_map]

private theorem loc_perm {P : Points} {t : List ℕ} (h : t.Perm (List.range P.length)) :
    (t.map (loc P)).Perm (P.map point) := by
  have he : (List.range P.length).map (loc P) = P.map point := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj' : j < P.length := by simpa using hj
    simp only [loc, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj']
  rw [← he]
  exact h.map _

private theorem dist_zero (p q : ℤ × ℤ) : chebyshevDist p q = 0 ↔ p = q := by
  simp [chebyshevDist, Prod.ext_iff, sub_eq_zero]

/-- Comparison for the two loops: consecutive visits must fit within their time gap;
any two visits at the same location must have equal times. -/
private def pairOK (next : Bool) (P : Points) (e f : Visit) : Prop :=
  e.1 < P.length ∧ f.1 < P.length ∧
  if next then e.2 < f.2 ∧ e.2 + chebyshevDist (loc P e.1) (loc P f.1) ≤ f.2
  else loc P e.1 = loc P f.1 → e.2 = f.2

private def following (C : List Visit) (B : ℕ) := C.tail ++ [((C.getD 0 (0, 0)).1, B)]

private def Accept (P : Points) (B : ℕ) (C : List Visit) : Prop :=
  C.length = P.length ∧ C.length = (following C B).length ∧
    (∀ p ∈ C.zip (following C B), pairOK true P p.1 p.2) ∧
    ∀ e ∈ C, ∀ f ∈ C, pairOK false P e f

private theorem following_at {C : List Visit} {B j : ℕ} (hj : j < C.length)
    (hf : j < (following C B).length) :
    (following C B)[j] = if h : j + 1 < C.length then C[j + 1] else (C[0].1, B) := by
  unfold following at *
  split
  · rw [List.getElem_append_left (by simp; omega), List.getElem_tail]
  · have he : j - C.tail.length = 0 := by simp; omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [he, List.getElem_cons_zero, List.getD_eq_getElem _ _ (by omega : 0 < C.length)]

private theorem sound {P : Points} {B : ℕ} {C : List Visit} (h : Accept P B C) :
    WellFormed (P, B) ∧ GeometricTravelingSalesmanLInfinityFeasible (P, B) := by
  obtain ⟨hlen, hf, hstep, hall⟩ := h
  have hc : 0 < C.length := by rw [hf]; simp [following]
  have step (j : ℕ) (hj : j < C.length) :
      pairOK true P C[j] (if h : j + 1 < C.length then C[j + 1] else (C[0].1, B)) := by
    have hz : j < (C.zip (following C B)).length := by simp [← hf, hj]
    have hs := hstep _ (List.getElem_mem hz)
    rw [List.getElem_zip, following_at hj] at hs
    exact hs
  have mono (i j : ℕ) (hi : i < C.length) (hj : j < C.length) (hij : i < j) :
      C[i].2 < C[j].2 := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hs := step j (by omega)
      simp only [pairOK, dite_eq_left hj, ↓reduceIte] at hs
      have lt : C[j].2 < C[j + 1].2 := hs.2.2.1
      by_cases he : i = j
      · subst i; exact lt
      exact lt_trans (ih (by omega) (by omega)) lt
  let t := C.map Prod.fst
  have ht : t.length = C.length := List.length_map _
  have hv : ∀ v ∈ t, v < P.length := by
    intro v hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact (hall e he e he).1
  have hd : (t.map (loc P)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [t, List.length_map] at hi hj
    simp only [t, List.getElem_map]
    have ha := (hall _ (List.getElem_mem hi) _ (List.getElem_mem hj)).2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at ha
    exact fun he => (mono i j hi hj hij).ne (ha he)
  have hn := List.Nodup.of_map _ hd
  have hp : t.Perm (List.range P.length) := by
    apply (hn.subperm (fun v h => List.mem_range.mpr (hv v h))).perm_of_length_le
    simp [ht, hlen]
  have bound (j : ℕ) (hj : j < C.length) : elapsed P t j ≤ C[j].2 := by
    induction j with
    | zero => simp [elapsed]
    | succ j ih =>
      have hj' : j < C.length := by omega
      have hs := step j hj'
      simp only [pairOK, dite_eq_left hj, ↓reduceIte] at hs
      rw [elapsed_succ, leg, Nat.mod_eq_of_lt (by omega : j + 1 < t.length),
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [t, List.getElem_map]
      exact (Nat.add_le_add_right (ih hj') _).trans hs.2.2.2
  let k := C.length - 1
  have hk : k < C.length := by unfold k; omega
  have he : k + 1 = t.length := by unfold k; omega
  have hs := step k hk
  rw [dite_eq_right (by omega)] at hs
  simp only [pairOK, ↓reduceIte] at hs
  refine ⟨⟨by dsimp; omega, (loc_perm hp).nodup_iff.mp hd, lt_of_le_of_lt (Nat.zero_le _) hs.2.2.1⟩,
    t, hn, ht.trans hlen, fun v h => hp.mem_iff.mpr (List.mem_range.mpr h), ?_⟩
  change Tsp.TourLength (toTspInstance (P, B)).2.1 t ≤ B
  rw [← elapsed_total P B t hv, ← he, elapsed_succ, leg, he, Nat.mod_self,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  simp only [t, List.getElem_map]
  exact (Nat.add_le_add_right (bound k hk) _).trans hs.2.2.2

private def visits (P : Points) (t : List ℕ) : List Visit :=
  (List.range t.length).map fun j => (t.getD j 0, elapsed P t j)

private theorem complete {P : Points} {B : ℕ} (hw : WellFormed (P, B))
    (h : GeometricTravelingSalesmanLInfinityFeasible (P, B)) :
    ∃ C, Accept P B C ∧ ∀ e ∈ C, e.1 < P.length ∧ e.2 ≤ B := by
  obtain ⟨t, -, ht, hv, hc⟩ := h
  change t.length = P.length at ht
  change ∀ v < P.length, v ∈ t at hv
  obtain ⟨hpos, hd, hb⟩ := hw
  change 0 < P.length at hpos
  change 0 < B at hb
  have hp : t.Perm (List.range P.length) := by
    symm
    apply (List.nodup_range.subperm (fun v h => hv v (List.mem_range.mp h))).perm_of_length_le
    simp [ht]
  have valid (v : ℕ) (h : v ∈ t) := List.mem_range.mp (hp.mem_iff.mp h)
  have distinct := (loc_perm hp).nodup_iff.mpr hd
  have total : elapsed P t t.length ≤ B := by rw [elapsed_total _ B _ valid]; exact hc
  have mono : Monotone (elapsed P t) := monotone_nat_of_le_succ fun j => by
    rw [elapsed_succ]; omega
  let C := visits P t
  have hl : C.length = t.length := by simp [C, visits]
  have entry (j : ℕ) (hj : j < C.length) : C[j] = (t[j]'(by omega), elapsed P t j) := by
    simp only [C, visits, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (show j < t.length by omega)]
  have each (e : Visit) (he : e ∈ C) : e.1 < P.length ∧ e.2 ≤ B := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [entry j hj]
    exact ⟨valid _ (List.getElem_mem _), (mono (by omega : j ≤ t.length)).trans total⟩
  have hf : C.length = (following C B).length := by simp [following]; omega
  refine ⟨C, ⟨hl.trans ht, hf, ?_, ?_⟩, each⟩
  · rw [List.forall_mem_iff_getElem]
    intro j hj
    have hj' : j < C.length := by simpa [← hf] using hj
    have hjt : j < t.length := by omega
    have hq := valid _ (List.getElem_mem hjt)
    rw [List.getElem_zip, following_at hj', entry j hj']
    have cost := elapsed_succ P t j
    rw [leg, List.getD_eq_getElem _ _ hjt] at cost
    split
    · rename_i hs
      have hs' : j + 1 < t.length := by omega
      rw [entry _ hs]
      simp only [pairOK, ↓reduceIte]
      rw [Nat.mod_eq_of_lt hs', List.getD_eq_getElem _ _ hs'] at cost
      have ne : loc P t[j] ≠ loc P t[j+1] := by
        have := distinct.getElem_inj_iff (i := j) (j := j+1) (hi := by simpa)
          (hj := by simpa)
        simpa using this
      have nz := mt (dist_zero _ _).mp ne
      exact ⟨hq, valid _ (List.getElem_mem hs'), by omega, cost.ge⟩
    · have hz : 0 < t.length := by omega
      rw [entry 0 (by omega)]
      simp only [pairOK, ↓reduceIte]
      have he : j + 1 = t.length := by omega
      rw [he, Nat.mod_self, List.getD_eq_getElem _ _ hz] at cost
      refine ⟨hq, valid _ (List.getElem_mem hz), ?_, cost.ge.trans total⟩
      by_cases h0 : j = 0
      · subst j; simpa [elapsed] using hb
      have ne : loc P t[j] ≠ loc P t[0] := by
        have := distinct.getElem_inj_iff (i := j) (j := 0) (hi := by simpa) (hj := by simpa)
        simpa [h0] using this
      have nz := mt (dist_zero _ _).mp ne
      omega
  · intro e he f hf'
    refine ⟨(each _ he).1, (each _ hf').1, ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf'
    rw [entry j hj, entry k hk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro heq
    have inj := distinct.getElem_inj_iff (i := j) (j := k) (hi := by simp; omega)
      (hj := by simp; omega)
    simp only [List.getElem_map] at inj
    rw [inj.mp heq]

/-! ### Reading the visits and comparing coordinates on raw bit strings -/

private abbrev Bits := List Bool

-- One signed inequality, `t + (p₁ - p₂) - (q₁ - q₂) ≤ u`.
private def direction (t u p q : Bits) : Bool :=
  decide (decodeNat t + decodeNat (firstFrame p) + decodeNat (afterFrame q) ≤
    decodeNat u + decodeNat (firstFrame q) + decodeNat (afterFrame p))

private def axis (t u p q : Bits) : Bool := direction t u p q && direction t u q p

private def fits (t u p q : Bits) : Bool :=
  axis t u (firstFrame p) (firstFrame q) && axis t u (afterFrame p) (afterFrame q)

private theorem axis_spec {p q : Bits} {a b : ℕ × ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) (t u : Bits) :
    axis t u p q = true ↔ decodeNat t + (toInt a - toInt b).natAbs ≤ decodeNat u := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  simp only [axis, direction, Bool.and_eq_true, decide_eq_true_eq, Option.some.inj ha,
    Option.some.inj hb, Option.some.inj hc, Option.some.inj hd, toInt]
  omega

private theorem fits_spec {p q : Bits} {a b : (ℕ × ℕ) × (ℕ × ℕ)} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) (t u : Bits) :
    fits t u p q = true ↔ decodeNat t + chebyshevDist (point a) (point b) ≤ decodeNat u := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  rw [fits, Bool.and_eq_true, axis_spec ha hc, axis_spec hb hd]
  simp only [chebyshevDist, point]
  omega

private def compareVisits (next : Bool) (ps e f : Bits) : Bool :=
  let p := frameAt (firstFrame e) ps
  let q := frameAt (firstFrame f) ps
  let t := afterFrame e
  let u := afterFrame f
  frameLt (firstFrame e) ps && (frameLt (firstFrame f) ps &&
    if next then decide (decodeNat t < decodeNat u) && fits t u p q
    else !fits [] [] p q || decide (decodeNat t = decodeNat u))

open Classical in
private theorem compareVisits_eq {ps e f : Bits} {P : Points} {a b : Visit}
    (hp : bitDecode ps = some P) (he : bitDecode e = some a) (hf : bitDecode f = some b)
    (next : Bool) : compareVisits next ps e f = decide (pairOK next P a b) := by
  obtain ⟨hi, ht⟩ := decode_pair_fields he
  obtain ⟨hj, hu⟩ := decode_pair_fields hf
  have hi' : decodeNat (firstFrame e) = a.1 := Option.some.inj hi
  have hj' : decodeNat (firstFrame f) = b.1 := Option.some.inj hj
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [compareVisits, Bool.and_eq_true, frameLt_decode hp, decide_eq_true_eq, pairOK,
    hi', hj', Option.some.inj ht, Option.some.inj hu]
  apply and_congr_right
  intro hai
  apply and_congr_right
  intro hbj
  have hp₁ := frameAt_decode hp (j := firstFrame e) (by rwa [hi'])
  have hp₂ := frameAt_decode hp (j := firstFrame f) (by rwa [hj'])
  cases next with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, fits_spec hp₁ hp₂,
      Option.some.inj ht, Option.some.inj hu, loc, List.getD_eq_getElem _ _ hai,
      List.getD_eq_getElem _ _ hbj, hi', hj']
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, fits_spec hp₁ hp₂, show decodeNat [] = 0 by rfl, zero_add,
      Nat.le_zero, dist_zero, decide_eq_true_eq, loc, List.getD_eq_getElem _ _ hai,
      List.getD_eq_getElem _ _ hbj, hi', hj']
    tauto

private def checkVisits (x w : Bits) : Bool :=
  let ps := firstFrame x
  let finish := delimit (firstFrame (firstFrame w)) ++ afterFrame x
  all2 (fun _ _ _ => true) [] w ps &&
    (all2 (compareVisits true) ps w (afterFrame w ++ delimit finish) &&
      allF (fun c e => allF (fun d f => compareVisits false (firstFrame d) (afterFrame d) f)
        (delimit (firstFrame c) ++ e) (afterFrame c)) (delimit ps ++ w) w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GeometricTravelingSalesmanInstance) q.1).isSome &&
    (bitDecode (α := List Visit) q.2).isSome && checkVisits q.1 q.2

private theorem finish_decode {w d : Bits} {C : List Visit} {B : ℕ}
    (hw : bitDecode w = some C) (hd : bitDecode d = some B) :
    bitDecode (α := Visit) (delimit (firstFrame (firstFrame w)) ++ d) =
      some ((C.getD 0 (0, 0)).1, B) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, hd, Option.map_some]
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => rfl
  | cons h _ => simp [firstFrame_delimit, (decode_pair_fields h).1]

private theorem checkVisits_iff {x w : Bits} {P : Points} {B : ℕ} {C : List Visit}
    (hx : bitDecode x = some (P, B)) (hw : bitDecode w = some C) :
    checkVisits x w = true ↔ Accept P B C := by
  classical
  obtain ⟨hp, hb⟩ := decode_pair_fields hx
  have hs := MaximumLeafSpanningTree.decode_shift hw (finish_decode hw hb)
  have hc : allF (fun c e => allF (fun d f => compareVisits false (firstFrame d) (afterFrame d) f)
      (delimit (firstFrame c) ++ e) (afterFrame c)) (delimit (firstFrame x) ++ w) w =
      C.all (fun a => C.all (fun b => decide (pairOK false P a b))) := by
    refine allF_decode hw fun e a he => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hw fun f b hf => ?_
    simpa using compareVisits_eq hp he hf false
  unfold checkVisits
  dsimp only
  rw [hc, all2_decode (Q := fun _ _ => true) hw hp (fun _ _ _ _ _ _ => rfl),
    all2_decode (Q := fun a b => decide (pairOK true P a b)) hw hs
      (fun _ _ _ _ ha hb => compareVisits_eq hp ha hb true)]
  simp [Accept, following, List.all_eq_true, and_assoc]

/-! ### Polynomial running time -/

-- The target in the PARTITION reduction is the sum of all the entries, including for
-- noncanonical payloads. Only three summands are needed here.
private theorem polyThree {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => encodeNat (decodeNat (a s) + decodeNat (b s) + decodeNat (c s)) := by
  have h := ((polyPack ha (polyPack hb (hc.comp polyDelimit))).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp (polyField true false)
  convert h using 1
  funext s
  have hd : undelimitBlocks (delimit (a s) ++ (delimit (b s) ++ delimit (c s))) =
      some [a s, b s, c s] := by simpa using undelimitBlocks_flatten_delimit [a s, b s, c s]
  simp [Partition.reduceToSubsetSum, decode_list_nat, hd, Cslib.Complexity.Karp.encodeSS,
    field_delimit, add_assoc]

private theorem polyDirection {t u p q : Bits → Bits} (ht : IsPolyTime t) (hu : IsPolyTime u)
    (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => direction (t s) (u s) (p s) (q s) := by
  have h := polyNotB (polyNatLt (polyThree hu (hq.comp polyFirstFrame) (hp.comp polyAfterFrame))
    (polyThree ht (hp.comp polyFirstFrame) (hq.comp polyAfterFrame)))
  convert h using 1
  funext s
  rw [Bool.eq_iff_iff]
  simp [direction, decode_encodeNat]

private theorem polyFits {t u p q : Bits → Bits} (ht : IsPolyTime t) (hu : IsPolyTime u)
    (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => fits (t s) (u s) (p s) (q s) := by
  have haxis {r s : Bits → Bits} (hr : IsPolyTime r) (hs : IsPolyTime s) :
      IsPolyTime fun x => axis (t x) (u x) (r x) (s x) :=
    combine Bool.and (polyDirection ht hu hr hs) (polyDirection ht hu hs hr)
  exact combine Bool.and (haxis (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (haxis (hp.comp polyAfterFrame) (hq.comp polyAfterFrame))

private theorem polyCompareVisits (next : Bool) {ps e f : Bits → Bits} (hp : IsPolyTime ps)
    (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun s => compareVisits next (ps s) (e s) (f s) := by
  have hi := he.comp polyFirstFrame
  have hj := hf.comp polyFirstFrame
  have ht := he.comp polyAfterFrame
  have hu := hf.comp polyAfterFrame
  have ha := polyFrameAt hi hp
  have hb := polyFrameAt hj hp
  refine combine Bool.and (polyFrameLt hi hp) (combine Bool.and (polyFrameLt hj hp) ?_)
  cases next
  · exact combine Bool.or (polyNotB (polyFits (polyConst []) (polyConst []) ha hb))
      (polyNatEq ht hu)
  · exact combine Bool.and (polyNatLt ht hu) (polyFits ht hu ha hb)

private theorem polyCheckVisits {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkVisits (x s) (w s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp := hx.comp hF
  have hend := polyPack ((hw.comp hF).comp hF) (hx.comp hA)
  have hall : IsPolyTime fun _ : Bits => true := polyHead (polyConst [true])
  exact combine Bool.and (polyAll2 (P := fun _ _ _ => true) hall (polyConst []) hw hp)
    (combine Bool.and (polyAll2 (P := compareVisits true)
      (polyCompareVisits true hF (hA.comp hF) (hA.comp hA)) hp hw
      (polyAppend (hw.comp hA) (hend.comp polyDelimit)))
      (polyAllF (P := fun c e => allF (fun d f => compareVisits false (firstFrame d)
        (afterFrame d) f) (delimit (firstFrame c) ++ e) (afterFrame c))
        (polyAllF (P := fun d f => compareVisits false (firstFrame d) (afterFrame d) f)
          (polyCompareVisits false (hF.comp hF) (hF.comp hA) hA)
          (polyPack (hF.comp hF) hA) (hF.comp hA)) (polyPack hp hw) hw))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable GeometricTravelingSalesmanInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hp hp)) polyDecodable_nat
  have hc : PolyDecodable (List Visit) := polyDecodable_list hp
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheckVisits hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w by rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Certificate size and membership -/

private theorem short {x : Bits} {P : Points} {B : ℕ} {C : List Visit}
    (hx : bitDecode x = some (P, B)) (hlen : C.length = P.length)
    (he : ∀ e ∈ C, e.1 < P.length ∧ e.2 ≤ B) :
    (bitEncode C).length ≤ 9 * (x.length + 1) ^ 2 := by
  have hp : P.length ≤ x.length := decoded_fst_list_length_le hx
  have hb : B.size ≤ x.length + 1 := by
    obtain ⟨p, d, rfl, -, hd⟩ := decoded_pair_parts hx
    have hd' : decodeNat d = B := Option.some.inj hd
    rw [← hd', ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    omega
  have h := MaximumLeafSpanningTree.length_encode_list_le C (B := 3 * x.length + 2) (by
    intro e hmem
    obtain ⟨hv, ht⟩ := he e hmem
    have h₁ : e.1.size ≤ e.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have h₂ := Nat.size_le_size ht
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega)
  rw [hlen] at h
  exact h.trans ((Nat.mul_le_mul_right _ hp).trans (by nlinarith))

/-- **GEOMETRIC TRAVELING SALESMAN belongs to NP in the `L∞` metric.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem geometricTravelingSalesmanLInfinity_mem_NP :
    geometricTravelingSalesmanLInfinityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GeometricTravelingSalesmanInstance) x with
  | none => simp [geometricTravelingSalesmanLInfinityDec, hx, verify]
  | some i =>
    obtain ⟨P, B⟩ := i
    simp only [geometricTravelingSalesmanLInfinityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ht⟩
      obtain ⟨C, hc, he⟩ := complete hw ht
      refine ⟨bitEncode C, by simpa using short hx hc.1 he, ?_⟩
      simpa only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] using
        (checkVisits_iff hx (bitDecode_bitEncode C)).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Visit) w with
      | none => simp [verify, hw] at hv
      | some C => exact sound ((checkVisits_iff hx hw).mp (Bool.and_eq_true _ _ |>.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity
