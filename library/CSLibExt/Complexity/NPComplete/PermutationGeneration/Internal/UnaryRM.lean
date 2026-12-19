/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ColorComplete
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Internal unary register machine and binary converter for PERMUTATION GENERATION

This internal module (derived here) provides two polynomial-time building blocks for emitting
canonically encoded PERMUTATION GENERATION instances from unary-encoded 3-COLOR graphs:

- Parallel unary-to-binary conversion (`uListToBin`, `uListsToBin`) using a non-growing 5-state
  `StreamScan` tick built on `ClosestBinarySucc.incBits_encodeNat` and `IsPolyTime.iterate`.
- A bounded polynomial-time iteration combinator (`polyIter`), a 15-register `FrameLoop` unary
  register machine (`Instr`, `rmStep`, `poly_rmStep`, `rmStep_length_le`, `rmStep_at`), opcode
  simulation lemmas (`Runs`, `runs_halt` through `runs_readUnary`), and `encodeE` input extractors
  (`unN`, `unM`, `unTail`, `initRM`, `poly_initRM`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

/-! ### Part 1: Unary-to-binary conversion (`rawTuple` / `rawLists` to `bitEncode`) -/

private def uNat (a : ℕ) : List Bool := List.replicate (2 * a) true ++ [false]
private def uList (ns : List ℕ) : List Bool := (ns.map fun a => delimit (uNat a)).flatten
private def uLists (xss : List (List ℕ)) : List Bool :=
  (xss.map fun ns => delimit (uList ns)).flatten
def rawTuple (ns : List ℕ) : List Bool :=
  ns.flatMap fun a => List.replicate a true ++ [false]
def rawLists (xss : List (List ℕ)) : List Bool :=
  (xss.map fun ns => delimit (rawTuple ns)).flatten

def toUListStep (_ : Unit) : Bool → Unit × List Bool
  | true => ((), [true, true, true, true])
  | false => ((), [true, false, false])

def rawToUList : List Bool → List Bool := scan toUListStep (fun _ => []) ()
def rawToULists : List Bool → List Bool := frameMap toUListStep (fun _ => []) ()

private theorem scan_toUList_append (x y : List Bool) :
    rawToUList (x ++ y) = rawToUList x ++ rawToUList y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · change [true, false, false] ++ rawToUList (x ++ y) =
        ([true, false, false] ++ rawToUList x) ++ rawToUList y
      rw [ih, List.append_assoc]
    · change [true, true, true, true] ++ rawToUList (x ++ y) =
        ([true, true, true, true] ++ rawToUList x) ++ rawToUList y
      rw [ih, List.append_assoc]

private theorem rawToUList_rep (a : ℕ) :
    rawToUList (List.replicate a true ++ [false]) = delimit (uNat a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    change [true, true, true, true] ++ rawToUList (List.replicate a true ++ [false]) = _
    rw [ih]
    simp only [uNat, show 2 * (a + 1) = (2 * a + 1) + 1 by omega, List.replicate_succ,
      List.cons_append, delimit]
    rfl

private theorem rawToUList_eq (ns : List ℕ) : rawToUList (rawTuple ns) = uList ns := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    simp only [rawTuple, uList, List.flatMap_cons, List.map_cons, List.flatten_cons]
    rw [scan_toUList_append, rawToUList_rep]
    exact congrArg (delimit (uNat a) ++ ·) ih

private theorem rawToULists_eq (xss : List (List ℕ)) : rawToULists (rawLists xss) = uLists xss := by
  have h1 : rawLists xss = ((xss.map rawTuple).map delimit).flatten := by
    simp [rawLists, List.map_map, Function.comp_def]
  rw [h1, rawToULists, frameMap_frames, List.map_map]
  unfold uLists
  congr 1
  exact List.map_congr_left fun ns _ => congrArg delimit (rawToUList_eq ns)

inductive TickQ | start | drop1 | skipU | incC | copy
  deriving DecidableEq

instance instFiniteTickQ : Finite TickQ :=
  Finite.of_equiv (Fin 5)
    { toFun := fun
        | 0 => .start | 1 => .drop1 | 2 => .skipU | 3 => .incC | 4 => .copy
      invFun := fun
        | .start => 0 | .drop1 => 1 | .skipU => 2 | .incC => 3 | .copy => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun q => by cases q <;> rfl }

def tickStep : TickQ → Bool → TickQ × List Bool
  | .start, true => (.drop1, [])
  | .start, false => (.copy, [false])
  | .drop1, true => (.skipU, [])
  | .drop1, false => (.incC, [false])
  | .skipU, true => (.skipU, [true])
  | .skipU, false => (.incC, [false])
  | .incC, true => (.incC, [false])
  | .incC, false => (.copy, [true])
  | .copy, b => (.copy, [b])

def tickFinish : TickQ → List Bool
  | .incC => [true]
  | _ => []

def tick : List Bool → List Bool := scan tickStep tickFinish .start

private def tickPhi : TickQ → ℕ
  | .start => 0 | .drop1 => 1 | .skipU => 2 | .incC => 1 | .copy => 0

private theorem tickStep_pot (q : TickQ) (b : Bool) :
    (tickStep q b).2.length + tickPhi (tickStep q b).1 ≤ tickPhi q + 1 := by
  cases q <;> cases b <;> decide

private theorem tickFinish_pot (q : TickQ) : (tickFinish q).length ≤ tickPhi q := by
  cases q <;> decide

private theorem scan_pot_le {Q : Type} {st : Q → Bool → Q × List Bool} {fi : Q → List Bool}
    (φ : Q → ℕ) (hs : ∀ q b, (st q b).2.length + φ (st q b).1 ≤ φ q + 1)
    (hf : ∀ q, (fi q).length ≤ φ q) (q : Q) (s : List Bool) :
    (scan st fi q s).length ≤ s.length + φ q := by
  induction s generalizing q with
  | nil => simpa [scan] using hf q
  | cons b s ih =>
    have h1 := ih (st q b).1
    have h2 := hs q b
    simp only [scan, List.length_append, List.length_cons] at h1 ⊢
    omega

private theorem frameStep_pot {Q : Type} {st : Q → Bool → Q × List Bool} {fi : Q → List Bool}
    {q₀ : Q} (φ : Q → ℕ) (h0 : φ q₀ = 0)
    (hs : ∀ q b, (st q b).2.length + φ (st q b).1 ≤ φ q + 1)
    (hf : ∀ q, (fi q).length ≤ φ q) :
    (∀ p b, (frameStep st fi q₀ p b).2.length +
      (2 * φ (frameStep st fi q₀ p b).1.2 + if (frameStep st fi q₀ p b).1.1 then 1 else 0) ≤
      (2 * φ p.2 + if p.1 then 1 else 0) + 1) ∧
    (∀ p : Bool × Q, ([] : List Bool).length ≤ 2 * φ p.2 + if p.1 then 1 else 0) ∧
    (2 * φ (false, q₀).2 + if (false, q₀).1 then 1 else 0) = 0 := by
  refine ⟨fun ⟨fl, q⟩ b => ?_, fun _ => Nat.zero_le _, by simp [h0]⟩
  cases fl with
  | true =>
    have hlen : ∀ l : List Bool, (l.flatMap fun c => [true, c]).length = 2 * l.length := by
      intro l; induction l with | nil => rfl | cons c l ih => simp [ih]; omega
    have h1 := hs q b
    simp only [frameStep, hlen, Bool.false_eq_true, ite_false, ite_true]; omega
  | false =>
    cases b with
    | true => simp only [frameStep, List.length_nil, Bool.false_eq_true, ite_false, ite_true]; omega
    | false =>
      have h1 := hf q
      simp only [frameStep, length_delimit, h0, Bool.false_eq_true, ite_false]; omega

def tickList : List Bool → List Bool := frameMap tickStep tickFinish .start
def tickLists : List Bool → List Bool :=
  frameMap (frameStep tickStep tickFinish .start) (fun _ => []) (false, .start)

private theorem tickList_length_le (s : List Bool) : (tickList s).length ≤ s.length := by
  have ⟨hs, hf, h0⟩ := frameStep_pot (q₀ := TickQ.start) tickPhi rfl tickStep_pot tickFinish_pot
  have h := scan_pot_le (fun p : Bool × TickQ => 2 * tickPhi p.2 + if p.1 then 1 else 0)
    hs hf (false, .start) s
  rw [h0, Nat.add_zero] at h
  exact h

private theorem tickLists_length_le (s : List Bool) : (tickLists s).length ≤ s.length := by
  let Φ₁ : Bool × TickQ → ℕ := fun p => 2 * tickPhi p.2 + if p.1 then 1 else 0
  have ⟨hs1, hf1, h01⟩ := frameStep_pot (q₀ := TickQ.start) tickPhi rfl tickStep_pot tickFinish_pot
  have ⟨hs2, hf2, h02⟩ := frameStep_pot (q₀ := (false, TickQ.start)) Φ₁ h01 hs1 hf1
  have h := scan_pot_le (fun p : Bool × Bool × TickQ => 2 * Φ₁ p.2 + if p.1 then 1 else 0)
    hs2 hf2 (false, (false, .start)) s
  rw [h02, Nat.add_zero] at h
  exact h

private theorem scan_tick_copy (s : List Bool) : scan tickStep tickFinish .copy s = s := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [scan, tickStep, ih]

private theorem scan_tick_incC (s : List Bool) :
    scan tickStep tickFinish .incC s = Cslib.Complexity.ClosestBinarySucc.incBits s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b with
    | false => simp [scan, tickStep, Cslib.Complexity.ClosestBinarySucc.incBits, scan_tick_copy]
    | true => simp [scan, tickStep, Cslib.Complexity.ClosestBinarySucc.incBits, ih]

private theorem scan_tick_skipU (m : ℕ) (s : List Bool) :
    scan tickStep tickFinish .skipU (List.replicate m true ++ false :: s) =
      List.replicate m true ++ false :: Cslib.Complexity.ClosestBinarySucc.incBits s := by
  induction m with
  | zero => simp [scan, tickStep, scan_tick_incC]
  | succ m ih => simp [List.replicate_succ, scan, tickStep, ih]

private theorem tick_succ (r k : ℕ) :
    tick (List.replicate (2 * (r + 1)) true ++ false :: Computability.encodeNat k) =
      List.replicate (2 * r) true ++ false :: Computability.encodeNat (k + 1) := by
  rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, List.replicate_succ, List.replicate_succ,
    List.cons_append, List.cons_append]
  simp only [tick, scan, tickStep, List.nil_append, scan_tick_skipU,
    Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat]

private theorem tick_zero (k : ℕ) :
    tick (false :: Computability.encodeNat k) = false :: Computability.encodeNat k := by
  simp [tick, scan, tickStep, scan_tick_copy]

private theorem tick_iter_uNat (a N : ℕ) (h : a ≤ N) :
    tick^[N] (uNat a) = false :: Computability.encodeNat a := by
  have hgen : ∀ (r k t : ℕ), r ≤ t →
      tick^[t] (List.replicate (2 * r) true ++ false :: Computability.encodeNat k) =
        false :: Computability.encodeNat (k + r) := by
    intro r
    induction r with
    | zero =>
      intro k t _
      simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, Nat.add_zero]
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply, tick_zero]; exact ih (Nat.zero_le _)
    | succ r ih =>
      intro k t ht
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [Function.iterate_succ_apply, tick_succ, ih (k + 1) t' (by omega),
        show k + 1 + r = k + (r + 1) by omega]
  have h0 : Computability.encodeNat 0 = [] := rfl
  simpa [uNat, h0] using hgen a 0 N h

private theorem frameMap_iter {Q : Type} (st : Q → Bool → Q × List Bool) (fi : Q → List Bool)
    (q₀ : Q) (t : ℕ) (ps : List (List Bool)) :
    (frameMap st fi q₀)^[t] (ps.map delimit).flatten =
      (ps.map fun p => delimit ((scan st fi q₀)^[t] p)).flatten := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have hm : (ps.map fun p => delimit ((scan st fi q₀)^[t] p)) =
        (ps.map fun p => (scan st fi q₀)^[t] p).map delimit := by rw [List.map_map]; rfl
    rw [hm, frameMap_frames, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => by
      simp only [Function.comp_apply, Function.iterate_succ_apply']

private theorem tickLists_iter (t : ℕ) (xss : List (List (List Bool))) :
    tickLists^[t] (xss.map fun ps => delimit (ps.map delimit).flatten).flatten =
      (xss.map fun ps => delimit (ps.map fun p => delimit (tick^[t] p)).flatten).flatten := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have hm : (xss.map fun ps => delimit (ps.map fun p => delimit (tick^[t] p)).flatten) =
        (xss.map fun ps => (ps.map fun p => delimit (tick^[t] p)).flatten).map delimit := by
      rw [List.map_map]; rfl
    rw [hm, tickLists, frameMap_frames, List.map_map]
    congr 1
    refine List.map_congr_left fun ps _ => ?_
    simp only [Function.comp_apply]
    congr 1
    have hm2 : (ps.map fun p => delimit (tick^[t] p)) =
        (ps.map fun p => tick^[t] p).map delimit := by rw [List.map_map]; rfl
    rw [hm2]
    change frameMap tickStep tickFinish .start _ = _
    rw [frameMap_frames, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => by
      simp only [Function.comp_apply, Function.iterate_succ_apply', tick]

def stripStep (q b : Bool) : Bool × List Bool := (true, if q then [b] else [])

private theorem scan_strip (b : Bool) (s : List Bool) :
    scan stripStep (fun _ => []) false (b :: s) = s := by
  have hcopy : ∀ t, scan stripStep (fun _ => []) true t = t := fun t => by
    induction t with | nil => rfl | cons c t ih => simp [scan, stripStep, ih]
  simp [scan, stripStep, hcopy]

def uListToBin (s : List Bool) : List Bool :=
  let u := rawToUList s
  frameMap stripStep (fun _ => []) false (tickList^[(bitEncode u).length + 1] u)

def uListsToBin (s : List Bool) : List Bool :=
  let u := rawToULists s
  frameMap (frameStep stripStep (fun _ => []) false) (fun _ => []) (false, false)
    (tickLists^[(bitEncode u).length + 1] u)

theorem poly_uListToBin : IsPolyTime uListToBin := by
  have h1 : IsPolyTime rawToUList := polyScan _ _ _
  have h2 : IsPolyTime (fun u : List Bool => tickList^[(bitEncode u).length + 1] u) :=
    (polyFrameMap tickStep tickFinish .start).iterate 0 fun u => by
      rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
      exact Nat.mul_le_mul_left 3 (tickList_length_le u)
  have h3 : IsPolyTime (frameMap stripStep (fun _ => []) false) := polyFrameMap _ _ _
  exact (h1.comp h2).comp h3

theorem poly_uListsToBin : IsPolyTime uListsToBin := by
  have h1 : IsPolyTime rawToULists := polyFrameMap _ _ _
  have h2 : IsPolyTime (fun u : List Bool => tickLists^[(bitEncode u).length + 1] u) :=
    (polyFrameMap _ _ _).iterate 0 fun u => by
      rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
      exact Nat.mul_le_mul_left 3 (tickLists_length_le u)
  have h3 : IsPolyTime
      (frameMap (frameStep stripStep (fun _ => []) false) (fun _ => []) (false, false)) :=
    polyFrameMap _ _ _
  exact (h1.comp h2).comp h3

theorem uListToBin_eq (ns : List ℕ) : uListToBin (rawTuple ns) = bitEncode ns := by
  have hu : rawToUList (rawTuple ns) = ((ns.map uNat).map delimit).flatten := by
    rw [rawToUList_eq, uList, List.map_map]; rfl
  have hbound : ∀ a ∈ ns, a ≤ (bitEncode (rawToUList (rawTuple ns))).length + 1 := by
    intro a ha
    rw [length_bitEncode_bits, rawToUList_eq]
    have hle : (delimit (uNat a)).length ≤ (uList ns).length := by
      rw [uList, List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨delimit (uNat a),
        List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩)
    simp only [length_delimit, uNat, List.length_append, List.length_replicate,
      List.length_singleton] at hle
    omega
  unfold uListToBin
  dsimp only
  set N := (bitEncode (rawToUList (rawTuple ns))).length + 1
  rw [show tickList^[N] (rawToUList (rawTuple ns)) =
      ((ns.map uNat).map fun p => delimit (tick^[N] p)).flatten by
    rw [hu, tickList]; exact frameMap_iter tickStep tickFinish .start N (ns.map uNat)]
  have hm : ((ns.map uNat).map fun p => delimit (tick^[N] p)) =
      ((ns.map uNat).map fun p => tick^[N] p).map delimit := by
    simp [List.map_map, Function.comp_def]
  rw [hm, frameMap_frames, List.map_map, List.map_map,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [tick_iter_uNat a _ (hbound a ha), scan_strip]
  rfl

theorem uListsToBin_eq (xss : List (List ℕ)) :
    uListsToBin (rawLists xss) = bitEncode xss := by
  have hu : rawToULists (rawLists xss) =
      ((xss.map fun ns => ns.map uNat).map fun ps => delimit (ps.map delimit).flatten).flatten := by
    rw [rawToULists_eq, uLists, List.map_map]
    congr 1
    exact List.map_congr_left fun ns _ => by simp [uList, List.map_map, Function.comp_def]
  have hbound : ∀ ns ∈ xss, ∀ a ∈ ns,
      a ≤ (bitEncode (rawToULists (rawLists xss))).length + 1 := by
    intro ns hns a ha
    rw [length_bitEncode_bits, rawToULists_eq]
    have hle1 : (delimit (uList ns)).length ≤ (uLists xss).length := by
      rw [uLists, List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨delimit (uList ns),
        List.mem_map.2 ⟨ns, hns, rfl⟩, rfl⟩)
    have hle2 : (delimit (uNat a)).length ≤ (uList ns).length := by
      rw [uList, List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨delimit (uNat a),
        List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩)
    simp only [length_delimit, uNat, List.length_append, List.length_replicate,
      List.length_singleton] at hle1 hle2
    omega
  unfold uListsToBin
  dsimp only
  set N := (bitEncode (rawToULists (rawLists xss))).length + 1
  rw [show tickLists^[N] (rawToULists (rawLists xss)) =
      ((xss.map fun ns => ns.map uNat).map fun ps =>
        delimit (ps.map fun p => delimit (tick^[N] p)).flatten).flatten by
    rw [hu]; exact tickLists_iter N (xss.map fun ns => ns.map uNat)]
  have hm : ((xss.map fun ns => ns.map uNat).map fun ps =>
      delimit (ps.map fun p => delimit (tick^[N] p)).flatten) =
      ((xss.map fun ns => ns.map uNat).map fun ps =>
        (ps.map fun p => delimit (tick^[N] p)).flatten).map delimit := by
    simp [List.map_map, Function.comp_def]
  rw [hm, frameMap_frames, List.map_map, List.map_map,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun ns hns => ?_
  simp only [Function.comp_apply]
  congr 1
  have hm2 : ((ns.map uNat).map fun p => delimit (tick^[N] p)) =
      ((ns.map uNat).map fun p => tick^[N] p).map delimit := by
    simp [List.map_map, Function.comp_def]
  rw [hm2]
  change frameMap stripStep (fun _ => []) false _ = bitEncode ns
  rw [frameMap_frames, List.map_map, List.map_map,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [tick_iter_uNat a _ (hbound ns hns a ha), scan_strip]
  rfl

/-! ### Part 2: Polynomial-time bounded iteration and unary register machine -/

private def iterWrap (step : List Bool → List Bool) (s : List Bool) : List Bool :=
  delimit (firstFrame s) ++ step (afterFrame s)

private theorem iterWrap_iter (step : List Bool → List Bool) (t : ℕ) (fuel st : List Bool) :
    (iterWrap step)^[t] (delimit fuel ++ st) = delimit fuel ++ step^[t] st := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp [iterWrap]

theorem polyIter {init ex step : List Bool → List Bool} (p : Polynomial ℕ) (c : ℕ)
    (hi : IsPolyTime init) (hs : IsPolyTime step) (he : IsPolyTime ex)
    (hlen : ∀ s, (step s).length ≤ s.length + c) :
    IsPolyTime (fun x => ex (step^[(bitEncode
      (delimit (List.replicate (p.eval x.length) false) ++ init x)).length + 1] (init x))) := by
  have hw : IsPolyTime (iterWrap step) := polyPack polyFirstFrame (polyAfterFrame.comp hs)
  have hw_len : ∀ s, (iterWrap step s).length ≤ s.length + (c + 1) := by
    intro s
    have h1 := length_frames s
    have h2 := hlen (afterFrame s)
    simp only [iterWrap, List.length_append, length_delimit]
    omega
  have hit := hw.iterate (3 * (c + 1)) fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := hw_len s; omega
  have hinit : IsPolyTime (fun x => delimit (List.replicate (p.eval x.length) false) ++ init x) :=
    polyPack (polySize p) hi
  have hall := (hinit.comp hit).comp (polyAfterFrame.comp he)
  convert hall using 1
  funext x
  simp only [Function.comp_apply, iterWrap_iter, afterFrame_delimit]

private theorem polyId : IsPolyTime (fun x : List Bool => x) := by
  have h : ∀ x : List Bool,
      scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () x = x := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ih]
  have hf : (fun x : List Bool => x) =
      scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () :=
    funext fun x => (h x).symm
  rw [hf]
  exact polyScan _ _ _

theorem fuel_steps_le (p : Polynomial ℕ) (init : List Bool → List Bool) (x : List Bool) :
    p.eval x.length ≤
      (bitEncode (delimit (List.replicate (p.eval x.length) false) ++ init x)).length + 1 := by
  rw [length_bitEncode_bits, List.length_append, length_delimit, List.length_replicate]
  omega

-- Indexed frame access for a tuple of `k` framed strings followed by an unframed tail.
def dropFrames : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => dropFrames k (afterFrame s)

def getFrame (k : ℕ) (s : List Bool) : List Bool := firstFrame (dropFrames k s)

private theorem polyDropFrames (k : ℕ) : IsPolyTime (dropFrames k) := by
  induction k with
  | zero => exact polyId
  | succ k ih => exact polyAfterFrame.comp ih

private theorem polyGetFrame (k : ℕ) : IsPolyTime (getFrame k) :=
  (polyDropFrames k).comp polyFirstFrame

private theorem length_dropFrames (k : ℕ) (s : List Bool) :
    2 * ((List.range k).map fun i => (getFrame i s).length).sum + (dropFrames k s).length ≤
      s.length := by
  induction k generalizing s with
  | zero => simp [dropFrames]
  | succ k ih =>
    have h1 := length_frames s
    have h2 := ih (afterFrame s)
    have hsum : ((List.range (k + 1)).map fun i => (getFrame i s).length).sum =
        (firstFrame s).length +
          ((List.range k).map fun i => (getFrame i (afterFrame s)).length).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      rfl
    rw [hsum]
    change 2 * ((firstFrame s).length + _) + (dropFrames k (afterFrame s)).length ≤ s.length
    omega

def packFrames : List (List Bool) → List Bool → List Bool
  | [], out => out
  | f :: fs, out => delimit f ++ packFrames fs out

private theorem dropFrames_packFrames (fs : List (List Bool)) (out : List Bool) :
    dropFrames fs.length (packFrames fs out) = out := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [dropFrames, packFrames, ih]

private theorem getFrame_packFrames (fs : List (List Bool)) (out : List Bool)
    {i : ℕ} (hi : i < fs.length) :
    getFrame i (packFrames fs out) = fs[i] := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons f fs ih =>
    cases i with
    | zero => simp [getFrame, dropFrames, packFrames]
    | succ i =>
      simp only [getFrame, dropFrames, packFrames, afterFrame_delimit, List.getElem_cons_succ]
      exact ih (by simp at hi; omega)

private theorem length_packFrames (fs : List (List Bool)) (out : List Bool) :
    (packFrames fs out).length =
      2 * (fs.map List.length).sum + fs.length + out.length := by
  induction fs with
  | nil => simp [packFrames]
  | cons f fs ih =>
    simp only [packFrames, List.length_append, length_delimit, ih, List.map_cons, List.sum_cons,
      List.length_cons]
    omega

-- 15-register unary machine: frame 0 is `pc`, frames 1..15 are `reg 0..14`, tail is `out`.
abbrev Reg := Fin 15

def rN : Reg := 0
def rM : Reg := 1
def rK : Reg := 2
def rBase : Reg := 3
def rPrevG : Reg := 4
def rU : Reg := 5
def rV : Reg := 6
def rW : Reg := 7
def rX1 : Reg := 8
def rX2 : Reg := 9
def rDu : Reg := 10
def rDv : Reg := 11
def rCol : Reg := 12
def rDone : Reg := 13
def rEs : Reg := 14

inductive Instr
  | halt
  | copyOut (src : Reg) (unit : List Bool) (next : ℕ)
  | emitLit (bs : List Bool) (next : ℕ)
  | addTo (src dst : Reg) (mult : ℕ) (next : ℕ)
  | clear (dst : Reg) (next : ℕ)
  | addConst (dst : Reg) (c : ℕ) (next : ℕ)
  | decOrJump (r : Reg) (zNext nzNext : ℕ)
  | brZero (r : Reg) (zNext nzNext : ℕ)
  | brOne (r : Reg) (oneNext otherNext : ℕ)
  | readUnary (dst : Reg) (okNext : ℕ)

def mkState (pc : ℕ) (regs : Reg → List Bool) (out : List Bool) : List Bool :=
  packFrames (List.replicate pc true :: (List.finRange 15).map regs) out

def readReg (r : Reg) (s : List Bool) : List Bool := getFrame (r.val + 1) s
def readOut (s : List Bool) : List Bool := dropFrames 16 s

private theorem getFrame_mkState_pc (pc : ℕ) (regs : Reg → List Bool) (out : List Bool) :
    getFrame 0 (mkState pc regs out) = List.replicate pc true :=
  getFrame_packFrames _ _ (by simp)

private theorem readReg_mkState (pc : ℕ) (regs : Reg → List Bool) (out : List Bool) (r : Reg) :
    readReg r (mkState pc regs out) = regs r := by
  unfold readReg mkState
  rw [getFrame_packFrames _ _ (by simp; omega)]
  simp

theorem readOut_mkState (pc : ℕ) (regs : Reg → List Bool) (out : List Bool) :
    readOut (mkState pc regs out) = out := by
  unfold readOut mkState
  simpa using dropFrames_packFrames (List.replicate pc true :: (List.finRange 15).map regs) out

def rebuild (pc : ℕ) (f : Reg → List Bool → List Bool) (g : List Bool → List Bool)
    (s : List Bool) : List Bool :=
  mkState pc (fun r => f r s) (g s)

private theorem polyRebuild (pc : ℕ) (f : Reg → List Bool → List Bool) (g : List Bool → List Bool)
    (hf : ∀ r, IsPolyTime (f r)) (hg : IsPolyTime g) :
    IsPolyTime (rebuild pc f g) := by
  have haux : ∀ (rs : List Reg),
      IsPolyTime (fun s => packFrames (rs.map fun r => f r s) (g s)) := by
    intro rs
    induction rs with
    | nil => exact hg
    | cons r rs ih => exact polyPack (hf r) ih
  exact polyPack (polyConst (List.replicate pc true)) (haux (List.finRange 15))

def upd1 (r : Reg) (v : List Bool → List Bool) : Reg → List Bool → List Bool :=
  fun i s => if i = r then v s else readReg i s

def upd2 (r₁ r₂ : Reg) (v₁ v₂ : List Bool → List Bool) : Reg → List Bool → List Bool :=
  fun i s => if i = r₁ then v₁ s else if i = r₂ then v₂ s else readReg i s

def execInstr (p : ℕ) : Instr → List Bool → List Bool
  | .halt, s => s
  | .copyOut src unit next, s =>
    if (readReg src s).isEmpty then
      rebuild next (upd2 src rDone (readReg rDone) (fun _ => [])) readOut s
    else
      rebuild p (upd2 src rDone (fun s => (readReg src s).tail)
        (fun s => true :: readReg rDone s)) (fun s => readOut s ++ unit) s
  | .emitLit bs next, s =>
    rebuild next readReg (fun s => readOut s ++ bs) s
  | .addTo src dst mult next, s =>
    if (readReg src s).isEmpty then
      rebuild next (upd2 src rDone (readReg rDone) (fun _ => [])) readOut s
    else
      rebuild p (fun i s =>
        if i = src then (readReg src s).tail
        else if i = rDone then true :: readReg rDone s
        else if i = dst then List.replicate mult true ++ readReg dst s
        else readReg i s) readOut s
  | .clear dst next, s =>
    rebuild next (upd1 dst (fun _ => [])) readOut s
  | .addConst dst c next, s =>
    rebuild next (upd1 dst (fun s => List.replicate c true ++ readReg dst s)) readOut s
  | .decOrJump r zNext nzNext, s =>
    if (readReg r s).isEmpty then
      rebuild zNext readReg readOut s
    else
      rebuild nzNext (upd1 r (fun s => (readReg r s).tail)) readOut s
  | .brZero r zNext nzNext, s =>
    if (readReg r s).isEmpty then
      rebuild zNext readReg readOut s
    else
      rebuild nzNext readReg readOut s
  | .brOne r oneNext otherNext, s =>
    if (readReg r s).isEmpty then
      rebuild otherNext readReg readOut s
    else if (readReg r s).tail.isEmpty then
      rebuild oneNext readReg readOut s
    else
      rebuild otherNext readReg readOut s
  | .readUnary dst okNext, s =>
    if (readReg rEs s).isEmpty then
      rebuild okNext readReg readOut s
    else if (readReg rEs s).headD false then
      rebuild p (upd2 rEs dst (fun s => (readReg rEs s).tail)
        (fun s => true :: readReg dst s)) readOut s
    else
      rebuild okNext (upd1 rEs (fun s => (readReg rEs s).tail)) readOut s

private theorem poly_readReg (r : Reg) : IsPolyTime (readReg r) := polyGetFrame (r.val + 1)
theorem poly_readOut : IsPolyTime readOut := polyDropFrames 16

private theorem poly_execInstr (p : ℕ) (ins : Instr) : IsPolyTime (execInstr p ins) := by
  have hcons : ∀ {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime (fun s => true :: f s) := fun hf => polyAppend (polyConst [true]) hf
  have hrep : ∀ (k : ℕ) {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime (fun s => List.replicate k true ++ f s) := fun k _ hf =>
    polyAppend (polyConst (List.replicate k true)) hf
  cases ins with
  | halt => exact polyId
  | copyOut src unit next =>
    refine polyIte ((poly_readReg src).comp polyIsEmpty)
      (polyRebuild next _ _ (fun i => by
        unfold upd2; split_ifs <;> [exact poly_readReg rDone; exact polyConst [];
          exact poly_readReg i]) poly_readOut)
      (polyRebuild p _ _ (fun i => by
        unfold upd2; split_ifs <;> [(exact (poly_readReg src).comp polyTail);
          exact hcons (poly_readReg rDone); exact poly_readReg i])
        (polyAppend poly_readOut (polyConst unit)))
  | emitLit bs next =>
    exact polyRebuild next _ _ poly_readReg (polyAppend poly_readOut (polyConst bs))
  | addTo src dst mult next =>
    refine polyIte ((poly_readReg src).comp polyIsEmpty)
      (polyRebuild next _ _ (fun i => by
        unfold upd2; split_ifs <;> [exact poly_readReg rDone; exact polyConst [];
          exact poly_readReg i]) poly_readOut)
      (polyRebuild p _ _ (fun i => by
        split_ifs
        · exact (poly_readReg src).comp polyTail
        · exact hcons (poly_readReg rDone)
        · exact hrep mult (poly_readReg dst)
        · exact poly_readReg i) poly_readOut)
  | clear dst next =>
    exact polyRebuild next _ _ (fun i => by
      unfold upd1; split_ifs <;> [exact polyConst []; exact poly_readReg i]) poly_readOut
  | addConst dst c next =>
    exact polyRebuild next _ _ (fun i => by
      unfold upd1; split_ifs <;> [exact hrep c (poly_readReg dst); exact poly_readReg i])
      poly_readOut
  | decOrJump r zNext nzNext =>
    exact polyIte ((poly_readReg r).comp polyIsEmpty)
      (polyRebuild zNext _ _ poly_readReg poly_readOut)
      (polyRebuild nzNext _ _ (fun i => by
        unfold upd1; split_ifs <;> [exact (poly_readReg r).comp polyTail; exact poly_readReg i])
        poly_readOut)
  | brZero r zNext nzNext =>
    exact polyIte ((poly_readReg r).comp polyIsEmpty)
      (polyRebuild zNext _ _ poly_readReg poly_readOut)
      (polyRebuild nzNext _ _ poly_readReg poly_readOut)
  | brOne r oneNext otherNext =>
    exact polyIte ((poly_readReg r).comp polyIsEmpty)
      (polyRebuild otherNext _ _ poly_readReg poly_readOut)
      (polyIte (((poly_readReg r).comp polyTail).comp polyIsEmpty)
        (polyRebuild oneNext _ _ poly_readReg poly_readOut)
        (polyRebuild otherNext _ _ poly_readReg poly_readOut))
  | readUnary dst okNext =>
    have hgen : ∀ (src : Reg), IsPolyTime (fun s =>
        if (readReg src s).isEmpty then rebuild okNext readReg readOut s
        else if (readReg src s).headD false then
          rebuild p (upd2 src dst (fun s => (readReg src s).tail)
            (fun s => true :: readReg dst s)) readOut s
        else rebuild okNext (upd1 src (fun s => (readReg src s).tail)) readOut s) := fun src =>
      polyIte ((poly_readReg src).comp polyIsEmpty)
        (polyRebuild okNext readReg readOut poly_readReg poly_readOut)
        (polyIte (polyHead (poly_readReg src))
          (polyRebuild p _ _ (fun i => by
            unfold upd2; split_ifs
            · exact (poly_readReg src).comp polyTail
            · exact hcons (poly_readReg dst)
            · exact poly_readReg i) poly_readOut)
          (polyRebuild okNext _ _ (fun i => by
            unfold upd1; split_ifs
            · exact (poly_readReg src).comp polyTail
            · exact poly_readReg i) poly_readOut))
    exact hgen rEs

def instrBound (p : ℕ) : Instr → ℕ
  | .halt => 0
  | .copyOut _ unit next => 2 * max p next + unit.length + 20
  | .emitLit bs next => 2 * next + bs.length + 20
  | .addTo _ _ mult next => 2 * max p next + 2 * mult + 20
  | .clear _ next => 2 * next + 20
  | .addConst _ c next => 2 * next + 2 * c + 20
  | .decOrJump _ z nz => 2 * max z nz + 20
  | .brZero _ z nz => 2 * max z nz + 20
  | .brOne _ a b => 2 * max a b + 20
  | .readUnary _ ok => 2 * max p ok + 20

private theorem sum_regs_le (s : List Bool) :
    2 * ((List.finRange 15).map fun r : Reg => (readReg r s).length).sum + (readOut s).length ≤
      s.length := by
  have h := length_dropFrames 16 s
  have hsum : ((List.range 16).map fun i => (getFrame i s).length).sum =
      (getFrame 0 s).length +
        ((List.finRange 15).map fun r : Reg => (readReg r s).length).sum := by
    have h16 : List.range 16 = 0 :: (List.finRange 15).map (fun r : Reg => r.val + 1) := by
      rw [List.range_succ_eq_map]
      exact congrArg (0 :: ·) (List.ext_getElem (by simp) (fun i hi1 hi2 => by simp))
    rw [h16, List.map_cons, List.sum_cons, List.map_map]
    rfl
  rw [hsum] at h
  change 2 * _ + (dropFrames 16 s).length ≤ s.length
  omega

private theorem sum_map_le_add {α : Type} (l : List α) (f g : α → ℕ) (r : α) (c : ℕ)
    (hnd : l.Nodup) (h1 : ∀ x ∈ l, x ≠ r → f x ≤ g x) (h2 : f r ≤ g r + c) :
    (l.map f).sum ≤ (l.map g).sum + c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases har : a = r
    · subst har
      have htail : (l.map f).sum ≤ (l.map g).sum :=
        List.sum_le_sum fun x hx => h1 x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx))
      omega
    · have ha := h1 a (List.mem_cons_self) har
      have htail := ih hnd.2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      omega

private theorem sum_map_le_swap {α : Type} (l : List α) (f g : α → ℕ)
    (r₁ r₂ : α) (c : ℕ) (hnd : l.Nodup) (hr₁ : r₁ ∈ l) (hr₂ : r₂ ∈ l) (hne : r₁ ≠ r₂)
    (hother : ∀ x ∈ l, x ≠ r₁ → x ≠ r₂ → f x ≤ g x) (hpair : f r₁ + f r₂ ≤ g r₁ + g r₂ + c) :
    (l.map f).sum ≤ (l.map g).sum + c := by
  classical
  have haux : ∀ (xs : List α), xs.Nodup →
      (∀ x ∈ xs, x ≠ r₁ → x ≠ r₂ → f x ≤ g x) →
      (xs.map f).sum + (if r₁ ∈ xs then 0 else f r₁) + (if r₂ ∈ xs then 0 else f r₂) ≤
      (xs.map g).sum + (if r₁ ∈ xs then 0 else g r₁) + (if r₂ ∈ xs then 0 else g r₂) + c := by
    intro xs hxs ho
    induction xs with
    | nil => simp; omega
    | cons a xs ih =>
      rw [List.nodup_cons] at hxs
      have hih := ih hxs.2 fun x hx => ho x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases h1 : a = r₁
      · subst h1
        have hnot1 : a ∉ xs := hxs.1
        have hne' : r₂ ≠ a := hne.symm
        simp only [true_or, ite_true, hnot1, ite_false, hne', false_or] at hih ⊢
        omega
      · by_cases h2 : a = r₂
        · subst h2
          have hnot2 : a ∉ xs := hxs.1
          have hne' : r₁ ≠ a := fun h => h1 h.symm
          simp only [true_or, ite_true, hnot2, ite_false, hne', false_or] at hih ⊢
          omega
        · have ha := ho a List.mem_cons_self h1 h2
          have h1' : r₁ ≠ a := fun h => h1 h.symm
          have h2' : r₂ ≠ a := fun h => h2 h.symm
          simp only [h1', h2', false_or] at hih ⊢
          omega
  have := haux l hnd hother
  simp only [hr₁, hr₂, ite_true, Nat.add_zero] at this
  exact this

private theorem rebuild_le (pc : ℕ) (f : Reg → List Bool → List Bool) (g : List Bool → List Bool)
    (s : List Bool) (c₁ c₂ : ℕ)
    (hf : ((List.finRange 15).map fun r => (f r s).length).sum ≤
      ((List.finRange 15).map fun r => (readReg r s).length).sum + c₁)
    (hg : (g s).length ≤ (readOut s).length + c₂) :
    (rebuild pc f g s).length ≤ s.length + (2 * pc + 2 * c₁ + c₂ + 16) := by
  have hbase := sum_regs_le s
  have hreb : (rebuild pc f g s).length =
      2 * pc + 2 * ((List.finRange 15).map fun r => (f r s).length).sum + 16 + (g s).length := by
    simp only [rebuild, mkState, length_packFrames, List.map_cons, List.sum_cons,
      List.length_replicate, List.length_cons, List.length_map, List.length_finRange,
      List.map_map, Function.comp_def]
    omega
  omega

private theorem execInstr_length_le (p : ℕ) (ins : Instr) (s : List Bool) :
    (execInstr p ins s).length ≤ s.length + instrBound p ins := by
  have hnd : (List.finRange 15).Nodup := List.nodup_finRange 15
  have hmem : ∀ r : Reg, r ∈ List.finRange 15 := fun r => List.mem_finRange r
  cases ins with
  | halt => simp [execInstr, instrBound]
  | copyOut src unit next =>
    simp only [execInstr, instrBound]
    split_ifs with he
    · refine (rebuild_le next _ _ s 0 0 ?_ (by omega)).trans (by omega)
      by_cases hsd : src = rDone
      · exact sum_map_le_add (List.finRange 15) _ _ src 0 hnd
          (fun x _ hx => by simp [upd2, hx, hsd ▸ hx]) (by simp [upd2, hsd])
      · exact sum_map_le_swap (List.finRange 15) _ _ src rDone 0 hnd
          (hmem src) (hmem rDone) hsd (fun x _ h1 h2 => by simp [upd2, h1, h2])
          (by simp [upd2, Ne.symm hsd])
    · have hpos : 0 < (readReg src s).length := List.length_pos_of_ne_nil (by
        intro h; simp [h] at he)
      refine (rebuild_le p _ _ s 0 unit.length ?_ (by simp)).trans (by omega)
      by_cases hsd : src = rDone
      · exact sum_map_le_add (List.finRange 15) _ _ src 0 hnd
          (fun x _ hx => by simp [upd2, hx, hsd ▸ hx]) (by simp [upd2])
      · exact sum_map_le_swap (List.finRange 15) _ _ src rDone 0 hnd
          (hmem src) (hmem rDone) hsd (fun x _ h1 h2 => by simp [upd2, h1, h2])
          (by simp [upd2, Ne.symm hsd]; omega)
  | emitLit bs next =>
    simp only [execInstr, instrBound]
    exact (rebuild_le next _ _ s 0 bs.length (by omega) (by simp)).trans (by omega)
  | addTo src dst mult next =>
    simp only [execInstr, instrBound]
    split_ifs with he
    · refine (rebuild_le next _ _ s 0 0 ?_ (by omega)).trans (by omega)
      by_cases hsd : src = rDone
      · exact sum_map_le_add (List.finRange 15) _ _ src 0 hnd
          (fun x _ hx => by simp [upd2, hx, hsd ▸ hx]) (by simp [upd2, hsd])
      · exact sum_map_le_swap (List.finRange 15) _ _ src rDone 0 hnd
          (hmem src) (hmem rDone) hsd (fun x _ h1 h2 => by simp [upd2, h1, h2])
          (by simp [upd2, Ne.symm hsd])
    · have hpos : 0 < (readReg src s).length := List.length_pos_of_ne_nil (by
        intro h; simp [h] at he)
      refine (rebuild_le p _ _ s mult 0 ?_ (by omega)).trans (by omega)
      have hstep1 : ((List.finRange 15).map fun i =>
            (if i = src then (readReg src s).tail
             else if i = rDone then true :: readReg rDone s
             else if i = dst then List.replicate mult true ++ readReg dst s
             else readReg i s).length).sum ≤
          ((List.finRange 15).map fun i =>
            (if i = src then (readReg src s).tail
             else if i = rDone then true :: readReg rDone s
             else readReg i s).length).sum + mult := by
        apply sum_map_le_add (List.finRange 15) _ _ dst mult hnd
        · intro x _ hx; simp only [hx, ite_false]; exact le_rfl
        · split_ifs
          · simp
          · simp
          · simp; omega
          · simp
      have hstep2 : ((List.finRange 15).map fun i =>
            (if i = src then (readReg src s).tail
             else if i = rDone then true :: readReg rDone s
             else readReg i s).length).sum ≤
          ((List.finRange 15).map fun i => (readReg i s).length).sum := by
        by_cases hsd : src = rDone
        · have := sum_map_le_add (List.finRange 15)
            (fun i => (if i = src then (readReg src s).tail
              else if i = rDone then true :: readReg rDone s else readReg i s).length)
            (fun i => (readReg i s).length) src 0 hnd
            (fun x _ hx => by simp [hx, hsd ▸ hx]) (by simp)
          omega
        · have := sum_map_le_swap (List.finRange 15)
            (fun i => (if i = src then (readReg src s).tail
              else if i = rDone then true :: readReg rDone s else readReg i s).length)
            (fun i => (readReg i s).length) src rDone 0 hnd (hmem src) (hmem rDone) hsd
            (fun x _ h1 h2 => by simp [h1, h2])
            (by simp [Ne.symm hsd]; omega)
          omega
      omega
  | clear dst next =>
    simp only [execInstr, instrBound]
    refine (rebuild_le next _ _ s 0 0 ?_ (by omega)).trans (by omega)
    exact sum_map_le_add (List.finRange 15) _ _ dst 0 hnd
      (fun x _ hx => by simp [upd1, hx]) (by simp [upd1])
  | addConst dst c next =>
    simp only [execInstr, instrBound]
    refine (rebuild_le next _ _ s c 0 ?_ (by omega)).trans (by omega)
    exact sum_map_le_add (List.finRange 15) _ _ dst c hnd
      (fun x _ hx => by simp [upd1, hx]) (by simp [upd1]; omega)
  | decOrJump r z nz =>
    simp only [execInstr, instrBound]
    split_ifs
    · exact (rebuild_le z _ _ s 0 0 (by omega) (by omega)).trans (by omega)
    · refine (rebuild_le nz _ _ s 0 0 ?_ (by omega)).trans (by omega)
      exact sum_map_le_add (List.finRange 15) _ _ r 0 hnd
        (fun x _ hx => by simp [upd1, hx]) (by simp [upd1])
  | brZero r z nz =>
    simp only [execInstr, instrBound]
    split_ifs <;> exact (rebuild_le _ _ _ s 0 0 (by omega) (by omega)).trans (by omega)
  | brOne r a b =>
    simp only [execInstr, instrBound]
    split_ifs <;> exact (rebuild_le _ _ _ s 0 0 (by omega) (by omega)).trans (by omega)
  | readUnary dst ok =>
    simp only [execInstr, instrBound]
    split_ifs with he hh
    · exact (rebuild_le ok _ _ s 0 0 (by omega) (by omega)).trans (by omega)
    · have hpos : 0 < (readReg rEs s).length := List.length_pos_of_ne_nil (by
        intro h; simp [h] at he)
      refine (rebuild_le p _ _ s 0 0 ?_ (by omega)).trans (by omega)
      by_cases hed : rEs = dst
      · exact sum_map_le_add (List.finRange 15) _ _ rEs 0 hnd
          (fun x _ hx => by simp [upd2, hx, ← hed]) (by simp [upd2])
      · exact sum_map_le_swap (List.finRange 15) _ _ rEs dst 0 hnd
          (hmem rEs) (hmem dst) hed (fun x _ h1 h2 => by simp [upd2, h1, h2])
          (by simp [upd2, Ne.symm hed]; omega)
    · refine (rebuild_le ok _ _ s 0 0 ?_ (by omega)).trans (by omega)
      exact sum_map_le_add (List.finRange 15) _ _ rEs 0 hnd
        (fun x _ hx => by simp [upd1, hx]) (by simp [upd1])

def runProgAux : ℕ → List Instr → List Bool → List Bool → List Bool
  | _, [], _, s => s
  | p, ins :: rest, pcTail, s =>
    if pcTail.isEmpty then execInstr p ins s
    else runProgAux (p + 1) rest pcTail.tail s

def rmStep (prog : List Instr) (s : List Bool) : List Bool :=
  runProgAux 0 prog (getFrame 0 s) s

def progBoundAux : ℕ → List Instr → ℕ
  | _, [] => 0
  | p, ins :: rest => max (instrBound p ins) (progBoundAux (p + 1) rest)

theorem poly_rmStep (prog : List Instr) : IsPolyTime (rmStep prog) := by
  have haux : ∀ (p : ℕ) (rest : List Instr) (f : List Bool → List Bool), IsPolyTime f →
      IsPolyTime (fun s => runProgAux p rest (f s) s) := by
    intro p rest
    induction rest generalizing p with
    | nil => intro _ _; exact polyId
    | cons ins rest ih =>
      intro f hf
      exact polyIte (hf.comp polyIsEmpty) (poly_execInstr p ins)
        (ih (p + 1) (fun s => (f s).tail) (hf.comp polyTail))
  exact haux 0 prog (getFrame 0) (polyGetFrame 0)

theorem rmStep_length_le (prog : List Instr) (s : List Bool) :
    (rmStep prog s).length ≤ s.length + progBoundAux 0 prog := by
  have haux : ∀ (p : ℕ) (rest : List Instr) (t : List Bool),
      (runProgAux p rest t s).length ≤ s.length + progBoundAux p rest := by
    intro p rest
    induction rest generalizing p with
    | nil => intro _; simp [runProgAux, progBoundAux]
    | cons ins rest ih =>
      intro t
      simp only [runProgAux, progBoundAux]
      split_ifs
      · have := execInstr_length_le p ins s; omega
      · have := ih (p + 1) t.tail; omega
  exact haux 0 prog (getFrame 0 s)

theorem rmStep_at {prog : List Instr} {p : ℕ} (hp : p < prog.length)
    (regs : Reg → List Bool) (out : List Bool) :
    rmStep prog (mkState p regs out) = execInstr p prog[p] (mkState p regs out) := by
  unfold rmStep
  rw [getFrame_mkState_pc]
  have haux : ∀ (q : ℕ) (rest : List Instr) (k : ℕ) (hk : k < rest.length),
      runProgAux q rest (List.replicate k true) (mkState p regs out) =
        execInstr (q + k) rest[k] (mkState p regs out) := by
    intro q rest
    induction rest generalizing q with
    | nil => intro _ hk; simp at hk
    | cons ins rest ih =>
      intro k hk
      cases k with
      | zero => simp [runProgAux]
      | succ k =>
        simp only [List.replicate_succ, runProgAux, List.isEmpty_cons, Bool.false_eq_true,
          ite_false, List.tail_cons, List.getElem_cons_succ]
        rw [ih (q + 1) k (by simp at hk; omega), show q + 1 + k = q + (k + 1) by omega]
  simpa using haux 0 prog p hp

/-! ### Part 3: Opcode simulation lemmas and `encodeE` extractors -/

def Runs (prog : List Instr) (t : ℕ) (s₁ s₂ : List Bool) : Prop :=
  (rmStep prog)^[t] s₁ = s₂

theorem Runs.refl {prog : List Instr} {s : List Bool} : Runs prog 0 s s := rfl

theorem Runs.trans {prog : List Instr} {t₁ t₂ : ℕ} {s₁ s₂ s₃ : List Bool}
    (h1 : Runs prog t₁ s₁ s₂) (h2 : Runs prog t₂ s₂ s₃) : Runs prog (t₁ + t₂) s₁ s₃ := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

theorem Runs.eq_target {prog : List Instr} {t : ℕ} {s₁ s₂ s₂' : List Bool}
    (h : Runs prog t s₁ s₂) (heq : s₂ = s₂') : Runs prog t s₁ s₂' := heq ▸ h

theorem Runs.step {prog : List Instr} {p : ℕ} {regs : Reg → List Bool} {out : List Bool}
    (hp : p < prog.length) :
    Runs prog 1 (mkState p regs out) (execInstr p prog[p] (mkState p regs out)) := by
  simpa [Runs] using rmStep_at hp regs out

theorem runs_halt {prog : List Instr} {p : ℕ} (hp : p < prog.length)
    (hi : prog[p] = .halt) (regs : Reg → List Bool) (out : List Bool) :
    rmStep prog (mkState p regs out) = mkState p regs out := by
  rw [rmStep_at hp, hi]; rfl

theorem runs_emitLit {prog : List Instr} {p next : ℕ} {bs : List Bool}
    (hp : p < prog.length) (hi : prog[p] = .emitLit bs next)
    (regs : Reg → List Bool) (out : List Bool) :
    Runs prog 1 (mkState p regs out) (mkState next regs (out ++ bs)) := by
  have h := Runs.step hp (regs := regs) (out := out)
  rw [hi] at h
  simpa [execInstr, rebuild, readReg_mkState, readOut_mkState] using h

theorem runs_clear {prog : List Instr} {p next : ℕ} {dst : Reg}
    (hp : p < prog.length) (hi : prog[p] = .clear dst next)
    (regs : Reg → List Bool) (out : List Bool) :
    Runs prog 1 (mkState p regs out) (mkState next (Function.update regs dst []) out) := by
  have h := Runs.step hp (regs := regs) (out := out)
  rw [hi] at h
  have hf : (fun r => upd1 dst (fun _ => []) r (mkState p regs out)) =
      Function.update regs dst [] := by
    funext r; unfold upd1; rw [Function.update_apply]; split_ifs <;> simp [readReg_mkState]
  simpa [execInstr, rebuild, readOut_mkState, hf] using h

theorem runs_addConst {prog : List Instr} {p next c : ℕ} {dst : Reg}
    (hp : p < prog.length) (hi : prog[p] = .addConst dst c next)
    (regs : Reg → List Bool) (out : List Bool) :
    Runs prog 1 (mkState p regs out)
      (mkState next (Function.update regs dst (List.replicate c true ++ regs dst)) out) := by
  have h := Runs.step hp (regs := regs) (out := out)
  rw [hi] at h
  have hf : (fun r => upd1 dst (fun s => List.replicate c true ++ readReg dst s) r
      (mkState p regs out)) = Function.update regs dst (List.replicate c true ++ regs dst) := by
    funext r; unfold upd1; rw [Function.update_apply]; split_ifs <;> simp [readReg_mkState]
  simpa [execInstr, rebuild, readOut_mkState, hf] using h

theorem runs_decOrJump_zero {prog : List Instr} {p z nz : ℕ} {r : Reg}
    (hp : p < prog.length) (hi : prog[p] = .decOrJump r z nz)
    (regs : Reg → List Bool) (hr : regs r = []) (out : List Bool) :
    Runs prog 1 (mkState p regs out) (mkState z regs out) := by
  have h := Runs.step hp (regs := regs) (out := out)
  rw [hi] at h
  simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, hr] using h

theorem runs_decOrJump_succ {prog : List Instr} {p z nz : ℕ} {r : Reg}
    (hp : p < prog.length) (hi : prog[p] = .decOrJump r z nz)
    (regs : Reg → List Bool) {b : Bool} {tl : List Bool} (hr : regs r = b :: tl) (out : List Bool) :
    Runs prog 1 (mkState p regs out) (mkState nz (Function.update regs r tl) out) := by
  have h := Runs.step hp (regs := regs) (out := out)
  rw [hi] at h
  have hf : (fun i => upd1 r (fun s => (readReg r s).tail) i (mkState p regs out)) =
      Function.update regs r tl := by
    funext i; unfold upd1; rw [Function.update_apply]
    split_ifs <;> simp [readReg_mkState, hr]
  simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, hr, hf] using h

theorem runs_brZero {prog : List Instr} {p z nz : ℕ} {r : Reg}
    (hp : p < prog.length) (hi : prog[p] = .brZero r z nz)
    (regs : Reg → List Bool) (out : List Bool) :
    Runs prog 1 (mkState p regs out) (mkState (if (regs r).isEmpty then z else nz) regs out) := by
  have h := Runs.step hp (regs := regs) (out := out)
  rw [hi] at h
  split_ifs with he <;> simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, he] using h

theorem runs_brOne {prog : List Instr} {p a b : ℕ} {r : Reg}
    (hp : p < prog.length) (hi : prog[p] = .brOne r a b)
    (regs : Reg → List Bool) (out : List Bool) :
    Runs prog 1 (mkState p regs out)
      (mkState (if regs r = [true] ∨ regs r = [false] then a else b) regs out) := by
  have h := Runs.step hp (regs := regs) (out := out)
  rw [hi] at h
  cases hr : regs r with
  | nil => simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, hr] using h
  | cons c tl =>
    cases tl with
    | nil =>
      cases c <;> simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, hr] using h
    | cons d tl' =>
      simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, hr] using h

theorem runs_copyOut {prog : List Instr} {p next : ℕ} {src : Reg} {unit : List Bool}
    (hp : p < prog.length) (hi : prog[p] = .copyOut src unit next) (hne : src ≠ rDone)
    (regs : Reg → List Bool) {a : ℕ} (hs : regs src = List.replicate a true)
    (hd : regs rDone = []) (out : List Bool) :
    Runs prog (a + 1) (mkState p regs out)
      (mkState next regs (out ++ (List.replicate a unit).flatten)) := by
  have hgen : ∀ (k d : ℕ) (regs' : Reg → List Bool) (o : List Bool),
      regs' src = List.replicate k true → regs' rDone = List.replicate d true →
      Runs prog (k + 1) (mkState p regs' o)
        (mkState next (Function.update (Function.update regs' rDone []) src
          (List.replicate (k + d) true)) (o ++ (List.replicate k unit).flatten)) := by
    intro k
    induction k with
    | zero =>
      intro d regs' o hs' hd'
      have h := Runs.step hp (regs := regs') (out := o)
      rw [hi] at h
      have hf : (fun i => upd2 src rDone (readReg rDone) (fun _ => []) i (mkState p regs' o)) =
          Function.update (Function.update regs' rDone []) src (List.replicate d true) := by
        funext i; unfold upd2
        by_cases h1 : i = src
        · subst h1; simp [readReg_mkState, hd']
        · by_cases h2 : i = rDone
          · subst h2; simp [h1]
          · simp [readReg_mkState, h1, h2]
      simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, hs', hf] using h
    | succ k ih =>
      intro d regs' o hs' hd'
      have h1 := Runs.step hp (regs := regs') (out := o)
      rw [hi] at h1
      let regs'' := Function.update (Function.update regs' rDone (List.replicate (d + 1) true))
        src (List.replicate k true)
      have hf : (fun i => upd2 src rDone (fun s => (readReg src s).tail)
          (fun s => true :: readReg rDone s) i (mkState p regs' o)) = regs'' := by
        funext i; unfold upd2
        by_cases h1 : i = src
        · subst h1; simp [regs'', readReg_mkState, hs', List.replicate_succ]
        · by_cases h2 : i = rDone
          · subst h2; simp [regs'', readReg_mkState, hd', h1, List.replicate_succ]
          · simp [regs'', readReg_mkState, h1, h2]
      have hstep : Runs prog 1 (mkState p regs' o) (mkState p regs'' (o ++ unit)) := by
        simp only [execInstr, rebuild, readOut_mkState] at h1
        have hne : (readReg src (mkState p regs' o)).isEmpty = false := by
          simp [readReg_mkState, hs']
        simp only [hne, Bool.false_eq_true, ite_false] at h1
        rwa [hf] at h1
      have h2 := ih (d + 1) regs'' (o ++ unit) (by simp [regs'']) (by simp [regs'', Ne.symm hne])
      have hreg : Function.update (Function.update regs'' rDone []) src
          (List.replicate (k + (d + 1)) true) =
          Function.update (Function.update regs' rDone []) src
            (List.replicate (k + 1 + d) true) := by
        funext i
        by_cases hi1 : i = src
        · subst hi1; simp [show k + (d + 1) = k + 1 + d by omega]
        · by_cases hi2 : i = rDone
          · subst hi2; simp [hi1]
          · simp [regs'', hi1, hi2]
      rw [hreg, List.append_assoc] at h2
      simpa [Nat.add_comm 1 (k + 1), List.replicate_succ] using hstep.trans h2
  have h := hgen a 0 regs out hs (by simpa using hd)
  have hreg : Function.update (Function.update regs rDone []) src (List.replicate (a + 0) true) =
      regs := by
    funext i
    by_cases hi1 : i = src
    · subst hi1; simp [hs]
    · by_cases hi2 : i = rDone
      · subst hi2; simp [hi1, hd]
      · simp [hi1, hi2]
  rwa [hreg] at h

theorem runs_addTo {prog : List Instr} {p next mult : ℕ} {src dst : Reg}
    (hp : p < prog.length) (hi : prog[p] = .addTo src dst mult next)
    (h1 : src ≠ rDone) (h2 : dst ≠ rDone) (h3 : src ≠ dst)
    (regs : Reg → List Bool) {a b : ℕ} (hs : regs src = List.replicate a true)
    (hb : regs dst = List.replicate b true) (hd : regs rDone = []) (out : List Bool) :
    Runs prog (a + 1) (mkState p regs out)
      (mkState next (Function.update regs dst (List.replicate (b + mult * a) true)) out) := by
  have hgen : ∀ (k d cur : ℕ) (regs' : Reg → List Bool),
      regs' src = List.replicate k true → regs' dst = List.replicate cur true →
      regs' rDone = List.replicate d true →
      Runs prog (k + 1) (mkState p regs' out)
        (mkState next (Function.update (Function.update (Function.update regs' rDone [])
          src (List.replicate (k + d) true)) dst (List.replicate (cur + mult * k) true)) out) := by
    intro k
    induction k with
    | zero =>
      intro d cur regs' hs' hc' hd'
      have h := Runs.step hp (regs := regs') (out := out)
      rw [hi] at h
      have hf : (fun i => upd2 src rDone (readReg rDone) (fun _ => []) i
          (mkState p regs' out)) =
          Function.update (Function.update (Function.update regs' rDone [])
            src (List.replicate d true)) dst (List.replicate cur true) := by
        funext i; unfold upd2
        by_cases hi1 : i = dst
        · subst hi1; simp [readReg_mkState, hc', h2, Ne.symm h3]
        · by_cases hi2 : i = src
          · subst hi2; simp [readReg_mkState, hd', hi1]
          · by_cases hi3 : i = rDone
            · subst hi3; simp [hi1, hi2]
            · simp [readReg_mkState, hi1, hi2, hi3]
      simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, hs', hf] using h
    | succ k ih =>
      intro d cur regs' hs' hc' hd'
      have hst := Runs.step hp (regs := regs') (out := out)
      rw [hi] at hst
      let regs'' := Function.update (Function.update (Function.update regs' rDone
        (List.replicate (d + 1) true)) src (List.replicate k true)) dst
        (List.replicate (cur + mult) true)
      have hf : (fun i =>
          if i = src then (readReg src (mkState p regs' out)).tail
          else if i = rDone then true :: readReg rDone (mkState p regs' out)
          else if i = dst then List.replicate mult true ++ readReg dst (mkState p regs' out)
          else readReg i (mkState p regs' out)) = regs'' := by
        funext i
        by_cases hi1 : i = dst
        · subst hi1
          simp only [regs'', readReg_mkState, hc', Ne.symm h3, h2, ite_false, ite_true,
            Function.update_self, ← List.replicate_add, Nat.add_comm]
        · by_cases hi2 : i = src
          · subst hi2; simp [regs'', readReg_mkState, hs', hi1, List.replicate_succ]
          · by_cases hi3 : i = rDone
            · subst hi3; simp [regs'', readReg_mkState, hd', hi1, hi2, List.replicate_succ]
            · simp [regs'', readReg_mkState, hi1, hi2, hi3]
      have hstep : Runs prog 1 (mkState p regs' out) (mkState p regs'' out) := by
        simp only [execInstr, rebuild, readOut_mkState] at hst
        have hne : (readReg src (mkState p regs' out)).isEmpty = false := by
          simp [readReg_mkState, hs']
        simp only [hne, Bool.false_eq_true, ite_false] at hst
        rwa [hf] at hst
      have hrec := ih (d + 1) (cur + mult) regs''
        (by simp [regs'', h3]) (by simp [regs'']) (by simp [regs'', Ne.symm h1, Ne.symm h2])
      have hreg : Function.update (Function.update (Function.update regs'' rDone [])
          src (List.replicate (k + (d + 1)) true)) dst
            (List.replicate (cur + mult + mult * k) true) =
          Function.update (Function.update (Function.update regs' rDone [])
            src (List.replicate (k + 1 + d) true)) dst
            (List.replicate (cur + mult * (k + 1)) true) := by
        funext i
        by_cases hi1 : i = dst
        · subst hi1; simp [show cur + mult + mult * k = cur + mult * (k + 1) by
            rw [Nat.mul_succ]; omega]
        · by_cases hi2 : i = src
          · subst hi2; simp [hi1, show k + (d + 1) = k + 1 + d by omega]
          · by_cases hi3 : i = rDone
            · subst hi3; simp [hi1, hi2]
            · simp [regs'', hi1, hi2, hi3]
      rw [hreg] at hrec
      simpa [Nat.add_comm 1 (k + 1)] using hstep.trans hrec
  have h := hgen a 0 b regs hs hb (by simpa using hd)
  have hreg : Function.update (Function.update (Function.update regs rDone [])
      src (List.replicate (a + 0) true)) dst (List.replicate (b + mult * a) true) =
      Function.update regs dst (List.replicate (b + mult * a) true) := by
    funext i
    by_cases hi1 : i = dst
    · subst hi1; simp
    · by_cases hi2 : i = src
      · subst hi2; simp [hi1, hs]
      · by_cases hi3 : i = rDone
        · subst hi3; simp [hi1, hi2, hd]
        · simp [hi1, hi2, hi3]
  rwa [hreg] at h

theorem runs_readUnary {prog : List Instr} {p ok : ℕ} {dst : Reg}
    (hp : p < prog.length) (hi : prog[p] = .readUnary dst ok) (hne : rEs ≠ dst)
    (regs : Reg → List Bool) {a : ℕ} {rest : List Bool}
    (he : regs rEs = List.replicate a true ++ false :: rest)
    (hd : regs dst = []) (out : List Bool) :
    Runs prog (a + 1) (mkState p regs out)
      (mkState ok (Function.update (Function.update regs dst (List.replicate a true)) rEs rest)
        out) := by
  have hgen : ∀ (k d : ℕ) (regs' : Reg → List Bool),
      regs' rEs = List.replicate k true ++ false :: rest →
      regs' dst = List.replicate d true →
      Runs prog (k + 1) (mkState p regs' out)
        (mkState ok (Function.update (Function.update regs' dst (List.replicate (k + d) true))
          rEs rest) out) := by
    intro k
    induction k with
    | zero =>
      intro d regs' he' hd'
      have h := Runs.step hp (regs := regs') (out := out)
      rw [hi] at h
      have hf : (fun i => upd1 rEs (fun s => (readReg rEs s).tail) i (mkState p regs' out)) =
          Function.update (Function.update regs' dst (List.replicate d true)) rEs rest := by
        funext i; unfold upd1
        by_cases hi1 : i = rEs
        · subst hi1; simp [readReg_mkState, he']
        · by_cases hi2 : i = dst
          · subst hi2; simp [readReg_mkState, hd', hi1]
          · simp [readReg_mkState, hi1, hi2]
      simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, he', hf] using h
    | succ k ih =>
      intro d regs' he' hd'
      have hst := Runs.step hp (regs := regs') (out := out)
      rw [hi] at hst
      let regs'' := Function.update (Function.update regs' dst (List.replicate (d + 1) true))
        rEs (List.replicate k true ++ false :: rest)
      have hf : (fun i => upd2 rEs dst (fun s => (readReg rEs s).tail)
          (fun s => true :: readReg dst s) i (mkState p regs' out)) = regs'' := by
        funext i; unfold upd2
        by_cases hi1 : i = rEs
        · subst hi1; simp [regs'', readReg_mkState, he', List.replicate_succ]
        · by_cases hi2 : i = dst
          · subst hi2; simp [regs'', readReg_mkState, hd', hi1, List.replicate_succ]
          · simp [regs'', readReg_mkState, hi1, hi2]
      have hstep : Runs prog 1 (mkState p regs' out) (mkState p regs'' out) := by
        simpa [execInstr, rebuild, readReg_mkState, readOut_mkState, he',
          List.replicate_succ, hf] using hst
      have hrec := ih (d + 1) regs'' (by simp [regs'']) (by simp [regs'', Ne.symm hne])
      have hreg : Function.update (Function.update regs'' dst
          (List.replicate (k + (d + 1)) true)) rEs rest =
          Function.update (Function.update regs' dst (List.replicate (k + 1 + d) true))
            rEs rest := by
        funext i
        by_cases hi1 : i = rEs
        · subst hi1; simp
        · by_cases hi2 : i = dst
          · subst hi2; simp [hi1, show k + (d + 1) = k + 1 + d by omega]
          · simp [regs'', hi1, hi2]
      rw [hreg] at hrec
      simpa [Nat.add_comm 1 (k + 1)] using hstep.trans hrec
  simpa using hgen a 0 regs he (by simpa using hd)

-- Input extractors on `encodeE n es`.
def unN : List Bool → List Bool :=
  scan (fun (q b : Bool) => if q then (true, []) else if b then (false, [true]) else (true, []))
    (fun _ => []) false

def unTail : List Bool → List Bool :=
  scan (fun (q b : Bool) => if q then (true, [b]) else if b then (false, []) else (true, []))
    (fun _ => []) false

def unM : List Bool → List Bool :=
  scan (fun (q b : Bool) => if b then (q, []) else if q then (false, [true]) else (true, []))
    (fun _ => []) false ∘ unTail

theorem unN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    unN (encodeE n es) = List.replicate n true := by
  have hdone : ∀ r, scan (fun (q b : Bool) =>
      if q then (true, []) else if b then (false, [true]) else (true, []))
      (fun _ => []) true r = [] := fun r => by
    induction r with | nil => rfl | cons b r ih => simp [scan, ih]
  have haux : ∀ k r, unN (List.replicate k true ++ false :: r) = List.replicate k true := by
    intro k r
    induction k with
    | zero => simp [unN, scan, hdone]
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      change true :: unN (List.replicate k true ++ false :: r) = true :: List.replicate k true
      rw [ih]
  rw [encodeE_eq]
  exact haux n _

theorem unTail_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    unTail (encodeE n es) = edgeBits es := by
  have hcopy : ∀ r, scan (fun (q b : Bool) =>
      if q then (true, [b]) else if b then (false, []) else (true, []))
      (fun _ => []) true r = r := fun r => by
    induction r with | nil => rfl | cons b r ih => simp [scan, ih]
  have haux : ∀ k r, unTail (List.replicate k true ++ false :: r) = r := fun k r => by
    induction k with
    | zero => simp [unTail, scan, hcopy]
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      change unTail (List.replicate k true ++ false :: r) = r
      exact ih
  rw [encodeE_eq]
  exact haux n _

theorem unM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    unM (encodeE n es) = List.replicate es.length true := by
  simp only [unM, Function.comp_apply, unTail_encodeE]
  have hskip : ∀ (q : Bool) (a : ℕ) (r : List Bool),
      scan (fun (q b : Bool) => if b then (q, []) else if q then (false, [true]) else (true, []))
        (fun _ => []) q (List.replicate a true ++ false :: r) =
      (if q then [true] else []) ++
        scan (fun (q b : Bool) => if b then (q, []) else if q then (false, [true]) else (true, []))
          (fun _ => []) (!q) r := by
    intro q a r
    induction a with
    | zero => cases q <;> simp [scan]
    | succ a ih => simp [List.replicate_succ, scan, ih]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hx : edgeBits (e :: es) =
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, hskip false e.1]
    simp only [Bool.false_eq_true, ite_false, List.nil_append, Bool.not_false]
    rw [hskip true e.2]
    simpa [List.replicate_succ] using ih

private theorem poly_unN : IsPolyTime unN := polyScan _ _ _
private theorem poly_unTail : IsPolyTime unTail := polyScan _ _ _
private theorem poly_unM : IsPolyTime unM := poly_unTail.comp (polyScan _ _ _)

def initRegs (x : List Bool) : Reg → List Bool
  | 0 => unN x
  | 1 => unM x
  | 14 => unTail x
  | _ => []

def initRM (x : List Bool) : List Bool := mkState 0 (initRegs x) []

theorem poly_initRM : IsPolyTime initRM := by
  refine polyPack (polyConst []) ?_
  have haux : ∀ (rs : List Reg),
      IsPolyTime (fun x => packFrames (rs.map fun r => initRegs x r) []) := by
    intro rs
    induction rs with
    | nil => exact polyConst []
    | cons r rs ih =>
      refine polyPack ?_ ih
      fin_cases r
      · exact poly_unN
      · exact poly_unM
      all_goals try exact polyConst []
      · exact poly_unTail
  exact haux (List.finRange 15)

end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal
