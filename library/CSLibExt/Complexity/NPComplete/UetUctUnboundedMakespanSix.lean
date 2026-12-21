/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# SAT reduces to UET-UCT scheduling with unrestricted processors and makespan six

`satDec_polyManyOneRed_uetUctUnboundedMakespanSix` uses three-coloring. Each vertex
has three pairs of jobs sharing a predecessor. At most one job in each pair can
start at time one. Two jobs sharing a successor force at least one of the three
positive jobs to start at time two or later. Such a job selects its color.

This reduction from three-coloring is independent; it is not the construction of the
source paper.

Source:
J. A. Hoogeveen, J. K. Lenstra and B. Veltman, "Three, four, five, six, or the complexity of
scheduling with communication delays", Operations Research Letters 16 (1994), 129-137,
doi:10.1016/0167-6377(94)90024-8 (problem `P̄|prec,c=1,p_j=1|C_max`, schedule of length at most
6; Theorem 4 of the preprint, CWI Report BS-R9229, 1992).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open UetUctScheduling (UetUctSchedulingInstance Arc UetUctSchedulingFeasible)

section Helpers

private abbrev Edges := List (ℕ × ℕ)

-- Offsets 1 and 2 encode a choice. Of the auxiliary jobs 4 and 5, at least one
-- starts at time two or later. This leaves room for no other late
-- predecessor at either join (6 or 7) if that join starts by time three.
private def group (i : ℕ) : Edges :=
  [(i, i + 1), (i, i + 2), (i + 3, i + 4), (i + 3, i + 5),
   (i + 4, i + 6), (i + 4, i + 7), (i + 5, i + 6), (i + 5, i + 7),
   (i + 6, i + 8), (i + 7, i + 8), (i + 1, i + 6)]

private def inside : Edges :=
  group 0 ++ group 9 ++ group 18 ++
    [(2, 27), (11, 27), (2, 28), (20, 28), (27, 29), (28, 29)]

private def across : Edges := [(1, 7), (10, 16), (19, 25)]

private def idx (v i : ℕ) := 30 * v + i

private def links (u v : ℕ) (ps : Edges) : Edges :=
  ps.map fun e => (idx u e.1, idx v e.2)

private def arcs (n : ℕ) (es : Edges) :=
  (List.range n).flatMap (fun v => links v v inside) ++
    es.flatMap fun e => links e.1 e.2 across

private def build (n : ℕ) (es : Edges) : UetUctSchedulingInstance :=
  (30 * n + 1, List.replicate (30 * n) 1, arcs n es, 6)

-- The coordinates give the time and local processor number.
private def place (c : Fin 3) (i : ℕ) : ℕ × ℕ :=
  let b := i / 9 * 9
  let chosen := c.val == i / 9
  if i = 27 then if c = 2 then (4, 29) else (3, if c = 0 then 11 else 2)
  else if i = 28 then if c = 2 then (3, 2) else (4, 29)
  else if i = 29 then (5, 29)
  else match i % 9 with
    | 0 => (0, b)
    | 1 => if chosen then (2, b + 1) else (1, b)
    | 2 => if chosen then (1, b) else (2, b + 2)
    | 3 => (0, b + 3)
    | 4 => (1, b + 3)
    | 5 => (2, b + 4)
    | 6 => if chosen then (4, b + 8) else (3, b + 4)
    | 7 => if chosen then (3, b + 4) else (4, b + 8)
    | _ => (5, b + 8)

private theorem bounds : ∀ c : Fin 3, ∀ i : Fin 30,
    (place c i).1 < 6 ∧ (place c i).2 < 30 := by decide +kernel

private theorem separate : ∀ c : Fin 3, ∀ i j : Fin 30,
    place c i = place c j → i = j := by decide +kernel

private theorem local_ok : ∀ c : Fin 3, ∀ e ∈ inside,
    e.1 < 30 ∧ e.2 < 30 ∧ (place c e.1).1 < (place c e.2).1 ∧
    ((place c e.1).1 + 2 ≤ (place c e.2).1 ∨ (place c e.1).2 = (place c e.2).2) := by
  decide +kernel

private theorem edge_ok : ∀ c d : Fin 3, c ≠ d → ∀ e ∈ across,
    e.1 < 30 ∧ e.2 < 30 ∧ (place c e.1).1 + 2 ≤ (place d e.2).1 := by
  decide +kernel

private def plan (c : ℕ → Fin 3) (j : ℕ) : ℕ × ℕ :=
  let p := place (c (j / 30)) (j % 30)
  (p.1, idx (j / 30) p.2)

private theorem plan_idx (c : ℕ → Fin 3) (v i : ℕ) (hi : i < 30) :
    plan c (idx v i) = ((place (c v) i).1, idx v (place (c v) i).2) := by
  simp only [plan, idx, show (30 * v + i) / 30 = v by omega, show (30 * v + i) % 30 = i by omega]

private theorem plan_inj (c : ℕ → Fin 3) : Function.Injective (plan c) := by
  intro j k h
  let a : Fin 30 := ⟨j % 30, by omega⟩
  let b : Fin 30 := ⟨k % 30, by omega⟩
  have hj := (bounds (c (j / 30)) a).2
  have hk := (bounds (c (k / 30)) b).2
  change ((place (c (j / 30)) a).1, 30 * (j / 30) + (place (c (j / 30)) a).2) =
    ((place (c (k / 30)) b).1, 30 * (k / 30) + (place (c (k / 30)) b).2) at h
  obtain ⟨ht, hp⟩ := Prod.mk.inj h
  have hv : j / 30 = k / 30 := by omega
  rw [hv] at ht hp hj
  have hm := congrArg Fin.val (separate (c (k / 30)) a b (Prod.ext ht (Nat.add_left_cancel hp)))
  change j % 30 = k % 30 at hm
  omega


private theorem forward {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (c : ℕ → Fin 3) (hc : ColProper c es) :
    WellFormed (build n es) ∧ UetUctSchedulingFeasible (build n es) := by
  have len : (build n es).2.1.length = 30 * n := List.length_replicate ..
  have good : ∀ e ∈ arcs n es, e.1 < 30 * n ∧ e.2 < 30 * n ∧
      (plan c e.1).1 < (plan c e.2).1 ∧
      ((plan c e.1).1 + 2 ≤ (plan c e.2).1 ∨ (plan c e.1).2 = (plan c e.2).2) := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hi, hj, ht, hd⟩ := local_ok (c v) p hp
      have := List.mem_range.mp hv
      simp only [plan_idx c v _ hi, plan_idx c v _ hj]
      simp only [idx]
      exact ⟨by omega, by omega, ht, hd.imp_right (congrArg (30 * v + ·))⟩
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hi, hj, ht⟩ := edge_ok _ _ (hc a ha) p hp
      have := hb a ha
      simp only [plan_idx c a.1 _ hi, plan_idx c a.2 _ hj]
      simp only [idx]
      exact ⟨by omega, by omega, by omega, .inl ht⟩
  let J := Fin (build n es).2.1.length
  have inc (j k : J) (h : Arc (build n es) j k) :
      (plan c j).1 < (plan c k).1 := (good (j.val, k.val) h).2.2.1
  have lim (j : J) : (plan c j).1 < 6 ∧ (plan c j).2 < 30 * n + 1 := by
    have hj := lt_of_lt_of_eq j.isLt len
    obtain ⟨a, b⟩ := bounds (c (j.val / 30)) ⟨j.val % 30, by omega⟩
    refine ⟨a, ?_⟩
    simp only [plan, idx]
    change (place (c (j.val / 30)) (j.val % 30)).2 < 30 at b
    omega
  constructor
  · refine ⟨⟨Nat.zero_lt_succ _, ?_, ?_, ?_⟩, len.le.trans (Nat.le_succ _), rfl⟩
    · intro p hp
      exact (List.mem_replicate.mp hp).2
    · intro e he
      rw [len]
      exact ⟨(good e he).1, (good e he).2.1⟩
    · have strict (j k : J) (h : Relation.TransGen (Arc (build n es)) j k) :
          (plan c j).1 < (plan c k).1 := by
        induction h with
        | single h => exact inc _ _ h
        | tail _ h ih => exact lt_trans ih (inc _ _ h)
      exact fun j h => (lt_irrefl _) (strict j j h)
  · refine ⟨fun j => (plan c j).1, fun j => ⟨(plan c j).2, (lim j).2⟩, ?_,
      fun j k h _ => inc j k h, ?_, fun j => (lim j).1⟩
    · exact fun j k hn hp ht => hn (Fin.ext (plan_inj c (Prod.ext ht (congrArg Fin.val hp))))
    · intro j k h hn
      exact (good (j.val, k.val) h).2.2.2.resolve_right fun e => hn (Fin.ext e)

-- Two distinct predecessors cannot both share the last slot before a job.
private theorem forks {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : UetUctSchedulingFeasible (build n es)) :
    ∃ s : ℕ → ℕ, (∀ j, s j ≤ 5) ∧
      (∀ x a b : ℕ, a ≠ b → (x, a) ∈ arcs n es → (x, b) ∈ arcs n es →
        2 ≤ s a ∨ 2 ≤ s b) ∧
      (∀ x a b : ℕ, a ≠ b → (a, x) ∈ arcs n es → (b, x) ∈ arcs n es →
        s a + 2 ≤ s x ∨ s b + 2 ≤ s x) := by
  obtain ⟨S, P, uniq, same, diff, dead⟩ := h
  let s (j : ℕ) := if h : j < (build n es).2.1.length then S ⟨j, h⟩ else 0
  let p (j : ℕ) := if h : j < (build n es).2.1.length then (P ⟨j, h⟩).val else 0
  have valid (a b : ℕ) (hab : (a, b) ∈ arcs n es) :
      a < (build n es).2.1.length ∧ b < (build n es).2.1.length := by
    simp only [build, List.length_replicate]
    rcases List.mem_append.mp hab with h' | h'
    · obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp h'
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp hv'
      have := List.mem_range.mp hv
      obtain ⟨hi, hj,-⟩ := local_ok 0 q hq
      simp only [idx, Prod.mk.injEq] at eq
      omega
    · obtain ⟨e, he, he'⟩ := List.mem_flatMap.mp h'
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp he'
      have := hb e he
      obtain ⟨hi, hj,-⟩ := edge_ok 0 1 (by decide) q hq
      simp only [idx, Prod.mk.injEq] at eq
      omega
  have gap (a b : ℕ) (hab : (a, b) ∈ arcs n es) :
      s a + 2 ≤ s b ∨ (s a + 1 = s b ∧ p a = p b) := by
    obtain ⟨ha, hb'⟩ := valid a b hab
    simp only [s, p, dite_eq_left ha, dite_eq_left hb']
    by_cases e : P ⟨a, ha⟩ = P ⟨b, hb'⟩
    · have g := same ⟨a, ha⟩ ⟨b, hb'⟩ hab e
      exact or_iff_not_imp_left.mpr fun hn => ⟨by omega, congrArg Fin.val e⟩
    · exact .inl (diff ⟨a, ha⟩ ⟨b, hb'⟩ hab e)
  have ne (a b : ℕ) (hn : a ≠ b) (ha : a < (build n es).2.1.length)
      (hb' : b < (build n es).2.1.length) (he : p a = p b) : s a ≠ s b := by
    simp only [s, p, dite_eq_left ha, dite_eq_left hb'] at he ⊢
    exact uniq _ _ (fun e => hn (congrArg Fin.val e)) (Fin.ext he)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro j
    unfold s
    split
    · rename_i hj
      have d : S ⟨j, hj⟩ + 1 ≤ 6 := dead _
      omega
    · decide
  · intro x a b hn ha hb'
    have := ne a b hn (valid _ _ ha).2 (valid _ _ hb').2
    have ga := gap _ _ ha
    have gb := gap _ _ hb'
    omega
  · intro x a b hn ha hb'
    have := ne a b hn (valid _ _ ha).1 (valid _ _ hb').1
    have ga := gap _ _ ha
    have gb := gap _ _ hb'
    omega

private theorem backward {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : UetUctSchedulingFeasible (build n es)) : ∃ c, ColProper c es := by
  obtain ⟨s, lim, out, inn⟩ := forks hb h
  have loc {v : ℕ} (hv : v < n) (i j : ℕ) (hij : (i, j) ∈ inside) :
      (idx v i, idx v j) ∈ arcs n es :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv,
      List.mem_map.mpr ⟨(i, j), hij, rfl⟩⟩)
  -- One of 27 and 28 must start by time three, so one of 2, 11 and 20
  -- starts by time one. Its sibling then selects a color.
  have pick (v : ℕ) : ∃ i : Fin 3, v < n → 2 ≤ s (idx v (9 * i.val + 1)) := by
    by_cases hv : v < n
    · have a := out _ _ _ (by unfold idx; omega)
        (loc hv 0 1 (by decide)) (loc hv 0 2 (by decide))
      have b := out _ _ _ (by unfold idx; omega)
        (loc hv 9 10 (by decide)) (loc hv 9 11 (by decide))
      have d := out _ _ _ (by unfold idx; omega)
        (loc hv 18 19 (by decide)) (loc hv 18 20 (by decide))
      have e := inn _ _ _ (by unfold idx; omega)
        (loc hv 2 27 (by decide)) (loc hv 11 27 (by decide))
      have f := inn _ _ _ (by unfold idx; omega)
        (loc hv 2 28 (by decide)) (loc hv 20 28 (by decide))
      have g := inn _ _ _ (by unfold idx; omega)
        (loc hv 27 29 (by decide)) (loc hv 28 29 (by decide))
      have := lim (idx v 29)
      by_cases h0 : 2 ≤ s (idx v 1)
      · exact ⟨0, fun _ => h0⟩
      by_cases h1 : 2 ≤ s (idx v 10)
      · exact ⟨1, fun _ => h1⟩
      exact ⟨2, fun _ => show 2 ≤ s (idx v 19) by omega⟩
    · exact ⟨0, fun h' => (hv h').elim⟩
  choose c hc using pick
  refine ⟨c, ?_⟩
  rintro ⟨u, v⟩ he eq
  obtain ⟨hu, hv⟩ := hb (u, v) he
  change v < n at hv
  change c u = c v at eq
  have h1 := hc u hu
  rw [eq] at h1
  have h2 := hc v hv
  let k := 9 * (c v).val
  change 2 ≤ s (idx u (k + 1)) at h1
  change 2 ≤ s (idx v (k + 1)) at h2
  have edge : (idx u (k + 1), idx v (k + 7)) ∈ arcs n es := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨(u, v), he, List.mem_map.mpr ⟨(k + 1, k + 7),?_, rfl⟩⟩
    exact (show ∀ i : Fin 3, (9 * i.val + 1, 9 * i.val + 7) ∈ across by decide) (c v)
  have l (i j : ℕ) (hij : ∀ r : Fin 3, (9 * r.val + i, 9 * r.val + j) ∈ inside) :=
    loc hv (k + i) (k + j) (hij (c v))
  -- A clash would delay both joins of the selected color beyond time three.
  have d := out _ _ _ (by unfold idx; omega) (l 3 4 (by decide)) (l 3 5 (by decide))
  have z := inn _ _ _ (by unfold idx; omega) (l 6 8 (by decide)) (l 7 8 (by decide))
  have := lim (idx v (k + 8))
  have a := inn _ _ _ (by unfold idx; omega) (l 1 6 (by decide)) (l 4 6 (by decide))
  have b := inn _ _ _ (by unfold idx; omega) (l 1 6 (by decide)) (l 5 6 (by decide))
  have e := inn _ _ _ (by unfold idx; omega) edge (l 4 7 (by decide))
  have f := inn _ _ _ (by unfold idx; omega) edge (l 5 7 (by decide))
  omega

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst)
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE)

private abbrev Bits := List Bool

-- Feed the graph converter an edgeless graph to obtain the binary length field.
private theorem binary : IsPolyTime (fun s : Bits => bitEncode s.length) := by
  let f (_ : Unit) (_ : Bool) := ((), [true])
  have aux (s : Bits) : scan f (fun _ => [false]) () s = encodeE s.length [] := by
    induction s with
    | nil => rfl
    | cons b s ih => rw [scan, ih, List.length_cons]; rfl
  convert ((polyScan f (fun _ => [false]) ()).comp isPolyTime_convF).comp polyFirstFrame
    using 2 with s
  simp only [Function.comp_apply, aux, convF_encodeE]
  change bitEncode s.length = firstFrame (delimit (bitEncode (s.length + 3 * 0)) ++ _)
  simp

private theorem unary {g : Bits → Bits} (hg : IsPolyTime g) (a b : ℕ) :
    IsPolyTime fun s => List.replicate (a * (g s).length + b) false := by
  have one : IsPolyTime (fun s => List.replicate (g s).length false) := by
    simpa only [Function.comp_def, Polynomial.eval_X] using hg.comp (polySize Polynomial.X)
  induction a with
  | zero => simpa using (polyConst (List.replicate b false))
  | succ a ih =>
    convert polyAppend one ih using 2 with s
    rw [← List.replicate_add, Nat.succ_mul]
    congr 1
    omega

private theorem number {g : Bits → Bits} (hg : IsPolyTime g) (a b : ℕ) :
    IsPolyTime fun s => bitEncode (a * (g s).length + b) := by
  simpa [Function.comp_def] using (unary hg a b).comp binary

private theorem polyLinks {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (ps : Edges) : IsPolyTime fun s => bitEncode (links (u s).length (v s).length ps) := by
  induction ps with
  | nil => exact polyConst []
  | cons e ps ih =>
    have h := polyPack (polyPack (number hu 30 e.1) (number hv 30 e.2)) ih
    convert h using 2 with s
    simp only [links, List.map_cons, bitEncode_eq_flatMap, List.flatMap_cons]
    rfl

private theorem polyBlocks {α : Type} [BitstringEncoding α] {g : Bits → Bits}
    {f : Bits → ℕ → List α} (hg : IsPolyTime g)
    (hf : IsPolyTime fun s => bitEncode (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun x => bitEncode ((List.range (g x).length).flatMap (f x)) := by
  have hn : IsPolyTime (fun x => List.replicate (g x).length false) := by
    simpa using unary hg 1 0
  convert polyFlatMapRange (f := fun x i => bitEncode (f x i)) hn hf using 2 with x
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

-- Convert the two unary endpoints to a single frame with a framed first field.
private def step (q b : Bool) : Bool × Bits :=
  if q then if b then (true,[true, false]) else (false,[false])
  else if b then (false,[true, true, true, false]) else (true,[true, false])

private def record (e : ℕ × ℕ) :=
  delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private def records := scan step (fun _ => []) false

private theorem records_eq (es : Edges) :
    records (edgeBits es) = ((es.map record).map delimit).flatten := by
  have right (n : ℕ) (r : Bits) : scan step (fun _ => []) true
      (List.replicate n true ++ false :: r) =
      delimit (List.replicate n false) ++ records r := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, scan, step, delimit, ih]
  have left (m n : ℕ) (r : Bits) : records
      (List.replicate m true ++ false :: (List.replicate n true ++ false :: r)) =
      delimit (record (m, n)) ++ records r := by
    induction m with
    | zero => simp [records, scan, step, right, record, delimit]
    | succ m ih =>
      simp only [records, record, List.replicate_succ, List.cons_append, scan, step,
        Bool.false_eq_true, ↓reduceIte, delimit] at ih ⊢
      simp [ih]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons, ← ih]
    convert left e.1 e.2 (edgeBits es) using 2
    simp [edgeBits]

private def readEdge (x : Bits) (i : ℕ) : ℕ × ℕ :=
  let p := frameAt (bitEncode i) (records x)
  ((firstFrame p).length, (afterFrame p).length)

private def count (x : Bits) := frameMarks (records x)

private theorem read_eq (es : Edges) :
    (List.range (count (edgeBits es)).length).map (readEdge (edgeBits es)) = es := by
  rw [count, records_eq, frameMarks_frames, List.length_replicate, List.length_map]
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, readEdge, records_eq, frameAt,
    undelimitBlocks_flatten_delimit]
  simp only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  simp [record]

private def header (q b : Bool) : Bool × Bits :=
  if q then if b then (true,[true, false]) else (false,[false])
  else (false,[b])

private def splitGraph := scan header (fun _ => []) true

private theorem split_eq (n : ℕ) (es : Edges) :
    splitGraph (encodeE n es) = delimit (List.replicate n false) ++ edgeBits es := by
  have rest (x : Bits) : scan header (fun _ => []) false x = x := by
    induction x <;> simp_all [scan, header]
  change scan header (fun _ => []) true (List.replicate n true ++ false :: edgeBits es) = _
  induction n with
  | zero => simp [scan, header, rest, delimit]
  | succ n ih => simp [List.replicate_succ, scan, header, delimit, ih]

private def graph (x : Bits) :=
  build (firstFrame x).length
    ((List.range (count (afterFrame x)).length).map (readEdge (afterFrame x)))

private theorem polyJobs : IsPolyTime fun x =>
    bitEncode (List.replicate (30 * (firstFrame x).length) (1 : ℕ)) := by
  let emit (_ : Unit) (_ : Bool) := ((), delimit (bitEncode (1 : ℕ)))
  have run (x : Bits) : scan emit (fun _ => []) () x =
      bitEncode (List.replicate x.length (1 : ℕ)) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [scan, List.length_cons, List.replicate_succ, bitEncode_eq_flatMap,
        List.flatMap_cons, ← bitEncode_eq_flatMap, ← ih]
  convert (unary polyFirstFrame 30 0).comp (polyScan emit (fun _ => []) ()) using 2 with x
  simp [run]

private theorem polyGraph : IsPolyTime fun x => bitEncode (graph x) := by
  have hr : IsPolyTime records := polyScan _ _ _
  have hc : IsPolyTime count := hr.comp (polyScan _ _ _)
  have hv := polyBlocks (f := fun _ i => links i i inside) polyFirstFrame
    (polyLinks polyFirstFrame polyFirstFrame inside)
  let f (x : Bits) (i : ℕ) :=
    links (readEdge (afterFrame x) i).1 (readEdge (afterFrame x) i).2 across
  have hp := polyFrameAt (polyFirstFrame.comp binary)
    ((polyAfterFrame.comp polyAfterFrame).comp hr)
  have he := polyBlocks (f := f) (polyAfterFrame.comp hc)
    (polyLinks (hp.comp polyFirstFrame) (hp.comp polyAfterFrame) across)
  have ha : IsPolyTime fun x => bitEncode (graph x).2.2.1 := by
    convert polyAppend hv he using 2 with x
    simp only [graph, build, arcs, List.flatMap_map, Function.comp_def, f,
      bitEncode_eq_flatMap, List.flatMap_append]
  exact polyPack (number polyFirstFrame 30 1)
    (polyPack polyJobs (polyPack ha (polyConst (bitEncode (6 : ℕ)))))

private theorem graph_eq (n : ℕ) (es : Edges) :
    graph (splitGraph (encodeE n es)) = build n es := by
  simp only [graph, split_eq, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    read_eq]

end Helpers

/-- **SAT reduces to UET-UCT SCHEDULING ON UNBOUNDEDLY MANY PROCESSORS WITH MAKESPAN AT MOST 6.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hoogeveen, Lenstra and Veltman (1994). -/
public theorem satDec_polyManyOneRed_uetUctUnboundedMakespanSix :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec uetUctUnboundedMakespanSixDec
    := by
  have hs : IsPolyTime splitGraph :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan _ _ _
  refine ⟨_, (isPolyTime_reduceCol.comp hs).comp polyGraph, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, graph_eq,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [uetUctUnboundedMakespanSixDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun ⟨c, hc⟩ => forward hr c hc, fun h => backward hr h.2⟩

end MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
