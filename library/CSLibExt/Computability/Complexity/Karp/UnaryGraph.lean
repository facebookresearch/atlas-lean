/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Computability.Complexity.PairProjection
public import CSLibExt.Computability.Complexity.MapFirst
public import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Unary loop bounds and adjacency tests for Karp graph reductions

Source: `CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueHardness`, the range generator
(`polyRange`), graph reader (`polySourceEdges`) and adjacency test (`allowed_iff`), factored
out for reductions which enumerate vertex pairs and emit lists of binary labels.
-/

namespace Cslib.Complexity.Karp.UnaryGraph

open MetaMathlibExt
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

local notation "Bits" => List Bool
local notation "Edges" => List (ℕ × ℕ)

-- Numbers used as loop bounds are available in unary. A loop argument consists of the
-- current index, framed, followed by the original input.
@[expose] public def Unary (n : Bits → ℕ) : Prop := IsPolyTime (fun x => List.replicate (n x) true)

private def arg (x : Bits) (i : ℕ) : Bits := delimit (List.replicate i true) ++ x

noncomputable section

-- IsPolyTime.iterate requires bounded growth on *every* input. If the body output on
-- arguments of length L has length at most q(L), reserve L q(L) bits in the state. The
-- shorter argument on the next pass frees enough space for that pass's output.
private def tape (q : Polynomial ℕ) (y acc : Bits) : Bits :=
  delimit y ++ (delimit (List.replicate ((Polynomial.X * q).eval y.length) false) ++ acc)

private def advance (q : Polynomial ℕ) (body : Bits → Bits) (s : Bits) : Bits :=
  let y := delimit (firstFrame (firstFrame s)).tail ++ afterFrame (firstFrame s)
  tape q y (body y ++ afterFrame (afterFrame s))

private def step (q : Polynomial ℕ) (body : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame (firstFrame s)).isEmpty then s
  else if (advance q body s).length ≤ s.length then advance q body s else s

private theorem polyStep (q : Polynomial ℕ) {body : Bits → Bits} (hb : IsPolyTime body) :
    IsPolyTime (step q body) := by
  have hid : IsPolyTime (fun x : Bits => x) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  have hy := polyPack ((polyFirstFrame.comp polyFirstFrame).comp polyTail)
    (polyFirstFrame.comp polyAfterFrame)
  have hadv : IsPolyTime (advance q body) := polyPack hy (polyPack
    (hy.comp (polySize (Polynomial.X * q)))
    (polyAppend (hy.comp hb) (polyAfterFrame.comp polyAfterFrame)))
  have hle := (polyPair hid hadv).comp polyLengthLe
  have hif : IsPolyTime (fun s => if (advance q body s).length ≤ s.length then
      advance q body s else s) := by
    simpa only [Function.comp_def, decide_eq_true_eq] using polyIte hle hadv hid
  exact polyIte ((polyFirstFrame.comp polyFirstFrame).comp polyIsEmpty) hid hif

private theorem step_tape {q : Polynomial ℕ} {body : Bits → Bits}
    (hb : ∀ y, (body y).length ≤ q.eval y.length) (x acc : Bits) (i : ℕ) :
    step q body (tape q (arg x (i + 1)) acc) =
      tape q (arg x i) (body (arg x i) ++ acc) := by
  have hlen : (arg x i).length + 1 ≤ (arg x (i + 1)).length := by
    simp only [arg, List.length_append, length_delimit, List.length_replicate]
    omega
  have hres := Nat.mul_le_mul hlen (TM2Composition.eval_mono q
    (show (arg x i).length ≤ (arg x (i + 1)).length by omega))
  have hbound : (tape q (arg x i) (body (arg x i) ++ acc)).length ≤
      (tape q (arg x (i + 1)) acc).length := by
    simp only [tape, List.length_append, length_delimit, List.length_replicate,
      Polynomial.eval_mul, Polynomial.eval_X]
    rw [Nat.add_mul, one_mul] at hres
    have := hb (arg x i)
    omega
  have ha : advance q body (tape q (arg x (i + 1)) acc) =
      tape q (arg x i) (body (arg x i) ++ acc) := by
    simp only [advance, tape, arg, firstFrame_delimit, afterFrame_delimit,
      List.replicate_succ, List.tail_cons]
  rw [step, ha, ite_eq_left hbound]
  simp [tape, arg, List.replicate_succ]

private theorem run_tape {q : Polynomial ℕ} {body : Bits → Bits}
    (hb : ∀ y, (body y).length ≤ q.eval y.length) (x : Bits) (i fuel : ℕ) (hi : i ≤ fuel)
    (acc : Bits) :
    (step q body)^[fuel] (tape q (arg x i) acc) =
      tape q (arg x 0) (((List.range i).flatMap fun j => body (arg x j)) ++ acc) := by
  induction i generalizing fuel acc with
  | zero =>
    have hfix : step q body (tape q (arg x 0) acc) = tape q (arg x 0) acc := by
      simp [step, tape, arg]
    simpa using Function.iterate_fixed hfix fuel
  | succ i ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [Function.iterate_succ_apply, step_tape hb, ih f (by omega)]
      simp [List.range_succ, List.flatMap_append, List.append_assoc]

public theorem polyRange {n : Bits → ℕ} (hn : Unary n) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun y => f (afterFrame y) (firstFrame y).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) := by
  let body := fun y => f (afterFrame y) (firstFrame y).length
  obtain ⟨q, hq⟩ := hf.length_bound
  let init := fun x => tape q (arg x (n x)) []
  have hy : IsPolyTime (fun x => arg x (n x)) :=
    polyPack hn (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst)
  have hinit : IsPolyTime init :=
    polyPack hy (polyPack (hy.comp (polySize (Polynomial.X * q))) (polyConst []))
  have hloop := (polyStep q hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split_ifs <;> omega)
  convert (hinit.comp hloop).comp (polyAfterFrame.comp polyAfterFrame) using 2 with x
  have hlen : n x ≤ (bitEncode (init x)).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [init, tape, arg, List.length_append, length_delimit, List.length_replicate]
    omega
  change _ = afterFrame (afterFrame ((step q body)^[(bitEncode (init x)).length + 1]
    (tape q (arg x (n x)) [])))
  rw [run_tape hq x _ _ hlen]
  simp [tape, arg]

end

public theorem Unary.length {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary fun x => (f x).length := by
  let st := fun (_ : Unit) (_ : Bool) => ((), [true])
  have he (y : Bits) : scan st (fun _ => []) () y = List.replicate y.length true := by
    induction y with
    | nil => rfl
    | cons b y ih => simp [scan, st, List.replicate_succ, ih]
  unfold Unary
  simpa only [Function.comp_def, he] using hf.comp (polyScan st (fun _ => []) ())

public theorem Unary.const (a : ℕ) : Unary fun _ => a := polyConst _

public theorem Unary.lift {a : Bits → ℕ} (ha : Unary a) : Unary fun x => a (afterFrame x) :=
  polyAfterFrame.comp ha

public theorem Unary.add {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x + b x := by
  unfold Unary
  simp only [List.replicate_add]
  exact polyAppend ha hb

public theorem Unary.mul {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x * b x := by
  unfold Unary
  convert polyRange ha (f := fun x _ => List.replicate (b x) true) hb.lift using 2 with x
  change List.replicate (a x * b x) true = _
  induction a x with
  | zero => simp
  | succ i ih =>
    simp [List.range_succ, List.flatMap_append, Nat.succ_mul, List.replicate_add, ih]

-- The public CLIQUE converter serializes the unary target size in binary, including for
-- the graph on zero vertices. Its third field is exactly the payload needed here.
public theorem Unary.binary {a : Bits → ℕ} (ha : Unary a) :
    IsPolyTime (fun x => bitEncode (a x)) := by
  have harg : IsPolyTime (fun x => encodeKG (a x) 0 []) := polyAppend ha (polyConst [false, false])
  convert (harg.comp isPolyTime_cliqueToDensest).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame) using 2 with x
  simp only [Function.comp_apply, cliqueToDensest, decodeKG_encodeKG, show pairs 0 = [] from rfl]
  change _ = firstFrame (afterFrame (afterFrame (delimit (bitEncode (0 : ℕ)) ++
    (delimit (bitEncode (edgesOfBits 0 [])) ++
      (delimit (bitEncode (a x)) ++ bitEncode ((a x).choose 2))))))
  simp

public theorem Unary.le {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime (fun x => decide (a x ≤ b x)) := by
  simpa only [Function.comp_def, List.length_replicate] using (polyPair hb ha).comp polyLengthLe

public theorem Unary.ne {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime (fun x => decide (a x ≠ b x)) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat, ne_eq, decide_not]
    using polyNotB (polyNatEq ha.binary hb.binary)

private def samePair (c e : Bits) : Bool :=
  decide (Computability.decodeNat (firstFrame c) = Computability.decodeNat (firstFrame e)) &&
  decide (Computability.decodeNat (afterFrame c) = Computability.decodeNat (afterFrame e))

public theorem polyMem {u v : Bits → ℕ} {es : Bits → Edges} (hu : Unary u) (hv : Unary v)
    (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => decide ((u x, v x) ∈ es x) := by
  have hp : IsPolyTime fun s => samePair (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine (· && ·)
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  convert polyAnyF hp (polyPack hu.binary hv.binary) he using 2 with x
  rw [anyF_decode (bitDecode_bitEncode (es x)) (Q := fun e => decide ((u x, v x) = e)) ?_]
  · apply Bool.eq_iff_iff.mpr
    simp
  · rintro y ⟨i, j⟩ hy
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hy
    change some (Computability.decodeNat (firstFrame y)) = some i at h₁
    change some (Computability.decodeNat (afterFrame y)) = some j at h₂
    apply Bool.eq_iff_iff.mpr
    simp [samePair, Option.some.inj h₁, Option.some.inj h₂, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat, Prod.mk.injEq]

-- Turn the first unary number into a frame and leave the suffix alone.
@[expose] public def headerStep (q b : Bool) : Bool × Bits :=
  (q && b, if q && b then [true, true] else [b])

@[expose] public def header : Bits → Bits := scan headerStep (fun _ => []) true

public theorem header_unary (k : ℕ) (xs : Bits) :
    header (List.replicate k true ++ false :: xs) = delimit (List.replicate k true) ++ xs := by
  have h (ys : Bits) : scan headerStep (fun _ => []) false ys = ys := by
    induction ys with
    | nil => rfl
    | cons b ys ih => simp [scan, headerStep, ih]
  unfold header
  induction k with
  | zero => simp [scan, headerStep, h, delimit]
  | succ k ih => simp [List.replicate_succ, scan, headerStep, ih, delimit]

@[expose] public def sourceEdges (x : Bits) : Edges :=
  match decodeKG x with
  | some (_, n, bits) => if bits.length = (pairs n).length then edgesOfBits n bits else []
  | none => []

public theorem polySourceEdges : IsPolyTime fun x => bitEncode (sourceEdges x) := by
  convert isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame) using 2 with x
  simp only [Function.comp_apply, sourceEdges, cliqueToDensest]
  cases decodeKG x with
  | none => rfl
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    by_cases h : bits.length = (pairs n).length
    · simp only [h, ↓reduceIte]
      change _ = firstFrame (afterFrame (delimit (bitEncode n) ++
        (delimit (bitEncode (edgesOfBits n bits)) ++ bitEncode (k, k.choose 2))))
      simp
    · simp only [h, ↓reduceIte]
      rfl

public theorem mem_edgesOfBits {n u v : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (huv : u < v) :
    (u, v) ∈ edgesOfBits n bits ↔ adjBits n bits u v = true := by
  let l := (pairs n).zip bits
  have hd : (l.map Prod.fst).Nodup := by
    rw [show l.map Prod.fst = pairs n from List.map_fst_zip hb.ge]
    exact pairs_nodup n
  have hlookup : (l.lookup (u, v)).getD false = true ↔ ((u, v), true) ∈ l := by
    constructor
    · intro h
      have hh : l.lookup (u, v) = some true := by simpa [Option.getD_eq_iff] using h
      obtain ⟨l₁, l₂, hl, _⟩ := List.lookup_eq_some_iff.mp hh
      rw [hl]
      simp
    · intro h
      rw [KGVerify.lookup_of_mem hd h]
      rfl
  rw [adjBits, min_eq_left huv.le, max_eq_right huv.le, hlookup]
  rw [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b⟩, h, he⟩
    cases b with
    | false => cases he
    | true => exact (show p = (u, v) from Option.some.inj he) ▸ h
  · intro h
    exact ⟨((u, v), true), h, rfl⟩

end Cslib.Complexity.Karp.UnaryGraph
