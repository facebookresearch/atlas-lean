/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreeAllocationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS belongs to NP

A certificate for an instance with `n` players and `m` goods gives the allocation and, for each
player, the values that witness envy-freeness:

* one owner frame per good, `n` bits with one `true` bit, at the position of the player who gets
  the good;
* for each player `p`, the value `u_p` of `p`'s own bundle, followed by one slack per player `q`,
  `u_p - v_p(A_q)`, where `v_p(A_q)` is `p`'s value for the bundle `A_q` of `q`.

Its length is at most `20 (|x| + 1)³` for an instance `x`.

The verifier reads the instance and the certificate as raw bit strings, without decoding them
first. The SUBSET-SUM certificate check `Cslib.Complexity.Karp.SSVerify.ssCheck` does all the
arithmetic: given a list of numbers, a target and a mask, it checks that the selected numbers sum
to the target. The `q`-th bits of the owner frames form the mask of the bundle `A_q`. The
verifier checks that every owner frame has one `true` bit and that there are `m` owner frames
(`ssCheck` on `m` ones). It then scans the players one at a time (`IsPolyTime.iterate` of a
polynomial-time step on a raw state). For player `p` it checks with `ssCheck` that the row has
`m` utilities, that the utilities selected by the mask of `A_p` sum to `u_p`, and, in an inner scan
over the slacks, that for each `q` the utilities selected by the mask of `A_q` and the `q`-th slack
sum to `u_p`, so that `v_p(A_q) ≤ u_p = v_p(A_p)`; after the inner scan no owner frame may have a
`true` bit left, so every bundle was checked. Last, no owner frame may have a `true` bit at
position `n` or later, so every good goes to a player. Since `ssCheck` reads canonical binary
numbers, the utilities and the certificate's values are normalized first, frame by frame.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyLengthLe)
open Computability (decodeNat encodeNat)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)
open Cslib.Complexity.FramedCNF (normalizeNat)

/-! ### Polynomial-time maps on raw bit strings -/

-- The identity map is polynomial-time.
public theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyPairOf {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

-- The bit-string encoding of an appended bit string.
public theorem bitEncode_bits_append (x y : List Bool) :
    bitEncode (x ++ y) = bitEncode x ++ bitEncode y := by
  change (((x ++ y).map bitEncode).map delimit).flatten =
    ((x.map bitEncode).map delimit).flatten ++ ((y.map bitEncode).map delimit).flatten
  simp

private theorem length_bitEncode_bits (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  change (((x.map bitEncode).map delimit).flatten).length = _
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons] at ih ⊢
    change 2 * 1 + 1 + _ = _
    omega

-- Framing the first part of a pair of bit strings and appending the second is polynomial-time.
public theorem polyToRaw : IsPolyTime (fun q : List Bool × List Bool => delimit q.1 ++ q.2) := by
  have hc : IsPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, y⟩
    change field true true (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
    rw [field_delimit, bitEncode_bits_append]
    simp
  exact polyDelimit.map_fst.comp hc

private def gateStep : Option Bool → Bool → Option Bool × List Bool
  | none, c => (some c, [])
  | some g, c => (some g, if g then [c] else [])

/-- The tail of `b :: l` when `b` is true, and the empty string otherwise. -/
private def gate : List Bool → List Bool := scan gateStep (fun _ => []) none

private theorem gate_cons (b : Bool) (l : List Bool) : gate (b :: l) = if b then l else [] := by
  have keep : ∀ (g : Bool) (l : List Bool),
      scan gateStep (fun _ => []) (some g) l = if g then l else [] := by
    intro g l
    induction l with
    | nil => cases g <;> rfl
    | cons c l ih => cases g <;> simp_all [scan, gateStep]
  simp [gate, scan, gateStep, keep]

private theorem polyIte {p : List Bool → Bool} {f : List Bool → List Bool}
    (hp : IsPolyTime p) (hf : IsPolyTime f) :
    IsPolyTime (fun s => if p s then f s else []) := by
  convert (polyAppend (hp.comp isPolyTime_singleton) hf).comp
    (polyScan gateStep (fun _ => []) none) using 1
  funext s
  exact (gate_cons (p s) (f s)).symm

-- The conjunction of two polynomial-time tests is polynomial-time.
public theorem polyAnd {p q : List Bool → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s && q s) :=
  IsPolyTime.combine Bool.and hp hq

private theorem polyNot {p : List Bool → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => !p s) :=
  IsPolyTime.combine (fun a _ => !a) hp hp

private theorem polyIf {p : List Bool → Bool} {f g : List Bool → List Bool}
    (hp : IsPolyTime p) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => if p s then f s else g s) := by
  convert polyAppend (polyIte hp hf) (polyIte (polyNot hp) hg) using 1
  funext s
  cases p s <;> simp

-- A scan that emits nothing before its end computes a left fold.
public theorem scan_silent {Q : Type} (step : Q → Bool → Q) (fin : Q → List Bool) :
    ∀ (q : Q) (s : List Bool), scan (fun q b => (step q b, [])) fin q s = fin (s.foldl step q)
  | _, [] => rfl
  | q, b :: s => by simp [scan, scan_silent step fin (step q b) s]

-- A Boolean left fold with finitely many states is polynomial-time.
public theorem polyFold {Q : Type} [Finite Q] (step : Q → Bool → Q) (q₀ : Q) (out : Q → Bool) :
    IsPolyTime (fun s : List Bool => out (s.foldl step q₀)) := by
  apply polyDecode
  have h : scan (fun q b => (step q b, [])) (fun q => [out q]) q₀ =
      fun s => bitEncode (out (s.foldl step q₀)) := funext (scan_silent step _ q₀)
  exact h ▸ polyScan _ _ _

private def nonemptyStep (_ _ : Bool) : Bool := true

private theorem polyIsEmpty : IsPolyTime (fun s : List Bool => s.isEmpty) := by
  have h : ∀ (q : Bool) (s : List Bool), s.foldl nonemptyStep q = (q || !s.isEmpty) := by
    intro q s
    induction s generalizing q with
    | nil => simp
    | cons b s ih => simp [ih, nonemptyStep]
  convert polyFold nonemptyStep false (fun q => !q) using 1
  funext s
  simp [h]

/-! ### Guarded steps -/

-- Apply `f` when `go` holds and `f` lengthens its input by at most two bits; otherwise keep the
-- input. Every guarded step meets the length condition of `IsPolyTime.iterate`.
public def guard (go : List Bool → Bool) (f : List Bool → List Bool) (s : List Bool) :
    List Bool :=
  if go s && decide ((f s).length ≤ (s ++ [false, false]).length) then f s else s

-- A guarded step of polynomial-time maps is polynomial-time.
public theorem polyGuard {go : List Bool → Bool} {f : List Bool → List Bool}
    (hgo : IsPolyTime go) (hf : IsPolyTime f) : IsPolyTime (guard go f) :=
  polyIf (polyAnd hgo ((polyPairOf (polyAppend polyId (polyConst [false, false])) hf).comp
    polyLengthLe)) hf polyId

-- A guarded step lengthens its input by at most two bits.
public theorem length_guard (go : List Bool → Bool) (f : List Bool → List Bool)
    (s : List Bool) : (guard go f s).length ≤ s.length + 2 := by
  unfold guard
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h
    simpa using h.2
  · omega

-- A guarded step whose test holds and whose map is short applies the map.
public theorem guard_of {go : List Bool → Bool} {f : List Bool → List Bool} {s : List Bool}
    (hgo : go s = true) (hf : (f s).length ≤ s.length + 2) : guard go f s = f s := by
  simp [guard, hgo, hf]

-- A guarded step whose test fails keeps its input.
public theorem guard_not {go : List Bool → Bool} {f : List Bool → List Bool} {s : List Bool}
    (hgo : go s = false) : guard go f s = s := by
  simp [guard, hgo]

/-! ### Frames and fields -/

-- The raw frames of a list of payloads.
public def frames (ps : List (List Bool)) : List Bool := (ps.map delimit).flatten

-- No payloads give no frames.
@[simp] public theorem frames_nil : frames [] = [] := by
  simp [frames]

-- The frames of a payload followed by more payloads.
@[simp] public theorem frames_cons (p : List Bool) (ps : List (List Bool)) :
    frames (p :: ps) = delimit p ++ frames ps := by
  simp [frames]

-- Unfolding `frames`.
public theorem frames_eq (ps : List (List Bool)) : frames ps = (ps.map delimit).flatten := by
  simp [frames]

-- A layout of framed fields followed by a raw last field.
public def lay : List (List Bool) → List Bool → List Bool
  | [], t => t
  | f :: fs, t => delimit f ++ lay fs t

-- Unfolding `lay` on no framed fields.
public theorem lay_nil (t : List Bool) : lay [] t = t := by
  simp [lay]

-- Unfolding `lay` on a first framed field.
public theorem lay_cons (f : List Bool) (fs : List (List Bool)) (t : List Bool) :
    lay (f :: fs) t = delimit f ++ lay fs t := by
  simp [lay]

-- `cut` is the field scan `field` of `PolynomialEncoding.StreamScan` with its definition in reach:
-- the loops below also use its value on the empty string and its length on any string.
public def splitStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

-- The payload of the first frame (`left`), the suffix after it (`right`), or both.
public def cut (left right : Bool) : List Bool → List Bool :=
  scan (splitStep left right) (fun _ => []) (some false)

-- The first-frame splitter is polynomial-time.
public theorem polyCut (left right : Bool) : IsPolyTime (cut left right) := polyScan _ _ _

-- The first-frame splitter on a framed payload followed by a suffix.
public theorem cut_delimit (left right : Bool) (p r : List Bool) :
    cut left right (delimit p ++ r) = (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (splitStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, splitStep]
  induction p with
  | nil => simpa [cut, delimit, scan, splitStep] using tail
  | cons b p ih =>
    cases left <;> simp_all [cut, delimit, scan, splitStep]

-- The first-frame splitter on the empty string.
public theorem cut_nil (left right : Bool) : cut left right [] = [] := by
  simp [cut, scan]

-- The payload of the first frame.
public theorem cut_fst (p r : List Bool) : cut true false (delimit p ++ r) = p := by
  simp [cut_delimit]

-- The suffix after the first frame.
public theorem cut_snd (p r : List Bool) : cut false true (delimit p ++ r) = r := by
  simp [cut_delimit]

-- The first-frame splitter never lengthens its input.
public theorem length_cut_le (left right : Bool) (s : List Bool) :
    (cut left right s).length ≤ s.length := by
  have h : ∀ (q : Option Bool) (s : List Bool),
      (scan (splitStep left right) (fun _ => []) q s).length ≤ s.length := by
    intro q s
    induction s generalizing q with
    | nil => simp [scan]
    | cons b s ih =>
      have := ih (splitStep left right q b).1
      have hb : (splitStep left right q b).2.length ≤ 1 := by
        rcases q with _ | _ | _ <;> cases left <;> cases right <;> simp [splitStep]
      simp only [scan, List.length_append, List.length_cons]
      omega
  exact h _ s

-- The suffix of a raw string after its first `k` frames.
public def suf : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => suf k (cut false true s)

-- The payload of the frame after the first `k` frames.
public def fld (k : ℕ) (s : List Bool) : List Bool := cut true false (suf k s)

-- Unfolding `suf` at zero frames.
public theorem suf_zero (s : List Bool) : suf 0 s = s := by
  simp [suf]

-- Unfolding `suf` at one more frame.
public theorem suf_succ (k : ℕ) (s : List Bool) : suf (k + 1) s = suf k (cut false true s) := by
  simp [suf]

-- Unfolding `fld`.
public theorem fld_eq (k : ℕ) (s : List Bool) : fld k s = cut true false (suf k s) := by
  simp [fld]

-- The suffix after the first `k` frames is polynomial-time.
public theorem polySuf (k : ℕ) : IsPolyTime (suf k) := by
  induction k with
  | zero => exact polyId
  | succ k ih => exact (polyCut false true).comp ih

-- The payload of the frame after the first `k` frames is polynomial-time.
public theorem polyFld (k : ℕ) : IsPolyTime (fld k) :=
  (polySuf k).comp (polyCut true false)

private theorem delimit_ne_nil (p : List Bool) : delimit p ≠ [] := by
  cases p <;> simp [delimit]

private theorem delimit_eq (p : List Bool) :
    delimit p = p.flatMap (fun b => [true, b]) ++ [false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

-- The frames of payloads of at most `B` bits.
public theorem length_frames_le (ps : List (List Bool)) (B : ℕ)
    (h : ∀ p ∈ ps, p.length ≤ B) : (frames ps).length ≤ ps.length * (2 * B + 1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have := ih fun q hq => h q (by simp [hq])
    simp only [frames_cons, List.length_append, length_delimit, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem length_frames_tail (ps : List (List Bool)) :
    (frames (ps.map List.tail)).length ≤ (frames ps).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, frames_cons, List.length_append, length_delimit,
      List.length_tail]
    omega

/-! ### Finite-state scans over frames -/

/-- The scan state: inside a frame after its first payload bit, and whether a continuation
marker was just read. -/
private def fbStep : Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (false, false), true => ((false, true), [])
  | (false, false), false => ((false, false), [false])
  | (false, true), b => ((true, false), [b])
  | (true, false), true => ((true, true), [])
  | (true, false), false => ((false, false), [])
  | (true, true), _ => ((true, false), [])

/-- The first payload bit of each frame, `false` for an empty frame. -/
private def firstBits : List Bool → List Bool := scan fbStep (fun _ => []) (false, false)

private theorem firstBits_frames (ps : List (List Bool)) :
    firstBits (frames ps) = ps.map (·.headD false) := by
  have rest : ∀ (q r : List Bool), scan fbStep (fun _ => []) (true, false)
      (q.flatMap (fun b => [true, b]) ++ false :: r) =
      scan fbStep (fun _ => []) (false, false) r := by
    intro q r
    induction q with
    | nil => simp [scan, fbStep]
    | cons b q ih => simpa [scan, fbStep] using ih
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold firstBits at ih ⊢
    cases p with
    | nil => simpa [delimit, scan, fbStep] using ih
    | cons b q =>
      have h := rest q (frames ps)
      rw [frames_cons, delimit_eq]
      simp [scan, fbStep, h, ih]

private def shStep : Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (false, false), true => ((false, true), [])
  | (false, false), false => ((false, false), [false])
  | (false, true), _ => ((true, false), [])
  | (true, false), true => ((true, true), [])
  | (true, false), false => ((false, false), [false])
  | (true, true), b => ((true, false), [true, b])

/-- Drop the first payload bit of each frame. -/
private def shift : List Bool → List Bool := scan shStep (fun _ => []) (false, false)

private theorem shift_frames (ps : List (List Bool)) :
    shift (frames ps) = frames (ps.map List.tail) := by
  have rest : ∀ (q r : List Bool), scan shStep (fun _ => []) (true, false)
      (q.flatMap (fun b => [true, b]) ++ false :: r) =
      delimit q ++ scan shStep (fun _ => []) (false, false) r := by
    intro q r
    induction q with
    | nil => simp [scan, shStep, delimit]
    | cons b q ih => simpa [scan, shStep, delimit] using ih
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold shift at ih ⊢
    cases p with
    | nil => simpa [delimit, scan, shStep] using ih
    | cons b q =>
      have h := rest q (frames ps)
      rw [frames_cons, delimit_eq]
      simp [scan, shStep, h, ih]

/-- `noTrue`: no payload bit is `true`. The state records whether a payload bit is due. -/
private def ntStep : Bool × Bool → Bool → Bool × Bool
  | (false, ok), c => (c, ok)
  | (true, ok), b => (false, ok && !b)

private def noTrue (s : List Bool) : Bool := (s.foldl ntStep (false, true)).2

private theorem noTrue_frames (ps : List (List Bool)) :
    noTrue (frames ps) = ps.all fun p => p.all (!·) := by
  have one : ∀ (p : List Bool) (ok : Bool),
      (delimit p).foldl ntStep (false, ok) = (false, ok && p.all (!·)) := by
    intro p
    induction p with
    | nil => intro ok; simp [delimit, ntStep]
    | cons b p ih => intro ok; simp [delimit, ntStep, ih, Bool.and_assoc]
  have all : ∀ (ok : Bool), (frames ps).foldl ntStep (false, ok) =
      (false, ok && ps.all fun p => p.all (!·)) := by
    induction ps with
    | nil => simp
    | cons p ps ih => intro ok; simp [List.foldl_append, one, ih, Bool.and_assoc]
  simp [noTrue, all]

/-- `oneHot`: every frame has exactly one `true` payload bit. The state records whether a
payload bit is due, the number of `true` bits of the frame so far (`none`, one, or more), and
whether every earlier frame had exactly one. -/
private def bump : Option Bool → Bool → Option Bool
  | c, false => c
  | none, true => some false
  | some _, true => some true

private def ohStep : Bool × Option Bool × Bool → Bool → Bool × Option Bool × Bool
  | (false, c, ok), true => (true, c, ok)
  | (false, c, ok), false => (false, none, ok && c == some false)
  | (true, c, ok), b => (false, bump c b, ok)

private def oneHot (s : List Bool) : Bool := (s.foldl ohStep (false, none, true)).2.2

/-- The number of `true` bits, capped at two. -/
private def capOf : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ + 2 => some true

private theorem bump_capOf (k : ℕ) (b : Bool) :
    bump (capOf k) b = capOf (k + if b then 1 else 0) := by
  rcases k with _ | _ | k <;> cases b <;> rfl

private theorem count_cons_true (b : Bool) (p : List Bool) :
    (b :: p).count true = (if b then 1 else 0) + p.count true := by
  cases b <;> simp [Nat.add_comm]

private theorem oneHot_frames (ps : List (List Bool)) :
    oneHot (frames ps) = ps.all fun p => p.count true == 1 := by
  have one : ∀ (p : List Bool) (k : ℕ) (ok : Bool),
      (delimit p).foldl ohStep (false, capOf k, ok) =
        (false, none, ok && capOf (k + p.count true) == some false) := by
    intro p
    induction p with
    | nil => intro k ok; simp [delimit, ohStep]
    | cons b p ih =>
      intro k ok
      simp only [delimit, List.foldl_cons, ohStep, bump_capOf, ih, count_cons_true,
        Nat.add_assoc]
  have hcap : ∀ n, (capOf n == some false) = (n == 1) := by
    intro n
    rcases n with _ | _ | n <;> rfl
  have all : ∀ (ok : Bool), (frames ps).foldl ohStep (false, none, ok) =
      (false, none, ok && ps.all fun p => p.count true == 1) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      intro ok
      have h1 : (delimit p).foldl ohStep (false, none, ok) =
          (false, none, ok && capOf (0 + p.count true) == some false) := one p 0 ok
      rw [Nat.zero_add, hcap] at h1
      rw [frames_cons, List.foldl_append, h1, ih]
      simp [Bool.and_assoc]
  simp [oneHot, all]

private theorem polyFirstBits : IsPolyTime firstBits := polyScan _ _ _

private theorem polyShift : IsPolyTime shift := polyScan _ _ _

private theorem polyNoTrue : IsPolyTime noTrue := polyFold ntStep (false, true) Prod.snd

private theorem polyOneHot : IsPolyTime oneHot :=
  polyFold ohStep (false, none, true) (fun q => q.2.2)

/-! ### Lists of numbers and the SUBSET-SUM verifier -/

private theorem drop_headD (l : List Bool) (k : ℕ) : (l.drop k).headD false = l.getD k false := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => cases k <;> simp

/-- Normalize every framed binary payload of a raw list. -/
private def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun l => if l = some false then [true, true, false] else [false])

private theorem polyNormList : IsPolyTime normList := polyBlocks _ _ _

private theorem normList_frames (ps : List (List Bool)) :
    normList (frames ps) = frames (ps.map normalizeNat) := by
  induction ps with
  | nil => simp [normList]
  | cons p ps ih =>
    unfold normList at ih ⊢
    rw [frames_cons, blocks_frame, ih, List.map_cons, frames_cons, List.nil_append]
    congr 1
    unfold normalizeNat
    split <;> simp_all [delimit_eq]

private theorem bitEncode_natList (as : List ℕ) :
    bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
  change ((as.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

/-- The normalized raw row is the encoding of the decoded row. -/
private theorem normList_eq (ns : List (List Bool)) :
    normList (frames ns) = bitEncode (ns.map decodeNat) := by
  rw [normList_frames, Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  simp [frames, List.map_map, Function.comp_def]

-- The SUBSET-SUM encoding as a framed target followed by the encoded numbers.
public theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [bitEncode_natList]
  rfl

/-- The SUBSET-SUM verifier on the target block `mT` and one `1` per frame of the raw list `L`,
all selected: `L` has as many frames as the number in `mT`. -/
private def cntOK (mT L : List Bool) : Bool :=
  ssCheck (mT ++ marks [true, true, false] L) (marks [true] L)

private theorem polyCntOK {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => cntOK (a s) (b s)) :=
  (polyPairOf (polyAppend ha (hb.comp (polyBlocks _ _ _))) (hb.comp (polyBlocks _ _ _))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem cntOK_frames (m : ℕ) (ps : List (List Bool)) :
    cntOK (delimit (encodeNat m)) (frames ps) = decide (ps.length = m) := by
  have h₁ : ∀ k : ℕ, (List.replicate k [true, true, false]).flatten =
      bitEncode (List.replicate k (1 : ℕ)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]
      rfl
  have h₂ : ∀ k : ℕ, (List.replicate k [true]).flatten = List.replicate k true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]; rfl
  have hp : ∀ k : ℕ, pick (List.replicate k 1) (List.replicate k true) = List.replicate k 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, pick, ih]
  unfold cntOK
  rw [frames, marks_frames, marks_frames, h₁, h₂, ← encodeSS_eq]
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, hp]
  simp

/-- The own check of a player: the SUBSET-SUM verifier on the target `uR`, the normalized row and
the mask `T`. -/
private theorem own_frames (uR : List Bool) (ns : List (List Bool)) (T : List Bool) :
    ssCheck (delimit (normalizeNat uR) ++ normList (frames ns)) T =
      decide ((pick (ns.map decodeNat) T).sum = decodeNat uR) := by
  rw [normList_eq, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ← encodeSS_eq,
    Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp

private theorem pick_append : ∀ (l₁ l₂ : List ℕ) (w₁ w₂ : List Bool), w₁.length = l₁.length →
    pick (l₁ ++ l₂) (w₁ ++ w₂) = pick l₁ w₁ ++ pick l₂ w₂
  | [], _, [], _, _ => rfl
  | a :: l₁, l₂, c :: w₁, w₂, h => by
    simp only [List.cons_append, pick, List.headD_cons, List.tail_cons]
    rw [pick_append l₁ l₂ w₁ w₂ (by simpa using h)]
    cases c <;> simp
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- The check of one bundle: the SUBSET-SUM verifier on the target `tgt`, the normalized row
`rowN` followed by the slack `dR`, and the mask `T` followed by `true`. -/
private def qOK (tgt rowN dR T : List Bool) : Bool :=
  ssCheck (tgt ++ (rowN ++ delimit (normalizeNat dR))) (T ++ [true])

private theorem polyQOK {a b c d : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime (fun s => qOK (a s) (b s) (c s) (d s)) :=
  (polyPairOf (polyAppend ha (polyAppend hb
    ((hc.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
      polyDelimit))) (polyAppend hd (polyConst [true]))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem qOK_frames (uR dR : List Bool) (ns : List (List Bool)) (T : List Bool)
    (hT : T.length = ns.length) :
    qOK (delimit (normalizeNat uR)) (normList (frames ns)) dR T =
      decide ((pick (ns.map decodeNat) T).sum + decodeNat dR = decodeNat uR) := by
  have he : delimit (normalizeNat uR) ++ (normList (frames ns) ++ delimit (normalizeNat dR)) =
      encodeSS (ns.map decodeNat ++ [decodeNat dR]) (decodeNat uR) := by
    rw [encodeSS_eq, normList_eq, bitEncode_natList, bitEncode_natList, List.flatMap_append,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    simp
  unfold qOK
  rw [he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    pick_append _ _ _ _ (by simpa using hT)]
  simp [pick]

/-! ### The inner loop: one player against every bundle -/

-- A layout of four framed fields and a last field is polynomial-time.
public theorem polyLay4 {a b c d t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) (ht : IsPolyTime t) :
    IsPolyTime (fun s => lay [a s, b s, c s, d s] (t s)) :=
  polyAppend (ha.comp polyDelimit) <| polyAppend (hb.comp polyDelimit) <|
    polyAppend (hc.comp polyDelimit) <| polyAppend (hd.comp polyDelimit) ht

-- The fields of a layout of four framed fields and a last field.
public theorem lay4 (a b c d t : List Bool) :
    fld 0 (lay [a, b, c, d] t) = a ∧ fld 1 (lay [a, b, c, d] t) = b ∧
      fld 2 (lay [a, b, c, d] t) = c ∧ fld 3 (lay [a, b, c, d] t) = d ∧
      suf 4 (lay [a, b, c, d] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

-- The length of a layout of four framed fields and a last field.
public theorem length_lay4 (a b c d t : List Bool) :
    (lay [a, b, c, d] t).length =
      2 * a.length + 2 * b.length + 2 * c.length + 2 * d.length + 4 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

/-- One step of the inner loop on `lay [F, Oc, D, rowN] tgt`: check the first slack of `D` with
the first bits of `Oc` as the mask, log a failure, drop the slack and shift `Oc`. -/
private def innerRaw (s : List Bool) : List Bool :=
  lay [fld 0 s ++ (if qOK (suf 4 s) (fld 3 s) (cut true false (fld 2 s)) (firstBits (fld 1 s))
      then [] else [true]), shift (fld 1 s), cut false true (fld 2 s), fld 3 s] (suf 4 s)

private def innerStep : List Bool → List Bool := guard (fun s => !(fld 2 s).isEmpty) innerRaw

private theorem polyInnerStep : IsPolyTime innerStep := by
  have hq := polyQOK (polySuf 4) (polyFld 3) ((polyFld 2).comp (polyCut true false))
    ((polyFld 1).comp polyFirstBits)
  exact polyGuard ((polyFld 2).comp (polyNot polyIsEmpty))
    (polyLay4 (polyAppend (polyFld 0) (polyIf hq (polyConst []) (polyConst [true])))
      ((polyFld 1).comp polyShift) ((polyFld 2).comp (polyCut false true)) (polyFld 3)
      (polySuf 4))

private def innerIter (t : List Bool) : List Bool := innerStep^[(bitEncode t).length + 1] t

private theorem polyInnerIter : IsPolyTime innerIter :=
  IsPolyTime.iterate polyInnerStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun s => !(fld 2 s).isEmpty) innerRaw s
    unfold innerStep
    omega

/-- The failure log of the inner loop on the owner frames `os` and the slacks `ds`. -/
private def innerFails (tgt rowN : List Bool) : List (List Bool) → List (List Bool) → List Bool
  | _, [] => []
  | os, d :: ds => (if qOK tgt rowN d (os.map (·.headD false)) then [] else [true]) ++
      innerFails tgt rowN (os.map List.tail) ds

private theorem innerStep_cons (tgt rowN F d : List Bool) (os ds : List (List Bool)) :
    innerStep (lay [F, frames os, frames (d :: ds), rowN] tgt) =
      lay [F ++ (if qOK tgt rowN d (os.map (·.headD false)) then [] else [true]),
        frames (os.map List.tail), frames ds, rowN] tgt := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := lay4 F (frames os) (frames (d :: ds)) rowN tgt
  have hraw : innerRaw (lay [F, frames os, frames (d :: ds), rowN] tgt) =
      lay [F ++ (if qOK tgt rowN d (os.map (·.headD false)) then [] else [true]),
        frames (os.map List.tail), frames ds, rowN] tgt := by
    rw [innerRaw, h0, h1, h2, h3, h4]
    simp only [frames_cons, cut_fst, cut_snd, firstBits_frames, shift_frames]
  unfold innerStep
  rw [guard_of (by rw [h2]; simp [delimit_ne_nil]), hraw]
  rw [hraw, length_lay4, length_lay4]
  have := length_frames_tail os
  simp only [frames_cons, List.length_append, length_delimit]
  split <;> simp <;> omega

private theorem innerStep_nil (tgt rowN F Oc : List Bool) :
    innerStep (lay [F, Oc, [], rowN] tgt) = lay [F, Oc, [], rowN] tgt := by
  obtain ⟨-, -, h2, -, -⟩ := lay4 F Oc [] rowN tgt
  exact guard_not (by simp [h2])

private theorem inner_iterate (tgt rowN : List Bool) : ∀ (ds os : List (List Bool))
    (F : List Bool) (N : ℕ), ds.length ≤ N →
    innerStep^[N] (lay [F, frames os, frames ds, rowN] tgt) =
      lay [F ++ innerFails tgt rowN os ds, frames (os.map (List.drop ds.length)), [], rowN] tgt
  | [], os, F, N, _ => by
    have hd : (List.drop 0 : List Bool → List Bool) = id := funext fun l => List.drop_zero
    simpa [innerFails, hd] using Function.iterate_fixed (innerStep_nil tgt rowN F (frames os)) N
  | d :: ds, os, F, N, h => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Function.iterate_succ_apply, innerStep_cons,
      inner_iterate tgt rowN ds _ _ N (by simpa using h)]
    simp [innerFails, List.append_assoc, List.map_map, Function.comp_def, List.drop_tail]

/-- The inner loop passes: every bundle check passed and no owner frame has a `true` bit left. -/
private def innerOK (O D rowN tgt : List Bool) : Bool :=
  (fld 0 (innerIter (lay [[], O, D, rowN] tgt))).isEmpty &&
    noTrue (fld 1 (innerIter (lay [[], O, D, rowN] tgt)))

private theorem polyInnerOK {a b c d : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime (fun s => innerOK (a s) (b s) (c s) (d s)) := by
  have ht := (polyLay4 (polyConst []) ha hb hc hd).comp polyInnerIter
  exact polyAnd ((ht.comp (polyFld 0)).comp polyIsEmpty) ((ht.comp (polyFld 1)).comp polyNoTrue)

private theorem innerOK_frames (os ds : List (List Bool)) (rowN tgt : List Bool) :
    innerOK (frames os) (frames ds) rowN tgt =
      ((innerFails tgt rowN os ds).isEmpty && os.all fun o => (o.drop ds.length).all (!·)) := by
  have hN : ds.length ≤ (bitEncode (lay [[], frames os, frames ds, rowN] tgt)).length + 1 := by
    rw [length_bitEncode_bits, length_lay4]
    have := length_le_length_flatten_delimit ds
    unfold frames
    omega
  unfold innerOK innerIter
  rw [inner_iterate tgt rowN ds os [] _ hN]
  obtain ⟨h0, h1, -, -, -⟩ := lay4 (innerFails tgt rowN os ds)
    (frames (os.map (List.drop ds.length))) [] rowN tgt
  simp [h0, h1, noTrue_frames, Function.comp_def]

private theorem ite_nil_iff (c : Bool) :
    (if c then ([] : List Bool) else [true]) = [] ↔ c = true := by
  cases c <;> simp

private theorem innerFails_eq_nil (tgt rowN : List Bool) : ∀ (ds os : List (List Bool)),
    innerFails tgt rowN os ds = [] ↔
      ∀ k (hk : k < ds.length), qOK tgt rowN ds[k] (os.map (·.getD k false)) = true
  | [], _ => by simp [innerFails]
  | d :: ds, os => by
    have hm : ∀ k, (os.map List.tail).map (·.getD k false) = os.map (·.getD (k + 1) false) := by
      intro k
      simp [Function.comp_def]
    have h0 : os.map (·.headD false) = os.map (·.getD 0 false) := by
      congr 1
      funext l
      cases l <;> rfl
    simp only [innerFails, List.append_eq_nil_iff, innerFails_eq_nil tgt rowN ds, hm, h0,
      ite_nil_iff]
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases k with _ | k
      · exact h₁
      · exact h₂ k (by simpa using hk)
    · intro h
      exact ⟨h 0 (by simp), fun k hk => h (k + 1) (by simpa using hk)⟩

/-! ### The outer loop: one player per step -/

private theorem polyLay5 {a b c d e t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) (he : IsPolyTime e)
    (ht : IsPolyTime t) : IsPolyTime (fun s => lay [a s, b s, c s, d s, e s] (t s)) :=
  polyAppend (ha.comp polyDelimit) (polyLay4 hb hc hd he ht)

private theorem lay5 (a b c d e t : List Bool) :
    fld 0 (lay [a, b, c, d, e] t) = a ∧ fld 1 (lay [a, b, c, d, e] t) = b ∧
      fld 2 (lay [a, b, c, d, e] t) = c ∧ fld 3 (lay [a, b, c, d, e] t) = d ∧
      fld 4 (lay [a, b, c, d, e] t) = e ∧ suf 5 (lay [a, b, c, d, e] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

private theorem length_lay5 (a b c d e t : List Bool) :
    (lay [a, b, c, d, e] t).length = 2 * a.length + 2 * b.length + 2 * c.length +
      2 * d.length + 2 * e.length + 5 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

/-- The target block of a player's certificate block `P`: its first frame, normalized. -/
private def tgtOf (P : List Bool) : List Bool := delimit (normalizeNat (cut true false P))

private theorem polyTgtOf : IsPolyTime tgtOf :=
  ((polyCut true false).comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit

/-- The checks of one player on its raw row `r` and certificate block `P`: the row is a list of
numbers with as many entries as `mT` says, `P` is a target `u` followed by slacks, the own
bundle, selected by the first bits of `Osh`, is worth `u`, and the inner loop on the owner frames
`O` passes. -/
private def rowCore (mT O Osh r P : List Bool) : Bool :=
  (undelimitBlocks r).isSome && (undelimit P).isSome &&
    (undelimitBlocks (cut false true P)).isSome && cntOK mT r &&
    ssCheck (tgtOf P ++ normList r) (firstBits Osh) &&
    innerOK O (cut false true P) (normList r) (tgtOf P)

/-- The checks of one player whose certificate block is the first frame of `CB`. -/
private def rowOK (mT O Osh r CB : List Bool) : Bool :=
  !CB.isEmpty && rowCore mT O Osh r (cut true false CB)

private theorem polyRowOK {mT O Osh r CB : List Bool → List Bool} (hmT : IsPolyTime mT)
    (hO : IsPolyTime O) (hOsh : IsPolyTime Osh) (hr : IsPolyTime r) (hCB : IsPolyTime CB) :
    IsPolyTime (fun s => rowOK (mT s) (O s) (Osh s) (r s) (CB s)) := by
  have hP := hCB.comp (polyCut true false)
  have hD := hP.comp (polyCut false true)
  have hT := hP.comp polyTgtOf
  have hN := hr.comp polyNormList
  exact polyAnd (hCB.comp (polyNot polyIsEmpty)) <| polyAnd (polyAnd (polyAnd (polyAnd
    (polyAnd (hr.comp polyUndelimitBlocksIsSome) (hP.comp polyUndelimitIsSome))
    (hD.comp polyUndelimitBlocksIsSome)) (polyCntOK hmT hr))
    ((polyPairOf (polyAppend hT hN) (hOsh.comp polyFirstBits)).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck)) (polyInnerOK hO hD hN hT)

/-- One step of the outer loop on `lay [mT, F, O, Osh, RR] CB`: check the first row of `RR` with
the first block of `CB`, log a failure, drop both, and shift `Osh`. -/
private def outerRaw (s : List Bool) : List Bool :=
  lay [fld 0 s, fld 1 s ++ (if rowOK (fld 0 s) (fld 2 s) (fld 3 s) (cut true false (fld 4 s))
      (suf 5 s) then [] else [true]), fld 2 s, shift (fld 3 s), cut false true (fld 4 s)]
    (cut false true (suf 5 s))

private def outerStep : List Bool → List Bool := guard (fun s => !(fld 4 s).isEmpty) outerRaw

private theorem polyOuterStep : IsPolyTime outerStep := by
  have hq := polyRowOK (polyFld 0) (polyFld 2) (polyFld 3) ((polyFld 4).comp (polyCut true false))
    (polySuf 5)
  exact polyGuard ((polyFld 4).comp (polyNot polyIsEmpty))
    (polyLay5 (polyFld 0) (polyAppend (polyFld 1) (polyIf hq (polyConst []) (polyConst [true])))
      (polyFld 2) ((polyFld 3).comp polyShift) ((polyFld 4).comp (polyCut false true))
      ((polySuf 5).comp (polyCut false true)))

private def outerIter (t : List Bool) : List Bool := outerStep^[(bitEncode t).length + 1] t

private theorem polyOuterIter : IsPolyTime outerIter :=
  IsPolyTime.iterate polyOuterStep 6 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard (fun s => !(fld 4 s).isEmpty) outerRaw s
    unfold outerStep
    omega

/-- The failure log of the outer loop on the raw rows `rs`, the shifted owner frames `os` and the
raw certificate blocks `CB`. -/
private def outerFails (mT O : List Bool) :
    List (List Bool) → List (List Bool) → List Bool → List Bool
  | [], _, _ => []
  | r :: rs, os, CB => (if rowOK mT O (frames os) r CB then [] else [true]) ++
      outerFails mT O rs (os.map List.tail) (cut false true CB)

private theorem outerStep_cons (mT F O r CB : List Bool) (os rs : List (List Bool)) :
    outerStep (lay [mT, F, O, frames os, frames (r :: rs)] CB) =
      lay [mT, F ++ (if rowOK mT O (frames os) r CB then [] else [true]), O,
        frames (os.map List.tail), frames rs] (cut false true CB) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := lay5 mT F O (frames os) (frames (r :: rs)) CB
  have hraw : outerRaw (lay [mT, F, O, frames os, frames (r :: rs)] CB) =
      lay [mT, F ++ (if rowOK mT O (frames os) r CB then [] else [true]), O,
        frames (os.map List.tail), frames rs] (cut false true CB) := by
    rw [outerRaw, h0, h1, h2, h3, h4, h5]
    simp only [frames_cons, cut_fst, cut_snd, shift_frames]
  unfold outerStep
  rw [guard_of (by rw [h4]; simp [delimit_ne_nil]), hraw]
  rw [hraw, length_lay5, length_lay5]
  have := length_frames_tail os
  have := length_cut_le false true CB
  simp only [frames_cons, List.length_append, length_delimit]
  split <;> simp <;> omega

private theorem outerStep_nil (mT F O Osh CB : List Bool) :
    outerStep (lay [mT, F, O, Osh, []] CB) = lay [mT, F, O, Osh, []] CB := by
  obtain ⟨-, -, -, -, h4, -⟩ := lay5 mT F O Osh [] CB
  exact guard_not (by simp [h4])

private theorem outer_iterate (mT O : List Bool) : ∀ (rs os : List (List Bool))
    (F CB : List Bool) (N : ℕ), rs.length ≤ N →
    outerStep^[N] (lay [mT, F, O, frames os, frames rs] CB) =
      lay [mT, F ++ outerFails mT O rs os CB, O, frames (os.map (List.drop rs.length)), []]
        (suf rs.length CB)
  | [], os, F, CB, N, _ => by
    have hd : (List.drop 0 : List Bool → List Bool) = id := funext fun l => List.drop_zero
    simpa [outerFails, hd, suf] using
      Function.iterate_fixed (outerStep_nil mT F O (frames os) CB) N
  | r :: rs, os, F, CB, N, h => by
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Function.iterate_succ_apply, outerStep_cons,
      outer_iterate mT O rs _ _ _ N (by simpa using h)]
    simp [outerFails, List.append_assoc, List.map_map, Function.comp_def, List.drop_tail, suf]

private theorem outerFails_eq_nil (mT O : List Bool) : ∀ (rs os : List (List Bool))
    (CB : List Bool), outerFails mT O rs os CB = [] ↔
      ∀ p (hp : p < rs.length), rowOK mT O (frames (os.map (List.drop p))) rs[p] (suf p CB) = true
  | [], _, _ => by simp [outerFails]
  | r :: rs, os, CB => by
    have hm : ∀ p, (os.map List.tail).map (List.drop p) = os.map (List.drop (p + 1)) := by
      intro p
      simp [Function.comp_def, List.drop_tail]
    have h0 : os.map (List.drop 0) = os := by
      rw [show (List.drop 0 : List Bool → List Bool) = id from funext fun l => List.drop_zero,
        List.map_id]
    simp only [outerFails, List.append_eq_nil_iff, outerFails_eq_nil mT O rs, hm, ite_nil_iff]
    constructor
    · rintro ⟨h₁, h₂⟩ p hp
      rcases p with _ | p
      · rw [h0]
        exact h₁
      · exact h₂ p (by simpa using hp)
    · intro h
      refine ⟨?_, fun p hp => h (p + 1) (by simpa using hp)⟩
      have := h 0 (by simp)
      rwa [h0] at this

/-! ### The verifier -/

/-- The raw instance of the verifier's input `delimit x ++ w`. -/
private def xOf (t : List Bool) : List Bool := cut true false t

/-- The raw rows of the instance. -/
private def rrOf (t : List Bool) : List Bool := cut false true (xOf t)

/-- The owner frames: the first frame of the certificate. -/
private def oOf (t : List Bool) : List Bool := cut true false (cut false true t)

/-- The certificate blocks: the rest of the certificate. -/
private def cbOf (t : List Bool) : List Bool := cut false true (cut false true t)

/-- The target block of the number of goods. -/
private def mtOf (t : List Bool) : List Bool := delimit (normalizeNat (cut true false (xOf t)))

/-- The state after the outer loop. -/
private def finOf (t : List Bool) : List Bool :=
  outerIter (lay [mtOf t, [], oOf t, oOf t, rrOf t] (cbOf t))

/-- The verifier on `delimit x ++ w`. -/
private def checkT (t : List Bool) : Bool :=
  (undelimit (xOf t)).isSome && (undelimitBlocks (rrOf t)).isSome &&
    (undelimitBlocks (oOf t)).isSome && oneHot (oOf t) && cntOK (mtOf t) (oOf t) &&
    (fld 1 (finOf t)).isEmpty && noTrue (fld 3 (finOf t))

private theorem polyCheckT : IsPolyTime checkT := by
  have hx : IsPolyTime xOf := polyCut true false
  have hrr : IsPolyTime rrOf := hx.comp (polyCut false true)
  have ho : IsPolyTime oOf := (polyCut false true).comp (polyCut true false)
  have hcb : IsPolyTime cbOf := (polyCut false true).comp (polyCut false true)
  have hmt : IsPolyTime mtOf := ((hx.comp (polyCut true false)).comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit
  have hlay : IsPolyTime (fun t => lay [mtOf t, [], oOf t, oOf t, rrOf t] (cbOf t)) :=
    polyLay5 hmt (polyConst []) ho ho hrr hcb
  have hfin : IsPolyTime finOf := hlay.comp polyOuterIter
  have h1 : IsPolyTime ((fun x => (undelimit x).isSome) ∘ xOf) := hx.comp polyUndelimitIsSome
  have h2 : IsPolyTime ((fun x => (undelimitBlocks x).isSome) ∘ rrOf) :=
    hrr.comp polyUndelimitBlocksIsSome
  have h3 : IsPolyTime ((fun x => (undelimitBlocks x).isSome) ∘ oOf) :=
    ho.comp polyUndelimitBlocksIsSome
  have h4 : IsPolyTime (oneHot ∘ oOf) := ho.comp polyOneHot
  have h5 : IsPolyTime (fun t => cntOK (mtOf t) (oOf t)) := polyCntOK hmt ho
  have h6 : IsPolyTime ((fun x : List Bool => x.isEmpty) ∘ fld 1 ∘ finOf) :=
    (hfin.comp (polyFld 1)).comp polyIsEmpty
  have h7 : IsPolyTime (noTrue ∘ fld 3 ∘ finOf) := (hfin.comp (polyFld 3)).comp polyNoTrue
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd h1 h2) h3) h4) h5) h6) h7

/-! ### Owner frames and bundles -/

private theorem getD_of_count {o : List Bool} (h : o.count true = 1) (q : ℕ) :
    o.getD q false = decide (q = o.idxOf true) := by
  induction o generalizing q with
  | nil => simp at h
  | cons b o ih =>
    rw [count_cons_true] at h
    cases b with
    | true =>
      have h0 : true ∉ o := by
        rw [← List.count_pos_iff]
        simp at h
        omega
      rcases q with _ | q
      · simp
      · rw [List.getD_cons_succ, List.getD_eq_getElem?_getD]
        cases hq : o[q]? with
        | none => simp
        | some c =>
          have := List.mem_of_getElem? hq
          cases c
          · simp
          · exact absurd this h0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      have hidx : (false :: o).idxOf true = o.idxOf true + 1 := by simp
      rcases q with _ | q
      · rw [hidx]
        simp
      · rw [List.getD_cons_succ, ih h q, hidx]
        simp

private theorem idxOf_lt {o : List Bool} {K : ℕ} (h : o.count true = 1)
    (hK : (o.drop K).all (!·) = true) : o.idxOf true < K := by
  by_contra hc
  have hmem : true ∈ o := List.count_pos_iff.mp (by omega)
  have hl := List.idxOf_lt_length_of_mem hmem
  have hget := List.getElem_idxOf hl
  have hd : o[o.idxOf true] ∈ o.drop K := by
    rw [List.mem_drop_iff_getElem]
    exact ⟨o.idxOf true - K, by omega, by congr 1; omega⟩
  rw [List.all_eq_true] at hK
  have := hK _ hd
  rw [hget] at this
  simp at this

/-- The masks of the bundles, from owner frames with one `true` bit each. -/
private theorem masks_eq {os : List (List Bool)} (hc : ∀ o ∈ os, o.count true = 1) (q : ℕ) :
    os.map (·.getD q false) = List.ofFn fun g : Fin os.length => decide (os[g].idxOf true = q) := by
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext g
  rw [getD_of_count (hc _ (List.getElem_mem _))]
  simp [eq_comm]

private theorem ofFn_mask {os : List (List Bool)} (hc : ∀ o ∈ os, o.count true = 1) {n : ℕ}
    (A : Fin os.length → Fin n) (hA : ∀ g, (A g : ℕ) = os[g].idxOf true) (q : Fin n) :
    (List.ofFn fun g => decide (A g = q)) = os.map (·.getD q false) := by
  rw [masks_eq hc]
  congr 1
  funext g
  simp [Fin.ext_iff, hA]

private theorem pick_all_false : ∀ (vals : List ℕ) (w : List Bool), (∀ b ∈ w, b = false) →
    pick vals w = []
  | [], _, _ => rfl
  | a :: vals, w, h => by
    have hw : w.headD false = false := by
      cases w with
      | nil => rfl
      | cons b w => simpa using h b (by simp)
    simp only [pick, hw, Bool.false_eq_true, ↓reduceIte]
    exact pick_all_false vals w.tail fun b hb => h b (List.mem_of_mem_tail hb)

/-- The sum selected by a mask `List.ofFn f` is the sum over the positions where `f` holds. -/
private theorem sum_pick_ofFn : ∀ {m : ℕ} (vals : List ℕ), vals.length = m → ∀ f : Fin m → Bool,
    (pick vals (List.ofFn f)).sum = ∑ g ∈ Finset.univ.filter (fun g => f g = true), vals.getD g 0
  | 0, vals, h, f => by
    rw [List.length_eq_zero_iff.mp h]
    simp [pick]
  | m + 1, a :: vals, h, f => by
    rw [List.ofFn_succ, Finset.sum_filter, Fin.sum_univ_succ, ← Finset.sum_filter]
    have ih := sum_pick_ofFn vals (by simpa using h) (fun i => f i.succ)
    cases hf : f 0 <;> simp [pick, ih]

/-- The utility of a bundle for a player, as the sum selected by the bundle's mask. -/
private theorem bundleUtility_eq {i : EnvyFreeAllocationInstance}
    (A : Fin i.1 → Fin i.2.length) (p q : Fin i.2.length) (hl : (i.2.get p).length = i.1) :
    bundleUtility i A p q = (pick (i.2.get p) (List.ofFn fun g => decide (A g = q))).sum := by
  rw [sum_pick_ofFn _ hl]
  simp [bundleUtility, utility]

/-! ### Decoding -/

private theorem decode_nat (p : List Bool) : bitDecode (α := ℕ) p = some (decodeNat p) := rfl

-- Decoding a pair: split off the first frame, then decode both parts.
public theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

-- Decoding a framed first part followed by a second part.
public theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  rw [decode_pair, undelimit_delimit]
  simp [ha, hb]

/-- The decoded row of a raw row. -/
private def rowOf (r : List Bool) : List ℕ := ((undelimitBlocks r).getD []).map decodeNat

private theorem rowOf_frames (ns : List (List Bool)) : rowOf (frames ns) = ns.map decodeNat := by
  simp [rowOf, frames, undelimitBlocks_flatten_delimit]

private theorem decode_rows : ∀ rs : List (List Bool), (∀ r ∈ rs, ∃ ns, r = frames ns) →
    rs.mapM (bitDecode (α := List ℕ)) = some (rs.map rowOf)
  | [], _ => rfl
  | r :: rs, h => by
    obtain ⟨ns, rfl⟩ := h r (by simp)
    have hr : bitDecode (α := List ℕ) (frames ns) = some (rowOf (frames ns)) := by
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, rowOf_frames, frames,
        undelimitBlocks_flatten_delimit]
      rfl
    simp [List.mapM_cons, hr, decode_rows rs fun r' hr' => h r' (by simp [hr'])]

private theorem decode_inst (mR : List Bool) (rs : List (List Bool))
    (h : ∀ r ∈ rs, ∃ ns, r = frames ns) :
    bitDecode (α := EnvyFreeAllocationInstance) (delimit mR ++ frames rs) =
      some (decodeNat mR, rs.map rowOf) := by
  have hl : bitDecode (α := List (List ℕ)) (frames rs) = some (rs.map rowOf) := by
    change (undelimitBlocks (frames rs)).bind (List.mapM bitDecode) = _
    rw [frames, undelimitBlocks_flatten_delimit, Option.bind_some]
    exact decode_rows rs h
  exact decode_pair_delimit (decode_nat mR) hl

/-! ### Soundness -/

/-- What the checks of one player give on decoded data: the row has `m` numbers, its own bundle
is worth some `u`, the first `K` bundles are worth at most `u`, and every owner is below `K`. -/
private theorem rowCore_sound {m p : ℕ} {os : List (List Bool)} {r P : List Bool}
    (hos : os.length = m)
    (h : rowCore (delimit (encodeNat m)) (frames os) (frames (os.map (List.drop p))) r P = true) :
    ∃ ns : List (List Bool), r = frames ns ∧ ns.length = m ∧ ∃ u K : ℕ,
      (pick (ns.map decodeNat) (os.map (·.getD p false))).sum = u ∧
      (∀ k < K, (pick (ns.map decodeNat) (os.map (·.getD k false))).sum ≤ u) ∧
      ∀ o ∈ os, (o.drop K).all (!·) = true := by
  simp only [rowCore, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨ns, hns⟩, ⟨⟨uR, D⟩, hP⟩⟩, ⟨ds, hds⟩⟩, hcnt⟩, hown⟩, hinner⟩ := h
  have hr : r = frames ns := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hns
  have hP' := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hP
  subst hr hP'
  rw [cut_snd] at hds hinner
  have hD : D = frames ds := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hds
  subst hD
  have ht : tgtOf (delimit uR ++ frames ds) = delimit (normalizeNat uR) := by
    simp [tgtOf, cut_fst]
  rw [cntOK_frames, decide_eq_true_eq] at hcnt
  rw [ht, firstBits_frames, own_frames, decide_eq_true_eq, List.map_map] at hown
  rw [ht, innerOK_frames, Bool.and_eq_true, List.isEmpty_iff, innerFails_eq_nil,
    List.all_eq_true] at hinner
  refine ⟨ns, rfl, hcnt, decodeNat uR, ds.length, ?_, fun k hk => ?_, hinner.2⟩
  · rw [← hown]
    simp only [Function.comp_def, drop_headD]
  · have hq := hinner.1 k hk
    rw [qOK_frames _ _ _ _ (by simp [hos, hcnt]), decide_eq_true_eq] at hq
    omega

private theorem checkT_sound {x w : List Bool} (h : checkT (delimit x ++ w) = true) :
    envyFreeAllocationDec x = true := by
  simp only [checkT, xOf, rrOf, oOf, cbOf, mtOf, finOf, cut_fst, cut_snd, Bool.and_eq_true,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨mR, RR⟩, hxu⟩, ⟨rs, hrs⟩⟩, ⟨os, hos⟩⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hxu
  subst hx
  simp only [cut_fst, cut_snd] at h5 h6 h7 hrs
  have hRR : RR = frames rs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hrs
  have hO : cut true false w = frames os :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hos
  subst hRR
  rw [hO] at h4 h5 h6 h7
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at h5 h6 h7
  generalize hm : decodeNat mR = m at h5 h6 h7
  rw [oneHot_frames, List.all_eq_true] at h4
  have hc : ∀ o ∈ os, o.count true = 1 := fun o ho => by simpa using h4 o ho
  rw [cntOK_frames, decide_eq_true_eq] at h5
  have hN : rs.length ≤
      (bitEncode (lay [delimit (encodeNat m), [], frames os, frames os, frames rs]
        (cut false true w))).length + 1 := by
    rw [length_bitEncode_bits, length_lay5]
    have := length_le_length_flatten_delimit rs
    unfold frames
    omega
  rw [outerIter, outer_iterate _ _ rs os [] _ _ hN] at h6 h7
  obtain ⟨-, h1, -, h3, -, -⟩ := lay5 (delimit (encodeNat m))
    ([] ++ outerFails (delimit (encodeNat m)) (frames os) rs os (cut false true w)) (frames os)
    (frames (os.map (List.drop rs.length))) [] (suf rs.length (cut false true w))
  rw [h1, List.nil_append, List.isEmpty_iff, outerFails_eq_nil] at h6
  rw [h3, noTrue_frames, List.all_eq_true] at h7
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h7
  have hrow : ∀ p (hp : p < rs.length), ∃ ns : List (List Bool), rs[p] = frames ns ∧
      ns.length = m ∧ ∃ u K : ℕ,
        (pick (ns.map decodeNat) (os.map (·.getD p false))).sum = u ∧
        (∀ k < K, (pick (ns.map decodeNat) (os.map (·.getD k false))).sum ≤ u) ∧
        ∀ o ∈ os, (o.drop K).all (!·) = true := by
    intro p hp
    have := h6 p hp
    simp only [rowOK, Bool.and_eq_true] at this
    exact rowCore_sound h5 this.2
  have hdec : ∀ r ∈ rs, ∃ ns, r = frames ns := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨ns, hns, -⟩ := hrow p hp
    exact ⟨ns, hns⟩
  unfold envyFreeAllocationDec
  rw [decode_inst mR rs hdec, hm]
  simp only [decide_eq_true_eq]
  subst h5
  have hlen : (rs.map rowOf).length = rs.length := List.length_map _
  have hA : ∀ g : Fin os.length, os[g].idxOf true < (rs.map rowOf).length := fun g => by
    rw [hlen]
    exact idxOf_lt (hc _ (List.getElem_mem _)) (h7 _ (List.getElem_mem _))
  refine ⟨fun row hmem => ?_, ⟨fun g => ⟨os[g].idxOf true, hA g⟩, fun p q => ?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨ns, hns, hl, -⟩ := hrow p hp
    simp [hns, rowOf_frames, hl]
  · have hp : (p : ℕ) < rs.length := hlen ▸ p.isLt
    obtain ⟨ns, hns, hl, u, K, hown, hK, hlt⟩ := hrow p hp
    have hget : (rs.map rowOf).get p = ns.map decodeNat := by
      simp [hns, rowOf_frames]
    have hl' : ((os.length, rs.map rowOf).2.get p).length = (os.length, rs.map rowOf).1 := by
      change ((rs.map rowOf).get p).length = os.length
      rw [hget, List.length_map, hl]
    rw [bundleUtility_eq _ _ _ hl', bundleUtility_eq _ _ _ hl',
      ofFn_mask hc (fun g => ⟨os[g].idxOf true, hA g⟩) (fun _ => rfl),
      ofFn_mask hc (fun g => ⟨os[g].idxOf true, hA g⟩) (fun _ => rfl)]
    simp only [hget, hown]
    by_cases hq : (q : ℕ) < K
    · exact hK q hq
    · rw [pick_all_false]
      · simp
      · intro b hb
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
        rw [getD_of_count (hc o ho)]
        have := idxOf_lt (hc o ho) (hlt o ho)
        simp only [decide_eq_false_iff_not]
        omega

/-! ### Completeness -/

-- Every successful list decoding comes from a list of frames.
public theorem decode_list_some {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ ps : List (List Bool), x = frames ps ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  obtain ⟨ps, hps, -⟩ := Option.bind_eq_some_iff.mp h
  have hx : x = frames ps := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  refine ⟨ps, hx, ?_⟩
  subst hx
  clear hps
  induction ps generalizing as with
  | nil =>
    change some [] = some as at h
    cases h
    exact List.Forall₂.nil
  | cons p ps ih =>
    rw [frames_cons, Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at h
    obtain ⟨a, ha, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as', has, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact List.Forall₂.cons ha (ih has)

private theorem exists_raw {x : List Bool} {i : EnvyFreeAllocationInstance}
    (h : bitDecode x = some i) :
    ∃ (mR : List Bool) (rns : List (List (List Bool))),
      x = delimit mR ++ frames (rns.map frames) ∧
        i = (decodeNat mR, rns.map (·.map decodeNat)) := by
  obtain ⟨m, rows⟩ := i
  obtain ⟨mR, RR, rfl, hm, hRR⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨rs, rfl, hall⟩ := decode_list_some hRR
  have key : ∀ (rs : List (List Bool)) (rows : List (List ℕ)),
      List.Forall₂ (fun r row => bitDecode (α := List ℕ) r = some row) rs rows →
        ∃ rns : List (List (List Bool)), rs = rns.map frames ∧
          rows = rns.map (·.map decodeNat) := by
    intro rs rows hf
    induction hf with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons r row rs rows hr _ ih =>
      obtain ⟨rns, rfl, rfl⟩ := ih
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hr
      obtain ⟨ns, hns, rfl⟩ := Option.map_eq_some_iff.mp hr
      have hr' : r = frames ns := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hns
      exact ⟨ns :: rns, by rw [hr']; rfl, rfl⟩
  obtain ⟨rns, rfl, rfl⟩ := key rs rows hall
  have hm' : m = decodeNat mR := Option.some.inj (hm.symm.trans (decode_nat mR))
  exact ⟨mR, rns, rfl, by rw [hm']⟩

private theorem onehot_getD {n : ℕ} (a : Fin n) (q : ℕ) :
    (List.ofFn fun q' : Fin n => decide (a = q')).getD q false = decide ((a : ℕ) = q) := by
  by_cases hq : q < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_ofFn]
    simp [Fin.ext_iff]
  · rw [List.getD_eq_default _ _ (by simpa using hq)]
    have := a.isLt
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    omega

private theorem onehot_count {n : ℕ} (a : Fin n) :
    (List.ofFn fun q' : Fin n => decide (a = q')).count true = 1 := by
  rw [List.count_ofFn]
  simp [Finset.filter_eq]

-- The suffix of a list of frames after its first `p` frames.
public theorem suf_frames : ∀ (p : ℕ) (bs : List (List Bool)),
    suf p (frames bs) = frames (bs.drop p)
  | 0, _ => rfl
  | p + 1, [] => by simpa [suf, cut_nil] using suf_frames p []
  | p + 1, b :: bs => by simp [suf, cut_snd, suf_frames p bs]

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem size_sum_le : ∀ as : List ℕ, as.sum.size ≤ (bitEncode as).length
  | [] => by simp
  | a :: as => by
    have := size_sum_le as
    have h := size_add_le a as.sum
    change (a + as.sum).size ≤ (delimit (bitEncode a) ++ bitEncode as).length
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_nat,
      BinaryNatEncoding.length_encodeNat]
    omega

/-- A player's checks pass on a certificate block with the own bundle's value `u` and slacks
`ds` that close every bundle check. -/
private theorem rowCore_complete {m p : ℕ} {os : List (List Bool)} (hos : os.length = m)
    (ns : List (List Bool)) (hns : ns.length = m) (u : ℕ) (ds : List ℕ)
    (hown : (pick (ns.map decodeNat) (os.map (·.getD p false))).sum = u)
    (hin : ∀ k (hk : k < ds.length),
      (pick (ns.map decodeNat) (os.map (·.getD k false))).sum + ds[k] = u)
    (hlast : ∀ o ∈ os, (o.drop ds.length).all (!·) = true) :
    rowCore (delimit (encodeNat m)) (frames os) (frames (os.map (List.drop p))) (frames ns)
      (delimit (encodeNat u) ++ frames (ds.map encodeNat)) = true := by
  have ht : tgtOf (delimit (encodeNat u) ++ frames (ds.map encodeNat)) =
      delimit (normalizeNat (encodeNat u)) := by
    simp [tgtOf, cut_fst]
  simp only [rowCore, Bool.and_eq_true, cut_snd, ht]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [frames, undelimitBlocks_flatten_delimit]
    rfl
  · simp [undelimit_delimit]
  · rw [frames, undelimitBlocks_flatten_delimit]
    rfl
  · rw [cntOK_frames]
    simp [hns]
  · rw [firstBits_frames, own_frames, Computability.decode_encodeNat, decide_eq_true_eq, ← hown]
    simp only [List.map_map, Function.comp_def, drop_headD]
  · rw [innerOK_frames, Bool.and_eq_true, List.isEmpty_iff, innerFails_eq_nil]
    refine ⟨fun k hk => ?_, by simpa [List.all_eq_true] using hlast⟩
    rw [qOK_frames _ _ _ _ (by simp [hos, hns]), List.getElem_map,
      Computability.decode_encodeNat, Computability.decode_encodeNat, decide_eq_true_eq]
    exact hin k (by simpa using hk)

-- A payload is no longer than the frames of a list that contains it.
public theorem length_le_frames {r : List Bool} {rs : List (List Bool)} (h : r ∈ rs) :
    r.length ≤ (frames rs).length := by
  induction rs with
  | nil => simp at h
  | cons r' rs ih =>
    rw [frames_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

private theorem checkT_complete_core (mR : List Bool) (rns : List (List (List Bool)))
    (i : EnvyFreeAllocationInstance) (hi : i = (decodeNat mR, rns.map (·.map decodeNat)))
    (hwf : WellFormed i) (A : Fin i.1 → Fin i.2.length)
    (hA : ∀ p q, bundleUtility i A p q ≤ bundleUtility i A p p) :
    ∃ w : List Bool, w.length ≤ 20 * ((delimit mR ++ frames (rns.map frames)).length + 1) ^ 3 ∧
      checkT (delimit (delimit mR ++ frames (rns.map frames)) ++ w) = true := by
  -- The certificate: one-hot owner frames, then for each player its own bundle's value and the
  -- slacks of all bundles.
  have hm : i.1 = decodeNat mR := by rw [hi]
  have hn : i.2.length = rns.length := by rw [hi]; simp
  have hget : ∀ (p : ℕ) (hp : p < i.2.length),
      i.2[p] = (rns[p]'(by rw [← hn]; exact hp)).map decodeNat := by
    intro p hp
    subst hi
    simp
  let os : List (List Bool) :=
    List.ofFn fun g : Fin i.1 => List.ofFn fun q : Fin i.2.length => decide (A g = q)
  let u : Fin i.2.length → ℕ := fun p => bundleUtility i A p p
  let ds : Fin i.2.length → List ℕ := fun p =>
    List.ofFn fun q : Fin i.2.length => u p - bundleUtility i A p q
  let blk : Fin i.2.length → List Bool := fun p =>
    delimit (encodeNat (u p)) ++ frames ((ds p).map encodeNat)
  let bs : List (List Bool) := List.ofFn blk
  have hos : os.length = i.1 := by simp [os]
  have hmask : ∀ q : ℕ, os.map (·.getD q false) = List.ofFn fun g => decide ((A g : ℕ) = q) := by
    intro q
    simp only [os, List.map_ofFn]
    congr 1
    funext g
    exact onehot_getD (A g) q
  have hbu : ∀ (p q : Fin i.2.length),
      bundleUtility i A p q = (pick (i.2.get p) (os.map (·.getD q false))).sum := by
    intro p q
    rw [bundleUtility_eq A p q (hwf _ (List.get_mem _ _)), hmask]
    congr 2
  set x := delimit mR ++ frames (rns.map frames) with hx
  have hRx : (frames (rns.map frames)).length ≤ x.length := by simp [hx]
  have hnx : i.2.length ≤ x.length := by
    have := length_le_length_flatten_delimit (rns.map frames)
    rw [hn]
    change (rns.map frames).length ≤ (frames (rns.map frames)).length at this
    simp only [List.length_map] at this
    omega
  have hmx : i.1 ≤ x.length := by
    rcases hrs : rns with _ | ⟨ns, rns'⟩
    · have h0 : i.2.length = 0 := by rw [hn, hrs]; rfl
      by_contra hc
      exact absurd (A ⟨0, by omega⟩).isLt (by omega)
    · have h0 : 0 < i.2.length := by rw [hn, hrs]; simp
      have hl := hwf _ (List.get_mem i.2 ⟨0, h0⟩)
      rw [List.get_eq_getElem, hget 0 h0] at hl
      have hmem : frames (rns[0]'(by rw [hrs]; simp)) ∈ rns.map frames :=
        List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
      have h1 := length_le_frames hmem
      have h2 := length_le_length_flatten_delimit (rns[0]'(by rw [hrs]; simp))
      change _ ≤ (frames _).length at h2
      simp only [List.length_map] at hl
      omega
  have hsize : ∀ p : Fin i.2.length, (u p).size ≤ 3 * x.length := by
    intro p
    have hp : (p : ℕ) < rns.length := hn ▸ p.isLt
    have hle : u p ≤ (i.2.get p).sum := by
      simp only [u, hbu]
      exact (Cslib.Complexity.Karp.SSVerify.pick_sublist _ _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have hdec : bitDecode (α := List ℕ) (frames rns[(p : ℕ)]) = some (i.2.get p) := by
      rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, frames,
        undelimitBlocks_flatten_delimit, List.get_eq_getElem, hget]
      rfl
    have h1 := Cslib.Complexity.PolynomialEncoding.decoded_list_nat_encode_length_le hdec
    have h2 := size_sum_le (i.2.get p)
    have h3 := length_le_frames (List.mem_map.mpr ⟨_, List.getElem_mem hp, rfl⟩ :
      frames rns[(p : ℕ)] ∈ rns.map frames)
    have h4 := Nat.size_le_size hle
    omega
  refine ⟨delimit (frames os) ++ frames bs, ?_, ?_⟩
  · have hO : (frames os).length ≤ os.length * (2 * i.2.length + 1) :=
      length_frames_le os _ fun o ho => by
        obtain ⟨g, rfl⟩ := List.mem_ofFn.mp ho
        simp
    have hB : ∀ b ∈ bs, b.length ≤ (i.2.length + 1) * (2 * (3 * x.length) + 1) := by
      intro b hb
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hb
      have hd : (frames ((ds p).map encodeNat)).length ≤
          ((ds p).map encodeNat).length * (2 * (3 * x.length) + 1) :=
        length_frames_le _ _ fun e he => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
          obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hd
          rw [BinaryNatEncoding.length_encodeNat]
          exact (Nat.size_le_size (Nat.sub_le _ _)).trans (hsize p)
      have he : (encodeNat (u p)).length ≤ 3 * x.length := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact hsize p
      simp only [blk, List.length_append, length_delimit, List.length_map, ds,
        List.length_ofFn] at hd ⊢
      nlinarith
    have hbs : (frames bs).length ≤
        bs.length * (2 * ((i.2.length + 1) * (2 * (3 * x.length) + 1)) + 1) :=
      length_frames_le bs _ hB
    simp only [bs, List.length_ofFn] at hbs
    rw [hos] at hO
    simp only [List.length_append, length_delimit]
    have hm2 : i.1 * (2 * i.2.length + 1) ≤ x.length * (2 * x.length + 1) :=
      Nat.mul_le_mul hmx (by omega)
    have hn2 : i.2.length * (2 * ((i.2.length + 1) * (2 * (3 * x.length) + 1)) + 1) ≤
        x.length * (2 * ((x.length + 1) * (2 * (3 * x.length) + 1)) + 1) :=
      Nat.mul_le_mul hnx (by nlinarith)
    nlinarith
  · have hN : (rns.map frames).length ≤ (bitEncode (lay [delimit (encodeNat (decodeNat mR)),
        [], frames os, frames os, frames (rns.map frames)] (frames bs))).length + 1 := by
      rw [length_bitEncode_bits, length_lay5]
      have : (rns.map frames).length ≤ (frames (rns.map frames)).length :=
        length_le_length_flatten_delimit _
      omega
    simp only [hx, checkT, xOf, rrOf, oOf, cbOf, mtOf, finOf, cut_fst, cut_snd, Bool.and_eq_true,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    rw [outerIter, outer_iterate _ _ (rns.map frames) os [] _ _ hN]
    obtain ⟨-, h1, -, h3, -, -⟩ := lay5 (delimit (encodeNat (decodeNat mR)))
      ([] ++ outerFails (delimit (encodeNat (decodeNat mR))) (frames os) (rns.map frames) os
        (frames bs)) (frames os) (frames (os.map (List.drop (rns.map frames).length))) []
      (suf (rns.map frames).length (frames bs))
    rw [h1, h3, List.nil_append]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [undelimit_delimit]
    · rw [frames, undelimitBlocks_flatten_delimit]
      rfl
    · rw [frames, undelimitBlocks_flatten_delimit]
      rfl
    · rw [oneHot_frames, List.all_eq_true]
      intro o ho
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp ho
      rw [onehot_count]
      rfl
    · rw [cntOK_frames, hos, hm]
      simp
    · rw [List.isEmpty_iff, outerFails_eq_nil]
      intro p hp
      have hp' : p < i.2.length := by simpa [hn] using hp
      have hbs : p < bs.length := by simp [bs, hp']
      rw [suf_frames, List.drop_eq_getElem_cons hbs, frames_cons, rowOK, cut_fst,
        List.getElem_map]
      have hb : bs[p] = blk ⟨p, hp'⟩ := by simp [bs]
      rw [hb, hm.symm]
      refine Bool.and_eq_true_iff.mpr ⟨by simp [delimit_ne_nil], ?_⟩
      have hns : (rns[p]'(by simpa using hp)).length = i.1 := by
        have := hwf _ (List.getElem_mem hp')
        rw [hget p hp', List.length_map] at this
        exact this
      apply rowCore_complete hos _ hns (u ⟨p, hp'⟩) (ds ⟨p, hp'⟩)
      · have h := hbu ⟨p, hp'⟩ ⟨p, hp'⟩
        simp only [List.get_eq_getElem, hget p hp'] at h
        exact h.symm
      · intro k hk
        have hk' : k < i.2.length := by simpa [ds] using hk
        have := hA ⟨p, hp'⟩ ⟨k, hk'⟩
        have h := hbu ⟨p, hp'⟩ ⟨k, hk'⟩
        simp only [List.get_eq_getElem, hget p hp'] at h
        rw [← h]
        simp only [ds, List.getElem_ofFn, u]
        omega
      · intro o ho
        obtain ⟨g, rfl⟩ := List.mem_ofFn.mp ho
        rw [List.drop_eq_nil_of_le (by simp [ds])]
        rfl
    · rw [noTrue_frames, List.all_eq_true]
      intro o ho
      obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp ho'
      rw [List.drop_eq_nil_of_le (by simp [hn])]
      rfl

private theorem checkT_complete {x : List Bool} (hx : envyFreeAllocationDec x = true) :
    ∃ w : List Bool, w.length ≤ 20 * (x.length + 1) ^ 3 ∧ checkT (delimit x ++ w) = true := by
  unfold envyFreeAllocationDec at hx
  cases hd : bitDecode (α := EnvyFreeAllocationInstance) x with
  | none => rw [hd] at hx; exact absurd hx (by simp)
  | some i =>
    rw [hd] at hx
    simp only [decide_eq_true_eq] at hx
    obtain ⟨hwf, A, hA⟩ := hx
    obtain ⟨mR, rns, rfl, hi⟩ := exists_raw hd
    exact checkT_complete_core mR rns i hi hwf A hA

/-! ### Membership in NP -/

private theorem polyVerifier :
    IsPolyTime (checkT ∘ fun q : List Bool × List Bool => delimit q.1 ++ q.2) :=
  polyToRaw.comp polyCheckT

/-- **ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem envyFreeAllocation_mem_NP :
    envyFreeAllocationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 3,
    checkT ∘ fun q : List Bool × List Bool => delimit q.1 ++ q.2, polyVerifier,
    fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => checkT_sound (x := x) (w := w) hw⟩⟩
  obtain ⟨w, hlen, hw⟩ := checkT_complete hx
  exact ⟨w, by simpa using hlen, hw⟩

end MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation
