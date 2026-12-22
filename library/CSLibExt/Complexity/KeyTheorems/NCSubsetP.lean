/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# NC is contained in P

`nc_subset_p` combines uniform generation with sequential evaluation of the gates.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.NCSubsetP

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

section Helpers

open BitstringEncoding Computability Turing
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyEncode polySize)

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  PHCollapse.polyDecode polyEncode

private def lookup (vs j : Bits) := (frameAt j vs).headD false

private theorem lookup_correct (vs j : Bits) :
    lookup (bitEncode vs) j = vs.getD (decodeNat j) false := by
  change (frameAt j (((vs.map fun b => [b]).map delimit).flatten)).headD false = _
  rw [frameAt, undelimitBlocks_flatten_delimit]
  generalize decodeNat j = i
  induction vs generalizing i with
  | nil => cases i <;> rfl
  | cons b vs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private def gate (x vs g : Bits) : Bool :=
  let k := decodeNat (firstFrame g)
  let r := afterFrame g
  if decide (k = 0) then allF lookup x r
  else if decide (k = 1) then allF (fun _ b => decide (decodeNat b = 1)) [] r
  else if decide (k = 2) then !allF lookup vs r
  else if decide (k = 3) then allF lookup vs r
  else anyF lookup vs r

private theorem polyGate {x v g : Bits → Bits} (hx : IsPolyTime x) (hv : IsPolyTime v)
    (hg : IsPolyTime g) : IsPolyTime (fun s => gate (x s) (v s) (g s)) := by
  have hk (n : ℕ) : IsPolyTime fun s => decide (decodeNat (firstFrame (g s)) = n) := by
    simpa [Function.comp_def] using polyNatEq (hg.comp polyFirstFrame) (polyConst (encodeNat n))
  have hr := hg.comp polyAfterFrame
  have hl : IsPolyTime fun s => lookup (firstFrame s) (afterFrame s) :=
    polyHead (polyFrameAt polyAfterFrame polyFirstFrame)
  have he : IsPolyTime fun s => decide (decodeNat (afterFrame s) = 1) := by
    simpa using polyNatEq polyAfterFrame (polyConst (encodeNat 1))
  exact polyIteB (hk 0) (polyAllF (P := lookup) hl hx hr)
    (polyIteB (hk 1) (polyAllF (P := fun _ b => decide (decodeNat b = 1)) he (polyConst []) hr)
      (polyIteB (hk 2) (polyNotB (polyAllF (P := lookup) hl hv hr))
        (polyIteB (hk 3) (polyAllF (P := lookup) hl hv hr) (polyAnyF (P := lookup) hl hv hr))))

private theorem nat_dec {b : Bits} {n : ℕ} (h : bitDecode b = some n) : decodeNat b = n :=
  Option.some.inj h

private theorem gate_correct {n : ℕ} (x vs g : Bits) (a : ACGate n)
    (hm : IsModFree [a]) (h : bitDecode g = some (acGateToPair a)) :
    gate (bitEncode x) (bitEncode vs) g =
      gateValue vs (fun i => x.getD i.val false) a := by
  have hk := nat_dec (decode_pair_fields h).1
  have hr := (decode_pair_fields h).2
  have ha (w : Bits) := allF_decode (P := lookup) (c := bitEncode w)
    (Q := fun i => w.getD i false) hr (fun b i hi => by rw [lookup_correct, nat_dec hi])
  have ho := anyF_decode (P := lookup) (c := bitEncode vs)
    (Q := fun i => vs.getD i false) hr (fun b i hi => by rw [lookup_correct, nat_dec hi])
  have hc := allF_decode (P := fun _ b => decide (decodeNat b = 1)) (c := [])
    (Q := fun i => decide (i = 1)) hr (fun b i hi => by rw [nat_dec hi])
  unfold gate
  simp only [hk, ha, ho, hc]
  cases a with
  | modGate m l => exact (show False from hm (.modGate m l) (by simp)).elim
  | const b => cases b <;> rfl
  | _ => simp [gateValue]

private theorem polyBound {f : Bits → Bits} (h : LogSpaceComputable f) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q) (p : Polynomial ℕ),
      ∀ x, M.Computes x (f x) ∧ M.RunsInTime x (p.eval x.length) := by
  obtain ⟨d, _, k, Q, hQ, M, hm⟩ := h
  obtain ⟨a, c, hb⟩ := Cslib.Turing.MultiTapeTM.exists_exponential_time_bound M
  open Polynomial in
    refine ⟨k, Q, hQ, M, (X + C 2) * C a * ((X + 1) ^ (c * d) * C (2 ^ (c * d))), ?_⟩
  intro x
  obtain ⟨hc, _, hs⟩ := hm x
  refine ⟨hc, (hb x _ hs ⟨hc.choose, hc.choose_spec.1⟩).mono ?_⟩
  simp only [Function.Embedding.coeFn_mk, id_eq, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  rw [Nat.mul_add, ← Nat.mul_assoc c, pow_add, Nat.mul_comm (c * d), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)) _))

-- Keep the most recent answer, the input, the accumulated values and the unread gates.
private def evalState (b : Bool) (x vs r : Bits) :=
  [b] ++ (delimit x ++ (delimit vs ++ r))

private def evalStep (s : Bits) :=
  let x := firstFrame s.tail
  let v := firstFrame (afterFrame s.tail)
  let r := afterFrame (afterFrame s.tail)
  let b := gate x v (firstFrame r)
  if r.isEmpty then s else evalState b x (v ++ delimit [b]) (afterFrame r)

private theorem polyEvalStep : IsPolyTime evalStep := by
  have hx := polyTail.comp polyFirstFrame
  have hv := (polyTail.comp polyAfterFrame).comp polyFirstFrame
  have hr := (polyTail.comp polyAfterFrame).comp polyAfterFrame
  have hb := (polyGate hx hv (hr.comp polyFirstFrame)).comp isPolyTime_singleton
  exact polyIte (hr.comp polyIsEmpty) polyId (polyAppend hb
    (polyPack hx (polyPack (polyAppend hv (hb.comp polyDelimit)) (hr.comp polyAfterFrame))))

private theorem evalGrowth (s : Bits) :
    (bitEncode (evalStep s)).length ≤ (bitEncode s).length + 27 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_frames s.tail
  have := length_frames (afterFrame s.tail)
  have := length_afterFrame_le (afterFrame (afterFrame s.tail))
  unfold evalStep
  dsimp only
  split
  · omega
  · simp only [evalState, List.length_append, length_delimit, List.length_cons, List.length_nil]
    have : s.tail.length = s.length - 1 := List.length_tail
    omega

private theorem encode_snoc (v : Bits) (b : Bool) :
    bitEncode (v ++ [b]) = bitEncode v ++ delimit [b] := by
  change (((v ++ [b]).map fun y => [y]).map delimit).flatten =
    ((v.map fun y => [y]).map delimit).flatten ++ _
  simp

private theorem evalLoop {n : ℕ} (x : Bits) (C : List (ACGate n)) (hm : IsModFree C)
    (bs : List Bits) (hb : List.Forall₂ (fun b a => bitDecode b = some (acGateToPair a)) bs C)
    (v : Bits) (t : ℕ) (ht : bs.length ≤ t) :
    (evalStep^[t] (evalState (v.getLast?.getD false) (bitEncode x) (bitEncode v)
      (bs.map delimit).flatten)).headD false =
      (C.foldl (fun w a => w ++ [gateValue w (fun i => x.getD i.val false) a]) v).getLast?.getD
        false := by
  induction hb generalizing v t with
  | nil =>
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply]
      have he (b : Bool) (y z : Bits) : evalStep (evalState b y z []) = evalState b y z [] := by
        simp only [evalStep, evalState, List.singleton_append, List.tail_cons, afterFrame_delimit]
        rfl
      simp only [List.map_nil, List.flatten_nil, he]
      exact ih (by simp)
  | @cons g a gs as hg _ ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      have ha : IsModFree [a] := fun z hz =>
        hm z (List.mem_cons.mpr (.inl (List.mem_singleton.mp hz)))
      have hs : IsModFree as := fun z hz => hm z (List.mem_cons_of_mem _ hz)
      have he (b : Bool) (y z r : Bits) :
          evalStep (evalState b y z (delimit g ++ r)) =
            evalState (gate y z g) y (z ++ delimit [gate y z g]) r := by
        have hne : (delimit g ++ r).isEmpty = false := by cases g <;> simp [delimit]
        simp only [evalState, evalStep, List.singleton_append, List.tail_cons,
          firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte]
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, he,
        gate_correct x v g a ha hg, ← encode_snoc, List.foldl_cons]
      simpa using ih hs (v ++ [gateValue v (fun i => x.getD i.val false) a]) t
        (by simpa using ht)

private theorem evaluate {L : DecisionProblem} {C : (n : ℕ) → List (ACGate n)}
    {desc : Bits → Bits} (hp : IsPolyTime desc)
    (hd : ∀ x, bitDecode (desc x) = some ((C x.length).map acGateToPair))
    (hm : ∀ n, IsModFree (C n))
    (hl : ∀ x, L x = true ↔
      (circuitEval (C x.length) (fun i => x.getD i.val false)).getLast? = some true) :
    L ∈ P := by
  let start (x : Bits) := evalState false (bitEncode x) [] (desc x)
  have hi : IsPolyTime start :=
    polyAppend (polyConst [false]) (polyPack polyEncode (polyPack (polyConst []) hp))
  have h := (hi.comp (polyEvalStep.iterate 27 evalGrowth)).comp (polyHead polyId)
  change IsPolyTime L
  convert h using 1
  funext x
  have hd' := hd x
  change (undelimitBlocks (desc x)).bind (List.mapM bitDecode) = _ at hd'
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp hd'
  have hf : List.Forall₂ (fun b a => bitDecode b = some (acGateToPair a)) bs (C x.length) := by
    simpa [List.forall₂_map_right_iff] using List.mapM_eq_some_iff_forall₂.mp he
  have ht : bs.length ≤ (bitEncode (start x)).length + 1 := by
    have := blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [start, evalState, List.length_append]
    omega
  have hx := evalLoop x _ (hm x.length) bs hf [] _ ht
  rw [← blocks_decode_sound hb] at hx
  change L x = (evalStep^[(bitEncode (start x)).length + 1] (start x)).headD false
  change (evalStep^[(bitEncode (start x)).length + 1] (start x)).headD false =
    (circuitEval (C x.length) (fun i => x.getD i.val false)).getLast?.getD false at hx
  rw [hx, Bool.eq_iff_iff, hl]
  cases (circuitEval (C x.length) (fun i => x.getD i.val false)).getLast? <;> simp

-- A fixed number of work tapes is represented by a tuple of framed strings.
private def bundle : {k : ℕ} → (Fin k → Bits) → Bits
  | 0, _ => []
  | k + 1, v => delimit (v 0) ++ bundle (k := k) (fun i => v i.succ)

private def slot (i : ℕ) (s : Bits) := firstFrame (afterFrame^[i] s)

private theorem slot_bundle {k : ℕ} (v : Fin k → Bits) (i : Fin k) :
    slot i.val (bundle v) = v i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slot, bundle]
    · simp only [slot, bundle, Fin.val_succ, Function.iterate_succ_apply, afterFrame_delimit]
      exact ih (fun l => v l.succ) j

private theorem polySlot (i : ℕ) : IsPolyTime (slot i) := by
  induction i with
  | zero => exact polyFirstFrame
  | succ i ih =>
    convert polyAfterFrame.comp ih using 1
    funext s
    simp only [slot, Function.comp_apply, Function.iterate_succ_apply]

private theorem polyBundle {k : ℕ} {f : Fin k → Bits → Bits} (hf : ∀ i, IsPolyTime (f i)) :
    IsPolyTime (fun s => bundle (fun i => f i s)) := by
  induction k with
  | zero => exact polyConst []
  | succ k ih => exact polyPack (hf 0) (ih (f := fun i => f i.succ) (fun i => hf i.succ))

private theorem bundle_bound {k : ℕ} (s : Bits) (v : Fin k → Bits)
    (h : ∀ i, (v i).length ≤ (slot i.val s).length + 10) :
    (bundle v).length ≤ s.length + 21 * k := by
  induction k generalizing s with
  | zero => simp [bundle]
  | succ k ih =>
    have ha := ih (afterFrame s) (fun i => v i.succ) (fun i => by
      simpa only [slot, Fin.val_succ, Function.iterate_succ_apply] using h i.succ)
    have hb : (v 0).length ≤ (firstFrame s).length + 10 := h 0
    rw [bundle, List.length_append, length_delimit]
    have := length_frames s
    omega

-- Store each work cell in two bits. Missing cells read as blanks.
private def symbol (s : Bits) : Option Bool :=
  if s.headD false then some (s.tail.headD false) else none

private def cell (b : Option Bool) : Bits := [b.isSome, b.getD false]

private def readCell : ℕ → Bits → Option Bool
  | 0, s => symbol s
  | i + 1, s => readCell i s.tail.tail

private theorem read_push (b : Option Bool) (s : Bits) :
    readCell 0 (cell b ++ s) = b := by cases b <;> rfl

private theorem read_pop (i : ℕ) (b : Option Bool) (s : Bits) :
    readCell (i + 1) (cell b ++ s) = readCell i s := rfl

private def shift (d : SignType) (b : Option Bool) (w : Bits) : Bits :=
  let l := firstFrame w
  let r := (afterFrame w).tail.tail
  match d with
  | .neg => delimit l.tail.tail ++ (cell (symbol l) ++ (cell b ++ r))
  | .zero => delimit l ++ (cell b ++ r)
  | .pos => delimit (cell b ++ l) ++ r

private theorem shift_bound (d : SignType) (b : Option Bool) (w : Bits) :
    (shift d b w).length ≤ w.length + 10 := by
  have := length_frames w
  cases d <;> simp only [shift, cell, List.length_append, length_delimit, List.length_tail,
    List.length_cons, List.length_nil] <;> omega

private theorem polyShift (d : SignType) (b : Option Bool) : IsPolyTime (shift d b) := by
  have hl := polyFirstFrame
  have hr := (polyAfterFrame.comp polyTail).comp polyTail
  have hc : IsPolyTime fun s => cell (symbol (firstFrame s)) := by
    have h := polyIte (polyHead hl)
      (polyIte (polyHead (hl.comp polyTail)) (polyConst [true, true]) (polyConst [true, false]))
      (polyConst [false, false])
    convert h using 1
    funext s
    simp only [Function.comp_apply, symbol]
    have he (a c : Bool) : cell (if a then some c else none) =
        if a then (if c then [true, true] else [true, false]) else [false, false] := by
      cases a <;> cases c <;> rfl
    exact he _ _
  cases d with
  | neg =>
    exact polyPack ((hl.comp polyTail).comp polyTail)
      (polyAppend hc (polyAppend (polyConst (cell b)) hr))
  | zero => exact polyPack hl (polyAppend (polyConst (cell b)) hr)
  | pos => exact polyPack (polyAppend (polyConst (cell b)) hl) hr

private def Tracks (w : Bits) (f : ℤ → Option Bool) (p : ℤ) : Prop :=
  (∀ i : ℕ, readCell i (firstFrame w) = f (p - 1 - i)) ∧
  (∀ i : ℕ, readCell i (afterFrame w) = f (p + i))

private theorem shift_tracks {w : Bits} {f : ℤ → Option Bool} {p : ℤ} (h : Tracks w f p)
    (d : SignType) (b : Option Bool) (f' : ℤ → Option Bool) (h0 : f' p = b)
    (hne : ∀ j, j ≠ p → f' j = f j) : Tracks (shift d b w) f' (p + d.cast) := by
  have hl := h.1
  have hr := h.2
  have hl' (i : ℕ) : readCell i (firstFrame w).tail.tail = f (p - 1 - ↑(i + 1)) := hl (i + 1)
  have hr' (i : ℕ) : readCell i (afterFrame w).tail.tail = f (p + ↑(i + 1)) := hr (i + 1)
  have htop : symbol (firstFrame w) = f (p - 1) := by simpa [readCell] using hl 0
  cases d <;> simp only [Tracks, shift, firstFrame_delimit, afterFrame_delimit, SignType.cast]
  case neg =>
    constructor
    · intro i
      rw [hl', hne _ (by omega)]
      congr 1
      omega
    · rintro (_ | (_ | i))
      · rw [read_push, htop, hne _ (by omega)]
        congr 1
        omega
      · rw [read_pop, read_push, show p + (-1 : ℤ) + ↑(1 : ℕ) = p by omega, h0]
      · rw [read_pop, read_pop, hr', hne _ (by omega)]
        congr 1
        omega
  case zero =>
    constructor
    · intro i
      rw [hl, hne _ (by omega), add_zero]
    · rintro (_ | i)
      · rw [read_push]
        simp [h0]
      · rw [read_pop, hr', hne _ (by omega), add_zero]
  case pos =>
    constructor
    · rintro (_ | i)
      · rw [read_push]
        simp [h0]
      · rw [read_pop, hl, hne _ (by omega)]
        congr 1
        omega
    · intro i
      rw [hr', hne _ (by omega)]
      congr 1
      omega

-- Dispatch on the finitely many possible observations of the machine.
private def Dispatch {α : Type} (f : Bits → α) : Prop :=
  ∀ g : α → Bits → Bits, (∀ a, IsPolyTime (g a)) → IsPolyTime (fun s => g (f s) s)

private theorem dispatchBool {f : Bits → Bool} (h : IsPolyTime f) : Dispatch f := by
  intro g hg
  convert polyIte h (hg true) (hg false) using 1
  funext s
  cases f s <;> rfl

private theorem dispatchSymbol {f : Bits → Bits} (hf : IsPolyTime f) :
    Dispatch (fun s => symbol (f s)) := by
  intro g hg
  exact dispatchBool (polyHead hf) (fun b s =>
    g (if b then some ((f s).tail.headD false) else none) s) fun b =>
      dispatchBool (polyHead (hf.comp polyTail))
        (fun c => g (if b then some c else none)) (fun _ => hg _)

private theorem dispatchVec {k : ℕ} {f : Fin k → Bits → Option Bool} (hf : ∀ i, Dispatch (f i)) :
    Dispatch (fun s i => f i s) := by
  induction k with
  | zero =>
    intro g hg
    convert hg Fin.elim0 using 1
    funext s
    exact congrArg (fun v => g v s) (Subsingleton.elim _ _)
  | succ k ih =>
    intro g hg
    have hh := ih (f := fun i => f i.succ) (fun i => hf i.succ)
    have he := hf 0 (fun a s => g (Fin.cons a (fun i => f i.succ s)) s)
      (fun a => hh (fun v => g (Fin.cons a v)) (fun _ => hg _))
    convert he using 1
    funext s
    apply congrArg (fun v => g v s)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

variable {Q : Type} {k : ℕ}

private def stateRead (code : Q → ℕ) (qs : List Q) (x : Bits) :=
  qs.find? (fun q => decide (decodeNat x = code q))

private theorem dispatchState (code : Q → ℕ) (qs : List Q) {f : Bits → Bits}
    (hf : IsPolyTime f) : Dispatch (fun s => stateRead code qs (f s)) := by
  intro g hg
  induction qs with
  | nil => exact hg none
  | cons q qs ih =>
    have h : IsPolyTime fun s => decide (decodeNat (f s) = code q) := by
      simpa using polyNatEq hf (polyConst (encodeNat (code q)))
    convert polyIte h (hg (some q)) ih using 1
    funext s
    simp only [stateRead, List.find?_cons]
    split <;> simp_all only [Bool.false_eq_true, ↓reduceIte]

private def writeState (code : Q → ℕ) (q : Option Q) : Bits :=
  encodeNat ((q.map (fun a => code a + 1)).getD 0)

private theorem read_write (code : Q → ℕ) (hi : Function.Injective code) (qs : List Q)
    (hall : ∀ q, q ∈ qs) (q : Option Q) :
    stateRead (fun a => code a + 1) qs (writeState code q) = q := by
  cases q with
  | none =>
    unfold stateRead writeState
    simp
  | some a =>
    unfold stateRead writeState
    simp only [Option.map_some, Option.getD_some, decode_encodeNat]
    specialize hall a
    induction qs with
    | nil => simp at hall
    | cons b qs ih =>
      by_cases e : a = b
      · subst b
        simp
      · simp [hi.eq_iff, e, ih ((List.mem_cons.mp hall).resolve_left e)]

-- The input is unary. Two counters record the distances to its end markers.
private def leftMove (d : SignType) (atRight : Bool) (l : Bits) : Bits :=
  match d with
  | .neg => l.tail
  | .zero => l
  | .pos => if atRight then l else false :: l

private def rightMove (d : SignType) (atLeft : Bool) (r : Bits) : Bits :=
  match d with
  | .neg => if atLeft then r else false :: r
  | .zero => r
  | .pos => r.tail

private theorem polyLeft (d : SignType) (b : Bool) : IsPolyTime (leftMove d b) := by
  cases d <;> cases b <;> first | exact polyTail | exact polyId |
    exact polyAppend (polyConst [false]) polyId

private theorem polyRight (d : SignType) (b : Bool) : IsPolyTime (rightMove d b) := by
  cases d <;> cases b <;> first | exact polyTail | exact polyId |
    exact polyAppend (polyConst [false]) polyId

private theorem move_lengths {n : ℕ} (p : Fin (n + 2)) (l r : Bits)
    (hl : l.length = p.val) (hr : r.length + p.val = n + 1) (d : SignType) :
    (leftMove d r.isEmpty l).length = (moveInputPos p d).val ∧
    (rightMove d l.isEmpty r).length + (moveInputPos p d).val = n + 1 := by
  have h := val_moveInputPos_eq p d
  cases d <;> cases l <;> cases r <;>
    simp only [SignType.cast, leftMove, rightMove, List.isEmpty_nil, List.isEmpty_cons,
      List.tail_nil, List.tail_cons, List.length_nil, List.length_cons, Bool.false_eq_true,
      ↓reduceIte] at * <;> omega

private def pack (q l r out work pad : Bits) :=
  delimit q ++ (delimit l ++ (delimit r ++ (delimit out ++ (delimit work ++ pad))))

private def writeWork (a : Action k Bool Q) (v : Fin k → Option Bool)
    (i : Fin k) (work : Bits) :=
  shift (a.workTapes i).2 ((a.workTapes i).1.getD (v i)) (slot i.val work)

private def advance (code : Q → ℕ) (a : Action k Bool Q) (u z : Bool)
    (v : Fin k → Option Bool) (s : Bits) :=
  pack (writeState code a.state) (leftMove a.inputTape z (slot 1 s))
    (rightMove a.inputTape u (slot 2 s)) (slot 3 s ++ a.output.toList)
    (bundle (fun i => writeWork a v i (slot 4 s))) []

private theorem polyAdvance (code : Q → ℕ) (a : Action k Bool Q) (u z : Bool)
    (v : Fin k → Option Bool) : IsPolyTime (advance code a u z v) := by
  have hw (i : Fin k) : IsPolyTime (fun s => writeWork a v i (slot 4 s)) :=
    ((polySlot 4).comp (polySlot i.val)).comp (polyShift _ _)
  exact polyPack (polyConst _) (polyPack ((polySlot 1).comp (polyLeft _ _))
    (polyPack ((polySlot 2).comp (polyRight _ _))
      (polyPack (polyAppend (polySlot 3) (polyConst _))
        (polyPack (polyBundle hw) (polyConst [])))))

private def observation (u z : Bool) : Option Bool := if u || z then none else some true

private noncomputable def simulate (M : MultiTapeTM k Bool Q) (code : Q → ℕ)
    (qs : List Q) (s : Bits) : Bits :=
  let u := (slot 1 s).isEmpty
  let z := (slot 2 s).isEmpty
  let v := fun i : Fin k => symbol (afterFrame (slot i.val (slot 4 s)))
  match stateRead (fun a => code a + 1) qs (slot 0 s) with
  | none => s
  | some q => advance code (M.tr q (observation u z) v) u z v s

private theorem polySimulate (M : MultiTapeTM k Bool Q) (code : Q → ℕ) (qs : List Q) :
    IsPolyTime (simulate M code qs) := by
  let branch (q : Q) (u z : Bool) (v : Fin k → Option Bool) :=
    advance code (M.tr q (observation u z) v) u z v
  let v (s : Bits) (i : Fin k) := symbol (afterFrame (slot i.val (slot 4 s)))
  have hv : Dispatch v := dispatchVec (f := fun i s => v s i)
    (fun i => dispatchSymbol (((polySlot 4).comp (polySlot i.val)).comp polyAfterFrame))
  let go (q : Option Q) (s : Bits) := match q with
    | none => s
    | some a => branch a (slot 1 s).isEmpty (slot 2 s).isEmpty (v s) s
  apply dispatchState (fun a => code a + 1) qs (polySlot 0) go
  rintro (_ | q)
  · exact polyId
  · exact dispatchBool ((polySlot 1).comp polyIsEmpty)
      (fun u s => branch q u (slot 2 s).isEmpty (v s) s) fun u =>
        dispatchBool ((polySlot 2).comp polyIsEmpty)
          (fun z s => branch q u z (v s) s) fun z =>
            hv (branch q u z) (fun _ => polyAdvance _ _ _ _ _)

private theorem slot_sum (s : Bits) :
    2 * ((slot 1 s).length + (slot 2 s).length + (slot 3 s).length + (slot 4 s).length)
      ≤ s.length := by
  have h0 := length_afterFrame_le s
  have h1 := length_frames (afterFrame s)
  have h2 := length_frames (afterFrame (afterFrame s))
  have h3 := length_frames (afterFrame (afterFrame (afterFrame s)))
  have h4 := length_frames (afterFrame (afterFrame (afterFrame (afterFrame s))))
  unfold slot
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  omega

private theorem simulate_growth [Finite Q] (M : MultiTapeTM k Bool Q) (code : Q → ℕ)
    (qs : List Q) : ∃ c, ∀ s, (bitEncode (simulate M code qs s)).length ≤
      (bitEncode s).length + c := by
  classical
  let := Fintype.ofFinite Q
  let m := Finset.univ.sup (fun q => (writeState code q).length)
  refine ⟨3 * (2 * m + 42 * k + 11), fun s => ?_⟩
  have h (a : Action k Bool Q) (u z : Bool) (v : Fin k → Option Bool) :
      (advance code a u z v s).length ≤ s.length + (2 * m + 42 * k + 11) := by
    have hq : (writeState code a.state).length ≤ m :=
      Finset.le_sup (f := fun q => (writeState code q).length) (Finset.mem_univ _)
    have hl : (leftMove a.inputTape z (slot 1 s)).length ≤ (slot 1 s).length + 1 := by
      cases a.inputTape <;> cases z <;> simp [leftMove] <;> omega
    have hr : (rightMove a.inputTape u (slot 2 s)).length ≤ (slot 2 s).length + 1 := by
      cases a.inputTape <;> cases u <;> simp [rightMove] <;> omega
    have ho : a.output.toList.length ≤ 1 := by cases a.output <;> simp
    have hw := bundle_bound (slot 4 s) (fun i => writeWork a v i (slot 4 s))
      (fun _ => shift_bound _ _ _)
    have := slot_sum s
    simp only [advance, pack, List.length_append, length_delimit, List.length_nil]
    omega
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold simulate
  dsimp only
  split
  · omega
  · exact (Nat.mul_le_mul_left 3 (h _ _ _ _)).trans (by rw [Nat.mul_add])

private theorem slots_pack (q l r o w p : Bits) :
    slot 0 (pack q l r o w p) = q ∧ slot 1 (pack q l r o w p) = l ∧
    slot 2 (pack q l r o w p) = r ∧ slot 3 (pack q l r o w p) = o ∧
    slot 4 (pack q l r o w p) = w := by
  simp [slot, pack, Function.iterate_succ_apply]

private def Represents {x : Bits} (code : Q → ℕ) (s : Bits) (c : Cfg k Bool Q x) : Prop :=
  slot 0 s = writeState code c.state ∧ (slot 1 s).length = c.inputPos.val ∧
  (slot 2 s).length + c.inputPos.val = x.length + 1 ∧ slot 3 s = c.output ∧
  ∀ i, Tracks (slot i.val (slot 4 s)) (c.workTapes i) (c.workTapePos i)

private theorem observation_eq {n : ℕ} (c : Cfg k Bool Q (List.replicate n true))
    (l r : Bits) (hl : l.length = c.inputPos.val)
    (hr : r.length + c.inputPos.val = (List.replicate n true).length + 1) :
    observation l.isEmpty r.isEmpty = c.inputSymbol := by
  by_cases h : c.inputPos.val = 0 ∨ c.inputPos.val = (List.replicate n true).length + 1
  · rw [inputSymbol_eq_none_of_boundary h]
    have he : l = [] ∨ r = [] := by
      simp only [← List.length_eq_zero_iff]
      omega
    rcases he with e | e <;> simp [e, observation]
  · have hl' : l.isEmpty = false := by
      cases l with
      | nil => simp only [List.length_nil] at hl; omega
      | cons => rfl
    have hr' : r.isEmpty = false := by
      cases r with
      | nil => simp only [List.length_nil] at hr; omega
      | cons => rfl
    rw [inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) (by omega),
      List.getElem_replicate]
    simp [observation, hl', hr']

private theorem advance_correct {x : Bits} {code : Q → ℕ} {s : Bits} {c : Cfg k Bool Q x}
    (h : Represents code s c) (a : Action k Bool Q) :
    Represents code (advance code a (slot 1 s).isEmpty (slot 2 s).isEmpty c.workTapeSymbols s)
      (a.apply c) := by
  obtain ⟨_, hl, hr, ho, hw⟩ := h
  obtain ⟨hl', hr'⟩ := move_lengths c.inputPos _ _ hl hr a.inputTape
  unfold Represents advance
  simp only [slots_pack, slot_bundle, ho]
  refine ⟨rfl, hl', hr', rfl, fun i => ?_⟩
  apply shift_tracks (hw i) (a.workTapes i).2 _ ((a.apply c).workTapes i)
  · simp only [Action.apply, Cfg.workTapeSymbols]
    cases (a.workTapes i).1 <;> simp
  · intro j hj
    simp only [Action.apply]
    cases (a.workTapes i).1 <;> simp [hj]

private theorem step_correct (M : MultiTapeTM k Bool Q) (code : Q → ℕ)
    (hi : Function.Injective code) (qs : List Q) (hall : ∀ q, q ∈ qs)
    {n : ℕ} {s : Bits} {c : Cfg k Bool Q (List.replicate n true)} (h : Represents code s c) :
    Represents code (simulate M code qs s) (M.step c) := by
  have hv : (fun i : Fin k => symbol (afterFrame (slot i.val (slot 4 s)))) =
      c.workTapeSymbols := by
    funext i
    simpa [readCell, Cfg.workTapeSymbols] using (h.2.2.2.2 i).2 0
  unfold simulate
  rw [h.1, read_write code hi qs hall, hv]
  cases e : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt e]
    exact h
  | some q =>
    rw [MultiTapeTM.step_of_state e]
    dsimp only
    rw [observation_eq c _ _ h.2.1 h.2.2.1]
    exact advance_correct h _

private def initial (M : MultiTapeTM k Bool Q) (code : Q → ℕ) (p : Polynomial ℕ) (x : Bits) :=
  pack (writeState code (some M.q₀)) [false] x [] (bundle (fun _ : Fin k => [false]))
    (List.replicate (p.eval x.length) false)

private theorem initial_correct (M : MultiTapeTM k Bool Q) (code : Q → ℕ)
    (p : Polynomial ℕ) (x : Bits) :
    Represents code (initial M code p x) (M.initCfg (List.replicate x.length true)) := by
  have he (i : ℕ) : readCell i [] = none := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  simp only [Represents, initial, slots_pack, slot_bundle, MultiTapeNTM.initCfg, Cfg.init]
  refine ⟨trivial, by simp, by simp, trivial, fun i => ?_⟩
  change Tracks (delimit [] ++ []) _ _
  simp only [Tracks, firstFrame_delimit, afterFrame_delimit, he, implies_true, and_self]

-- Padding the initial configuration supplies enough iterations even for a superlinear bound.
set_option maxHeartbeats 800000 in
private theorem polyUnary {f : Bits → Bits} (h : LogSpaceComputable f) :
    IsPolyTime (fun x : Bits => f (List.replicate x.length true)) := by
  classical
  obtain ⟨k, Q, hQ, M, p, hm⟩ := polyBound h
  let := Fintype.ofFinite Q
  let code (q : Q) := (Fintype.equivFin Q q).val
  have hinj : Function.Injective code :=
    Fin.val_injective.comp (Fintype.equivFin Q).injective
  let qs : List Q := Finset.univ.toList
  have hall (q : Q) : q ∈ qs := by simp [qs]
  obtain ⟨c, hc⟩ := simulate_growth M code qs
  have hs := (polySimulate M code qs).iterate c hc
  have hi : IsPolyTime (initial M code p) :=
    polyPack (polyConst _) (polyPack (polyConst _) (polyPack polyId
      (polyPack (polyConst _) (polyPack (polyConst _) (polySize p)))))
  convert (hi.comp hs).comp (polySlot 3) using 1
  funext x
  let w := List.replicate x.length true
  let t := (bitEncode (initial M code p x)).length + 1
  have hr (j : ℕ) : Represents code ((simulate M code qs)^[j] (initial M code p x))
      (M.runFrom (M.initCfg w) j) := by
    induction j with
    | zero => exact initial_correct M code p x
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      unfold MultiTapeTM.runFrom
      rw [Function.iterate_succ_apply']
      exact step_correct M code hinj qs hall ih
  have ht : p.eval w.length ≤ t := by
    simp only [t, w, List.length_replicate, length_bitEncode_bits, initial, pack,
      List.length_append]
    omega
  have hout := (Cslib.Turing.MultiTapeTM.computes_iff_output_of_runsInTime
    ((hm w).2.mono ht)).mp (hm w).1
  exact (hout.symm.trans (hr t).2.2.2.1.symm)

end Helpers

/-- **NC is contained in P.** Every decision problem in $\mathsf{NC}$ belongs to $\mathsf{P}$.

Source: S. Arora and B. Barak, Computational Complexity:
A Modern Approach, 2009, Theorem 6.22 (NC ⊆ P); M. Sipser, Introduction to the
Theory of Computation, 3rd ed., 2013, Theorem 9.21. -/
public theorem nc_subset_p :
    NC ⊆ P
    := by
  intro L hL
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hL
  obtain ⟨_, _, C, ⟨desc, hdesc, hd⟩, hC⟩ := hk
  exact evaluate (C := C) (polyUnary hdesc) (fun x => hd x.length)
    (fun n => (hC n).2.1) (fun x => (hC x.length).2.2.2.2.2 x rfl)

end MetaMathlibExt.Complexity.KeyTheorems.NCSubsetP
