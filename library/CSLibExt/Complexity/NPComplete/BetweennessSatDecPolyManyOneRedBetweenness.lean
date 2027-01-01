/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BetweennessDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to BETWEENNESS

`satDec_polyManyOneRed_betweenness` factors the reduction through three-coloring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Betweenness

section Helpers

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Triple (α : Type) := α × α × α

private def between (a b c : ℕ) := a < b ∧ b < c ∨ c < b ∧ b < a

private def holds {α : Type} (p : α → ℕ) (t : Triple α) :=
  between (p t.1) (p t.2.1) (p t.2.2)

private def mapT {α β : Type} (f : α → β) (t : Triple α) : Triple β :=
  (f t.1, f t.2.1, f t.2.2)

-- Ties between labels absent from a common constraint can be broken arbitrarily.
private theorem realize (n : ℕ) (ts : List (Triple ℕ)) (p : ℕ → ℕ)
    (h : ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ holds p t) :
    WellFormed (n, ts) ∧ BetweennessFeasible (n, ts) := by
  let cmp := fun i j => decide (p i ≤ p j)
  let l := (List.range n).mergeSort cmp
  have hp : l.Perm (List.range n) := List.mergeSort_perm _ _
  have hs : l.Pairwise (fun i j => p i ≤ p j) := by
    have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have hu : ∀ a b, cmp a b || cmp b a := by simp [cmp, le_total]
    exact (List.pairwise_mergeSort ht hu _).imp fun hij => of_decide_eq_true hij
  have lt {a b : ℕ} (ha : a < n) (hb : b < n) (hab : p a < p b) :
      l.idxOf a < l.idxOf b := by
    have ia := List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr ha))
    have ib := List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr hb))
    by_contra! he
    have hh : p l[l.idxOf b] ≤ p l[l.idxOf a] := by
      rcases he.eq_or_lt with eq | lt
      · simp [eq]
      · exact List.pairwise_iff_getElem.mp hs _ _ ib ia lt
    rw [List.getElem_idxOf, List.getElem_idxOf] at hh
    omega
  constructor
  · intro t ht
    obtain ⟨a, b, c, d⟩ := h t ht
    simp only [holds, between] at d
    exact ⟨a, b, c, fun e => by rw [e] at d; omega, fun e => by rw [e] at d; omega,
      fun e => by rw [e] at d; omega⟩
  · refine ⟨l, hp, fun t ht => ?_⟩
    obtain ⟨a, b, c, d⟩ := h t ht
    exact d.imp (fun q => ⟨lt a b q.1, lt b c q.2⟩) (fun q => ⟨lt c b q.1, lt b a q.2⟩)

private def ones : ℕ → PosNum
  | 0 => .one
  | n + 1 => .bit1 (ones n)

private def label (i : ℕ) : ℕ := (ones i : ℕ)

private theorem code (i : ℕ) : bitEncode (label i) = List.replicate (i + 1) true := by
  change Computability.encodeNum ((ones i : ℕ) : Num) = _
  rw [PosNum.of_to_nat]
  change Computability.encodePosNum (ones i) = _
  induction i with
  | zero => rfl
  | succ i ih => simp [ones, Computability.encodePosNum, List.replicate_succ, ih]

private theorem increasing : StrictMono label := by
  apply strictMono_nat_of_lt_succ
  intro i
  change (ones i : ℕ) < (PosNum.bit1 (ones i) : ℕ)
  simp

-- A symbol names a global marker or one of seven labels of an endpoint.
private abbrev Sym := Option Bool × ℕ

private def index (e : Edge) (s : Sym) : ℕ :=
  match s.1 with
  | none => s.2
  | some b => 7 * (if b then e.2 else e.1) + 4 + s.2

private def anchor (i : ℕ) : Sym := (none, i)
private def node (b : Bool) (i : ℕ) : Sym := (some b, i)

private def localTs (b : Bool) : List (Triple Sym) :=
  [(node b 0, node b 6, node b 1), (node b 6, anchor 1, node b 2)] ++
    [0, 1, 2].flatMap fun i =>
      [(anchor 0, node b i, anchor 3), (node b i, anchor 2, node b (i + 3))]

private def patternTs : List (Triple Sym) :=
  [(anchor 0, anchor 1, anchor 2), (anchor 0, anchor 2, anchor 3)] ++
    localTs false ++ localTs true ++
    [0, 1, 2].map fun i => (node false i, node true (i + 3), anchor 0)

private def gadget (e : Edge) := patternTs.map (mapT (label ∘ index e))

private def target (n : ℕ) (es : List Edge) : BetweennessInstance :=
  (label (7 * n + 4), es.reverse.flatMap gadget)

private def level (k : Fin 3) (i : ℕ) : ℕ :=
  if i < 3 then if k.val = i then 4 else 12 + 2 * i
  else if i < 6 then if k.val + 3 = i then 9 else 2
  else if k.val = 2 then 13 else 5

private def marker (i : ℕ) := if i = 0 then 0 else if i = 1 then 7 else if i = 2 then 8 else 18

private def height (a b : Fin 3) (s : Sym) : ℕ :=
  match s.1 with
  | none => marker s.2
  | some q => level (if q then b else a) s.2

private def valid (s : Sym) := s.2 < if s.1.isSome then 7 else 4

private theorem valid_pattern :
    ∀ t ∈ patternTs, valid t.1 ∧ valid t.2.1 ∧ valid t.2.2 := by
  unfold valid
  decide

private theorem pattern_height :
    ∀ a b : Fin 3, a ≠ b → ∀ t ∈ patternTs, holds (height a b) t := by
  unfold holds between
  decide

private def rank (c : ℕ → Fin 3) (i : ℕ) :=
  if i < 4 then marker i else level (c ((i - 4) / 7)) ((i - 4) % 7)

private theorem rank_spec (c : ℕ → Fin 3) (e : Edge) (s : Sym) (hs : valid s) :
    rank c (index e s) = height (c e.1) (c e.2) s := by
  rcases s with ⟨_ | b, i⟩
  · simp [rank, index, height, show i < 4 from hs]
  · have hi : i < 7 := hs
    let u := if b then e.2 else e.1
    change rank c (7 * u + 4 + i) = level (if b then c e.2 else c e.1) i
    rw [rank, ite_eq_right (by omega), show (7 * u + 4 + i - 4) / 7 = u by omega,
      show (7 * u + 4 + i - 4) % 7 = i by omega]
    cases b <;> rfl

private theorem forward (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (c : ℕ → Fin 3) (hc : ColProper c es) :
    WellFormed (target n es) ∧ BetweennessFeasible (target n es) := by
  classical
  let p := rank c ∘ Function.invFun label
  apply realize _ _ p
  intro t ht
  obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  have he' := List.mem_reverse.mp he
  obtain ⟨hu, hv⟩ := hb e he'
  obtain ⟨ha, hd, hf⟩ := valid_pattern s hs
  have small (x : Sym) (hx : valid x) : label (index e x) < label (7 * n + 4) := by
    apply increasing
    rcases x with ⟨_ | b, i⟩
    · have : i < 4 := hx
      change i < _
      omega
    · have : i < 7 := hx
      cases b <;> simp only [index, Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨small _ ha, small _ hd, small _ hf, ?_⟩
  simp only [holds, mapT, Function.comp_apply, p, Function.leftInverse_invFun
    increasing.injective _, rank_spec c e _ ha, rank_spec c e _ hd, rank_spec c e _ hf]
  exact pattern_height _ _ (hc e he') s hs

private def pick (p : ℕ → ℕ) (u : ℕ) : Fin 3 :=
  if p (7 * u + 4) < p 2 then 0 else if p (7 * u + 4 + 1) < p 2 then 1 else 2

private theorem chosen (p : ℕ → ℕ) (e : Edge) (b : Bool) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (h23 : p 2 < p 3)
    (h : ∀ t ∈ localTs b, holds (p ∘ index e) t) :
    let i := (pick p (if b then e.2 else e.1)).val
    p 0 < p (index e (node b i)) ∧ p (index e (node b i)) < p 2 ∧
      p 2 < p (index e (node b (i + 3))) := by
  let u := if b then e.2 else e.1
  let i := (pick p u).val
  have hi : i ∈ [0, 1, 2] := by
    have : i < 3 := (pick p u).isLt
    simp
    omega
  have a := h (node b 0, node b 6, node b 1) (by simp [localTs])
  have d := h (node b 6, anchor 1, node b 2) (by simp [localTs])
  have f := h (anchor 0, node b i, anchor 3)
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, by simp⟩))
  have g := h (node b i, anchor 2, node b (i + 3))
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, by simp⟩))
  have small : p (index e (node b i)) < p 2 := by
    simp only [holds, between, Function.comp_apply, index, node, anchor] at a d
    change p (7 * u + 4 + (pick p u).val) < p 2
    unfold pick
    rw [← show u = (if b then e.2 else e.1) from rfl] at a d
    simp only [Nat.add_zero] at a
    split
    · assumption
    split
    · assumption
    change p (7 * u + 4 + 2) < p 2
    omega
  change p 0 < p (index e (node b i)) ∧ _ ∧ _
  exact ⟨(show between (p 0) (p (index e (node b i))) (p 3) from f).resolve_right
    (fun r => by omega) |>.1, small, (show between (p (index e (node b i))) (p 2)
      (p (index e (node b (i + 3)))) from g).resolve_right (fun r => by omega) |>.2⟩

private theorem backward (n : ℕ) (es : List Edge) (h : BetweennessFeasible (target n es)) :
    ∃ c, ColProper c es := by
  obtain ⟨l, _, hl⟩ := h
  let q := fun i => l.idxOf (label i)
  let p := fun i => if q 0 < q 2 then q i else l.length - q i
  refine ⟨pick p, fun e he => ?_⟩
  have all (s : Triple Sym) (hs : s ∈ patternTs) : holds (q ∘ index e) s :=
    hl _ (List.mem_flatMap.mpr ⟨e, List.mem_reverse.mpr he, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)
  have bounds (i) : q i ≤ l.length := List.idxOf_le_length
  have hp (s : Triple Sym) (hs : s ∈ patternTs) : holds (p ∘ index e) s := by
    have hh := all s hs
    have := bounds (index e s.1)
    have := bounds (index e s.2.1)
    have := bounds (index e s.2.2)
    simp only [holds, between, Function.comp_apply, p] at hh ⊢
    split <;> omega
  have ac : between (q 0) (q 1) (q 2) := all (anchor 0, anchor 1, anchor 2) (by simp [patternTs])
  have h02 : p 0 < p 2 := by
    have := bounds 0
    unfold between at ac
    unfold p
    split <;> omega
  have ab : between (p 0) (p 1) (p 2) := hp (anchor 0, anchor 1, anchor 2) (by simp [patternTs])
  have cd : between (p 0) (p 2) (p 3) := hp (anchor 0, anchor 2, anchor 3) (by simp [patternTs])
  unfold between at ab cd
  have hx (b : Bool) := chosen p e b (by omega) (by omega) (by omega)
    (fun t ht => hp t (by cases b <;> simp [patternTs, ht]))
  have hu := hx false
  have hv := hx true
  simp only [Bool.false_eq_true, ↓reduceIte] at hu hv
  intro eq
  rw [eq] at hu
  let i := (pick p e.2).val
  have hi : i ∈ [0, 1, 2] := by
    have : i < 3 := (pick p e.2).isLt
    simp
    omega
  have hh : between (p (index e (node false i))) (p (index e (node true (i + 3)))) (p 0) :=
    hp (node false i, node true (i + 3), anchor 0)
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  unfold between i at hh
  omega

-- The initial scan converts the unary fields to frames of seven bits per unit.
private def unary (n : ℕ) := List.replicate (7 * n) true

private def frames (es : List Edge) :=
  es.flatMap fun e => delimit (unary e.1) ++ delimit (unary e.2)

private def expand : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then List.replicate 14 true else [false])) (fun _ => []) ()

private theorem expand_field (n : ℕ) (r : Bits) :
    expand (List.replicate n true ++ false :: r) = delimit (unary n) ++ expand r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    change List.replicate 14 true ++ expand _ = _
    rw [ih, show unary (n + 1) = List.replicate 7 true ++ unary n by
      simp [unary, Nat.mul_succ, Nat.add_comm, List.replicate_add]]
    rfl

private theorem expand_graph (n : ℕ) (es : List Edge) :
    expand (encodeE n es) = delimit (unary n) ++ frames es := by
  rw [encodeE, expand_field]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      expand_field, frames] at ih ⊢
    rw [ih]

private def fieldCode (s : Sym) (x : Bits) : Bits :=
  (match s.1 with
    | none => []
    | some false => firstFrame x
    | some true => firstFrame (afterFrame x)) ++
  List.replicate (match s.1 with | none => s.2 + 1 | some _ => s.2 + 5) true

private def emitT (t : Triple Sym) (x : Bits) :=
  delimit (delimit (fieldCode t.1 x) ++ (delimit (fieldCode t.2.1 x) ++ fieldCode t.2.2 x))

private def emit (ts : List (Triple Sym)) (x : Bits) := ts.flatMap fun t => emitT t x

private theorem emit_spec (e : Edge) (es : List Edge) :
    emit patternTs (frames (e :: es)) = bitEncode (gadget e) := by
  have h (s : Sym) : fieldCode s (frames (e :: es)) = bitEncode (label (index e s)) := by
    rw [code]
    rcases s with ⟨_ | (_ | _), i⟩ <;>
      simp [fieldCode, frames, index, unary, List.append_assoc,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega
  unfold gadget
  generalize patternTs = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change emitT t (frames (e :: es)) ++ emit ts (frames (e :: es)) =
      delimit (bitEncode (mapT (label ∘ index e) t)) ++ bitEncode (ts.map (mapT (label ∘ index e)))
    rw [ih, emitT, h, h, h]
    rfl

private theorem polyFieldCode (s : Sym) : IsPolyTime (fieldCode s) := by
  unfold fieldCode
  apply polyAppend _ (polyConst _)
  cases s.1 with
  | none => exact polyConst []
  | some b =>
    cases b
    · exact polyFirstFrame
    · exact polyAfterFrame.comp polyFirstFrame

private theorem polyEmit (ts : List (Triple Sym)) : IsPolyTime (emit ts) := by
  induction ts with
  | nil => exact polyConst []
  | cons t ts ih =>
    exact polyAppend ((polyPack (polyFieldCode t.1)
      (polyPack (polyFieldCode t.2.1) (polyFieldCode t.2.2))).comp polyDelimit) ih

private theorem emit_bound (x : Bits) :
    (emit patternTs x).length ≤
      210 * ((firstFrame x).length + (firstFrame (afterFrame x)).length) + 3000 := by
  let m := (firstFrame x).length + (firstFrame (afterFrame x)).length
  have h (s : Sym) (hs : valid s) : (fieldCode s x).length ≤ m + 11 := by
    rcases s with ⟨_ | (_ | _), i⟩ <;> simp [valid, fieldCode, m] at hs ⊢ <;> omega
  have aux (ts : List (Triple Sym)) (ht : ts ⊆ patternTs) :
      (emit ts x).length ≤ ts.length * (10 * m + 115) := by
    induction ts with
    | nil => simp [emit]
    | cons t ts ih =>
      obtain ⟨a, b, c⟩ := valid_pattern t (ht List.mem_cons_self)
      have ha := h _ a
      have hb := h _ b
      have hc := h _ c
      have hd := ih (fun _ he => ht (List.mem_cons_of_mem _ he))
      change (emitT t x ++ emit ts x).length ≤ _
      rw [List.length_cons, Nat.succ_mul]
      simp only [emitT, length_delimit, List.length_append]
      omega
  have hh := aux patternTs (by exact fun _ h => h)
  rw [show patternTs.length = 21 by rfl] at hh
  unfold m at hh
  omega

-- Nesting the remaining input in frames pays for copying the endpoints into
-- several triples. Each iteration increases the encoded state length by at most a fixed
-- constant.
private def wrap : ℕ → Bits → Bits
  | 0 => id
  | k + 1 => delimit ∘ wrap k

private def unwrap : ℕ → Bits → Bits
  | 0 => id
  | k + 1 => unwrap k ∘ firstFrame

private theorem un_wrap (k : ℕ) (x : Bits) : unwrap k (wrap k x) = x := by
  have hf (y : Bits) : firstFrame (delimit y) = y := by simpa using firstFrame_delimit y []
  induction k with
  | zero => rfl
  | succ k ih => simp only [wrap, unwrap, Function.comp_apply, hf, ih]

private theorem wrap_size (k : ℕ) (x : Bits) :
    (wrap k x).length + 1 = 2 ^ k * (x.length + 1) := by
  induction k with
  | zero => simp [wrap]
  | succ k ih =>
    simp only [wrap, Function.comp_apply, length_delimit, pow_succ', Nat.mul_assoc, ← ih]
    omega

private theorem unwrap_size (k : ℕ) (x : Bits) :
    2 ^ k * (unwrap k x).length ≤ x.length := by
  induction k generalizing x with
  | zero => simp [unwrap]
  | succ k ih =>
    simp only [unwrap, Function.comp_apply, pow_succ', Nat.mul_assoc]
    have := ih (firstFrame x)
    have := length_frames x
    omega

private theorem polyIdBits : IsPolyTime (id : Bits → Bits) := by
  let step := fun (_ : Unit) (b : Bool) => ((), [b])
  have he : scan step (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  rw [← he]
  exact polyScan _ _ _

private theorem polyWrap (k : ℕ) : IsPolyTime (wrap k) := by
  induction k with
  | zero => exact polyIdBits
  | succ k ih => exact ih.comp polyDelimit

private theorem polyUnwrap (k : ℕ) : IsPolyTime (unwrap k) := by
  induction k with
  | zero => exact polyIdBits
  | succ k ih => exact polyFirstFrame.comp ih

private def pack (x acc : Bits) := delimit (wrap 7 x) ++ acc
private def rest (s : Bits) := unwrap 7 (firstFrame s)

private def step (s : Bits) :=
  if (rest s).isEmpty then s else
    pack (afterFrame (afterFrame (rest s))) (emit patternTs (rest s) ++ afterFrame s)

private theorem polyStep : IsPolyTime step := by
  have hr : IsPolyTime rest := polyFirstFrame.comp (polyUnwrap 7)
  have ht := ((hr.comp polyAfterFrame).comp polyAfterFrame).comp (polyWrap 7)
  have ho := polyAppend (hr.comp (polyEmit patternTs)) polyAfterFrame
  have hh := polyIte (hr.comp polyIsEmpty) polyIdBits (polyPack ht ho)
  simp only [Function.comp_def, id_eq] at hh
  unfold step pack
  exact hh

private theorem step_size (s : Bits) :
    (bitEncode (step s)).length ≤ (bitEncode s).length + 12000 := by
  rw [length_bitEncode_bits, length_bitEncode_bits, step]
  split
  · omega
  have a := length_frames s
  have b : 128 * (rest s).length ≤ (firstFrame s).length := unwrap_size 7 _
  have c := length_frames (rest s)
  have d := length_frames (afterFrame (rest s))
  have e := emit_bound (rest s)
  have f := wrap_size 7 (afterFrame (afterFrame (rest s)))
  rw [show (2 : ℕ) ^ 7 = 128 by rfl] at f
  simp only [pack, List.length_append, length_delimit]
  omega

private theorem encode_append (a b : List (Triple ℕ)) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  change (((a ++ b).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem step_run (es : List Edge) (acc : Bits) (k : ℕ) (hk : es.length ≤ k) :
    step^[k] (pack (frames es) acc) =
      pack [] (bitEncode (es.reverse.flatMap gadget) ++ acc) := by
  have hr (x a : Bits) : rest (pack x a) = x := by simp [rest, pack, un_wrap]
  have ha (x a : Bits) : afterFrame (pack x a) = a := by simp [pack]
  induction es generalizing acc k with
  | nil =>
    have hh : step (pack [] acc) = pack [] acc := by rw [step, hr]; rfl
    exact Function.iterate_fixed hh k
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hn : (frames (e :: es)).isEmpty = false := by
        simp [frames, List.isEmpty_eq_false_iff, ← List.length_pos_iff, length_delimit]
      have he : afterFrame (afterFrame (frames (e :: es))) = frames es := by
        simp [frames, List.append_assoc]
      rw [Function.iterate_succ_apply, step, hr, hn, ha, he, emit_spec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih _ _ (by simpa using hk), List.reverse_cons, List.flatMap_append,
        List.flatMap_singleton, encode_append, List.append_assoc]

private def loop (x : Bits) :=
  let s := pack x []
  afterFrame (step^[(bitEncode s).length + 1] s)

private theorem polyLoop : IsPolyTime loop := by
  have hi : IsPolyTime (fun x => pack x []) := polyPack (polyWrap 7) (polyConst [])
  have hh := (hi.comp (IsPolyTime.iterate polyStep 12000 step_size)).comp polyAfterFrame
  simp only [Function.comp_def] at hh
  unfold loop
  exact hh

private theorem loop_spec (es : List Edge) :
    loop (frames es) = bitEncode (es.reverse.flatMap gadget) := by
  have he : es.length ≤ (frames es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      change (e :: es).length ≤ ((delimit (unary e.1) ++ delimit (unary e.2)) ++ frames es).length
      simp only [List.length_cons, List.length_append, length_delimit]
      omega
  have hw := wrap_size 7 (frames es)
  rw [show (2 : ℕ) ^ 7 = 128 by rfl] at hw
  have hk : es.length ≤ (bitEncode (pack (frames es) [])).length + 1 := by
    simp only [pack, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  unfold loop
  dsimp only
  rw [step_run _ _ _ hk, pack, afterFrame_delimit, List.append_nil]

private def convertGraph (x : Bits) :=
  delimit (firstFrame (expand x) ++ List.replicate 5 true) ++ loop (afterFrame (expand x))

private theorem polyConvert : IsPolyTime convertGraph := by
  have h : IsPolyTime expand := polyScan _ _ _
  have hh := polyPack (polyAppend (h.comp polyFirstFrame) (polyConst (List.replicate 5 true)))
    ((h.comp polyAfterFrame).comp polyLoop)
  simp only [Function.comp_def] at hh
  exact hh

private theorem convert_spec (n : ℕ) (es : List Edge) :
    convertGraph (encodeE n es) = bitEncode (target n es) := by
  rw [convertGraph, expand_graph, firstFrame_delimit, afterFrame_delimit, loop_spec]
  change _ = delimit (bitEncode (label (7 * n + 4))) ++ bitEncode (es.reverse.flatMap gadget)
  rw [code, unary, ← List.replicate_add]

private theorem correct (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = betweennessDec (convertGraph (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, convert_spec]
  simp only [and_iff_right hr, colorable_iff_exists_colProper hb, betweennessDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun ⟨c, hc⟩ => forward n es hr c hc, fun h => backward n es h.2⟩

end Helpers

open Cslib.Complexity.Karp

/-- **SAT reduces to BETWEENNESS.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BETWEENNESS; M. Opatrny, "Total ordering problem" (1979). -/
public theorem satDec_polyManyOneRed_betweenness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec betweennessDec
    := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply correct
    decide

end MetaMathlibExt.Complexity.NPComplete.Betweenness
