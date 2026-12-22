/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TetravexDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SplitLengths
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Prod

/-!
# A reduction from SAT to Tetravex

We use `reduceCol` and build a square with a row for each edge (repeating a palette edge
as padding). Each row has six bands, one for each ordered pair of distinct colors. Within
a band each vertex has a marker and three color tiles. A marker for an endpoint demands
that the next tile display the corresponding color of the pair. Vertical labels synchronize
the markers and colors across rows. Thus any whole band gives a coloring, even if the
solution does not place exactly three color tiles after each marker.

Conversely the six permutations of a proper coloring give six bands. On each edge they
use each ordered pair once, so this places precisely the given tiles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Karp PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair polyScan scan)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

private abbrev Bits := List Bool
private abbrev Tile := ℕ × ℕ × ℕ × ℕ
private abbrev Edge := ℕ × ℕ
private abbrev U (n : ℕ) := List.replicate n false

/-! ### Concatenate polynomial-time outputs over a unary range -/

private theorem polySelf : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def Unary (f : Bits → ℕ) := IsPolyTime (fun s => U (f s))

private theorem uLength {f : Bits → Bits} (hf : IsPolyTime f) : Unary fun x => (f x).length := by
  simpa [Unary, U, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem uAdd {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => f x + g x := by
  simpa only [Unary, U, List.replicate_add] using polyAppend hf hg

private theorem uConst (n : ℕ) : Unary fun _ => n := polyConst _

private theorem uEnc {f : Bits → ℕ} (hf : Unary f) : IsPolyTime fun x => encodeNat (f x) := by
  have h := (IsPolyTime.comp hf polyFramedLength).comp polyFirstFrame
  simpa [Function.comp_def, U, show ∀ b, firstFrame (delimit b) = b from fun b => by
    simpa using firstFrame_delimit b []] using h

-- At remaining count i the padding has length z * p(z), z = |δ(x)| + i. Each decrement
-- frees enough space for the next block. A guard also bounds growth on malformed states.
private noncomputable def state (p : Polynomial ℕ) (x k acc : Bits) :=
  delimit x ++ (delimit k ++ (delimit (U ((Polynomial.X * p).eval (delimit x ++ k).length)) ++ acc))

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private noncomputable def advance (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) :=
  let x := firstFrame s
  let k := (firstFrame (afterFrame s)).tail
  state p x k (f x k.length ++ output s)

private noncomputable def step (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) :=
  if (firstFrame (afterFrame s)).isEmpty then s else
    if decide ((advance p f s).length ≤ s.length) then advance p f s else s

private theorem polyState (p : Polynomial ℕ) {x k a : Bits → Bits}
    (hx : IsPolyTime x) (hk : IsPolyTime k) (ha : IsPolyTime a) :
    IsPolyTime fun s => state p (x s) (k s) (a s) :=
  polyPack hx (polyPack hk (polyPack ((polyPack hx hk).comp (polySize _)) ha))

private theorem polyOutput : IsPolyTime output :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyStep (p : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) : IsPolyTime (step p f) := by
  have hk := polyAfterFrame.comp polyFirstFrame
  have ht := hk.comp polyTail
  have hb := (polyPack polyFirstFrame ht).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hb
  have ha : IsPolyTime (advance p f) := polyState p polyFirstFrame ht (polyAppend hb polyOutput)
  exact polyIte (hk.comp polyIsEmpty) polySelf
    (polyIte ((polyPair polySelf ha).comp polyLengthLe) ha polySelf)

private theorem runStep (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (x : Bits)
    (hb : ∀ i, (f x i).length ≤ p.eval ((delimit x).length + i)) (k i : ℕ) (a : Bits)
    (hi : i ≤ k) :
    output ((step p f)^[k] (state p x (U i) a)) = (List.range i).flatMap (f x) ++ a := by
  induction k generalizing i a with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [output, state]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases i with
    | zero =>
      have hz : step p f (state p x (U 0) a) = state p x (U 0) a := by
        simp [step, state, U]
      rw [hz, ih 0 a (by omega)]
    | succ i =>
      let s := state p x (U (i + 1)) a
      have he : advance p f s = state p x (U i) (f x i ++ a) := by
        simp [advance, s, output, state, U, List.replicate_succ]
      have hl : (advance p f s).length ≤ s.length := by
        rw [he]
        have hm := Nat.mul_le_mul_left ((delimit x).length + i)
          (TM2Composition.eval_mono p (Nat.le_succ ((delimit x).length + i)))
        have hp := (hb i).trans (TM2Composition.eval_mono p (Nat.le_succ _))
        simp only [s, state, U, List.length_append, List.length_replicate, Polynomial.eval_mul,
          Polynomial.eval_X, Nat.add_succ, Nat.succ_mul, length_delimit] at hm hp ⊢
        omega
      have hs : step p f s = state p x (U i) (f x i ++ a) := by
        have hn : (firstFrame (afterFrame s)).isEmpty = false := by
          simp [s, state, U, List.replicate_succ]
        simp only [step, hn, Bool.false_eq_true, ↓reduceIte, decide_eq_true hl]
        exact he
      rw [hs, ih i _ (by omega), List.range_succ]
      simp

private theorem polyRange {n : Bits → ℕ} {f : Bits → ℕ → Bits} (hn : Unary n)
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime fun s => (List.range (n s)).flatMap (f s) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let init := fun x => state p x (U (n x)) []
  have hinit : IsPolyTime init := polyState p polySelf hn (polyConst [])
  have hit := (polyStep p hf).iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · omega
    · split
      · rename_i h; simp only [decide_eq_true_eq] at h; omega
      · omega
  convert (hinit.comp hit).comp polyOutput using 2 with x
  have hb (i : ℕ) : (f x i).length ≤ p.eval ((delimit x).length + i) := by
    simpa [U] using hp (delimit x ++ U i)
  have hi : n x ≤ (bitEncode (init x)).length + 1 := by
    simp only [init, state, U, length_bitEncode_bits, List.length_append, length_delimit,
      List.length_replicate]; omega
  simpa [Function.comp_def, init] using (runStep p f x hb _ _ [] hi).symm

/-! ### Read the unary graph a row at a time -/

private def frames := scan (fun _ b => ((), if b then [true, false] else [false])) (fun _ => []) ()

private theorem frames_unary (n : ℕ) (r : Bits) :
    frames (List.replicate n true ++ false :: r) = delimit (U n) ++ frames r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [frames, scan, U, List.replicate_succ, delimit, List.cons_append,
      List.nil_append, ↓reduceIte, List.cons.injEq, true_and] at ih ⊢
    exact ih

private def ends (es : List Edge) := es.flatMap fun e => [U e.1, U e.2]

private theorem frames_graph (n : ℕ) (es : List Edge) :
    frames (encodeE n es) = ((U n :: ends es).map delimit).flatten := by
  unfold encodeE
  rw [frames_unary, List.map_cons, List.flatten_cons]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      frames_unary, ends, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]

private def getNum (s : Bits) (i : ℕ) := (frameAt (encodeNat i) (frames s)).length

-- Beyond the edge list both fields are empty. Substitute the palette edge (0, 1);
-- the graphs emitted by reduceCol contain it and have no loops.
private def edge (s : Bits) (y : ℕ) : Edge :=
  let u := getNum s (y + y + 1)
  let v := getNum s (y + y + 2)
  if u = v then (0, 1) else (u, v)

private theorem ends_get (es : List Edge) (y : ℕ) :
    ((ends es).getD (y + y) [], (ends es).getD (y + y + 1) []) =
      match es[y]? with
      | none => ([], [])
      | some e => (U e.1, U e.2) := by
  induction es generalizing y with
  | nil => simp [ends, List.getD_eq_getElem?_getD]
  | cons e es ih =>
    cases y with
    | zero => rfl
    | succ y =>
      rw [show y + 1 + (y + 1) = y + y + 2 by omega]
      exact ih y

private theorem edge_graph (n : ℕ) (es : List Edge) (y : ℕ)
    (hd : ∀ e ∈ es, e.1 ≠ e.2) : edge (encodeE n es) y = es.getD y (0, 1) := by
  have hg (i : ℕ) : getNum (encodeE n es) (i + 1) = ((ends es).getD i []).length := by
    simp only [getNum, frameAt, frames_graph, undelimitBlocks_flatten_delimit]
    simp
  have h := ends_get es y
  simp only [edge, hg, List.getD_eq_getElem?_getD (l := es)]
  cases he : es[y]? with
  | none => rw [he] at h; rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]; rfl
  | some e =>
    rw [he] at h
    have hn := hd e (List.mem_of_getElem? he)
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
    simp [U, hn]

private theorem uEq {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun s => decide (a s = b s) := by
  simpa using polyNatEq (uEnc ha) (uEnc hb)

private theorem uIf {a b : Bits → ℕ} {c : Bits → Bool} (hc : IsPolyTime c) (ha : Unary a)
    (hb : Unary b) : Unary fun s => if c s then a s else b s := by
  unfold Unary
  convert polyIte hc ha hb using 2 with s
  simp only [apply_ite U]

private theorem uEdge {x : Bits → Bits} {y : Bits → ℕ} (hx : IsPolyTime x) (hy : Unary y) :
    Unary (fun s => (edge (x s) (y s)).1) ∧ Unary (fun s => (edge (x s) (y s)).2) := by
  have hs : IsPolyTime (fun s => frames (x s)) := hx.comp (polyScan _ _ _)
  have h (i : ℕ) : Unary fun s => getNum (x s) (y s + y s + i) :=
    uLength (polyFrameAt (uEnc (uAdd (uAdd hy hy) (uConst i))) hs)
  have hc := uEq (h 1) (h 2)
  constructor
  · convert uIf hc (uConst 0) (h 1) using 1
    funext s; simp [edge, apply_ite Prod.fst]
  · convert uIf hc (uConst 1) (h 2) using 1
    funext s; simp [edge, apply_ite Prod.snd]

/-! ### The tiles -/

private abbrev Color := Fin 3
private abbrev Pair := Color × Color
private def pairs : List Pair := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
private def colors : List Color := [0, 1, 2]

-- A final high bit makes every tuple a canonical binary integer.
private def key (a b c d : ℕ) := decodeNat (bitEncode (a, b, c, d) ++ [true])

private theorem encKey (a b c d : ℕ) :
    encodeNat (key a b c d) = bitEncode (a, b, c, d) ++ [true] :=
  (SatVerifier.encodeNat_decodeNat_eq_iff _).2 (Or.inr (by simp))

private theorem key_inj {a b c d i j k l : ℕ} (h : key a b c d = key i j k l) :
    a = i ∧ b = j ∧ c = k ∧ d = l := by
  have hh := congrArg encodeNat h
  rw [encKey, encKey, List.append_cancel_right_eq] at hh
  simpa using congrArg (bitDecode (α := Tile)) hh

private def wire (r : ℕ) (p : Pair) (c : ℕ) := key r p.1 p.2 c

private theorem wire_inj {r r' c c' : ℕ} {p q : Pair} (h : wire r p c = wire r' q c') :
    r = r' ∧ p = q ∧ c = c' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := key_inj h
  exact ⟨h₁, Prod.ext (Fin.ext h₂) (Fin.ext h₃), h₄⟩

private def piece (y l r c a b : ℕ) : Tile := (key y l r c, b, key (y + 1) l r c, a)

-- Color 3 is the neutral message. Only the requested color can answer a nonneutral
-- message, and every signal tile clears the message on its right.
private def want (e : Edge) (p : Pair) (i : ℕ) : ℕ :=
  if i = e.1 then p.1.val else if i = e.2 then p.2.val else 3

-- Ranks increase by one at the start and each marker, stay put at the signals, and
-- fall back to zero at the stop. Both vertical sides record the two horizontal ranks.
private def start (y : ℕ) (p : Pair) := piece y 0 1 3 0 (wire 1 p 3)
private def stop (n y : ℕ) (p : Pair) := piece y (n + 1) 0 3 (wire (n + 1) p 3) 0
private def marker (y : ℕ) (e : Edge) (p : Pair) (i : ℕ) :=
  piece y (i + 1) (i + 2) 3 (wire (i + 1) p 3) (wire (i + 2) p (want e p i))
private def signal (y : ℕ) (e : Edge) (p : Pair) (i : ℕ) (c : Color) :=
  piece y (i + 2) (i + 2) c (wire (i + 2) p (if want e p i = c.val then c.val else 3))
    (wire (i + 2) p 3)

private def group (y : ℕ) (e : Edge) (p : Pair) (cs : ℕ → List Color) (i : ℕ) :=
  marker y e p i :: (cs i).map (signal y e p i)

private def band (n y : ℕ) (e : Edge) (p : Pair) (cs : ℕ → List Color) :=
  start y p :: ((List.range n).flatMap (group y e p cs) ++ [stop n y p])

private def row (n y : ℕ) (e : Edge) := pairs.flatMap fun p => band n y e p (fun _ => colors)
private def side (n : ℕ) := 6 * (4 * n + 2)
private def board (n : ℕ) (E : ℕ → Edge) : TetravexInstance :=
  (side n, (List.range (side n)).flatMap fun y => row n y (E y))

/-! ### Polynomial time of the board construction -/

private def Enc {α : Type} [BitstringEncoding α] (f : Bits → α) :=
  IsPolyTime fun s => bitEncode (f s)

private theorem encTuple {a b c d : Bits → ℕ} (ha : Enc a) (hb : Enc b) (hc : Enc c)
    (hd : Enc d) : Enc fun s => (a s, b s, c s, d s) :=
  polyPack ha (polyPack hb (polyPack hc hd))

private theorem eKey {a b c d : Bits → ℕ} (ha : Unary a) (hb : Unary b) (hc : Unary c)
    (hd : Unary d) : Enc fun s => key (a s) (b s) (c s) (d s) := by
  change IsPolyTime fun s => encodeNat (key (a s) (b s) (c s) (d s))
  simp only [encKey]
  have ht : Enc fun s => (a s, b s, c s, d s) :=
    encTuple (uEnc ha) (uEnc hb) (uEnc hc) (uEnc hd)
  exact polyAppend ht (polyConst _)

private theorem eWire {r c : Bits → ℕ} (p : Pair) (hr : Unary r) (hc : Unary c) :
    Enc fun s => wire (r s) p (c s) := eKey hr (uConst _) (uConst _) hc

private theorem ePiece {y l r a b : Bits → ℕ} (c : ℕ) (hy : Unary y) (hl : Unary l)
    (hr : Unary r) (ha : Enc a) (hb : Enc b) :
    Enc fun s => piece (y s) (l s) (r s) c (a s) (b s) :=
  encTuple (eKey hy hl hr (uConst _)) hb (eKey (uAdd hy (uConst 1)) hl hr (uConst _)) ha

private theorem eCons {t : Bits → Tile} {ts : Bits → List Tile} (ht : Enc t) (hs : Enc ts) :
    Enc fun s => t s :: ts s := polyPack ht hs

private theorem eNil : Enc (fun _ => ([] : List Tile)) := polyConst _

private theorem eAppend {a b : Bits → List Tile} (ha : Enc a) (hb : Enc b) :
    Enc fun s => a s ++ b s := by
  unfold Enc at *
  simp only [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append] at *
  exact polyAppend ha hb

private theorem eRange {n : Bits → ℕ} {f : Bits → ℕ → List Tile} (hn : Unary n)
    (hf : Enc fun s => f (firstFrame s) (afterFrame s).length) :
    Enc fun s => (List.range (n s)).flatMap (f s) := by
  unfold Enc at *
  simp only [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc] at *
  exact polyRange (f := fun s i => (f s i).flatMap fun t => delimit (bitEncode t)) hn hf

private theorem eGroup {y i : Bits → ℕ} {e : Bits → Edge} (p : Pair) (hy : Unary y)
    (hi : Unary i) (hu : Unary fun s => (e s).1) (hv : Unary fun s => (e s).2) :
    Enc fun s => group (y s) (e s) p (fun _ => colors) (i s) := by
  have hw : Unary fun s => want (e s) p (i s) := by
    simpa [want] using uIf (uEq hi hu) (uConst p.1.val)
      (uIf (uEq hi hv) (uConst p.2.val) (uConst 3))
  have h₁ := uAdd hi (uConst 1)
  have h₂ := uAdd hi (uConst 2)
  have hs (c : Color) : Enc fun s => signal (y s) (e s) p (i s) c := by
    have hc : Unary fun s => if want (e s) p (i s) = c.val then c.val else 3 := by
      simpa using uIf (uEq hw (uConst c.val)) (uConst c.val) (uConst 3)
    exact ePiece c hy h₂ h₂ (eWire p h₂ hc) (eWire p h₂ (uConst 3))
  exact eCons (ePiece 3 hy h₁ h₂ (eWire p h₁ (uConst 3)) (eWire p h₂ hw))
    (eCons (hs 0) (eCons (hs 1) (eCons (hs 2) eNil)))

private theorem eBand {x : Bits → Bits} {y : Bits → ℕ} (p : Pair) (hx : IsPolyTime x)
    (hy : Unary y) :
    Enc fun s => band (x s).length (y s) (edge (x s) (y s)) p (fun _ => colors) := by
  have hn := uLength hx
  have h := uAdd hn (uConst 1)
  have hz : Enc (fun _ => (0 : ℕ)) := polyConst _
  refine eCons (ePiece 3 hy (uConst 0) (uConst 1) hz (eWire p (uConst 1) (uConst 3)))
    (eAppend (eRange (f := fun s => group (y s) (edge (x s) (y s)) p (fun _ => colors)) hn ?_)
      (eCons (ePiece 3 hy h (uConst 0) (eWire p h (uConst 3)) hz) eNil))
  have hy' : Unary fun s => y (firstFrame s) := polyFirstFrame.comp hy
  have he := uEdge (polyFirstFrame.comp hx) hy'
  exact eGroup p hy' (uLength polyAfterFrame) he.1 he.2

private theorem eRow {x : Bits → Bits} {y : Bits → ℕ} (hx : IsPolyTime x) (hy : Unary y) :
    Enc fun s => row (x s).length (y s) (edge (x s) (y s)) := by
  unfold row
  generalize pairs = ps
  induction ps with
  | nil => exact eNil
  | cons p ps ih => exact eAppend (eBand p hx hy) ih

private def emit (s : Bits) := bitEncode (board s.length (edge s))

private theorem polyEmit : IsPolyTime emit := by
  have hn : Unary fun s : Bits => side s.length := by
    have mul (k : ℕ) {f : Bits → ℕ} (hf : Unary f) : Unary fun s => k * f s := by
      induction k with
      | zero => simpa using uConst 0
      | succ k ih => simpa only [Nat.succ_mul] using uAdd ih hf
    exact mul 6 (uAdd (mul 4 (uLength polySelf)) (uConst 2))
  exact polyPack (uEnc hn) (eRange (f := fun s y => row s.length y (edge s y)) hn
    (eRow polyFirstFrame (uLength polyAfterFrame)))

/-! ### Placing a permutation of the tiles -/

private theorem row_length (n y : ℕ) (e : Edge) : (row n y e).length = side n := by
  have hb (p : Pair) : (band n y e p (fun _ => colors)).length = 4 * n + 2 := by
    unfold band
    rw [List.length_cons, List.length_append, List.length_flatMap_range n 4 _
      (fun _ _ => rfl)]
    simp [Nat.mul_comm]
  simp only [row, pairs, List.flatMap_cons, List.flatMap_nil, List.length_append, hb,
    List.length_nil, side]
  omega

private theorem wellFormed (n : ℕ) (E : ℕ → Edge) : WellFormed (board n E) :=
  List.length_flatMap_range _ _ _ fun y _ => row_length n y _

private def Path (a : ℕ) (ts : List Tile) (b : ℕ) : Prop :=
  ts.map (fun t => t.2.2.2) ++ [b] = a :: ts.map (fun t => t.2.1)

private theorem Path.join {a b c : ℕ} {ts us : List Tile} (ht : Path a ts b)
    (hu : Path b us c) : Path a (ts ++ us) c := by
  unfold Path at *
  rw [List.map_append, List.append_assoc, hu, ← List.singleton_append,
    ← List.append_assoc, ht, List.cons_append, List.map_append]

private theorem Path.matching {a b : ℕ} {ts : List Tile} (ht : Path a ts b)
    (i : ℕ) (hi : i + 1 < ts.length) : ts[i].2.1 = ts[i + 1].2.2.2 := by
  unfold Path at ht
  have h := congrArg (fun xs => xs[i + 1]?) ht
  simpa [List.getElem?_append_left (show i + 1 < (ts.map (fun t => t.2.2.2)).length by simpa),
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < ts.length by omega)]
    using h.symm

private theorem realize {m : ℕ} {ts : List Tile} (rs : ℕ → List Tile)
    (hl : ∀ y < m, (rs y).length = m) (hp : ((List.range m).flatMap rs).Perm ts)
    (hh : ∀ y < m, Path 0 (rs y) 0)
    (hv : ∀ y, y + 1 < m → (rs y).map (fun t => t.2.2.1) = (rs (y + 1)).map Prod.fst) :
    TetravexFeasible (m, ts) := by
  let tile := fun j => ts.getD j (0, 0, 0, 0)
  have hm : (List.range ts.length).map tile = ts := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [tile, List.getElem?_eq_getElem hi]
  have hperm : ((List.range m).flatMap rs).Perm ((List.range ts.length).map tile) := by rwa [hm]
  have hrel := congrFun (congrFun (List.eq_map_comp_perm tile) ((List.range m).flatMap rs))
    (List.range ts.length)
  replace hperm := Eq.mpr hrel hperm
  obtain ⟨idx, hidx, hpi⟩ := hperm
  have hlen : idx.length = m * m := by
    simpa [List.length_flatMap_range m m rs hl] using congrArg List.length hidx.symm
  have hlt (x y : ℕ) (hx : x < m) (hy : y < m) : y * m + x < idx.length := by
    rw [hlen]
    exact (Nat.add_lt_add_left hx _).trans_le (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hy)
  let f := fun x y => idx.getD (y * m + x) 0
  have hat (x y : ℕ) (hx : x < m) (hy : y < m) : tile (f x y) = (rs y)[x]'(by rwa [hl y hy]) := by
    have h := List.extract_flatMap_range m m rs hl hy
    rw [hidx] at h
    have hg := congrArg (fun xs => xs[x]?) h
    have hj := hlt x y hx hy
    simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.getElem?_take,
      hx, ↓reduceIte, List.getElem?_drop, List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show x < (rs y).length by rwa [hl y hy]), Option.map_some,
      Option.some.injEq] at hg
    simpa only [f, List.getD_eq_getElem _ _ hj] using hg
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hi := hlt x y hx hy
    have hf : f x y = idx[y * m + x] := List.getD_eq_getElem _ _ hi
    rw [hf]
    exact List.mem_range.mp (hpi.mem_iff.mp (List.getElem_mem hi))
  · intro x hx y hy z hz w hw he
    change x < m at hx
    change z < m at hz
    simp only [f, List.getD_eq_getElem _ _ (hlt x y hx hy),
      List.getD_eq_getElem _ _ (hlt z w hz hw)] at he
    have heq := (hpi.nodup_iff.mpr List.nodup_range).getElem_inj_iff.mp he
    have hyw : y = w := by
      rcases lt_trichotomy y w with h | h | h
      · have := Nat.mul_le_mul_right m h; rw [Nat.succ_mul] at this; omega
      · exact h
      · have := Nat.mul_le_mul_right m h; rw [Nat.succ_mul] at this; omega
    subst w
    exact ⟨by omega, rfl⟩
  · intro x y hx hy
    change x + 1 < m at hx
    change (tile (f x y)).2.1 = (tile (f (x + 1) y)).2.2.2
    rw [hat x y (by omega) hy, hat _ _ hx hy]
    exact (hh y hy).matching x (by rwa [hl y hy])
  · intro x y hx hy
    change y + 1 < m at hy
    have hy' : y < m := by omega
    change x < m at hx
    change (tile (f x y)).2.2.1 = (tile (f x (y + 1))).1
    rw [hat x _ hx hy', hat x _ hx hy]
    have hg := congrArg (fun xs => xs[x]?) (hv y hy)
    simpa [List.getElem?_eq_getElem (show x < (rs y).length by rwa [hl y hy']),
      List.getElem?_eq_getElem (show x < (rs (y + 1)).length by rwa [hl _ hy])] using hg

/-! ### Six copies of a coloring -/

private def twist (p : Pair) (c : Color) : Color :=
  if c = 0 then p.1 else if c = 1 then p.2 else 0 - p.1 - p.2

private def shift (c : Color) : List Color := [c, c + 1, c + 2]

private theorem shift_perm : ∀ c, (shift c).Perm colors := by decide

private theorem pair_perm : ∀ a b : Color, a ≠ b →
    (pairs.map (fun p => (twist p a, twist p b))).Perm pairs := by decide

private theorem pair_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := by decide

private def paint (n y : ℕ) (e : Edge) (f : ℕ → Color) (p : Pair) :=
  band n y e (twist p (f e.1), twist p (f e.2)) (fun i => shift (twist p (f i)))

private def painted (n y : ℕ) (e : Edge) (f : ℕ → Color) := pairs.flatMap (paint n y e f)

private theorem paint_perm (n y : ℕ) (e : Edge) (f : ℕ → Color) (h : f e.1 ≠ f e.2) :
    (painted n y e f).Perm (row n y e) := by
  have hp := (pair_perm _ _ h).flatMap_right (fun p => band n y e p (fun _ => colors))
  rw [List.flatMap_map] at hp
  refine List.Perm.trans (List.Perm.flatMap_left pairs ?_) hp
  intro p _
  unfold paint band
  apply List.Perm.cons
  apply List.Perm.append_right
  apply List.Perm.flatMap_left
  intro i _
  exact List.Perm.cons _ ((shift_perm _).map _)

private theorem group_path (y : ℕ) (e : Edge) (p : Pair) (cs : ℕ → Color) (i : ℕ)
    (hw : want e p i = 3 ∨ want e p i = (cs i).val) :
    Path (wire (i + 1) p 3) (group y e p (fun j => shift (cs j)) i) (wire (i + 2) p 3) := by
  have hd : ∀ a : Color, a.val ≠ (a + 1).val ∧ a.val ≠ (a + 2).val := by decide
  have ht : ∀ a : Color, 3 ≠ a.val := by decide
  rcases hw with hw | hw <;>
    simp [Path, group, marker, signal, piece, shift, hw, ht, (hd _).1, (hd _).2]

private theorem paint_path (n y : ℕ) (e : Edge) (f : ℕ → Color) (p : Pair) :
    Path 0 (paint n y e f p) 0 := by
  let q := (twist p (f e.1), twist p (f e.2))
  let g := fun i => twist p (f i)
  have h (k : ℕ) : Path (wire 1 q 3)
      ((List.range k).flatMap (group y e q (fun i => shift (g i)))) (wire (k + 1) q 3) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      apply ih.join
      apply group_path
      unfold want
      split
      · subst k; exact Or.inr rfl
      · split
        · subst k; exact Or.inr rfl
        · exact Or.inl rfl
  have hs : Path 0 [start y q] (wire 1 q 3) := rfl
  have ht : Path (wire (n + 1) q 3) [stop n y q] 0 := rfl
  exact hs.join ((h n).join ht)

private theorem painted_path (n y : ℕ) (e : Edge) (f : ℕ → Color) :
    Path 0 (painted n y e f) 0 := by
  unfold painted
  generalize pairs = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (paint_path n y e f p).join ih

private theorem painted_vertical (n y : ℕ) (e e' : Edge) (f : ℕ → Color) :
    (painted n y e f).map (fun t => t.2.2.1) = (painted n (y + 1) e' f).map Prod.fst := by
  simp only [painted, paint, band, List.map_flatMap, List.map_cons, List.map_append,
    List.map_nil, group, List.map_map, Function.comp_def, start, stop, marker, signal, piece]

private theorem complete (n : ℕ) (E : ℕ → Edge) (f : ℕ → Color)
    (hf : ∀ y < side n, f (E y).1 ≠ f (E y).2) : TetravexFeasible (board n E) := by
  refine realize (m := side n) (ts := (board n E).2) (fun y => painted n y (E y) f)
    (fun y hy => (paint_perm n y _ f (hf y hy)).length_eq.trans (row_length n y _))
    (List.Perm.flatMap_left _ fun y hy => paint_perm n y _ f (hf y (List.mem_range.mp hy)))
    (fun y _ => painted_path n y _ f) (fun y _ => painted_vertical n y _ _ f)

/-! ### Reading the ranks, colors and horizontal messages -/

-- The boundary between successive bands carries 0 rather than a pair.
private def link (r : ℕ) (p : Pair) (a : ℕ) := if r = 0 then 0 else wire r p a

private theorem link_inj {r s a b : ℕ} {p q : Pair} (h : link r p a = link s q b) :
    r = s ∧ (r ≠ 0 → p = q ∧ a = b) := by
  have hn (k : ℕ) (u : Pair) (v : ℕ) : wire k u v ≠ 0 := by
    intro he
    have := congrArg encodeNat he
    unfold wire at this
    rw [encKey] at this
    exact List.append_ne_nil_of_right_ne_nil _ (by simp) this
  unfold link at h
  split at h <;> split at h
  · exact ⟨by omega, by simp_all⟩
  · exact (hn _ _ _ h.symm).elim
  · exact (hn _ _ _ h).elim
  · exact ⟨(wire_inj h).1, fun _ => (wire_inj h).2⟩

private structure Info where
  y : ℕ
  l : ℕ
  r : ℕ
  c : ℕ
  p : Pair
  a : ℕ
  b : ℕ
  deriving Inhabited

private def Info.tile (d : Info) := piece d.y d.l d.r d.c (link d.l d.p d.a) (link d.r d.p d.b)

private structure Valid (n : ℕ) (E : ℕ → Edge) (d : Info) : Prop where
  height : d.y < side n
  distinct : d.p.1 ≠ d.p.2
  rise : d.r ≤ d.l + 1
  reset : d.r = 0 → d.l = n + 1
  request : ∀ i, d.l = i + 1 → d.r = i + 2 → d.b = want (E d.y) d.p i
  answer : d.a ≠ 3 → d.c = d.a

private theorem classify {n : ℕ} {E : ℕ → Edge} {t : Tile} (h : t ∈ (board n E).2) :
    ∃ d : Info, Valid n E d ∧ t = d.tile := by
  obtain ⟨y, hy, ht⟩ := List.mem_flatMap.mp h
  have hlt := List.mem_range.mp hy
  obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp ht
  have hne := pair_ne p hp
  rw [band, List.mem_cons, List.mem_append, List.mem_singleton] at hb
  rcases hb with rfl | hg | rfl
  · refine ⟨⟨y, 0, 1, 3, p, 3, 3⟩, ⟨hlt, hne, le_rfl, ?_, ?_, ?_⟩, rfl⟩ <;> simp
  · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hg
    rw [group, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨c, _, rfl⟩
    · refine ⟨⟨y, i + 1, i + 2, 3, p, 3, want (E y) p i⟩,
        ⟨hlt, hne, le_rfl, ?_, ?_, ?_⟩, rfl⟩ <;> simp
    · refine ⟨⟨y, i + 2, i + 2, c, p, if want (E y) p i = c.val then c.val else 3, 3⟩,
        ⟨hlt, hne, Nat.le_succ _, ?_, ?_, ?_⟩, rfl⟩
      · simp
      · intro j h₁ h₂; dsimp only at h₁ h₂; omega
      · dsimp only; split <;> simp
  · refine ⟨⟨y, n + 1, 0, 3, p, 3, 3⟩, ⟨hlt, hne, Nat.zero_le _, ?_, ?_, ?_⟩, rfl⟩ <;> simp

private theorem covers {m : ℕ} {ts : List Tile} (hl : ts.length = m * m) (f : ℕ → ℕ → ℕ)
    (hb : ∀ x < m, ∀ y < m, f x y < ts.length)
    (hi : ∀ x < m, ∀ y < m, ∀ z < m, ∀ w < m, f x y = f z w → x = z ∧ y = w)
    {t : Tile} (ht : t ∈ ts) : ∃ x < m, ∃ y < m, ts.getD (f x y) (0, 0, 0, 0) = t := by
  let F : Fin m × Fin m → Fin ts.length := fun q =>
    ⟨f q.1 q.2, hb _ q.1.isLt _ q.2.isLt⟩
  have hf : Function.Injective F := by
    intro a b he
    obtain ⟨h₁, h₂⟩ := hi _ a.1.isLt _ a.2.isLt _ b.1.isLt _ b.2.isLt (congrArg Fin.val he)
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  have hs := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hf, by simp [hl]⟩).2
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨a, ha⟩ := hs ⟨j, hj⟩
  refine ⟨_, a.1.isLt, _, a.2.isLt, ?_⟩
  rw [show f a.1 a.2 = j from congrArg Fin.val ha, List.getD_eq_getElem _ _ hj]

-- A square of side m has no room to shift a chain of m consecutive ranks in [0,m).
private theorem aligned {m : ℕ} (d : ℕ → Info) (hb : ∀ y < m, (d y).y < m)
    (hv : ∀ y, y + 1 < m → (d y).tile.2.2.1 = (d (y + 1)).tile.1)
    (y : ℕ) (hy : y < m) : (d y).y = y ∧ (d y).l = (d 0).l ∧ (d y).r = (d 0).r ∧
      (d y).c = (d 0).c := by
  have h (k : ℕ) (hk : k < m) : (d k).y = (d 0).y + k ∧ (d k).l = (d 0).l ∧
      (d k).r = (d 0).r ∧ (d k).c = (d 0).c := by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨ha, hl, hr, hc⟩ := ih (by omega)
      obtain ⟨h₁, h₂, h₃, h₄⟩ := key_inj (hv k hk)
      exact ⟨by omega, h₂.symm.trans hl, h₃.symm.trans hr, h₄.symm.trans hc⟩
  have := (h (m - 1) (by omega)).1
  have := hb (m - 1) (by omega)
  exact ⟨by have := (h y hy).1; omega, (h y hy).2⟩

private structure Layout (n : ℕ) (E : ℕ → Edge) where
  d : ℕ → ℕ → Info
  valid : ∀ x < side n, ∀ y < side n, Valid n E (d x y)
  down : ∀ x < side n, ∀ y < side n, (d x y).y = y ∧ (d x y).l = (d x 0).l ∧
    (d x y).r = (d x 0).r ∧ (d x y).c = (d x 0).c
  across : ∀ x y, x + 1 < side n → y < side n →
    (d x y).r = (d (x + 1) y).l ∧ ((d x y).r ≠ 0 →
      (d x y).p = (d (x + 1) y).p ∧ (d x y).b = (d (x + 1) y).a)
  breaks : ∃ a b, a < b ∧ b < side n ∧ (d a 0).r = 0 ∧ (d b 0).r = 0

private theorem layout {n : ℕ} {E : ℕ → Edge} (hf : TetravexFeasible (board n E)) :
    Nonempty (Layout n E) := by
  classical
  obtain ⟨f, hb, hi, hh, hv⟩ := hf
  let t := fun x y => (board n E).2.getD (f x y) (0, 0, 0, 0)
  have h (x y : ℕ) : ∃ d : Info, x < side n → y < side n → Valid n E d ∧ t x y = d.tile := by
    by_cases hxy : x < side n ∧ y < side n
    · have hmem : t x y ∈ (board n E).2 := by
        rw [show t x y = _ from List.getD_eq_getElem _ _ (hb _ hxy.1 _ hxy.2)]
        exact List.getElem_mem _
      obtain ⟨d, hd⟩ := classify hmem
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨default, fun hx hy => (hxy ⟨hx, hy⟩).elim⟩
  choose d hd using h
  have hal (x : ℕ) (hx : x < side n) := aligned (m := side n) (d x)
    (fun y hy => (hd x y hx hy).1.height) (fun y hy => by
      rw [← (hd x y hx (by omega)).2, ← (hd x _ hx hy).2]
      exact hv x y hx hy)
  refine ⟨⟨d, fun x hx y hy => (hd x y hx hy).1, hal, ?_, ?_⟩⟩
  · intro x y hx hy
    have he : (d x y).tile.2.1 = (d (x + 1) y).tile.2.2.2 := by
      rw [← (hd x y (by omega) hy).2, ← (hd _ y hx hy).2]
      exact hh x y hx hy
    exact link_inj he
  · have hz : 0 < side n := by unfold side; omega
    have hs (p : Pair) (hp : p ∈ pairs) :
        ∃ x < side n, (d x 0).r = 0 ∧ (d x 0).tile = stop n 0 p := by
      have ht : stop n 0 p ∈ (board n E).2 := by
        refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hz, ?_⟩
        exact List.mem_flatMap.mpr ⟨p, hp, by simp [band]⟩
      obtain ⟨x, hx, y, hy, he⟩ := covers (m := side n) (wellFormed n E) f hb hi ht
      change t x y = _ at he
      rw [(hd x y hx hy).2] at he
      obtain ⟨hy0, _, hr, _⟩ := key_inj (congrArg Prod.fst he)
      have : y = 0 := (hal x hx y hy).1.symm.trans hy0
      subst y
      exact ⟨x, hx, hr, he⟩
    obtain ⟨a, ha, ra, ta⟩ := hs (0, 1) (by decide)
    obtain ⟨b, hb', rb, tb⟩ := hs (0, 2) (by decide)
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact ⟨a, b, hab, hb', ra, rb⟩
    · have he := congrArg (fun t : Tile => t.2.2.2) (ta.symm.trans tb)
      exact absurd (wire_inj he).2.1 (by decide)
    · exact ⟨b, a, hab, ha, rb, ra⟩

/-! ### Extract a coloring between two consecutive resets -/

namespace Layout

variable {n : ℕ} {E : ℕ → Edge} (g : Layout n E)

private theorem interval : ∃ a b, a < b ∧ b < side n ∧ (g.d a 0).r = 0 ∧
    (g.d b 0).r = 0 ∧ ∀ x, a < x → x < b → (g.d x 0).r ≠ 0 := by
  obtain ⟨a, z, haz, hz, ha, hr⟩ := g.breaks
  have h : ∃ x, a < x ∧ (g.d x 0).r = 0 := ⟨z, haz, hr⟩
  have hb := Nat.find_spec h
  exact ⟨a, Nat.find h, hb.1, lt_of_le_of_lt (Nat.find_min' h ⟨haz, hr⟩) hz, ha,
    hb.2, fun x hx hx' he => Nat.find_min h hx' ⟨hx, he⟩⟩

-- Find the first left rank at least i+2. The preceding tile must be the marker of i.
private theorem crossing {a b : ℕ} (hab : a < b) (hb : b < side n)
    (ha : (g.d a 0).r = 0) (hr : (g.d b 0).r = 0) (i : ℕ) (hi : i < n) :
    ∃ x, a < x ∧ x < b ∧ (g.d x 0).l = i + 1 ∧ (g.d x 0).r = i + 2 := by
  have hz : 0 < side n := by omega
  have hstart := (g.across a 0 (by omega) hz).1
  have hend := (g.valid b hb 0 hz).reset hr
  have h : ∃ k, a < k ∧ i + 2 ≤ (g.d k 0).l := ⟨b, hab, by omega⟩
  obtain ⟨hk, hl⟩ := Nat.find_spec h
  have hkb := Nat.find_min' h (m := b) ⟨hab, by omega⟩
  have hne : Nat.find h ≠ a + 1 := by intro he; rw [he] at hl; omega
  let x := Nat.find h - 1
  have hx : a < x := by unfold x; omega
  have hx' : x + 1 = Nat.find h := by unfold x; omega
  have hsmall : ¬ i + 2 ≤ (g.d x 0).l := fun he =>
    Nat.find_min h (by omega : x < Nat.find h) ⟨hx, he⟩
  have had := (g.across x 0 (by omega) hz).1
  rw [hx'] at had
  have := (g.valid x (by omega) 0 hz).rise
  exact ⟨x, hx, by omega, by omega, by omega⟩

private theorem bandPair {a b : ℕ} (hb : b < side n)
    (hs : ∀ x, a < x → x < b → (g.d x 0).r ≠ 0) {y : ℕ} (hy : y < side n)
    (x : ℕ) (hx : a < x) (hx' : x < b) : (g.d x y).p = (g.d (a + 1) y).p := by
  induction x, hx using Nat.le_induction with
  | base => rfl
  | succ x hx ih =>
    have hne : (g.d x y).r ≠ 0 := by
      rw [(g.down x (by omega) y hy).2.2.1]; exact hs x hx (by omega)
    exact ((g.across x y (by omega) hy).2 hne).1.symm.trans (ih (by omega))

include g in
private theorem colorable (hbnd : ∀ y < side n, (E y).1 < n ∧ (E y).2 < n ∧ (E y).1 ≠ (E y).2) :
    ∃ f : ℕ → Color, ∀ y < side n, f (E y).1 ≠ f (E y).2 := by
  classical
  obtain ⟨a, b, hab, hb, ha, hr, hs⟩ := g.interval
  have hm := g.crossing hab hb ha hr
  choose! pos hpos using hm
  let f := fun i => (⟨(g.d (pos i + 1) 0).c % 3, Nat.mod_lt _ (by decide)⟩ : Color)
  refine ⟨f, fun y hy => ?_⟩
  let p := (g.d (a + 1) y).p
  have hread (i : ℕ) (hi : i < n) (c : Color) (hc : want (E y) p i = c.val) : f i = c := by
    obtain ⟨h₁, h₂, hl, hr'⟩ := hpos i hi
    have hx : pos i < side n := by omega
    have hx' : pos i + 1 < side n := by omega
    obtain ⟨he, hl', hr'', _⟩ := g.down _ hx y hy
    have hright := hr''.trans hr'
    have hq := (g.valid _ hx y hy).request i (hl'.trans hl) hright
    rw [he, g.bandPair hb hs hy _ h₁ h₂, hc] at hq
    have heq := (g.across (pos i) y hx' hy).2 (by omega) |>.2
    have han := (g.valid _ hx' y hy).answer (by omega)
    have hv := (g.down _ hx' y hy).2.2.2
    apply Fin.ext
    change (g.d (pos i + 1) 0).c % 3 = c.val
    rw [← hv, han, ← heq, hq, Nat.mod_eq_of_lt c.isLt]
  obtain ⟨hu, hv, hn⟩ := hbnd y hy
  rw [hread _ hu p.1 (by simp [want]), hread _ hv p.2 (by simp [want, Ne.symm hn])]
  exact (g.valid (a + 1) (by omega) y hy).distinct

end Layout

/-! ### Composition, including undecodable SAT inputs -/

private theorem graphSize (n : ℕ) (es : List Edge) :
    n ≤ (encodeE n es).length ∧ es.length ≤ (encodeE n es).length := by
  have he : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  rw [encodeE_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem graphCorrect (n : ℕ) (es : List Edge) (hp : (0, 1) ∈ es)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = tetravexDec (emit (encodeE n es)) := by
  let s := encodeE n es
  let E := edge s
  obtain ⟨hn, he⟩ := graphSize n es
  have hm (y : ℕ) : E y ∈ es := by
    rw [show E y = es.getD y (0, 1) from edge_graph n es y (fun e h => (hb e h).2.2)]
    by_cases h : y < es.length
    · rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)] using hp
  have hiff : (∃ f, ColProper f es) ↔ TetravexFeasible (board s.length E) := by
    constructor
    · rintro ⟨f, hf⟩
      exact complete _ _ f fun y _ => hf _ (hm y)
    · intro hf
      obtain ⟨g⟩ := layout hf
      obtain ⟨f, hc⟩ := g.colorable fun y _ => by
        obtain ⟨h₁, h₂, h₃⟩ := hb _ (hm y)
        exact ⟨h₁.trans_le hn, h₂.trans_le hn, h₃⟩
      refine ⟨f, fun e h => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_iff_getElem.mp h
      have hs : y < side s.length := by unfold s side; omega
      have heq : E y = es[y] := (edge_graph n es y (fun e h => (hb e h).2.2)).trans
        (List.getD_eq_getElem _ _ hy)
      simpa only [heq] using hc y hs
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', colorable_iff_exists_colProper hb, hiff]
  simp [tetravexDec, emit, bitDecode_bitEncode, wellFormed, s, E]

/-- **SAT reduces to TETRAVEX.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Takenaga and Walsh (2006). -/
public theorem satDec_polyManyOneRed_tetravex :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tetravexDec := by
  refine ⟨emit ∘ reduceCol, isPolyTime_reduceCol.comp polyEmit, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, reduceCol]
  split
  · rename_i φ _
    have h := colGood_colSt φ
    exact graphCorrect _ _ (List.mem_reverse.mpr h.palette.1) fun e he =>
      h.em_lt e (List.mem_reverse.mp he)
  · exact graphCorrect 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.Tetravex
