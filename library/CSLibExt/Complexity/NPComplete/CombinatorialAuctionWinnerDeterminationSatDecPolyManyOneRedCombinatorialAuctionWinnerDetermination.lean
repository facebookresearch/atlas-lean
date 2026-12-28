/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDeterminationDefs

import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to combinatorial auction winner determination

`satDec_polyManyOneRed_combinatorialAuctionWinnerDetermination` gives each vertex of a
three-coloring instance three unit bids. They share a vertex item. Bids for the same color
at opposite ends of an edge share an item indexed by that edge occurrence and color.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination

open Cslib.Complexity.Karp
open ComplexityTheory BitstringEncoding

section Helpers

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def pack (x y : Bits) := delimit x ++ y

private def frames (xs : List Bits) := (xs.map delimit).flatten

private def rest (s : Bits) := pack (firstFrame s) (afterFrame (afterFrame s))

-- Store the input, a padding block and the accumulated output. For an emitter bounded
-- by q, reserve m * q(m) bits at input length m. Consuming one frame frees at least
-- q(m) bits, enough to prepend the next chunk without growing the state.
private def state (p : Polynomial ℕ) (s a : Bits) :=
  pack s (pack (List.replicate (p.eval s.length) false) a)

private def output (s : Bits) := afterFrame (afterFrame s)

private def advance (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) :=
  state p (rest (firstFrame s)) (f (firstFrame s) ++ output s)

-- The guard also controls the length on arbitrary malformed states.
private def step (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) :=
  if (afterFrame (firstFrame s)).isEmpty then s
  else if (advance p f s).length ≤ s.length then advance p f s else s

private theorem polyStep (p : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (step p f) := by
  have hr : IsPolyTime rest := polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)
  have ht := polyFirstFrame.comp hr
  have ha : IsPolyTime (advance p f) := polyPack ht (polyPack (ht.comp (polySize p))
    (polyAppend (polyFirstFrame.comp hf) (polyAfterFrame.comp polyAfterFrame)))
  have h := polyIte ((polyPair polyId ha).comp polyLengthLe) ha polyId
  simp only [Function.comp_def, decide_eq_true_eq] at h
  exact polyIte ((polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty) polyId h

-- Each call sees the fixed context and the unprocessed suffix. Prepending the chunks
-- puts them in increasing order of the number of frames remaining after the current one.
private def collect (f : Bits → Bits) (c : Bits) : List Bits → Bits
  | [] => []
  | x :: xs => collect f c xs ++ f (pack c (frames (x :: xs)))

private theorem runCollect {f : Bits → Bits} {q : Polynomial ℕ}
    (hq : ∀ s, (f s).length ≤ q.eval s.length) (c : Bits) (xs : List Bits)
    (a : Bits) (k : ℕ) (hk : xs.length ≤ k) :
    output ((step (Polynomial.X * q) f)^[k]
      (state (Polynomial.X * q) (pack c (frames xs)) a)) = collect f c xs ++ a := by
  induction xs generalizing a k with
  | nil =>
    have h : step (Polynomial.X * q) f (state (Polynomial.X * q) (pack c (frames [])) a) =
        state (Polynomial.X * q) (pack c (frames [])) a := by
      simp only [step, state, pack, firstFrame_delimit, afterFrame_delimit]
      rfl
    rw [Function.iterate_fixed h]
    simp [output, state, pack, collect]
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let s := pack c (frames (x :: xs))
      let t := pack c (frames xs)
      have hl : t.length + 1 ≤ s.length := by
        simp [s, t, pack, frames, length_delimit]
      have hp : t.length * q.eval t.length + (f s).length ≤ s.length * q.eval s.length := by
        have := hq s
        have := TM2Composition.eval_mono q (show t.length ≤ s.length by omega)
        have hm := Nat.mul_le_mul_right (q.eval s.length) hl
        rw [Nat.add_mul, one_mul] at hm
        have := Nat.mul_le_mul_left t.length this
        omega
      have hr : rest s = t := by
        simp [rest, s, t, pack, frames]
      have he : (afterFrame s).isEmpty = false := by
        simp [s, pack, frames, List.isEmpty_iff,
          show delimit x ≠ [] from fun h => by
            have := congrArg List.length h
            simp [length_delimit] at this]
      let p := Polynomial.X * q
      have hs : step p f (state p s a) = state p t (f s ++ a) := by
        have ha : advance p f (state p s a) = state p t (f s ++ a) := by
          unfold advance output
          simp only [state, pack, firstFrame_delimit, afterFrame_delimit, hr]
        unfold step
        rw [ha, ite_eq_right, ite_eq_left]
        · simp only [state, pack, List.length_append, length_delimit, List.length_replicate,
            p, Polynomial.eval_mul, Polynomial.eval_X]
          omega
        · simpa only [state, pack, firstFrame_delimit, he] using Bool.false_ne_true
      rw [Function.iterate_succ_apply, hs, ih _ k (by simpa using hk), collect,
        List.append_assoc]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ c xs, g (pack c (frames xs)) = collect f c xs := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let p := Polynomial.X * q
  have hi : IsPolyTime (fun s => state p s []) :=
    polyPack polyId (polyPack (polySize p) (polyConst []))
  have ht := IsPolyTime.iterate (polyStep p hf) 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split_ifs <;> omega)
  refine ⟨_, (hi.comp ht).comp (polyAfterFrame.comp polyAfterFrame), fun c xs => ?_⟩
  have hl : xs.length ≤ (frames xs).length := length_le_length_flatten_delimit xs
  simp only [Function.comp_apply]
  change output _ = _
  rw [runCollect hq, List.append_nil]
  rw [length_bitEncode_bits]
  simp only [state, pack, List.length_append, length_delimit]
  omega

/-! ### The auction and its encoding -/

private abbrev Edge := ℕ × ℕ

private def incident (v : ℕ) (e : Edge) : Prop := v = e.1 ∨ v = e.2

private instance (v : ℕ) (e : Edge) : Decidable (incident v e) := by
  unfold incident
  infer_instance

-- Multiples of four identify vertices. The other three residues encode the color,
-- and the quotient identifies the edge by its position counted from the end.
private def tokens (v : ℕ) (d : Fin 3) : List Edge → List ℕ
  | [] => []
  | e :: es => tokens v d es ++ if incident v e then [4 * es.length + (d.val + 1)] else []

private def bid (es : List Edge) (v : ℕ) (d : Fin 3) : List ℕ × ℕ :=
  (4 * v :: tokens v d es, 1)

private def bids (es : List Edge) : ℕ → List (List ℕ × ℕ)
  | 0 => []
  | n + 1 => bids es n ++ [bid es n 0, bid es n 1, bid es n 2]

private def auction (n : ℕ) (es : List Edge) : CombinatorialAuctionWinnerDeterminationInstance :=
  (4 * (n + es.length), bids es n, n)

open Function TM2Program Cslib.Complexity.PolynomialEncoding in
private theorem polyBinary : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := UnaryNat.component false
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def four (s : Bits) := (s ++ s) ++ (s ++ s)

private theorem polyFour : IsPolyTime four :=
  polyAppend (polyAppend polyId polyId) (polyAppend polyId polyId)

private theorem four_length (s : Bits) : (four s).length = 4 * s.length := by
  simp only [four, List.length_append]
  omega

private theorem polySame {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => decide ((f s).length = (g s).length)) := by
  have h := IsPolyTime.combine Bool.and ((polyPair hg hf).comp polyLengthLe)
    ((polyPair hf hg).comp polyLengthLe)
  convert h using 2 with s
  simp [le_antisymm_iff]

private def unary (n : ℕ) := List.replicate n true

private def edgeWord (e : Edge) := pack (unary e.1) (unary e.2)

private def edges (es : List Edge) := frames (es.map edgeWord)

private theorem marks_length (es : List Edge) : (frameMarks (edges es)).length = es.length := by
  unfold edges frames
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private def emitToken (d : Fin 3) (s : Bits) : Bits :=
  let v := firstFrame s
  let e := firstFrame (afterFrame s)
  let i := frameMarks (afterFrame (afterFrame s))
  if v.length = (firstFrame e).length ∨ v.length = (afterFrame e).length then
    delimit (bitEncode (four i ++ unary (d.val + 1)).length)
  else []

private theorem polyToken (d : Fin 3) : IsPolyTime (emitToken d) := by
  have he := polyAfterFrame.comp polyFirstFrame
  have hc := IsPolyTime.combine Bool.or (polySame polyFirstFrame (he.comp polyFirstFrame))
    (polySame polyFirstFrame (he.comp polyAfterFrame))
  have hi := ((polyAfterFrame.comp polyAfterFrame).comp (polyScan marksStep (fun _ => []) false))
  have h := polyIte hc (((polyAppend (hi.comp polyFour) (polyConst (unary (d.val + 1)))).comp
    polyBinary).comp polyDelimit) (polyConst [])
  unfold emitToken
  simpa only [frameMarks, Function.comp_def, Bool.or_eq_true, decide_eq_true_eq] using h

private theorem encode_append {α : Type} [BitstringEncoding α] (l r : List α) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  change (((l ++ r).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem collect_tokens (d : Fin 3) (v : Bits) (es : List Edge) :
    collect (emitToken d) v (es.map edgeWord) = bitEncode (tokens v.length d es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, collect, ih, tokens, encode_append]
    congr 1
    change emitToken d (pack v (pack (edgeWord e) (edges es))) = _
    simp only [emitToken, edgeWord, pack, firstFrame_delimit, afterFrame_delimit,
      List.length_append, four_length, marks_length, unary, List.length_replicate, incident]
    split
    · change _ = delimit _ ++ []
      rw [List.append_nil]
    · rfl

private theorem polyBid (d : Fin 3) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ es v, g (pack (edges es) (pack [] v)) =
      delimit (bitEncode (bid es v.length d)) := by
  obtain ⟨f, hf, h⟩ := polyCollect (polyToken d)
  have hv := polyAfterFrame.comp polyAfterFrame
  have ht := (polyPack hv polyFirstFrame).comp hf
  have hb := polyPack ((hv.comp polyFour).comp polyBinary) ht
  refine ⟨_, (polyPack hb (polyConst (bitEncode (1 : ℕ)))).comp polyDelimit, fun es v => ?_⟩
  simp only [Function.comp_apply, pack, firstFrame_delimit, afterFrame_delimit, four_length]
  change delimit (pack (pack (bitEncode (4 * v.length)) (f (pack v (frames (es.map edgeWord)))))
    (bitEncode (1 : ℕ))) = _
  rw [h, collect_tokens]
  rfl

private theorem empty_frames (n : ℕ) :
    frames (List.replicate n []) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (false :: ·) ih

private theorem polyBids :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ n es,
      g (pack (edges es) (List.replicate n false)) = bitEncode (bids es n) := by
  obtain ⟨a, ha, ea⟩ := polyBid 0
  obtain ⟨b, hb, eb⟩ := polyBid 1
  obtain ⟨c, hc, ec⟩ := polyBid 2
  obtain ⟨g, hg, eg⟩ := polyCollect (polyAppend ha (polyAppend hb hc))
  refine ⟨g, hg, fun n es => ?_⟩
  rw [← empty_frames, eg]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, collect, ih, bids, encode_append]
    congr 1
    change a (pack (edges es) (pack [] (frames (List.replicate n [])))) ++
      (b (pack (edges es) (pack [] (frames (List.replicate n [])))) ++
       c (pack (edges es) (pack [] (frames (List.replicate n []))))) = _
    rw [ea, eb, ec, empty_frames, List.length_replicate]
    simp only [show ∀ (x : List ℕ × ℕ) xs, bitEncode (x :: xs) =
      delimit (bitEncode x) ++ bitEncode xs from fun _ _ => rfl,
      show bitEncode ([] : List (List ℕ × ℕ)) = [] from rfl, List.append_nil]

-- Reframe the two unary endpoints of each edge in a single pass.
private def parseStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, true])
  | 2, false => (1, [false])

private def parse := scan parseStep (fun _ => [])

private theorem parse_right (v : ℕ) (s : Bits) :
    parse 2 (unary v ++ false :: s) = pack (unary v) (parse 1 s) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change parse 2 (true :: (unary v ++ false :: s)) = _
    change true :: true :: parse 2 (unary v ++ false :: s) = _
    rw [ih]
    rfl

private theorem parse_left (u v : ℕ) (s : Bits) :
    parse 1 (unary u ++ false :: (unary v ++ false :: s)) =
      pack (pack (unary u) (unary v)) (parse 1 s) := by
  induction u with
  | zero =>
    change true :: false :: parse 2 (unary v ++ false :: s) = _
    rw [parse_right]
    rfl
  | succ u ih =>
    change true :: true :: true :: true ::
      parse 1 (unary u ++ false :: (unary v ++ false :: s)) = _
    rw [ih]
    rfl

private theorem parse_edges (es : List Edge) : parse 1 (edgeBits es) = edges es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.append_assoc,
      List.singleton_append]
    rw [← edgeBits, ← unary, ← unary, parse_left, ih]
    rfl

private theorem parse_graph (n : ℕ) (es : List Edge) :
    parse 0 (encodeE n es) = pack (List.replicate n false) (edges es) := by
  induction n with
  | zero =>
    change false :: parse 1 (edgeBits es) = _
    rw [parse_edges]
    rfl
  | succ n ih =>
    change true :: false :: parse 0 (encodeE n es) = _
    rw [ih]
    rfl

private theorem polyAuction :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ n es, g (encodeE n es) = bitEncode (auction n es) := by
  obtain ⟨b, hb, eb⟩ := polyBids
  have hm := ((polyAppend polyFirstFrame
    (polyAfterFrame.comp (polyScan marksStep (fun _ => []) false))).comp polyFour).comp polyBinary
  have hd := (polyPack polyAfterFrame polyFirstFrame).comp hb
  have h := polyPack hm (polyPack hd (polyFirstFrame.comp polyBinary))
  have hp : IsPolyTime (parse 0) := polyScan _ _ _
  refine ⟨_, hp.comp h, fun n es => ?_⟩
  simp only [Function.comp_apply, parse_graph, pack, firstFrame_delimit, afterFrame_delimit,
    four_length, List.length_append, List.length_replicate]
  change pack (bitEncode (4 * (n + (frameMarks (edges es)).length)))
    (pack (b (pack (edges es) (List.replicate n false))) (bitEncode n)) = _
  rw [marks_length, eb]
  rfl

/-! ### Item conflicts -/

private theorem token_spec (v : ℕ) (d : Fin 3) (es : List Edge) :
    (tokens v d es).Nodup ∧ ∀ x ∈ tokens v d es,
      ∃ i < es.length, x = 4 * i + (d.val + 1) := by
  induction es with
  | nil => simp [tokens]
  | cons e es ih =>
    rw [tokens, List.length_cons]
    split
    · constructor
      · rw [List.nodup_append]
        refine ⟨ih.1, by simp, fun a ha b hb hab => ?_⟩
        obtain ⟨i, hi, he⟩ := ih.2 a ha
        simp only [List.mem_singleton] at hb
        omega
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · obtain ⟨i, hi, he⟩ := ih.2 x hx
          exact ⟨i, by omega, he⟩
        · exact ⟨es.length, by omega, hx⟩
    · rw [List.append_nil]
      refine ⟨ih.1, fun x hx => ?_⟩
      obtain ⟨i, hi, he⟩ := ih.2 x hx
      exact ⟨i, by omega, he⟩

private theorem common (v w : ℕ) (d : Fin 3) (es : List Edge) :
    (∃ x ∈ tokens v d es, x ∈ tokens w d es) ↔
      ∃ e ∈ es, incident v e ∧ incident w e := by
  induction es with
  | nil => simp [tokens]
  | cons e es ih =>
    have fresh (u : ℕ) : 4 * es.length + (d.val + 1) ∉ tokens u d es := by
      intro h
      obtain ⟨i, hi, he⟩ := (token_spec u d es).2 _ h
      omega
    simp only [tokens, List.mem_append, List.mem_cons, exists_eq_or_imp,
      ← ih, List.mem_ite_nil_right]
    grind

private theorem bids_mem (es : List Edge) (n : ℕ) (b : List ℕ × ℕ) :
    b ∈ bids es n ↔ ∃ v < n, ∃ d, b = bid es v d := by
  induction n with
  | zero => simp [bids]
  | succ n ih =>
    rw [bids, List.mem_append, ih]
    constructor
    · rintro (⟨v, hv, d, rfl⟩ | h)
      · exact ⟨v, by omega, d, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        refine ⟨n, by omega, ?_⟩
        rcases h with h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
    · rintro ⟨v, hv, d, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with h | rfl
      · exact Or.inl ⟨v, h, d, rfl⟩
      · right
        fin_cases d <;> simp

private theorem wellFormed (n : ℕ) (es : List Edge) : WellFormed (auction n es) := by
  intro b hb
  obtain ⟨v, hv, d, rfl⟩ := (bids_mem es n b).1 hb
  obtain ⟨hn, ht⟩ := token_spec v d es
  change (4 * v :: tokens v d es).Nodup ∧
    ∀ x ∈ 4 * v :: tokens v d es, x < 4 * (n + es.length)
  rw [List.nodup_cons]
  refine ⟨⟨fun h => ?_, hn⟩, fun x hx => ?_⟩
  · obtain ⟨i, _, he⟩ := ht _ h
    omega
  · rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · obtain ⟨i, hi, he⟩ := ht _ hx
      omega

private theorem separate {es : List Edge} {c : ℕ → Fin 3} (hc : ColProper c es)
    {v w : ℕ} (hne : v ≠ w) :
    Disjoint (bid es v (c v)).1.toFinset (bid es w (c w)).1.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [bid, List.mem_toFinset, List.mem_cons] at hx hy
  rcases hx with rfl | hx <;> rcases hy with hy | hy
  · omega
  · obtain ⟨i, _, he⟩ := (token_spec w (c w) es).2 _ hy
    omega
  · obtain ⟨i, _, he⟩ := (token_spec v (c v) es).2 _ hx
    omega
  · obtain ⟨i, _, hi⟩ := (token_spec v (c v) es).2 _ hx
    obtain ⟨j, _, hj⟩ := (token_spec w (c w) es).2 _ hy
    have hd : c v = c w := Fin.ext (by omega)
    rw [← hd] at hy
    obtain ⟨e, he, hv, hw⟩ := (common v w (c v) es).1 ⟨x, hx, hy⟩
    have := hc e he
    unfold incident at hv hw
    grind

private theorem price (n : ℕ) (es : List Edge) (W : Finset (Fin (bids es n).length)) :
    (∑ i ∈ W, ((bids es n).get i).2) = W.card := by
  have h (i : Fin (bids es n).length) : ((bids es n).get i).2 = 1 := by
    obtain ⟨v, _, d, he⟩ := (bids_mem es n _).1 (List.get_mem (bids es n) i)
    rw [he]
    rfl
  simp only [h]
  simp

private theorem ofColor (n : ℕ) (es : List Edge) (c : ℕ → Fin 3) (hc : ColProper c es) :
    CombinatorialAuctionWinnerDeterminationFeasible (auction n es) := by
  have pick (v : Fin n) : ∃ i : Fin (bids es n).length,
      (bids es n).get i = bid es v (c v) :=
    List.mem_iff_get.1 ((bids_mem es n _).2 ⟨v, v.isLt, c v, rfl⟩)
  choose j hj using pick
  have inj : Function.Injective j := by
    intro u v h
    have he := (hj u).symm.trans ((congrArg (bids es n).get h).trans (hj v))
    simp only [bid, Prod.mk.injEq, List.cons.injEq] at he
    exact Fin.ext (by omega)
  unfold auction
  refine ⟨Finset.univ.image j, ?_, ?_⟩
  · intro i hi k hk hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hk
    change Disjoint ((bids es n).get (j u)).1.toFinset ((bids es n).get (j v)).1.toFinset
    rw [hj, hj]
    exact separate hc (fun h => hne (congrArg j (Fin.ext h)))
  · change n ≤ ∑ i ∈ Finset.univ.image j, ((bids es n).get i).2
    rw [price, Finset.card_image_of_injective _ inj]
    simp

private theorem toColor {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : CombinatorialAuctionWinnerDeterminationFeasible (auction n es)) :
    ∃ c, ColProper c es := by
  unfold auction at h
  obtain ⟨W, hd, ht⟩ := h
  change n ≤ ∑ i ∈ W, ((bids es n).get i).2 at ht
  rw [price] at ht
  have read (i : Fin (bids es n).length) :
      ∃ v < n, ∃ d, (bids es n).get i = bid es v d :=
    (bids_mem es n _).1 (List.get_mem _ _)
  choose v hv d he using read
  have apart (i) (hi : i ∈ W) (j) (hj : j ∈ W) (hne : i ≠ j) :
      ∀ x ∈ (bid es (v i) (d i)).1, x ∉ (bid es (v j) (d j)).1 := by
    have hh : Disjoint ((bids es n).get i).1.toFinset ((bids es n).get j).1.toFinset :=
      hd hi hj hne
    rw [he, he, Finset.disjoint_left] at hh
    simpa only [List.mem_toFinset] using hh
  have inj : Set.InjOn v (W : Set _) := by
    intro i hi j hj hij
    by_contra hne
    exact apart i hi j hj hne (4 * v i) (by simp [bid]) (by simp [bid, hij])
  have cover : W.image v = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_range.2 (hv i)
    · rwa [Finset.card_range, Finset.card_image_of_injOn inj]
  have pick (u : Fin n) : ∃ i ∈ W, v i = u.val := by
    apply Finset.mem_image.1
    rw [cover]
    exact Finset.mem_range.2 u.isLt
  choose j hj hjv using pick
  refine ⟨fun u => if h : u < n then d (j ⟨u, h⟩) else 0, ?_⟩
  intro e he'
  obtain ⟨hu, hw, hne⟩ := hb e he'
  simp only [dite_eq_left hu, dite_eq_left hw]
  intro heq
  let u : Fin n := ⟨e.1, hu⟩
  let w : Fin n := ⟨e.2, hw⟩
  have hju : j u ≠ j w := fun h => hne ((hjv u).symm.trans ((congrArg v h).trans (hjv w)))
  have ha := apart _ (hj u) _ (hj w) hju
  change d (j u) = d (j w) at heq
  rw [hjv, hjv, heq] at ha
  obtain ⟨x, hx, hy⟩ := (common e.1 e.2 (d (j w)) es).2 ⟨e, he', Or.inl rfl, Or.inr rfl⟩
  exact ha x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)

private theorem correct {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      combinatorialAuctionWinnerDeterminationDec (bitEncode (auction n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [and_iff_right hr, combinatorialAuctionWinnerDeterminationDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed, true_and]
  exact ⟨fun ⟨c, hc⟩ => ofColor n es c hc, toColor hb⟩

end Helpers

/-- **SAT reduces to COMBINATORIAL AUCTION WINNER DETERMINATION.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Rothkopf, Pekeč and Harstad (1998); Sandholm (2002). -/
public theorem satDec_polyManyOneRed_combinatorialAuctionWinnerDetermination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec combinatorialAuctionWinnerDeterminationDec
    := by
  obtain ⟨g, hg, eg⟩ := polyAuction
  refine ⟨g ∘ reduceCol, isPolyTime_reduceCol.comp hg, fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol, eg]
    apply correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol, eg]
    apply correct
    decide

end MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination
