/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeFixedDDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Bounded diameter spanning tree belongs to NP for a fixed diameter bound

This module proves `boundedDiameterSpanningTreeFixedD_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeFixedD

open BoundedDiameterSpanningTree
  (BoundedDiameterSpanningTreeInstance BoundedDiameterSpanningTreeFeasible)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ComplexityTheory.IsPolyTime (combine)

section Helpers

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Instance := BoundedDiameterSpanningTreeInstance
private abbrev Certificate := List ℕ × List Edge
private abbrev Bits := List Bool

/-- An operation on raw encodings, with its semantics on successful decodings. -/
private structure Expr {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  sound {x : Bits} {a : α} : bitDecode x = some a → bitDecode (run x) = some (f a)

/-- A polynomial-time Boolean test with its semantics on successful decodings. -/
private structure Test {α : Type} [BitstringEncoding α] (p : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  sound {x : Bits} {a : α} : bitDecode x = some a → (run x = true ↔ p a)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Expr.ident : Expr (@id α) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, id⟩

private def Expr.fst : Expr (@Prod.fst α β) :=
  ⟨firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private def Expr.snd : Expr (@Prod.snd α β) :=
  ⟨afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private def Expr.comp {f : α → β} {g : β → γ} (a : Expr f) (b : Expr g) :
    Expr (g ∘ f) :=
  ⟨b.run ∘ a.run, a.poly.comp b.poly, fun h => b.sound (a.sound h)⟩

private lemma decodePair {x y : Bits} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [hx, hy]

private def Expr.pair {f : α → β} {g : α → γ} (a : Expr f) (b : Expr g) :
    Expr (fun x => (f x, g x)) where
  run x := delimit (a.run x) ++ b.run x
  poly := polyPack a.poly b.poly
  sound h := decodePair (a.sound h) (b.sound h)

private def Expr.const (b : β) : Expr (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private def Test.on {f : α → β} {p : β → Prop} (t : Test p) (e : Expr f) :
    Test (p ∘ f) :=
  ⟨t.run ∘ e.run, e.poly.comp t.poly, fun h => t.sound (e.sound h)⟩

private def Test.congr {p q : α → Prop} (t : Test p) (h : ∀ a, p a ↔ q a) : Test q :=
  ⟨t.run, t.poly, fun ha => (t.sound ha).trans (h _)⟩

private def Test.and {p q : α → Prop} (a : Test p) (b : Test q) :
    Test (fun x => p x ∧ q x) :=
  ⟨fun x => a.run x && b.run x, combine Bool.and a.poly b.poly,
    fun h => by rw [Bool.and_eq_true, a.sound h, b.sound h]⟩

private def Test.or {p q : α → Prop} (a : Test p) (b : Test q) :
    Test (fun x => p x ∨ q x) :=
  ⟨fun x => a.run x || b.run x, combine Bool.or a.poly b.poly,
    fun h => by rw [Bool.or_eq_true, a.sound h, b.sound h]⟩

private def Test.not {p : α → Prop} (a : Test p) : Test (fun x => ¬p x) :=
  ⟨fun x => !a.run x, polyNotB a.poly, fun h => by simp [← a.sound h]⟩

private def Test.eq {f g : α → ℕ} (a : Expr f) (b : Expr g) :
    Test (fun x => f x = g x) :=
  ⟨fun x => decide (decodeNat (a.run x) = decodeNat (b.run x)), polyNatEq a.poly b.poly,
    fun h => by simp [Option.some.inj (a.sound h), Option.some.inj (b.sound h)]⟩

private def Test.lt {f g : α → ℕ} (a : Expr f) (b : Expr g) :
    Test (fun x => f x < g x) :=
  ⟨fun x => decide (decodeNat (a.run x) < decodeNat (b.run x)), polyNatLt a.poly b.poly,
    fun h => by simp [Option.some.inj (a.sound h), Option.some.inj (b.sound h)]⟩

private def Test.all {p : α × β → Prop} (t : Test p) {f : α → List β} (e : Expr f) :
    Test (fun a => ∀ b ∈ f a, p (a, b)) where
  run x := allF (fun c b => t.run (delimit c ++ b)) x (e.run x)
  poly := polyAllF
    (by simpa only [Function.comp_def] using (polyPack polyFirstFrame polyAfterFrame).comp t.poly)
    (Expr.ident (α := α)).poly e.poly
  sound {x a} h := by
    classical
    rw [allF_decode (e.sound h) (Q := fun b => decide (p (a, b)))]
    · simp
    · intro z b hz
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact t.sound (decodePair h hz)

private def Test.any {p : α × β → Prop} (t : Test p) {f : α → List β} (e : Expr f) :
    Test (fun a => ∃ b ∈ f a, p (a, b)) where
  run x := anyF (fun c b => t.run (delimit c ++ b)) x (e.run x)
  poly := polyAnyF
    (by simpa only [Function.comp_def] using (polyPack polyFirstFrame polyAfterFrame).comp t.poly)
    (Expr.ident (α := α)).poly e.poly
  sound {x a} h := by
    classical
    rw [anyF_decode (e.sound h) (Q := fun b => decide (p (a, b)))]
    · simp
    · intro z b hz
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact t.sound (decodePair h hz)

private def Test.count {f : α → List β} {g : α → ℕ} (xs : Expr f) (n : Expr g)
    (extra : Bool) : Test (fun a => (f a).length + extra.toNat = g a) where
  run x := frameCountEq (n.run x) (if extra then false :: xs.run x else xs.run x)
  poly := by
    cases extra
    · exact polyFrameCountEq n.poly xs.poly
    · exact polyFrameCountEq n.poly (polyAppend (polyConst [false]) xs.poly)
  sound {x a} h := by
    cases extra
    · simp [frameCountEq_decode (xs.sound h), Option.some.inj (n.sound h)]
    · have hd := xs.sound h
      change ((undelimitBlocks (xs.run x)).bind (List.mapM bitDecode)) = _ at hd
      obtain ⟨bs, hu, hm⟩ := Option.bind_eq_some_iff.mp hd
      have hl := length_eq_of_mapM_eq_some bitDecode hm
      have he := blocks_decode_sound hu
      have hb : undelimitBlocks (false :: xs.run x) = some ([] :: bs) := by
        rw [he]
        exact undelimitBlocks_flatten_delimit ([] :: bs)
      simp [frameCountEq, hb, Option.some.inj (n.sound h), hl]

/-- A finite-state transducer used inside a frame. -/
private structure Scanner (Q : Type) where
  step : Q → Bool → Q × Bits
  finish : Q → Bits
  start : Q

private def Scanner.run {Q : Type} (s : Scanner Q) : Bits → Bits :=
  scan s.step s.finish s.start

private def Scanner.skip : Scanner Unit :=
  ⟨fun _ _ => ((), []), fun _ => [], ()⟩

private lemma Scanner.skip_run (x : Bits) : Scanner.skip.run x = [] := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

private def Scanner.nat : Scanner (Option Bool) :=
  ⟨fun _ b => (some b, [b]), fun q => if q = some false then [true] else [], none⟩

private lemma Scanner.nat_run (x : Bits) :
    Scanner.nat.run x = encodeNat (decodeNat x) := by
  rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have h (q : Option Bool) (z : Bits) :
      scan Scanner.nat.step Scanner.nat.finish q z =
        z ++ Scanner.nat.finish (z.getLast?.orElse fun _ => q) := by
    induction z generalizing q with
    | nil => rfl
    | cons b z ih =>
      simp only [scan, Scanner.nat, List.singleton_append]
      change b :: scan Scanner.nat.step Scanner.nat.finish (some b) z = _
      rw [ih]
      cases z with
      | nil => rfl
      | cons c z =>
        have hsome := List.getLast?_eq_some_getLast (l := c :: z) (by simp)
        simp [List.getLast?_cons_cons, hsome, Scanner.nat]
  by_cases hx : x.getLast? = some false <;>
    simpa [Scanner.run, Scanner.nat, Cslib.Complexity.FramedCNF.normalizeNat, hx] using h none x

/-- Scan the first field of a pair, keeping its delimiters when requested, then scan the rest. -/
private def Scanner.pair {Q R : Type} (a : Scanner Q) (b : Scanner R) (keep : Bool) :
    Scanner ((Bool × Q) ⊕ R) where
  start := .inl (false, a.start)
  finish
    | .inl _ => []
    | .inr q => b.finish q
  step
    | .inl (true, q), bit =>
      (.inl (false, (a.step q bit).1),
        if keep then (a.step q bit).2.flatMap (fun c => [true, c]) else (a.step q bit).2)
    | .inl (false, q), true => (.inl (true, q), [])
    | .inl (false, q), false =>
      (.inr b.start, if keep then delimit (a.finish q) else a.finish q)
    | .inr q, bit => (.inr (b.step q bit).1, (b.step q bit).2)

private lemma Scanner.pair_run {Q R : Type} (a : Scanner Q) (b : Scanner R) (keep : Bool)
    (p r : Bits) :
    (a.pair b keep).run (delimit p ++ r) =
      (if keep then delimit (a.run p) else a.run p) ++ b.run r := by
  have suffix (q : R) :
      scan (a.pair b keep).step (a.pair b keep).finish (.inr q) r =
        scan b.step b.finish q r := by
    induction r generalizing q with
    | nil => rfl
    | cons bit r ih =>
      exact congrArg ((b.step q bit).2 ++ ·) (ih (b.step q bit).1)
  have firstPart (q : Q) :
      scan (a.pair b keep).step (a.pair b keep).finish (.inl (false, q)) (delimit p ++ r) =
        (if keep then delimit (scan a.step a.finish q p) else scan a.step a.finish q p) ++
          b.run r := by
    induction p generalizing q with
    | nil =>
      exact congrArg ((if keep then delimit (a.finish q) else a.finish q) ++ ·) (suffix b.start)
    | cons bit p ih =>
      change (if keep then (a.step q bit).2.flatMap (fun c => [true, c])
        else (a.step q bit).2) ++
        scan (a.pair b keep).step (a.pair b keep).finish (.inl (false, (a.step q bit).1))
          (delimit p ++ r) = _
      rw [ih]
      cases keep <;> simp [scan, delimit_append, List.append_assoc]
  exact firstPart a.start

private lemma Scanner.frames_run {Q : Type} (s : Scanner Q) {xs : Bits} {as : List α}
    (hd : bitDecode xs = some as) (f : α → Bits)
    (hf : ∀ x a, bitDecode x = some a → s.run x = f a) :
    frameMap s.step s.finish s.start xs = (as.map (delimit ∘ f)).flatten := by
  change ((undelimitBlocks xs).bind (List.mapM bitDecode)) = _ at hd
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
  rw [blocks_decode_sound hb, frameMap_frames]
  have hs := List.mapM_eq_some_iff_forall₂.mp hm
  clear hd hb hm
  induction hs with
  | nil => rfl
  | cons h _ ih => simp [Scanner.run, Function.comp_apply, ← hf _ _ h, ih]

private def Scanner.endpoints :=
  Scanner.nat.pair (Scanner.nat.pair Scanner.skip false) true

private lemma Scanner.endpoints_run {x : Bits} {e : Edge} (h : bitDecode x = some e) :
    Scanner.endpoints.run x = bitEncode (e.1, e.2.1) := by
  obtain ⟨a, r, rfl, ha, hr⟩ := decoded_pair_parts h
  obtain ⟨b, w, rfl, hb, _⟩ := decoded_pair_parts hr
  simp only [Scanner.endpoints, Scanner.pair_run, Scanner.nat_run, Scanner.skip_run,
    Option.some.inj ha, Option.some.inj hb, Bool.false_eq_true, ite_false, ite_true,
    List.append_nil]
  rfl

private lemma countCheck_nodup (bs : List Bits) :
    FrameCount.countCheck false (bs.map delimit).flatten [true, true] = true ↔ bs.Nodup := by
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not]
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro h b
    by_cases hb : b ∈ bs
    · have := h b hb
      omega
    · simp [List.count_eq_zero_of_not_mem hb]
  · intro h b _
    have := h b
    omega

private def Test.nodup {f : α → List β} (e : Expr f) {Q : Type} [Finite Q]
    (s : Scanner Q) (key : β → γ)
    (hs : ∀ x b, bitDecode x = some b → s.run x = bitEncode (key b)) :
    Test (fun a => ((f a).map key).Nodup) where
  run x := FrameCount.countCheck false (frameMap s.step s.finish s.start (e.run x)) [true, true]
  poly := (polyPair (e.poly.comp (polyFrameMap _ _ _)) (polyConst _)).comp
    (FrameCount.isPolyTime_countCheck false)
  sound {_ a} h := by
    rw [s.frames_run (e.sound h) _ hs]
    have he : (f a).map (delimit ∘ fun b => bitEncode (key b)) =
        (((f a).map key).map bitEncode).map delimit := by
      simp [List.map_map, Function.comp_def]
    rw [he, countCheck_nodup]
    exact List.nodup_map_iff fun _ _ eq =>
      Option.some.inj (by simpa using congrArg (bitDecode (α := γ)) eq)

/-- Recognize the sole encoding of one and emit one empty frame. Emit two for other weights. -/
private def Scanner.weightValue : Scanner (Option Bool) :=
  ⟨fun q b => (some (q.isNone && b), []),
    fun q => if q = some true then [false] else [false, false], none⟩

private def chargedWeight (e : Edge) : ℕ := if e.2.2 = 1 then 1 else 2

private lemma Scanner.weightValue_run (x : Bits) :
    Scanner.weightValue.run x = List.replicate (if decodeNat x = 1 then 1 else 2) false := by
  have he : decodeNat x = 1 ↔ x = [true] := by
    constructor
    · intro h
      have hn : Cslib.Complexity.FramedCNF.normalizeNat x = [true] := by
        rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, h]
        rfl
      unfold Cslib.Complexity.FramedCNF.normalizeNat at hn
      split at hn
      · have hl := congrArg List.length hn
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
        simp_all
      · exact hn
    · rintro rfl
      rfl
  simp only [he]
  have h (b : Bool) (z : Bits) :
      scan Scanner.weightValue.step Scanner.weightValue.finish (some b) z =
        if z.isEmpty && b then [false] else [false, false] := by
    induction z generalizing b with
    | nil => cases b <;> rfl
    | cons c z ih => simp [scan, Scanner.weightValue, show
        scan (fun q d => (some (q.isNone && d), []))
          (fun q => if q = some true then [false] else [false, false]) (some false) z =
            [false, false] from by simpa [Scanner.weightValue] using ih false]
  cases x with
  | nil => rfl
  | cons b z =>
    change scan Scanner.weightValue.step Scanner.weightValue.finish (some b) z = _
    rw [h]
    cases z <;> cases b <;> rfl

private def Scanner.weight :=
  Scanner.skip.pair (Scanner.skip.pair Scanner.weightValue false) false

private lemma Scanner.weight_run {x : Bits} {e : Edge} (h : bitDecode x = some e) :
    Scanner.weight.run x = List.replicate (chargedWeight e) false := by
  obtain ⟨a, r, rfl, _, hr⟩ := decoded_pair_parts h
  obtain ⟨b, w, rfl, _, hw⟩ := decoded_pair_parts hr
  simp [Scanner.weight, Scanner.pair_run, Scanner.skip_run, Scanner.weightValue_run,
    chargedWeight, Option.some.inj hw]

private def flattenPayloads : Bits → Bits := blocks [] (fun b => [b]) (fun _ => [])

private lemma flattenPayloads_frames (bs : List Bits) :
    flattenPayloads (bs.map delimit).flatten = bs.flatten := by
  induction bs with
  | nil => simp [flattenPayloads]
  | cons b bs ih =>
    have he : b.flatMap (fun c => [c]) = b := by induction b <;> simp_all
    simpa [flattenPayloads, blocks_frame, he] using congrArg (b ++ ·) ih

private lemma weightFrames (es : List Edge) :
    (es.map (fun e => List.replicate (chargedWeight e) false)).flatten =
      ((List.replicate ((es.map chargedWeight).sum) ([] : Bits)).map delimit).flatten := by
  have frames (n : ℕ) :
      ((List.replicate n ([] : Bits)).map delimit).flatten = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, List.map_cons, List.flatten_cons, delimit,
        List.singleton_append, ih]
  rw [frames]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.replicate_add, ih]

private def Test.budget {f : α → List Edge} {g : α → ℕ} (e : Expr f) (b : Expr g) :
    Test (fun a => ((f a).map chargedWeight).sum ≤ g a) where
  run x := !frameLt (b.run x)
    (flattenPayloads
      (frameMap Scanner.weight.step Scanner.weight.finish Scanner.weight.start (e.run x)))
  poly := polyNotB (polyFrameLt b.poly ((e.poly.comp (polyFrameMap _ _ _)).comp
    (polyBlocks _ _ _)))
  sound h := by
    rw [Scanner.weight.frames_run (e.sound h) _ (fun _ _ => Scanner.weight_run),
      ← List.map_map, flattenPayloads_frames, weightFrames]
    simp only [frameLt, undelimitBlocks_flatten_delimit, List.length_replicate,
      Option.some.inj (b.sound h)]
    simp

/-- The first and second endpoints of a weighted edge. -/
private def ends (e : Edge) : ℕ × ℕ := (e.1, e.2.1)

private def firstVertex : Expr (@Prod.fst ℕ (ℕ × ℕ)) := Expr.fst
private def secondVertex : Expr (fun e : Edge => e.2.1) := Expr.snd.comp Expr.fst
private def edgeWeight : Expr (fun e : Edge => e.2.2) := Expr.snd.comp Expr.snd
private def vertexCount : Expr (@Prod.fst ℕ (List Edge × ℕ × ℕ)) := Expr.fst
private def inputEdges : Expr (fun i : Instance => i.2.1) := Expr.snd.comp Expr.fst
private def diameter : Expr (fun i : Instance => i.2.2.1) := Expr.snd.comp (Expr.snd.comp Expr.fst)
private def budget : Expr (fun i : Instance => i.2.2.2) := Expr.snd.comp (Expr.snd.comp Expr.snd)

private def vertexList : Expr (@Prod.fst (List ℕ) (List Edge)) := Expr.fst
private def treeEdges : Expr (@Prod.snd (List ℕ) (List Edge)) := Expr.snd

private def Test.endpointsNodup {f : α → List Edge} (e : Expr f) :
    Test (fun a => ((f a).map ends).Nodup) :=
  Test.nodup e Scanner.endpoints ends fun _ _ => Scanner.endpoints_run

private def Test.verticesNodup {f : α → List ℕ} (e : Expr f) :
    Test (fun a => (f a).Nodup) :=
  (Test.nodup e Scanner.nat id fun _ _ h => by
    rw [Scanner.nat_run, Option.some.inj h]
    rfl).congr (by simp)

private def Test.hasEdge {f : α → List Edge} {u v : α → ℕ}
    (es : Expr f) (a : Expr u) (b : Expr v) :
    Test (fun x => ∃ e ∈ f x, e.1 = u x ∧ e.2.1 = v x) :=
  ((Test.eq (Expr.snd.comp firstVertex) (Expr.fst.comp a)).and
    (Test.eq (Expr.snd.comp secondVertex) (Expr.fst.comp b))).any es

private def Test.hasWeightedEdge {f : α → List Edge} {g : α → Edge}
    (es : Expr f) (e : Expr g) : Test (fun x => g x ∈ f x) :=
  (((Test.eq (Expr.snd.comp firstVertex) (Expr.fst.comp (e.comp firstVertex))).and
    (Test.eq (Expr.snd.comp secondVertex) (Expr.fst.comp (e.comp secondVertex)))).and
    (Test.eq (Expr.snd.comp edgeWeight) (Expr.fst.comp (e.comp edgeWeight)))).any es
    |>.congr (by
      intro x
      simp only [Function.comp_apply]
      constructor
      · rintro ⟨a, ha, ⟨h₁, h₂⟩, h₃⟩
        have : a = g x := Prod.ext h₁ (Prod.ext h₂ h₃)
        simpa [this] using ha
      · intro h
        exact ⟨g x, h, ⟨rfl, rfl⟩, rfl⟩)

private def testInstance (D : ℕ) : Test (WellFormed D) := by
  let n : Expr (fun q : Instance × Edge => q.1.1) := Expr.fst.comp vertexCount
  let u : Expr (fun q : Instance × Edge => q.2.1) := Expr.snd.comp firstVertex
  let v : Expr (fun q : Instance × Edge => q.2.2.1) := Expr.snd.comp secondVertex
  let w : Expr (fun q : Instance × Edge => q.2.2.2) := Expr.snd.comp edgeWeight
  let edgeOk := ((Test.lt u n).and (Test.lt v n)).and
    ((Test.eq u v).not.and
      (((Test.hasEdge (Expr.fst.comp inputEdges) v u).not).and
        ((Test.eq w (Expr.const 1)).or (Test.eq w (Expr.const 2)))))
  refine ((Test.endpointsNodup inputEdges).and ((edgeOk.all inputEdges).and
    ((Test.lt (Expr.const 0) diameter).and ((Test.lt vertexCount diameter).not.and
      ((Test.lt (Expr.const 0) budget).and (Test.eq diameter (Expr.const D))))))).congr ?_
  intro i
  simp only [WellFormed, BoundedDiameterSpanningTree.WellFormed,
    BoundedDiameterSpanningTree.endpoints, Function.comp_apply, not_lt]
  constructor
  · rintro ⟨hd, he, hpos, hle, hb, hD⟩
    refine ⟨⟨⟨hd, ?_⟩, ?_, hpos, hle, hb⟩, hD, fun e h => (he e h).2.2.2⟩
    · intro p hp
      obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨hu, hv⟩, hd, hr, _⟩ := he e hem
      refine ⟨hu, hv, hd, ?_⟩
      intro hm
      obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hm
      exact hr ⟨q, hq, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
    · intro e he'
      rcases (he e he').2.2.2 with hw | hw <;> omega
  · rintro ⟨⟨⟨hd, he⟩, _, hpos, hle, hb⟩, hD, hw⟩
    refine ⟨hd, ?_, hpos, hle, hb, hD⟩
    intro e hem
    obtain ⟨hu, hv, hne, hr⟩ := he (ends e) (List.mem_map.mpr ⟨e, hem, rfl⟩)
    refine ⟨⟨hu, hv⟩, hne, ?_, hw e hem⟩
    rintro ⟨q, hq, hq₁, hq₂⟩
    exact hr (List.mem_map.mpr ⟨q, hq, Prod.ext hq₁ hq₂⟩)

private def stepEdge (es : List Edge) (u v : ℕ) : Prop :=
  (∃ e ∈ es, e.1 = u ∧ e.2.1 = v) ∨ (∃ e ∈ es, e.1 = v ∧ e.2.1 = u)

private def shortWalk (c : Certificate) (u v : ℕ) : ℕ → Prop
  | 0 => u = v
  | k + 1 => u = v ∨ ∃ z ∈ c.1, stepEdge c.2 u z ∧ shortWalk c z v k

private abbrev WalkQuery := Certificate × ℕ × ℕ

private def testWalk : (k : ℕ) → Test (fun q : WalkQuery => shortWalk q.1 q.2.1 q.2.2 k)
  | 0 => Test.eq (Expr.snd.comp Expr.fst) (Expr.snd.comp Expr.snd)
  | k + 1 =>
    let u : Expr (fun q : WalkQuery => q.2.1) := Expr.snd.comp Expr.fst
    let v : Expr (fun q : WalkQuery => q.2.2) := Expr.snd.comp Expr.snd
    let es := Expr.fst.comp (Expr.fst.comp treeEdges)
    let next := Expr.snd
    let curr := Expr.fst.comp u
    let edge := (Test.hasEdge es curr next).or (Test.hasEdge es next curr)
    let query := (Expr.fst.comp Expr.fst).pair (next.pair (Expr.fst.comp v))
    (Test.eq u v).or ((edge.and ((testWalk k).on query)).any (Expr.fst.comp vertexList))

private def testDiameter (D : ℕ) :
    Test (fun c : Certificate => ∀ u ∈ c.1, ∀ v ∈ c.1, shortWalk c u v D) :=
  (((testWalk D).on ((Expr.fst.comp Expr.fst).pair
    ((Expr.fst.comp Expr.snd).pair Expr.snd))).all (Expr.fst.comp vertexList)).all vertexList

private def ValidCertificate (D : ℕ) (i : Instance) (c : Certificate) : Prop :=
  c.1.Nodup ∧ c.1.length = i.1 ∧ (∀ v ∈ c.1, v < i.1) ∧
    (c.2.map ends).Nodup ∧ c.2.length + 1 = i.1 ∧ (∀ e ∈ c.2, e ∈ i.2.1) ∧
    (c.2.map chargedWeight).sum ≤ i.2.2.2 ∧ (∀ u ∈ c.1, ∀ v ∈ c.1, shortWalk c u v D)

private def testCertificate (D : ℕ) :
    Test (fun q : Instance × Certificate => ValidCertificate D q.1 q.2) := by
  let vs : Expr (fun q : Instance × Certificate => q.2.1) := Expr.snd.comp vertexList
  let es : Expr (fun q : Instance × Certificate => q.2.2) := Expr.snd.comp treeEdges
  let n : Expr (fun q : Instance × Certificate => q.1.1) := Expr.fst.comp vertexCount
  let b : Expr (fun q : Instance × Certificate => q.1.2.2.2) := Expr.fst.comp budget
  exact (Test.verticesNodup vs).and ((Test.count vs n false).and
    (((Test.lt Expr.snd (Expr.fst.comp n)).all vs).and ((Test.endpointsNodup es).and
      ((Test.count es n true).and
        (((Test.hasWeightedEdge (Expr.fst.comp (Expr.fst.comp inputEdges)) Expr.snd).all es).and
          ((Test.budget es b).and ((testDiameter D).on Expr.snd)))))))

private def verifierTest (D : ℕ) :
    Test (fun q : Instance × Certificate => WellFormed D q.1 ∧ ValidCertificate D q.1 q.2) :=
  ((testInstance D).on Expr.fst).and (testCertificate D)

private def verify (D : ℕ) (x w : Bits) : Bool :=
  (bitDecode (α := Instance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    (verifierTest D).run (delimit x ++ w)

private lemma polyVerify (D : ℕ) : IsPolyTime (fun q : Bits × Bits => verify D q.1 q.2) := by
  let readInput := unframeBits
  have hr : IsPolyTime readInput := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hr
  have hw := polyAfterFrame.comp hr
  have he : PolyDecodable Edge :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list he)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list he)
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    ((polyPack hx hw).comp (verifierTest D).poly))
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, readInput, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private lemma verify_iff {D : ℕ} {x w : Bits} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify D x w = true ↔ WellFormed D i ∧ ValidCertificate D i c := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact (verifierTest D).sound (decodePair hx hw)

/-! ### The graph described by a certificate -/

private def edgeKey (e : Edge) : Sym2 ℕ := s(e.1, e.2.1)

private def graph (n : ℕ) (es : List Edge) : SimpleGraph (Fin n) :=
  Cslib.Complexity.Karp.edgeGraph n (es.map ends)

private lemma graph_adj {n : ℕ} {es : List Edge} {u v : Fin n} :
    (graph n es).Adj u v ↔ u ≠ v ∧ stepEdge es u.val v.val := by
  simp only [graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, stepEdge,
    List.mem_map, Prod.ext_iff, ends]

private lemma graph_eq {i : Instance} : graph i.1 i.2.1 = BoundedDiameterSpanningTree.Graph i :=
  rfl

private lemma edgeKey_injOn {es : List Edge}
    (hn : (es.map ends).Nodup)
    (hr : ∀ e ∈ es, (e.2.1, e.1) ∉ es.map ends) :
    Set.InjOn edgeKey (↑es.toFinset : Set Edge) := by
  classical
  intro e he f hf hef
  simp only [Finset.mem_coe, List.mem_toFinset] at he hf
  rcases Sym2.eq_iff.mp hef with h | h
  · exact List.inj_on_of_nodup_map hn he hf (Prod.ext h.1 h.2)
  · exact (hr f hf (List.mem_map.mpr ⟨e, he, Prod.ext h.1 h.2⟩)).elim

open Classical in
private lemma edgeImage {n : ℕ} {es : List Edge}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1) :
    (graph n es).edgeFinset.image (Sym2.map Fin.val) = es.toFinset.image edgeKey := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    induction t using Sym2.inductionOn with
    | _ u v =>
      have ha := (graph_adj.mp (SimpleGraph.mem_edgeFinset.mp ht)).2
      rcases ha with ⟨e, he, hu, hv⟩ | ⟨e, he, hv, hu⟩
      · exact Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, by simp [edgeKey, hu, hv]⟩
      · exact Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he,
          by simp [edgeKey, hu, hv]⟩
  · intro hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    have he' := List.mem_toFinset.mp he
    obtain ⟨hu, hv, huv⟩ := h e he'
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2.1, hv⟩
    exact Finset.mem_image.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr
      (graph_adj.mpr ⟨fun h => huv (congrArg Fin.val h), Or.inl ⟨e, he', rfl, rfl⟩⟩), rfl⟩

open Classical in
private lemma cardTreeEdges {n : ℕ} {es : List Edge}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1)
    (hn : (es.map ends).Nodup)
    (hr : ∀ e ∈ es, (e.2.1, e.1) ∉ es.map ends) :
    (graph n es).edgeFinset.card = es.length := by
  classical
  rw [← Finset.card_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    edgeImage h, Finset.card_image_of_injOn (edgeKey_injOn hn hr)]
  exact List.toFinset_card_of_nodup (List.Nodup.of_map ends hn)

private lemma inputEdgeFacts {D : ℕ} {i : Instance} (hw : WellFormed D i)
    {es : List Edge} (hs : ∀ e ∈ es, e ∈ i.2.1) :
    (∀ e ∈ es, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
      ∀ e ∈ es, (e.2.1, e.1) ∉ es.map ends := by
  have h (e) (he : e ∈ es) := hw.1.1.2 (ends e) (List.mem_map.mpr ⟨e, hs e he, rfl⟩)
  refine ⟨fun e he => ⟨(h e he).1, (h e he).2.1, (h e he).2.2.1⟩, ?_⟩
  intro e he hr
  obtain ⟨f, hf, hm⟩ := List.mem_map.mp hr
  exact (h e he).2.2.2 (List.mem_map.mpr ⟨f, hs f hf, hm⟩)

private noncomputable def listedWeight (i : Instance) (s : Sym2 ℕ) : ℕ :=
  ((i.2.1.find? fun e => s = edgeKey e).map fun e => e.2.2).getD 0

private lemma listedWeight_eq {D : ℕ} {i : Instance} (hw : WellFormed D i)
    {e : Edge} (he : e ∈ i.2.1) : listedWeight i (edgeKey e) = e.2.2 := by
  classical
  have hinj := edgeKey_injOn hw.1.1.1 (inputEdgeFacts hw fun _ h => h).2
  unfold listedWeight
  have hf : (i.2.1.find? fun f => decide (edgeKey e = edgeKey f)) = some e := by
    cases hh : i.2.1.find? (fun f => decide (edgeKey e = edgeKey f)) with
    | none => have := List.find?_eq_none.mp hh e he; simp at this
    | some f =>
      have hm := List.mem_of_find?_eq_some hh
      have hkey : edgeKey e = edgeKey f :=
        of_decide_eq_true (List.find?_some (p := fun f => decide (edgeKey e = edgeKey f)) hh)
      congr 1
      exact hinj (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr he) hkey.symm
  rw [hf]
  rfl

open Classical in
private lemma treeWeight {D : ℕ} {i : Instance} (hw : WellFormed D i)
    {es : List Edge} (hs : ∀ e ∈ es, e ∈ i.2.1) (hn : (es.map ends).Nodup) :
    ∑ e ∈ (graph i.1 es).edgeFinset, BoundedDiameterSpanningTree.weight i e =
      (es.map chargedWeight).sum := by
  classical
  obtain ⟨hf, hr⟩ := inputEdgeFacts hw hs
  have hl : es.Nodup := List.Nodup.of_map ends hn
  calc
    _ = ∑ e ∈ (graph i.1 es).edgeFinset.image (Sym2.map Fin.val), listedWeight i e := by
      rw [Finset.sum_image (Sym2.map.injective Fin.val_injective).injOn]
      rfl
    _ = ∑ e ∈ es.toFinset, listedWeight i (edgeKey e) := by
      rw [edgeImage hf, Finset.sum_image (edgeKey_injOn hn hr)]
    _ = ∑ e ∈ es.toFinset, chargedWeight e := by
      apply Finset.sum_congr rfl
      intro e he
      have hm := hs e (List.mem_toFinset.mp he)
      rw [listedWeight_eq hw hm, chargedWeight]
      rcases hw.2.2 e hm with h | h <;> simp [h]
    _ = _ := by rw [List.sum_toFinset _ hl]

private lemma vertex_mem {n : ℕ} {vs : List ℕ} (hn : vs.Nodup) (hc : vs.length = n)
    (hr : ∀ v ∈ vs, v < n) (v : Fin n) : v.val ∈ vs := by
  have h : vs.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      exact Finset.mem_range.mpr (hr u (List.mem_toFinset.mp hu))
    · rw [Finset.card_range, List.toFinset_card_of_nodup hn, hc]
  rw [← List.mem_toFinset, h]
  exact Finset.mem_range.mpr v.isLt

private lemma walkOfShort {n : ℕ} {c : Certificate}
    (hr : ∀ u ∈ c.1, u < n) (he : ∀ e ∈ c.2, e.1 ≠ e.2.1)
    {u v : Fin n} {k : ℕ} (h : shortWalk c u.val v.val k) :
    ∃ p : (graph n c.2).Walk u v, p.length ≤ k := by
  induction k generalizing u with
  | zero =>
    have h' : u = v := Fin.ext h
    subst u
    exact ⟨.nil, by simp⟩
  | succ k ih =>
    rcases h with h | ⟨z, hz, hes, hrest⟩
    · have h' : u = v := Fin.ext h
      subst u
      exact ⟨.nil, by simp⟩
    · let z' : Fin n := ⟨z, hr z hz⟩
      have hne : u ≠ z' := by
        intro eq
        have eqv : u.val = z := congrArg Fin.val eq
        rcases hes with ⟨e, hem, ha, hb⟩ | ⟨e, hem, ha, hb⟩
        · exact he e hem (ha.trans (eqv.trans hb.symm))
        · exact he e hem (ha.trans (eqv.symm.trans hb.symm))
      obtain ⟨p, hp⟩ := ih (u := z') hrest
      exact ⟨.cons (graph_adj.mpr ⟨hne, hes⟩) p, by simpa using Nat.succ_le_succ hp⟩

private lemma shortOfWalk {n : ℕ} {c : Certificate}
    (hm : ∀ v : Fin n, v.val ∈ c.1) {u v : Fin n} (p : (graph n c.2).Walk u v)
    {k : ℕ} (hp : p.length ≤ k) : shortWalk c u.val v.val k := by
  induction p generalizing k with
  | nil => cases k <;> simp [shortWalk]
  | @cons x y z h p ih =>
    cases k with
    | zero => simp at hp
    | succ k => exact Or.inr ⟨y.val, hm y, (graph_adj.mp h).2,
        ih (by simpa using hp)⟩

private lemma certificateSound {D : ℕ} {i : Instance} {c : Certificate}
    (hw : WellFormed D i) (hc : ValidCertificate D i c) :
    BoundedDiameterSpanningTreeFeasible i := by
  classical
  obtain ⟨hn, hl, hr, hd, hcount, hsub, hb, hshort⟩ := hc
  obtain ⟨he, hf⟩ := inputEdgeFacts hw hsub
  let T := graph i.1 c.2
  have hmem := vertex_mem hn hl hr
  have hwalk (u v : Fin i.1) : ∃ p : T.Walk u v, p.length ≤ D :=
    walkOfShort hr (fun e h => (he e h).2.2) (hshort _ (hmem u) _ (hmem v))
  have hT : T.IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    let : Nonempty (Fin i.1) := ⟨⟨0, hw.1.2.2.1.trans_le hw.1.2.2.2.1⟩⟩
    refine ⟨⟨fun u v => ⟨(hwalk u v).choose⟩⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, cardTreeEdges he hd hf]
    exact hcount
  refine ⟨T, ?_, hT, ?_, ?_⟩
  · rw [← graph_eq]
    intro u v h
    obtain ⟨hne, h⟩ := graph_adj.mp h
    apply graph_adj.mpr
    refine ⟨hne, ?_⟩
    rcases h with ⟨e, hem, h⟩ | ⟨e, hem, h⟩
    · exact Or.inl ⟨e, hsub e hem, h⟩
    · exact Or.inr ⟨e, hsub e hem, h⟩
  · rw [show T = graph i.1 c.2 from rfl, treeWeight hw hsub hd]
    exact hb
  · intro u v p hp
    obtain ⟨q, hq⟩ := hwalk u v
    have eq := (hT.existsUnique_path u v).unique hp q.bypass_isPath
    rw [eq, hw.2.1]
    exact q.length_bypass_le_length.trans hq

private noncomputable def certificateOf (i : Instance) (T : SimpleGraph (Fin i.1)) : Certificate :=
  open Classical in
  (List.range i.1, i.2.1.filter fun e => decide
    (edgeKey e ∈ T.edgeFinset.image (Sym2.map Fin.val)))

private lemma selectedSub {i : Instance} {T : SimpleGraph (Fin i.1)} :
    ∀ e ∈ (certificateOf i T).2, e ∈ i.2.1 :=
  fun _ h => (List.mem_filter.mp h).1

private lemma graph_certificateOf {i : Instance}
    {T : SimpleGraph (Fin i.1)}
    (hle : T ≤ BoundedDiameterSpanningTree.Graph i) :
    graph i.1 (certificateOf i T).2 = T := by
  classical
  ext u v
  rw [graph_adj]
  constructor
  · rintro ⟨_, ⟨e, he, hu, hv⟩ | ⟨e, he, hv, hu⟩⟩
    all_goals
      have hm := of_decide_eq_true (List.mem_filter.mp he).2
      obtain ⟨s, hs, hs'⟩ := Finset.mem_image.mp hm
      have hEq : s = s(u, v) := (Sym2.map.injective Fin.val_injective) (by
        rw [hs']
        simp [edgeKey, hu, hv])
      exact SimpleGraph.mem_edgeFinset.mp (hEq ▸ hs)
  · intro h
    have h' := hle h
    rw [← graph_eq] at h'
    obtain ⟨hne, hh⟩ := graph_adj.mp h'
    refine ⟨hne, ?_⟩
    have selected (e : Edge) (he : e ∈ i.2.1)
        (heq : edgeKey e = Sym2.map Fin.val s(u, v)) :
        e ∈ (certificateOf i T).2 := by
      apply List.mem_filter.mpr
      refine ⟨he, decide_eq_true ?_⟩
      exact heq ▸ Finset.mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr h)
    rcases hh with ⟨e, he, hu, hv⟩ | ⟨e, he, hv, hu⟩
    · exact Or.inl ⟨e, selected e he (by simp [edgeKey, hu, hv]), hu, hv⟩
    · exact Or.inr ⟨e, selected e he (by simp [edgeKey, hu, hv]), hv, hu⟩

open Classical in
private lemma certificateComplete {D : ℕ} {i : Instance} (hw : WellFormed D i)
    {T : SimpleGraph (Fin i.1)} (hle : T ≤ BoundedDiameterSpanningTree.Graph i)
    (ht : T.IsTree) (hb : ∑ e ∈ T.edgeFinset, BoundedDiameterSpanningTree.weight i e ≤ i.2.2.2)
    (hp : ∀ (u v : Fin i.1) (p : T.Walk u v), p.IsPath → p.length ≤ i.2.2.1) :
    ValidCertificate D i (certificateOf i T) := by
  classical
  let c := certificateOf i T
  have heq := graph_certificateOf hle
  have hn : (c.2.map ends).Nodup :=
    ((List.filter_sublist (l := i.2.1)).map ends).nodup hw.1.1.1
  obtain ⟨hf, hr⟩ := inputEdgeFacts hw (selectedSub (T := T))
  have hc := cardTreeEdges hf hn hr
  rw [heq] at hc
  refine ⟨List.nodup_range, List.length_range, fun _ => List.mem_range.mp, hn, ?_,
    selectedSub, ?_, ?_⟩
  · simpa [hc] using ht.card_edgeFinset
  · rw [← treeWeight hw selectedSub hn, heq]
    exact hb
  · intro u hu v hv
    let u' : Fin i.1 := ⟨u, List.mem_range.mp hu⟩
    let v' : Fin i.1 := ⟨v, List.mem_range.mp hv⟩
    have htree : (graph i.1 c.2).IsTree := heq ▸ ht
    obtain ⟨p, hpath, _⟩ := htree.existsUnique_path u' v'
    have hbnd (p : (graph i.1 c.2).Walk u' v') : p.IsPath → p.length ≤ D := by
      rw [← hw.2.1]
      have h' : ∀ p : (graph i.1 c.2).Walk u' v', p.IsPath → p.length ≤ i.2.2.1 := by
        rw [heq]
        exact hp u' v'
      exact h' p
    exact shortOfWalk (fun x => List.mem_range.mpr x.isLt) p (hbnd p hpath)

private lemma edgeList_length {es : List Edge} (m : ℕ)
    (h : ∀ e ∈ es, e.1.size ≤ m ∧ e.2.1.size ≤ m ∧ e.2.2.size ≤ 2) :
    (bitEncode es).length ≤ es.length * (8 * m + 11) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih fun f hf => h f (by simp [hf])
    change (delimit (delimit (bitEncode e.1) ++
      (delimit (bitEncode e.2.1) ++ bitEncode e.2.2)) ++ bitEncode es).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private lemma certificateSize {D : ℕ} {i : Instance} {x : Bits} {T : SimpleGraph (Fin i.1)}
    (hx : bitDecode x = some i) (hw : WellFormed D i)
    (hc : ValidCertificate D i (certificateOf i T)) :
    (bitEncode (certificateOf i T)).length ≤ 26 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, d, b⟩ := i
  obtain ⟨nr, rest, hr, hn, hs⟩ := decoded_pair_parts hx
  obtain ⟨er, _, her, hes, _⟩ := decoded_pair_parts hs
  let c := certificateOf (n, es, d, b) T
  let m := x.length + 1
  have he : es.length ≤ x.length := by
    have h := decoded_list_length_le hes
    rw [hr, her]
    simp only [List.length_append, length_delimit]
    omega
  have hsel : c.2.length ≤ x.length := (List.length_filter_le _ _).trans he
  have hcnt : c.2.length + 1 = n := hc.2.2.2.2.1
  have hnv : n ≤ m := by omega
  have hns : n.size ≤ m := by
    rw [← Option.some.inj hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    refine (Cslib.Complexity.FramedCNF.length_normalizeNat_le nr).trans ?_
    dsimp only [m]
    rw [hr]
    simp only [List.length_append, length_delimit]
    omega
  have hvs : (bitEncode c.1).length ≤ m * (2 * m + 1) := by
    apply (list_nat_encode_length_le c.1 m fun v hv =>
      (Nat.size_le_size (hc.2.2.1 v hv).le).trans hns).trans
    apply Nat.mul_le_mul_right
    rw [hc.2.1]
    exact hnv
  have hws : (bitEncode c.2).length ≤ m * (8 * m + 11) := by
    refine (edgeList_length m (fun e h => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    have hi := selectedSub (T := T) e h
    have he := (inputEdgeFacts hw (fun _ h => h)).1 e hi
    have hw' := hw.2.2 e hi
    exact ⟨(Nat.size_le_size he.1.le).trans hns, (Nat.size_le_size he.2.1.le).trans hns,
      (Nat.size_le_size (show e.2.2 ≤ 2 by omega)).trans (by decide)⟩
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ 26 * m ^ 2
  simp only [List.length_append, length_delimit]
  have hm : 1 ≤ m := by omega
  nlinarith [Nat.mul_le_mul_left m hm]

end Helpers

/-- **BOUNDED DIAMETER SPANNING TREE belongs to NP for every fixed `D ≥ 4`, even with edge weights
1 or 2.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedDiameterSpanningTreeFixedD_mem_NP (D : ℕ) (hD : 4 ≤ D) :
    boundedDiameterSpanningTreeFixedDDec D ∈ Cslib.Complexity.NP := by
  classical
  have _ := hD
  refine ⟨Polynomial.C 26 * (Polynomial.X + 1) ^ 2, (fun q => verify D q.1 q.2),
    polyVerify D, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [boundedDiameterSpanningTreeFixedDDec, verify, hx]
  | some i =>
    simp only [boundedDiameterSpanningTreeFixedDDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, T, hle, ht, hb, hp⟩
      have hc := certificateComplete hw hle ht hb hp
      refine ⟨bitEncode (certificateOf i T), ?_, (verify_iff hx (bitDecode_bitEncode _)).2 ⟨hw, hc⟩⟩
      simpa using certificateSize hx hw hc
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        have h := (verify_iff hx hw).1 hv
        exact ⟨h.1, certificateSound h.1 h.2⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeFixedD
