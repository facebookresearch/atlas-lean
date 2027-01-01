/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PennyGraphDominatingSetDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# NP-completeness of dominating set in penny graphs

For membership we verify a list of indices, using integer arithmetic for the two comparisons
with unit distance. For hardness we use the explicit drawing in the partial grid reduction.
Stretch each grid edge to a path of length four: this prevents contacts across missing edges,
while increasing the domination number by exactly one per edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PennyGraphDominatingSet

open Computability MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
open Gadgets PadDense EmitGrid Construction

private abbrev Pt := RatCode × RatCode
private abbrev Bits := List Bool

/-! ### Formulation in terms of distances -/

private def Positive (p : Pt) : Prop := 0 < p.1.2 ∧ 0 < p.2.2

private theorem formed {P : List Pt} {k : ℕ} (hb : 1 ≤ k ∧ k ≤ P.length)
    (hp : ∀ i : Fin P.length, Positive P[i])
    (hs : ∀ i j : Fin P.length, i ≠ j → 1 ≤ dist (point P[i]) (point P[j])) :
    WellFormed (P, k) := by
  refine ⟨⟨?_, List.nodup_iff_injective_getElem.mpr ?_, hb⟩, hs⟩
  · intro p h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
    exact hp i
  · intro i j h
    simp only [List.getElem_map, Prod.mk.injEq] at h
    apply Fin.ext
    by_contra ne
    have h' := hs ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩
      (fun e => ne (congrArg (@Fin.val P.length) e))
    suffices (1 : ℝ) ≤ 0 from (not_le.mpr zero_lt_one) this
    simpa [point, h.1, h.2] using h'

private theorem covers {P : List Pt} (S : Finset (Fin P.length)) :
    (unitDiskGraph P).IsDominating ↑S ↔
      ∀ i : Fin P.length, ∃ j ∈ S, dist (point P[i]) (point P[j]) ≤ 1 := by
  constructor
  · intro h i
    rcases h i with hi | ⟨j, hj, hadj⟩
    · exact ⟨i, hi, by simp⟩
    refine ⟨j, hj, ?_⟩
    rcases hadj.2 with h' | h'
    · exact (dist_comm _ _).trans_le h'
    · exact h'
  · intro h i
    obtain ⟨j, hj, hd⟩ := h i
    by_cases e : j = i
    · exact .inl (e ▸ hj)
    · exact .inr ⟨j, hj, e, .inr hd⟩

/-! ### Polynomial-time operations on framed strings -/

private structure Fast (α : Type) [BitstringEncoding α] where
  run : Bits → α
  poly : IsPolyTime run

private abbrev W := Fast Bits
private abbrev B := Fast Bool

private def input : W := ⟨id, polyDecode polyEncode⟩
private def first (a : W) : W := ⟨_, a.poly.comp polyFirstFrame⟩
private def rest (a : W) : W := ⟨_, a.poly.comp polyAfterFrame⟩
private def lit (t : Bits) : W := ⟨_, polyConst t⟩
private def one := lit (encodeNat 1)
private def empty := lit []
private def plus (a b : W) : W := ⟨_, polyEncodeAdd a.poly b.poly⟩
private def times (a b : W) : W := ⟨_, polyEncodeMul a.poly b.poly⟩
private def eqn (a b : W) : B := ⟨_, polyNatEq a.poly b.poly⟩
private def lt (a b : W) : B := ⟨_, polyNatLt a.poly b.poly⟩
private def neg (b : B) : B := ⟨_, polyNotB b.poly⟩
private def both (a b : B) : B := ⟨_, combine Bool.and a.poly b.poly⟩
private def either (a b : B) : B := ⟨_, combine Bool.or a.poly b.poly⟩
private def branch (b : B) (x y : W) : W := ⟨_, polyIte b.poly x.poly y.poly⟩
private def join (a b : W) : W := ⟨_, polyAppend a.poly b.poly⟩
private def pack (a b : W) : W := ⟨_, polyPack a.poly b.poly⟩
private def edge (a b : W) : W := pack (pack a b) empty
private def len (a : W) : W := ⟨_, (PolyCount.length a.poly).binary⟩
private def tail (d : ℕ) : W := rest^[d] input
private def read (d : ℕ) : W := first (tail d)

private def litN (n : ℕ) := lit (encodeNat n)
private def square (x : W) := times x x
private def mark (x : W) : W := ⟨marks [false] ∘ x.run, x.poly.comp (polyBlocks _ _ _)⟩
private def nth (i xs : W) : W := ⟨_, polyFrameAt i.poly xs.poly⟩

-- Each loop pushes the current index as a new first frame.
private def each (ticks body : W) : W :=
  ⟨fun s => (List.range (ticks.run s).length).flatMap
    (fun j => body.run (delimit (encodeNat j) ++ s)), by
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
      (f := fun x j => body.run (delimit (encodeNat j) ++ x)) (PolyCount.length ticks.poly)
    exact (polyPack (PolyCount.length polyFirstFrame).binary polyAfterFrame).comp body.poly⟩

/-! ### Certificate verifier -/

private def isNil (a : W) : B := ⟨_, a.poly.comp polyIsEmpty⟩
private def someIndex (ticks : W) (body : B) : B := neg (isNil (each ticks (branch body one empty)))
private def allIndices (ticks : W) (body : B) : B := neg (someIndex ticks (neg body))
private def positive (a : W) : B := lt empty a
private def pairPos (p : W) : B := both (positive (rest (first p))) (positive (rest (rest p)))

private def high (p q : W) :=
  plus (times (first (first p)) (rest q)) (times (rest (first q)) (rest p))
private def low (p q : W) := high q p

private def distanceTerms (p q : W) : W × W :=
  let x := first p
  let y := rest p
  let u := first q
  let v := rest q
  let a := high x u
  let b := low x u
  let c := high y v
  let e := low y v
  let d := square (times (rest x) (rest u))
  let f := square (times (rest y) (rest v))
  let lhs := plus (times (plus (square a) (square b)) f) (times (plus (square c) (square e)) d)
  let twice := fun z : W => plus z z
  let rhs := plus (times d f) (twice (plus (times (times a b) f) (times (times c e) d)))
  (lhs, rhs)

private def atMostOne (p q : W) : B := neg (lt (distanceTerms p q).2 (distanceTerms p q).1)
private def atLeastOne (p q : W) : B := neg (lt (distanceTerms p q).1 (distanceTerms p q).2)

private def points (depth : ℕ) := first (read depth)
private def indices (depth : ℕ) := tail (depth + 1)

private def okInput : B := by
  have natPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have rat := polyDecodable_prod natPair polyDecodable_nat
  have inst :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod rat rat)) polyDecodable_nat
  exact ⟨fun s => (bitDecode (α := UnitDiskDominatingSetInstance) ((read 0).run s)).isSome,
    inst _ (read 0).poly⟩

private def okCert : B := ⟨fun s => (bitDecode (α := List ℕ) ((indices 0).run s)).isSome,
  polyDecodable_list polyDecodable_nat _ (indices 0).poly⟩

private def bounds : B :=
  let k := rest (read 0)
  both (both (positive k) (neg (lt (len (mark (points 0))) k)))
    (both (neg (lt k (len (mark (indices 0)))))
      (allIndices (mark (indices 0)) (lt (nth (read 0) (indices 1)) (len (mark (points 1))))))

-- Check separation against all points and coverage by a certificate point.
private def perPoint : B :=
  let p := nth (read 1) (points 2)
  let q := nth (read 0) (points 2)
  let center := nth (nth (read 0) (indices 2)) (points 2)
  both (pairPos (nth (read 0) (points 1))) (both
    (allIndices (mark (points 1)) (either (eqn (read 1) (read 0)) (atLeastOne p q)))
    (someIndex (mark (indices 1)) (atMostOne p center)))

private def checks : B :=
  both (both okInput okCert) (both bounds (allIndices (mark (points 0)) perPoint))

private def verify (q : Bits × Bits) := checks.run (delimit q.1 ++ q.2)

private theorem verifyPoly : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have packed := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (packed.comp checks.poly) fun ⟨x, w⟩ => ?_
  change checks.run (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem count_marks {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) : (marks [false] x).length = l.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, marks_frames, List.flatten_replicate_singleton, List.length_replicate]
  exact (List.mapM_eq_some_iff_forall₂.mp hm).length_eq

private theorem at_index {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) (i : Fin l.length) :
    bitDecode (frameAt (encodeNat i.val) x) = some l[i] := by
  change bitDecode (frameAt (encodeNat i.val) x) = some l[i.val]
  simpa only [decode_encodeNat] using frameAt_decode h (j := encodeNat i.val)
    (by simpa only [decode_encodeNat] using i.isLt)

private theorem some_iff (t : W) (a : B) (s : Bits) {n : ℕ} (h : (t.run s).length = n) :
    (someIndex t a).run s = true ↔
      ∃ i : Fin n, a.run (delimit (encodeNat i.val) ++ s) = true := by
  change (!(List.range (t.run s).length |>.flatMap fun j =>
    if a.run (delimit (encodeNat j) ++ s) then encodeNat 1 else []).isEmpty) = true ↔ _
  have hn : encodeNat 1 ≠ [] := by decide
  simp [h, List.flatMap_eq_nil_iff, hn, Fin.exists_iff]

private theorem all_iff (t : W) (a : B) (s : Bits) {n : ℕ} (h : (t.run s).length = n) :
    (allIndices t a).run s = true ↔
      ∀ i : Fin n, a.run (delimit (encodeNat i.val) ++ s) = true := by
  change (!(someIndex t (neg a)).run s) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, some_iff t (neg a) s h]
  simp [neg]

private def coordOf (x : Bits) : RatCode :=
  ((decodeNat (firstFrame (firstFrame x)), decodeNat (afterFrame (firstFrame x))),
    decodeNat (afterFrame x))

private def ptOf (x : Bits) : Pt := (coordOf (firstFrame x), coordOf (afterFrame x))

private theorem pt_decode {x : Bits} {p : Pt} (h : bitDecode x = some p) : ptOf x = p := by
  have coord {s : Bits} {r : RatCode} (hr : bitDecode s = some r) : coordOf s = r := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hr
    obtain ⟨h₃, h₄⟩ := decode_pair_fields h₁
    exact Prod.ext (Prod.ext (Option.some.inj h₃) (Option.some.inj h₄)) (Option.some.inj h₂)
  exact Prod.ext (coord (decode_pair_fields h).1) (coord (decode_pair_fields h).2)

-- Clear the two positive denominators and put negative terms on the other side.
private def plusPart (a b : RatCode) := a.1.1 * b.2 + b.1.2 * a.2

private theorem coord_sub {a b : RatCode} (ha : 0 < a.2) (hb : 0 < b.2) :
    (a.val : ℝ) - (b.val : ℝ) =
      ((plusPart a b : ℝ) - plusPart b a) / ((a.2 : ℝ) * b.2) := by
  simp only [RatCode.val, plusPart]
  push_cast
  field_simp
  ring

private def terms (p q : Pt) : ℕ × ℕ :=
  let a := plusPart p.1 q.1
  let b := plusPart q.1 p.1
  let c := plusPart p.2 q.2
  let e := plusPart q.2 p.2
  let d := (p.1.2 * q.1.2) ^ 2
  let f := (p.2.2 * q.2.2) ^ 2
  let z := a * b * f + c * e * d
  ((a ^ 2 + b ^ 2) * f + (c ^ 2 + e ^ 2) * d, d * f + (z + z))

private theorem terms_iff {p q : Pt} (hp : Positive p) (hq : Positive q) :
    ((terms p q).1 ≤ (terms p q).2 ↔ dist (point p) (point q) ≤ 1) ∧
    ((terms p q).2 ≤ (terms p q).1 ↔ 1 ≤ dist (point p) (point q)) := by
  have hd : (0 : ℝ) < (p.1.2 : ℝ) * q.1.2 := by have := hp.1; have := hq.1; positivity
  have hf : (0 : ℝ) < (p.2.2 : ℝ) * q.2.2 := by have := hp.2; have := hq.2; positivity
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, ← sq_le_sq₀ zero_le_one dist_nonneg,
    EuclideanSpace.dist_sq_eq, one_pow]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  rw [coord_sub hp.1 hq.1, coord_sub hp.2 hq.2, div_pow, div_pow,
    div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity),
    one_le_div (by positivity), ← @Nat.cast_le ℝ _ _ _ _ _ (terms p q).1 (terms p q).2,
    ← @Nat.cast_le ℝ _ _ _ _ _ (terms p q).2 (terms p q).1]
  simp only [terms]
  push_cast
  constructor <;> constructor <;> intro h <;> linarith only [h]

private theorem distance_iff (a b : W) (s : Bits) {p q : Pt}
    (ha : bitDecode (a.run s) = some p) (hb : bitDecode (b.run s) = some q)
    (hp : Positive p) (hq : Positive q) :
    ((atMostOne a b).run s = true ↔ dist (point p) (point q) ≤ 1) ∧
    ((atLeastOne a b).run s = true ↔ 1 ≤ dist (point p) (point q)) := by
  have ht : (decodeNat ((distanceTerms a b).1.run s),
      decodeNat ((distanceTerms a b).2.run s)) = terms p q := by
    rw [← pt_decode ha, ← pt_decode hb]
    simp only [distanceTerms, high, low, square, times, plus, first, rest, Function.comp_apply,
      decode_encodeNat, terms, plusPart, ptOf, coordOf, sq]
  simp only [atMostOne, atLeastOne, neg, lt, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, (Prod.mk.inj ht).1, (Prod.mk.inj ht).2]
  exact terms_iff hp hq

private def push (i : ℕ) (s : Bits) := delimit (encodeNat i) ++ s

private theorem bound_iff {x w : Bits} {P : List Pt} {k : ℕ} {c : List ℕ}
    (hx : bitDecode x = some (P, k)) (hw : bitDecode w = some c) :
    bounds.run (delimit x ++ w) = true ↔
      (1 ≤ k ∧ k ≤ P.length) ∧ c.length ≤ k ∧ ∀ j : Fin c.length, c[j] < P.length := by
  have hp := count_marks (decode_pair_fields hx).1
  have hk : decodeNat (afterFrame x) = k := Option.some.inj (decode_pair_fields hx).2
  have hc := count_marks hw
  unfold bounds
  simp only [both, Bool.and_eq_true]
  have dn (n : ℕ) : decodeNat (bitEncode n) = n := decode_encodeNat n
  have hz : decodeNat [] = 0 := rfl
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp [positive, lt, neg, rest, read, tail, first, input, empty, lit, len, mark, points,
      hz, hk, hp, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  · simp [lt, neg, rest, read, tail, first, input, len, mark, indices, hk, hc]
  · rw [all_iff _ _ _ (n := c.length) (by
      change (marks [false] (afterFrame (delimit x ++ w))).length = _
      rw [afterFrame_delimit, hc])]
    refine forall_congr' fun j => ?_
    simp only [lt, nth, indices, points, read, tail, Function.iterate_succ_apply',
      Function.iterate_zero_apply, rest, first, input, id_eq, Function.comp_apply,
      firstFrame_delimit, afterFrame_delimit, len, mark, dn, decide_eq_true_eq]
    have he : decodeNat (frameAt (encodeNat j) w) = c[j] := Option.some.inj (at_index hw j)
    rw [he, hp]

private theorem scan_iff {x w : Bits} {P : List Pt} {k : ℕ} {c : List ℕ}
    (hx : bitDecode x = some (P, k)) (hw : bitDecode w = some c)
    (hc : ∀ j : Fin c.length, c[j] < P.length) :
    (allIndices (mark (points 0)) perPoint).run (delimit x ++ w) = true ↔
      (∀ i : Fin P.length, Positive P[i]) ∧
      (∀ i j : Fin P.length, i ≠ j → 1 ≤ dist (point P[i]) (point P[j])) ∧
      ∀ i : Fin P.length, ∃ j : Fin c.length,
        dist (point P[i]) (point (P.get ⟨c[j], hc j⟩)) ≤ 1 := by
  have hP := (decode_pair_fields hx).1
  let s := delimit x ++ w
  have size : (mark (points 0)).run s = marks [false] (firstFrame x) := by
    change marks [false] (firstFrame (firstFrame (delimit x ++ w))) = _
    rw [firstFrame_delimit]
  rw [all_iff _ _ _ ((congrArg List.length size).trans (count_marks hP))]
  have pos (i : Fin P.length) :
      (pairPos (nth (read 0) (points 1))).run (push i s) = true ↔ Positive P[i] := by
    rw [← pt_decode (at_index hP i)]
    have hz : decodeNat [] = 0 := rfl
    simp only [pairPos, both, positive, lt, first, rest, nth, points, read, tail,
      Function.iterate_succ_apply', Function.iterate_zero_apply, input, id_eq, empty, lit,
      Function.comp_apply, push, s, firstFrame_delimit, afterFrame_delimit, hz, Bool.and_eq_true,
      decide_eq_true_eq, Positive, ptOf, coordOf]
  have step (i : Fin P.length) (hp : ∀ j : Fin P.length, Positive P[j]) :
      perPoint.run (push i s) = true ↔
        (∀ j : Fin P.length, i ≠ j → 1 ≤ dist (point P[i]) (point P[j])) ∧
        ∃ j : Fin c.length, dist (point P[i]) (point (P.get ⟨c[j], hc j⟩)) ≤ 1 := by
    have h1 : ((mark (points 1)).run (push i s)).length = P.length := by
      simp only [mark, points, read, tail, Function.iterate_succ_apply',
        Function.iterate_zero_apply, input, id_eq, Function.comp_apply, rest,
        first, push, s, firstFrame_delimit,
        afterFrame_delimit, count_marks hP]
    have h2 : ((mark (indices 1)).run (push i s)).length = c.length := by
      simp only [mark, indices, tail, Function.iterate_succ_apply',
        Function.iterate_zero_apply, input, id_eq, Function.comp_apply, rest,
        push, s, afterFrame_delimit, count_marks hw]
    have hpi (j : ℕ) : bitDecode ((nth (read 1) (points 2)).run (push j (push i s))) =
        some P[i] := by
      simp only [nth, points, read, tail, Function.iterate_succ_apply',
        Function.iterate_zero_apply, input, id_eq, Function.comp_apply, rest,
        first, push, s, firstFrame_delimit,
        afterFrame_delimit, at_index hP i]
    unfold perPoint
    change (_ && (_ && _)) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, pos, and_iff_right (hp i), all_iff _ _ _ h1,
      some_iff _ _ _ h2]
    apply and_congr
    · refine forall_congr' fun j => ?_
      have hj : bitDecode ((nth (read 0) (points 2)).run (push j (push i s))) = some P[j] := by
        simp only [nth, points, read, tail, Function.iterate_succ_apply',
          Function.iterate_zero_apply, input, id_eq, Function.comp_apply, rest,
          first, push, s, firstFrame_delimit,
          afterFrame_delimit, at_index hP j]
      have he : (eqn (read 1) (read 0)).run (push j (push i s)) = true ↔ i = j := by
        simp only [eqn, read, tail, Function.iterate_succ_apply',
          Function.iterate_zero_apply, input, id_eq, Function.comp_apply, rest,
          first, push, firstFrame_delimit,
          afterFrame_delimit, decode_encodeNat, decide_eq_true_eq, Fin.ext_iff]
      change (_ || _) = true ↔ _
      rw [Bool.or_eq_true]
      exact (or_congr he (distance_iff _ _ _ (hpi j) hj (hp i) (hp j)).2).trans (by tauto)
    · refine exists_congr fun j => ?_
      have hj : bitDecode ((nth (nth (read 0) (indices 2)) (points 2)).run
          (push j (push i s))) = some (P.get ⟨c[j], hc j⟩) := by
        have e : decodeNat (frameAt (encodeNat j) w) = c[j] := Option.some.inj (at_index hw j)
        simp only [nth, indices, points, read, tail, Function.iterate_succ_apply',
          Function.iterate_zero_apply, input, id_eq, Function.comp_apply, rest,
          first, push, s,
          firstFrame_delimit, afterFrame_delimit]
        simpa only [e, List.get_eq_getElem] using frameAt_decode hP (j := frameAt (encodeNat j) w)
          (by rw [e]; exact hc j)
      exact (distance_iff _ _ _ (hpi j) hj (hp i) (hp ⟨_, hc j⟩)).1
  constructor
  · intro h
    have hp (i : Fin P.length) := (pos i).mp (Bool.and_eq_true _ _ |>.mp (h i)).1
    exact ⟨hp, fun i => ((step i hp).mp (h i)).1, fun i => ((step i hp).mp (h i)).2⟩
  · rintro ⟨hp, hd, h⟩ i
    exact (step i hp).mpr ⟨hd i, h i⟩

private theorem verify_iff (x w : Bits) :
    verify (x, w) = true ↔
      ((bitDecode (α := UnitDiskDominatingSetInstance) x).isSome = true ∧
        (bitDecode (α := List ℕ) w).isSome = true) ∧
      bounds.run (delimit x ++ w) = true ∧
      (allIndices (mark (points 0)) perPoint).run (delimit x ++ w) = true := by
  change (((bitDecode (α := UnitDiskDominatingSetInstance) (firstFrame (delimit x ++ w))).isSome &&
    (bitDecode (α := List ℕ) (afterFrame (delimit x ++ w))).isSome) &&
      (bounds.run (delimit x ++ w) &&
      (allIndices (mark (points 0)) perPoint).run (delimit x ++ w))) = true ↔ _
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true]

private theorem membership : pennyGraphDominatingSetDec ∈ NP := by
  classical
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify, verifyPoly, fun x => ?_⟩
  cases hx : bitDecode (α := UnitDiskDominatingSetInstance) x with
  | none => simp [pennyGraphDominatingSetDec, hx, verify_iff]
  | some a =>
    obtain ⟨P, k⟩ := a
    simp only [pennyGraphDominatingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hp, _, hb⟩, hs⟩, S, hS, hdom⟩
      let c := S.toList.map Fin.val
      have hl : c.length ≤ k := by simpa [c] using hS
      have hc (j : Fin c.length) : c[j] < P.length := by
        have hm : c[j] ∈ S.toList.map Fin.val := List.getElem_mem ..
        obtain ⟨i, _, e⟩ := List.mem_map.mp hm
        exact e ▸ i.isLt
      have hm := decoded_fst_list_length_le hx
      refine ⟨bitEncode c, ?_, (verify_iff _ _).mpr ⟨by simp [hx],
        (bound_iff hx (bitDecode_bitEncode c)).mpr ⟨hb, hl, hc⟩,
        (scan_iff hx (bitDecode_bitEncode c) hc).mpr ⟨fun i => hp _ (List.getElem_mem ..), hs, ?_⟩⟩⟩
      · have he := bounded_nat_list_encode_length_le c x.length ((hl.trans hb.2).trans hm)
          (fun a ha => by obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha; exact (hc j).trans_le hm)
        simpa using he
      · intro i
        obtain ⟨v, hv, hd⟩ := (covers S).mp hdom i
        have hv' : v.val ∈ c := List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv'
        refine ⟨j, ?_⟩
        change c[j] = v.val at hj
        simp only [hj]
        exact hd
    · rintro ⟨w, _, hw⟩
      obtain ⟨⟨_, hc⟩, hb, hs⟩ := (verify_iff x w).mp hw
      obtain ⟨c, he⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨hk, hl, ht⟩ := (bound_iff hx he).mp hb
      obtain ⟨hp, hd, hdom⟩ := (scan_iff hx he ht).mp hs
      let f (j : Fin c.length) : Fin P.length := ⟨c[j], ht j⟩
      refine ⟨formed hk hp hd, Finset.univ.image f, Finset.card_image_le.trans ?_,
        (covers _).mpr fun i => ?_⟩
      · simpa using hl
      · obtain ⟨j, hj⟩ := hdom i
        exact ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ _), hj⟩

/-! ### Unit contacts on the dilated grid -/

private abbrev Site := ℕ × ℕ

private def code (p : Site) : Pt := (((p.1, 0), 1), ((p.2, 0), 1))

private def gap (p q : Site) : ℕ := p.1.dist q.1 + p.2.dist q.2

private theorem gap_symm (p q : Site) : gap p q = gap q p := by
  simp only [gap, Nat.dist_comm]

private theorem gap_triangle (p q r : Site) : gap p r ≤ gap p q + gap q r := by
  have := Nat.dist.triangle_inequality p.1 q.1 r.1
  have := Nat.dist.triangle_inequality p.2 q.2 r.2
  unfold gap
  omega

private theorem gap_zero {p q : Site} : gap p q = 0 ↔ p = q := by
  simp only [gap, Nat.dist, Prod.ext_iff]
  omega

private theorem code_dist (p q : Site) :
    (dist (point (code p)) (point (code q)) ≤ 1 ↔ gap p q ≤ 1) ∧
    (1 ≤ dist (point (code p)) (point (code q)) ↔ p ≠ q) := by
  have axis (a b : ℕ) : ((a : ℝ) - b) ^ 2 = ((a.dist b : ℕ) : ℝ) ^ 2 := by
    simp only [Nat.dist]
    rcases le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  rw [← sq_le_sq₀ dist_nonneg zero_le_one, ← sq_le_sq₀ zero_le_one dist_nonneg,
    EuclideanSpace.dist_sq_eq, one_pow, ne_eq, ← gap_zero]
  simp only [point, code, Fin.sum_univ_two, Real.dist_eq, RatCode.val, sq_abs, gap,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  simp only [sub_zero, div_one, axis]
  norm_cast
  generalize p.1.dist q.1 = a
  generalize p.2.dist q.2 = b
  have ha : a ≤ a ^ 2 := by nlinarith
  have hb : b ≤ b ^ 2 := by nlinarith
  constructor
  · constructor
    · omega
    · intro h
      have : a ≤ 1 := by omega
      have : b ≤ 1 := by omega
      interval_cases a <;> interval_cases b <;> first | decide | omega
  · constructor
    · intro h h'
      simp_all
    · omega

private def blend (a b : ℕ) (p q : Site) : Site := (a * p.1 + b * q.1, a * p.2 + b * q.2)

private def old (p : Site) := blend 4 0 p p

private def inner (p q : Site) (i : Fin 3) : Site :=
  if i = 0 then blend 3 1 p q else if i = 1 then blend 2 2 p q else blend 1 3 p q

private theorem gap_old (p q : Site) : gap (old p) (old q) ≤ 1 ↔ p = q := by
  simp only [old, blend, gap, Nat.dist, Prod.ext_iff]
  omega

private theorem gap_port {p q : Site} (h : gap p q = 1) (r : Site) (i : Fin 3) :
    gap (old r) (inner p q i) ≤ 1 ↔ (r = p ∧ i = 0) ∨ (r = q ∧ i = 2) := by
  fin_cases i <;> norm_num [inner, old, blend, gap, Nat.dist, Prod.ext_iff] at h ⊢ <;> omega

private theorem old_ne_inner {p q : Site} (h : gap p q = 1) (r : Site) (i : Fin 3) :
    old r ≠ inner p q i := by
  fin_cases i <;> norm_num [inner, old, blend, gap, Nat.dist, Prod.ext_iff] at h ⊢ <;> omega

private theorem gap_inner {p q : Site} (h : gap p q = 1) (i j : Fin 3) :
    gap (inner p q i) (inner p q j) = i.val.dist j.val := by
  fin_cases i <;> fin_cases j <;>
    norm_num [inner, blend, gap, Nat.dist] at h ⊢ <;>
    first | (change _ = (1 : ℕ); omega) | (change _ = (2 : ℕ); omega)

private theorem direction {p q : Site} (h : gap p q = 1) :
    (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨ (p.1 = q.1 ∧ q.2 + 1 = p.2) := by
  unfold gap Nat.dist at h
  omega

-- The midpoints of distinct unit edges have Manhattan distance at least four after scaling.
set_option maxHeartbeats 800000 in
-- Comparing midpoints by integer arithmetic splits into sixteen direction pairs.
private theorem same_cell {p q r s : Site} (h : gap p q = 1) (k : gap r s = 1)
    {i j : Fin 3} (d : gap (inner p q i) (inner r s j) ≤ 1) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have h₁ := gap_triangle (inner p q 1) (inner p q i) (inner r s 1)
  have h₂ := gap_triangle (inner p q i) (inner r s j) (inner r s 1)
  rw [gap_inner h] at h₁
  rw [gap_inner k] at h₂
  have hm : gap (inner p q 1) (inner r s 1) ≤ 3 := by
    simp only [Nat.dist, Fin.val_one] at h₁ h₂
    omega
  clear h₁ h₂ d i j
  replace h := direction h
  replace k := direction k
  norm_num [gap, Nat.dist, inner, blend, Prod.ext_iff] at hm ⊢
  rcases h with h | h | h | h <;> rcases k with k | k | k | k <;> omega

/-! ### Domination under four-edge subdivision -/

open MetaMathlibExt.Complexity.NPComplete.DominatingSet (Graph DominatingSetFeasible)

private structure Drawing (n : ℕ) (E : List Site) where
  coord : ℕ → Site
  inj : Function.Injective coord
  simple : DominatingSet.WellFormed (n, E, 0)
  unit : ∀ e ∈ E, gap (coord e.1) (coord e.2) = 1

private abbrev Vertex (n m : ℕ) := Fin n ⊕ (Fin m × Fin 3)

namespace Drawing

variable {n : ℕ} {E : List Site} (g : Drawing n E)

private def left (e : Fin E.length) : Fin n :=
  ⟨E[e].1, (g.simple.2 _ (List.getElem_mem ..)).1⟩

private def right (e : Fin E.length) : Fin n :=
  ⟨E[e].2, (g.simple.2 _ (List.getElem_mem ..)).2.1⟩

private theorem step (e : Fin E.length) : gap (g.coord E[e].1) (g.coord E[e].2) = 1 :=
  g.unit _ (List.getElem_mem ..)

private def pos : Vertex n E.length → Site
  | .inl v => old (g.coord v)
  | .inr (e, i) => inner (g.coord E[e].1) (g.coord E[e].2) i

private def Near (a b : Vertex n E.length) := gap (g.pos a) (g.pos b) ≤ 1

private theorem symm {a b : Vertex n E.length} : g.Near a b → g.Near b a := by
  unfold Near
  rw [gap_symm]
  exact id

private theorem atOld (a b : Fin n) : g.Near (.inl a) (.inl b) ↔ a = b := by
  rw [Near, pos, pos, gap_old, g.inj.eq_iff, Fin.ext_iff]

private theorem atPort (a : Fin n) (e : Fin E.length) (i : Fin 3) :
    g.Near (.inl a) (.inr (e, i)) ↔ (a = g.left e ∧ i = 0) ∨ (a = g.right e ∧ i = 2) := by
  rw [Near, pos, pos, gap_port (g.step e), g.inj.eq_iff, g.inj.eq_iff]
  simp only [Fin.ext_iff, left, right]

private theorem same {e f : Fin E.length} {i j : Fin 3}
    (h : g.Near (.inr (e, i)) (.inr (f, j))) : e = f := by
  rcases same_cell (g.step e) (g.step f) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact List.nodup_iff_injective_get.mp g.simple.1 (Prod.ext (g.inj h₁) (g.inj h₂))
  · have hr : (E[e].2, E[e].1) = E[f] := Prod.ext (g.inj h₂) (g.inj h₁)
    have he : E[e] ∈ E := List.getElem_mem ..
    exact ((g.simple.2 _ he).2.2.2 (by rw [hr]; exact List.getElem_mem ..)).elim

private theorem along (e : Fin E.length) (i j : Fin 3) :
    g.Near (.inr (e, i)) (.inr (e, j)) ↔ i.val.dist j.val ≤ 1 := by
  rw [Near, pos, pos, gap_inner (g.step e)]

private theorem pos_injective : Function.Injective g.pos := by
  rintro (a | ⟨e, i⟩) (b | ⟨f, j⟩) h
  · exact congrArg Sum.inl ((g.atOld a b).mp (by unfold Near; rw [h, gap_zero.mpr rfl]; decide))
  · exact (old_ne_inner (g.step f) (g.coord a) j h).elim
  · exact (old_ne_inner (g.step e) (g.coord b) i h.symm).elim
  · have hz := gap_zero.mpr h
    obtain rfl := g.same (e := e) (f := f) (i := i) (j := j) (hz.le.trans (by decide))
    rw [pos, pos, gap_inner (g.step e)] at hz
    rw [Fin.ext (Nat.eq_of_dist_eq_zero hz)]

private def Dominated (k : ℕ) : Prop :=
  ∃ S : Finset (Vertex n E.length), S.card ≤ k + E.length ∧ ∀ v, ∃ u ∈ S, g.Near v u

private def Hits (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ S ∨ ∃ e, (v = g.left e ∨ v = g.right e) ∧ (g.left e ∈ S ∨ g.right e ∈ S)

private theorem hits_iff (S : Finset (Fin n)) (k : ℕ) :
    g.Hits S ↔ ∀ v, v ∈ S ∨ ∃ u ∈ S, (Graph (n, E, k)).Adj u v := by
  constructor
  · intro h v
    have edge (e : Fin E.length) : (Graph (n, E, k)).Adj (g.left e) (g.right e) := by
      have he : E[e] ∈ E := List.getElem_mem ..
      exact ⟨fun h => (g.simple.2 _ he).2.2.1 (congrArg (@Fin.val n) h), .inl he⟩
    rcases h v with h | ⟨e, rfl | rfl, hl | hr⟩
    · exact .inl h
    · exact .inl hl
    · exact .inr ⟨_, hr, (edge e).symm⟩
    · exact .inr ⟨_, hl, edge e⟩
    · exact .inl hr
  · intro h v
    rcases h v with h | ⟨u, hu, _, hm | hm⟩
    · exact .inl h
    · obtain ⟨e, he⟩ := List.mem_iff_get.mp hm
      have hl : g.left e = u := Fin.ext (congrArg Prod.fst he)
      have hr : g.right e = v := Fin.ext (congrArg Prod.snd he)
      exact .inr ⟨e, .inr hr.symm, .inl (hl.symm ▸ hu)⟩
    · obtain ⟨e, he⟩ := List.mem_iff_get.mp hm
      have hl : g.left e = v := Fin.ext (congrArg Prod.fst he)
      have hr : g.right e = u := Fin.ext (congrArg Prod.snd he)
      exact .inr ⟨e, .inl hl.symm, .inr (hr.symm ▸ hu)⟩

-- Choose the far port from a selected endpoint, or the middle if neither endpoint is selected.
private theorem extend {k : ℕ} (h : DominatingSetFeasible (n, E, k)) : g.Dominated k := by
  obtain ⟨S, hk, hS⟩ := h
  have hits := (g.hits_iff S k).mpr hS
  let pick (e : Fin E.length) : Fin 3 :=
    if g.left e ∈ S then 2 else if g.right e ∈ S then 0 else 1
  let T : Finset (Vertex n E.length) :=
    S.image Sum.inl ∪ Finset.univ.image (fun e => Sum.inr (e, pick e))
  have keep {v} (hv : v ∈ S) : Sum.inl v ∈ T :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
  have added (e) : Sum.inr (e, pick e) ∈ T :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
  refine ⟨T, (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans hk) (Finset.card_image_le.trans (by simp))), ?_⟩
  rintro (v | ⟨e, i⟩)
  · by_cases hv : v ∈ S
    · exact ⟨_, keep hv, (g.atOld v v).mpr rfl⟩
    obtain ⟨e, he, hs⟩ := (hits v).resolve_left hv
    refine ⟨_, added e, (g.atPort _ _ _).mpr ?_⟩
    rcases he with rfl | rfl
    · exact .inl ⟨rfl, by simp [pick, hv, hs.resolve_left hv]⟩
    · exact .inr ⟨rfl, by simp [pick, hs.resolve_right hv]⟩
  · by_cases hl : g.left e ∈ S
    · by_cases hi : i = 0
      · exact ⟨_, keep hl, g.symm ((g.atPort _ _ _).mpr (.inl ⟨rfl, hi⟩))⟩
      · refine ⟨_, added e, (g.along _ _ _).mpr ?_⟩
        rw [show pick e = 2 by simp [pick, hl]]
        change i.val.dist 2 ≤ 1
        unfold Nat.dist
        omega
    · by_cases hr : g.right e ∈ S
      · by_cases hi : i = 2
        · exact ⟨_, keep hr, g.symm ((g.atPort _ _ _).mpr (.inr ⟨rfl, hi⟩))⟩
        · refine ⟨_, added e, (g.along _ _ _).mpr ?_⟩
          rw [show pick e = 0 by simp [pick, hl, hr]]
          change i.val.dist 0 ≤ 1
          unfold Nat.dist
          omega
      · refine ⟨_, added e, (g.along _ _ _).mpr ?_⟩
        rw [show pick e = 1 by simp [pick, hl, hr]]
        change i.val.dist 1 ≤ 1
        unfold Nat.dist
        omega

-- Reserve one chosen interior for each middle vertex and project everything else.
private theorem project {k : ℕ} (h : g.Dominated k) : DominatingSetFeasible (n, E, k) := by
  classical
  obtain ⟨T, hk, hd⟩ := h
  have mid (e : Fin E.length) : ∃ i : Fin 3, Sum.inr (e, i) ∈ T := by
    obtain ⟨v | ⟨f, j⟩, hv, hn⟩ := hd (.inr (e, 1))
    · have := (g.atPort _ _ _).mp (g.symm hn)
      simp at this
    · obtain rfl := g.same hn
      exact ⟨j, hv⟩
  choose pick hp using mid
  let reserve (e : Fin E.length) : Vertex n E.length := .inr (e, pick e)
  let R := Finset.univ.image reserve
  have sub : R ⊆ T := by
    intro v hv
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
    exact hp e
  have sz : R.card = E.length := by
    have inj : Function.Injective reserve := fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  let proj : Vertex n E.length → Fin n := Sum.elim id (fun p => g.left p.1)
  let S := (T \ R).image proj
  have keep (v) (hv : Sum.inl v ∈ T) : v ∈ S := by
    refine Finset.mem_image.mpr ⟨.inl v, Finset.mem_sdiff.mpr ⟨hv, ?_⟩, rfl⟩
    simp [R, reserve]
  have saved (e i) (hi : Sum.inr (e, i) ∈ T) (hne : i ≠ pick e) : g.left e ∈ S := by
    refine Finset.mem_image.mpr ⟨.inr (e, i), Finset.mem_sdiff.mpr ⟨hi, ?_⟩, rfl⟩
    simp [R, reserve, Ne.symm hne]
  refine ⟨S, Finset.card_image_le.trans ?_, (g.hits_iff _ _).mp ?_⟩
  · rw [Finset.card_sdiff_of_subset sub, sz]
    exact Nat.sub_le_iff_le_add.mpr hk
  · intro v
    obtain ⟨u | ⟨e, i⟩, hu, hn⟩ := hd (.inl v)
    · exact .inl ((g.atOld _ _).mp hn ▸ keep u hu)
    have hport := (g.atPort _ _ _).mp hn
    refine .inr ⟨e, hport.imp And.left And.left, ?_⟩
    by_cases hi : i = pick e
    · let far : Fin 3 := if i = 0 then 2 else 0
      have sep : ¬ far.val.dist i.val ≤ 1 := by
        rcases hport with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      obtain ⟨w | ⟨f, j⟩, hw, hn'⟩ := hd (.inr (e, far))
      · rcases (g.atPort _ _ _).mp (g.symm hn') with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact .inl (keep _ hw)
        · exact .inr (keep _ hw)
      · obtain rfl := g.same hn'
        refine .inl (saved _ _ hw fun hj => sep ?_)
        rw [hi, ← hj]
        exact (g.along _ _ _).mp hn'
    · exact .inl (saved e i hu hi)

-- The list order matches the emitter: first the old sites, then one triple per edge.
private def triple (p q : Site) : List Pt :=
  [code (inner p q 0), code (inner p q 1), code (inner p q 2)]

private def centers :=
  (List.range n).map (fun i => code (old (g.coord i))) ++
    E.flatMap fun e => triple (g.coord e.1) (g.coord e.2)

private theorem size_centers : g.centers.length = n + E.length * 3 := by
  have aux (l : List Site) :
      (l.flatMap fun e => triple (g.coord e.1) (g.coord e.2)).length = l.length * 3 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [triple]; omega
  rw [centers, List.length_append, List.length_map, List.length_range, aux]

private theorem labelling :
    ∃ f : Vertex n E.length ≃ Fin g.centers.length, ∀ v, g.centers[f v] = code (g.pos v) := by
  have mem (v : Vertex n E.length) : code (g.pos v) ∈ g.centers := by
    rcases v with a | ⟨e, i⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_range.mpr a.isLt, rfl⟩)
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨E[e], List.getElem_mem .., ?_⟩)
      fin_cases i <;> simp [pos, triple]
  choose f hf using fun v => List.mem_iff_get.mp (mem v)
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun a b he => g.pos_injective ?_, by simp [Vertex, size_centers]⟩
    have h := (hf a).symm.trans ((congrArg g.centers.get he).trans (hf b))
    simpa [code, Prod.ext_iff] using h
  exact ⟨Equiv.ofBijective f bij, hf⟩

private theorem correct {k : ℕ} (hk : 1 ≤ k ∧ k ≤ n) :
    WellFormed (g.centers, k + E.length) ∧
      (UnitDiskDominatingSetFeasible (g.centers, k + E.length) ↔
        DominatingSetFeasible (n, E, k)) := by
  obtain ⟨f, hf⟩ := g.labelling
  have close (v u) : dist (point g.centers[f v]) (point g.centers[f u]) ≤ 1 ↔ g.Near v u := by
    rw [hf, hf]
    exact (code_dist _ _).1
  refine ⟨formed (by rw [size_centers]; omega) ?_ ?_, ?_⟩
  · intro i
    obtain ⟨v, rfl⟩ := f.surjective i
    rw [hf]
    exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  · intro i j ne
    obtain ⟨v, rfl⟩ := f.surjective i
    obtain ⟨u, rfl⟩ := f.surjective j
    rw [hf, hf, (code_dist _ _).2]
    exact fun e => ne (congrArg f (g.pos_injective e))
  · constructor
    · rintro ⟨T, ht, h⟩
      apply g.project
      refine ⟨T.image f.symm, Finset.card_image_le.trans ht, fun v => ?_⟩
      obtain ⟨j, hj, d⟩ := (covers T).mp h (f v)
      obtain ⟨u, rfl⟩ := f.surjective j
      exact ⟨u, Finset.mem_image.mpr ⟨_, hj, f.symm_apply_apply u⟩, (close v u).mp d⟩
    · intro h
      obtain ⟨T, ht, hd⟩ := g.extend h
      refine ⟨T.image f, Finset.card_image_le.trans ht, (covers _).mpr ?_⟩
      intro i
      obtain ⟨v, rfl⟩ := f.surjective i
      obtain ⟨u, hu, d⟩ := hd v
      exact ⟨_, Finset.mem_image_of_mem f hu, (close v u).mpr d⟩

end Drawing

/-! ### The drawing of the partial grid, translated up six rows -/

private def site (n v : ℕ) : Site :=
  ((gridCoord n v).1.toNat, ((gridCoord n v).2 + 6).toNat)

private theorem site_spec (n v : ℕ) :
    ((site n v).1 : ℤ) = (gridCoord n v).1 ∧ ((site n v).2 : ℤ) = (gridCoord n v).2 + 6 := by
  unfold site gridCoord
  split
  · have h := varCoord_bounds ⟨v % varV, Nat.mod_lt _ (by decide)⟩
    have := Int.natCast_nonneg (v / varV)
    dsimp only [tileW] at h ⊢
    omega
  · have h := tileCoord_bounds ⟨(v - n * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    have := Int.natCast_nonneg (((v - n * varV) / tileV) / (2 * n))
    have := Int.natCast_nonneg (((v - n * varV) / tileV) % (2 * n))
    dsimp only [tileW, tileH] at h ⊢
    omega

private theorem site_inj (n : ℕ) : Function.Injective (site n) := by
  intro i j h
  obtain ⟨hi, hi'⟩ := site_spec n i
  rw [h] at hi hi'
  obtain ⟨hj, hj'⟩ := site_spec n j
  exact gridCoord_injective n (Prod.ext (by omega) (by omega))

private theorem local_index {r d : ℕ} (hr : r < d) (a : ℕ) :
    (a * d + r) / d = a ∧ (a * d + r) % d = r := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod,
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem var_at {n j r : ℕ} (hj : j < n) (hr : r < varV) :
    gridCoord n (varBase j + r) = (32 * (j : ℤ) + (varCoord r).1, (varCoord r).2) := by
  have h : varBase j + r < n * varV := by unfold varBase varV at *; omega
  rw [gridCoord, ite_eq_left h]
  simp only [varBase, (local_index hr j).1, (local_index hr j).2]
  rfl

private theorem tile_at {n c r : ℕ} (i : ℕ) (hc : c < 2 * n) (hr : r < tileV) :
    gridCoord n (tileBase n i c + r) =
      (16 * (c : ℤ) + (tileCoord r).1, 12 * (i : ℤ) + (tileCoord r).2) := by
  rw [gridCoord, ite_eq_right (by unfold tileBase; omega)]
  have h : tileBase n i c + r - n * varV = (i * (2 * n) + c) * tileV + r := by
    unfold tileBase
    omega
  obtain ⟨ht, hu⟩ := local_index hr (i * (2 * n) + c)
  simp only [h, ht, hu, (local_index hc i).1, (local_index hc i).2]
  rfl

-- Translating the partial grid drawing by six rows preserves unit steps.
private theorem grid_unit {m n : ℕ} {bits : Bits} {e : Site} (he : e ∈ gridEdges m n bits) :
    gap (site n e.1) (site n e.2) = 1 := by
  have h := gridCoord_isGridEdge he
  have h₁ := site_spec n e.1
  have h₂ := site_spec n e.2
  simp only [isGridEdge, decide_eq_true_eq] at h
  unfold gap Nat.dist
  omega

private def drawing {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : Bits) :
    Drawing (totalVerts m n) (gridEdges m n bits) :=
  ⟨site n, site_inj n, (gridInstance_wellFormed hm hn bits).1, fun _ => grid_unit⟩

/-! ### Converting the padded formula to a list of centers -/

-- Two initial unary counts give the number of variables and the number of clauses.
private def header (s : W) : W :=
  ⟨_, s.poly.comp (polyScan (Q := Bool)
    (fun p b => (p && b, if p && b then [false] else [])) (fun _ => []) true)⟩

private def stripHeader (s : W) : W :=
  ⟨_, s.poly.comp (polyScan (Q := Bool)
    (fun p b => (p && b, if p then [] else [b])) (fun _ => []) true)⟩

private def translate (q : List (ℤ × ℤ)) (x y : W) : W :=
  q.foldr (fun p acc =>
    join (edge (plus x (litN p.1.toNat)) (plus y (litN (p.2 + 6).toNat))) acc) empty

private def coordinates : W :=
  let vars := each (header input) (translate varCoordsList (times (litN 32) (read 0)) empty)
  let cols := header (tail 1)
  let tiles := each (header (stripHeader input)) (each (join cols cols)
    (translate tileCoordsList (times (litN 16) (read 0)) (times (litN 12) (read 1))))
  join vars tiles

private def naturalRat (x : W) := pack (pack x empty) one
private def place (s t : ℕ) (p q : W) : W :=
  let axis (coord : W → W) :=
    naturalRat (plus (times (litN s) (coord p)) (times (litN t) (coord q)))
  edge (axis first) (axis rest)

-- Input has coordinate table in the first frame and (N, edges, K) in its tail.
private def edgesOf (s : W) := first (rest (rest s))

private def original : W :=
  let p := nth (read 0) (read 1)
  each (mark (read 0)) (place 4 0 p p)

private def interiors : W :=
  let e := nth (read 0) (edgesOf (tail 1))
  let p := nth (first e) (read 1)
  let q := nth (rest e) (read 1)
  each (mark (edgesOf input)) (join (place 3 1 p q) (join (place 2 2 p q) (place 1 3 p q)))
private def emitPoints :=
  pack (join original interiors) (plus (tail 3) (len (mark (edgesOf input))))

private def make : W :=
  let payload := pack coordinates ⟨emitGrid, isPolyTime_emitGrid⟩
  let yes := pack (place 0 0 empty empty) one
  branch ⟨_, polyIsEmpty⟩ yes ⟨_, payload.poly.comp emitPoints.poly⟩

private def reduce : Bits → Bits := make.run ∘ padDense

private theorem fast : IsPolyTime reduce := isPolyTime_padDense.comp make.poly

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)

private theorem run_each (t b : W) (s : Bits) : (each t b).run s =
    (List.range (t.run s).length).flatMap fun i => b.run (push i s) := rfl

private theorem run_join (a b : W) (s : Bits) : (join a b).run s = a.run s ++ b.run s := rfl

private theorem run_pack (a b : W) (s : Bits) : (pack a b).run s = delimit (a.run s) ++ b.run s :=
  rfl

private theorem blocks_of_range (count width : ℕ) (f g : ℕ → Bits)
    (h : ∀ i < count, g i = (List.range width).flatMap fun j => f (i * width + j)) :
    (List.range count).flatMap g = (List.range (count * width)).flatMap f := by
  induction count with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, Nat.succ_mul, List.range_add, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
      ih (fun i hi => h i (by omega)), h k (by omega)]

private def offset (x y : ℕ) (p : ℤ × ℤ) : Site := (x + p.1.toNat, y + (p.2 + 6).toNat)

private theorem translate_eq (q : List (ℤ × ℤ)) (x y : W) (s : Bits) :
    (translate q x y).run s =
      bitEncode (q.map (offset (decodeNat (x.run s)) (decodeNat (y.run s)))) := by
  induction q with
  | nil => rfl
  | cons p q ih =>
    rw [List.map_cons, bitEncode_cons]
    unfold translate at *
    rw [List.foldr_cons, run_join, ih]
    simp only [edge, pack, plus, litN, lit, decode_encodeNat, empty, List.append_nil]
    rfl

private theorem header_eq (t : W) (s : Bits) (n : ℕ) (r : Bits)
    (h : t.run s = List.replicate n true ++ false :: r) :
    ((header t).run s).length = n ∧ (stripHeader t).run s = r := by
  simp only [header, stripHeader, Function.comp_apply, h]
  clear h
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, List.nil_append]
    induction r <;> simp_all [scan]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, scan, Bool.and_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.length_cons, ih.1, ih.2, and_self]

private theorem table_eq (m n : ℕ) (bits : Bits) :
    coordinates.run (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
      bitEncode ((List.range (totalVerts m n)).map (site n)) := by
  let row := List.replicate m true ++ false :: bits
  let s := List.replicate n true ++ false :: row
  let entry (v : ℕ) := delimit (bitEncode (site n v))
  have h₁ := header_eq input s n row rfl
  have h₂ := header_eq (stripHeader input) s m bits h₁.2
  unfold coordinates
  rw [run_join, run_each, run_each, h₁.1, h₂.1, bitEncode_eq_flatMap, List.flatMap_map,
    totalVerts, List.range_add, List.flatMap_append, List.flatMap_map]
  apply congrArg₂ (· ++ ·)
  · apply blocks_of_range n varV entry
    intro j hj
    unfold entry
    rw [translate_eq, ← List.flatMap_map (fun r => site n (j * varV + r))
      (fun p => delimit (bitEncode p))]
    rw [← bitEncode_eq_flatMap]
    congr 1
    apply List.ext_getElem
    · simp [varCoordsList_length]
    · intro r h _
      have hr : r < varV := by simpa [varCoordsList_length] using h
      have eq := var_at hj hr
      have hv := varCoord_eq_getElem ⟨r, hr⟩
      have hb := varCoord_bounds ⟨r, hr⟩
      simp only [times, litN, lit, read, tail, Function.iterate_zero_apply, first, input,
        Function.comp_apply, id_eq, push, firstFrame_delimit, decode_encodeNat, empty,
        List.getElem_map, List.getElem_range, site, eq, offset]
      change varCoord r = varCoordsList[r]'(by rw [varCoordsList_length]; exact hr) at hv
      rw [← hv]
      have hz : decodeNat [] = 0 := rfl
      rw [hz]
      dsimp only at hb
      apply Prod.ext <;> dsimp <;> omega
  · rw [Nat.mul_assoc]
    apply blocks_of_range m (2 * n * tileV) (fun i => entry (n * varV + i))
    intro i hi
    have hc := header_eq (tail 1) (push i s) n row (by
      change afterFrame (delimit (encodeNat i) ++ s) = s
      rw [afterFrame_delimit])
    rw [run_each, run_join, List.length_append, hc.1, ← two_mul]
    apply blocks_of_range (2 * n) tileV
    intro c hc'
    unfold entry
    rw [translate_eq, ← List.flatMap_map (fun r => site n
      (n * varV + (i * (2 * n * tileV) + (c * tileV + r)))) (fun p => delimit (bitEncode p))]
    rw [← bitEncode_eq_flatMap]
    congr 1
    apply List.ext_getElem
    · simp [tileCoordsList_length]
    · intro r h _
      have hr : r < tileV := by simpa [tileCoordsList_length] using h
      have eq := tile_at i hc' hr
      have ht := tileCoord_eq_getElem ⟨r, hr⟩
      have hb := tileCoord_bounds ⟨r, hr⟩
      have he : n * varV + (i * (2 * n * tileV) + (c * tileV + r)) = tileBase n i c + r := by
        unfold tileBase; ring
      simp only [times, litN, lit, read, tail, Function.iterate_succ_apply',
        Function.iterate_zero_apply, first, rest, input, Function.comp_apply, id_eq, push,
        firstFrame_delimit, afterFrame_delimit, decode_encodeNat, List.getElem_map,
        List.getElem_range, site, he, eq, offset]
      change tileCoord r = tileCoordsList[r]'(by rw [tileCoordsList_length]; exact hr) at ht
      rw [← ht]
      dsimp only at hb
      apply Prod.ext <;> dsimp <;> omega

private theorem place_eq (a b : ℕ) (x y : W) (s : Bits) {p q : Site}
    (hx : bitDecode (x.run s) = some p) (hy : bitDecode (y.run s) = some q) :
    (place a b x y).run s = delimit (bitEncode (code (blend a b p q))) := by
  obtain ⟨hx₁, hx₂⟩ := decode_pair_fields hx
  obtain ⟨hy₁, hy₂⟩ := decode_pair_fields hy
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
      bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 := rfl
  have num (n : ℕ) : bitEncode n = encodeNat n := rfl
  simp only [place, naturalRat, edge, pack, plus, times, litN, lit, empty, first, rest,
    Function.comp_apply, decode_encodeNat, Option.some.inj hx₁, Option.some.inj hx₂,
    Option.some.inj hy₁, Option.some.inj hy₂, code, blend, pair, num, one,
    show encodeNat 0 = [] from rfl, List.append_nil]

private theorem flat_range {α : Type} (l : List α) (f : ℕ → Bits) (g : α → Bits)
    (h : ∀ i : Fin l.length, f i = g l[i]) :
    (List.range l.length).flatMap f = l.flatMap g := by
  have eq : List.range l.length = (List.finRange l.length).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [eq, List.flatMap_map]
  conv => rhs; arg 2; rw [← List.map_get_finRange l]
  rw [List.flatMap_map]
  exact List.flatMap_congr (fun i _ => h i)

private theorem emit_eq {n : ℕ} {E : List Site} (g : Drawing n E) (k : ℕ) :
    emitPoints.run (delimit (bitEncode ((List.range n).map g.coord)) ++ bitEncode (n, E, k)) =
      bitEncode (g.centers, k + E.length) := by
  let T := (List.range n).map g.coord
  let s := delimit (bitEncode T) ++ bitEncode (n, E, k)
  have et : (read 0).run s = bitEncode T := firstFrame_delimit _ _
  have eg : (tail 1).run s = bitEncode (n, E, k) := afterFrame_delimit _ _
  have ep : bitEncode (n, E, k) = delimit (encodeNat n) ++ (delimit (bitEncode E) ++ encodeNat k) :=
    rfl
  have eE : (edgesOf input).run s = bitEncode E := by
    change firstFrame (afterFrame ((tail 1).run s)) = _
    rw [eg, ep, afterFrame_delimit, firstFrame_delimit]
  have ek : (tail 3).run s = encodeNat k := by
    change afterFrame (afterFrame ((tail 1).run s)) = _
    rw [eg, ep, afterFrame_delimit, afterFrame_delimit]
  have tm : ((mark (read 0)).run s).length = n := by
    change (marks [false] ((read 0).run s)).length = n
    rw [et, count_marks (bitDecode_bitEncode T)]
    simp [T]
  have em : ((mark (edgesOf input)).run s).length = E.length := by
    change (marks [false] ((edgesOf input).run s)).length = _
    rw [eE, count_marks (bitDecode_bitEncode E)]
  have get {j : Bits} (h : decodeNat j < n) :
      bitDecode (frameAt j (bitEncode T)) = some (g.coord (decodeNat j)) := by
    have ht : decodeNat j < T.length := by simpa [T] using h
    rw [frameAt_decode (bitDecode_bitEncode T) ht]
    simp only [T, List.getElem_map, List.getElem_range]
  have cost : (plus (tail 3) (len (mark (edgesOf input)))).run s = bitEncode (k + E.length) := by
    change encodeNat (decodeNat ((tail 3).run s) +
      decodeNat (bitEncode ((mark (edgesOf input)).run s).length)) = _
    rw [ek, em, decode_encodeNat, show decodeNat (bitEncode E.length) = E.length from
      decode_encodeNat _]
    rfl
  change emitPoints.run s = delimit (bitEncode g.centers) ++ bitEncode (k + E.length)
  rw [emitPoints, run_pack, cost, run_join, Drawing.centers, bitEncode_eq_flatMap,
    List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  refine congrArg (fun z : Bits => delimit z ++ bitEncode (k + E.length)) ?_
  refine congrArg₂ (fun a b : Bits => a ++ b) ?_ ?_
  · unfold original
    rw [run_each, tm]
    refine List.flatMap_congr fun j hj => ?_
    have h : bitDecode ((nth (read 0) (read 1)).run (push j s)) = some (g.coord j) := by
      change bitDecode (frameAt (firstFrame (delimit (encodeNat j) ++ s))
        (firstFrame (afterFrame (delimit (encodeNat j) ++ s)))) = _
      rw [firstFrame_delimit, afterFrame_delimit, show firstFrame s = bitEncode T from et,
        get (by rw [decode_encodeNat]; exact List.mem_range.mp hj), decode_encodeNat]
    exact place_eq 4 0 _ _ _ h h
  · unfold interiors
    rw [run_each, em]
    apply flat_range E
    intro j
    let e := nth (read 0) (edgesOf (tail 1))
    have he : bitDecode (e.run (push j s)) = some E[j] := by
      change bitDecode (frameAt (firstFrame (delimit (encodeNat j) ++ s))
        (firstFrame (afterFrame (afterFrame (afterFrame (delimit (encodeNat j) ++ s)))))) = _
      rw [firstFrame_delimit, afterFrame_delimit]
      change bitDecode (frameAt (encodeNat j) ((edgesOf input).run s)) = _
      rw [eE, at_index (bitDecode_bitEncode E) j]
    have tr : (read 1).run (push j s) = bitEncode T := by
      change firstFrame (afterFrame (delimit (encodeNat j) ++ s)) = _
      rw [afterFrame_delimit]
      exact et
    have readEnd (a : W) (v : ℕ) (hv : decodeNat (a.run (push j s)) = v) (hl : v < n) :
        bitDecode ((nth a (read 1)).run (push j s)) = some (g.coord v) := by
      change bitDecode (frameAt (a.run (push j s)) ((read 1).run (push j s))) = _
      rw [tr, get (hv.trans_lt hl), hv]
    have h := g.simple.2 E[j] (List.getElem_mem ..)
    have hp := readEnd (first e) E[j].1 (Option.some.inj (decode_pair_fields he).1) h.1
    have hq := readEnd (rest e) E[j].2 (Option.some.inj (decode_pair_fields he).2) h.2.1
    rw [run_join, run_join, place_eq _ _ _ _ _ hp hq, place_eq _ _ _ _ _ hp hq,
      place_eq _ _ _ _ _ hp hq]
    simp only [Drawing.triple, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

open Cslib.Complexity.DenseSAT

private theorem make_grid {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : Bits) :
    make.run (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
      bitEncode ((drawing hm hn bits).centers, totalK m n + (gridEdges m n bits).length) := by
  let s := List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)
  have hne : s.isEmpty = false := by simp [s]
  have ht := table_eq m n bits
  have he : emitGrid s = bitEncode (gridInstance m n bits) := by
    unfold s
    rw [emitGrid, parseHeader_padded hn hm]
  have run (x : Bits) (hx : x.isEmpty = false) :
      make.run x = emitPoints.run (delimit (coordinates.run x) ++ emitGrid x) := by
    simp only [make, branch, Function.comp_apply, run_pack, hx, Bool.false_eq_true, ↓reduceIte]
  unfold s at hne he
  rw [run _ hne, ht, he]
  exact emit_eq (drawing hm hn bits) (totalK m n)

private theorem reduce_correct (w : Bits) :
    denseSatDec w = pennyGraphDominatingSetDec (reduce w) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, pennyGraphDominatingSetDec, reduce, Function.comp_apply,
    decide_eq_true_eq]
  by_cases h : decodeCNF w = []
  · have he : make.run (padDense w) = bitEncode (([code (0, 0)], 1) : List Pt × ℕ) := by
      rw [show padDense w = [] by simp [padDense, h]]
      rfl
    rw [he, bitDecode_bitEncode, decide_eq_true_eq]
    constructor
    · intro _
      refine ⟨formed (by decide) (fun i => ?_) ?_, Finset.univ, by simp, fun i => .inl ?_⟩
      · fin_cases i; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
      · intro i j ne
        fin_cases i
        fin_cases j
        exact ne rfl |>.elim
      · exact Finset.mem_univ _
    · exact fun _ => ⟨[], fun c hc => by simp [h] at hc⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [h])
    let bits := paddedBits (w.length / 2) (decodeCNF w)
    have hp : padDense w = List.replicate (w.length / 2) true ++ false ::
        (List.replicate (decodeCNF w).length true ++ false :: bits) := by
      simp [padDense, h, bits]
    rw [hp, make_grid hm hn, bitDecode_bitEncode, decide_eq_true_eq]
    have hw := gridInstance_wellFormed hm hn bits
    obtain ⟨hwf, hfeas⟩ := (drawing hm hn bits).correct (k := totalK _ _) ⟨hw.2.1, hw.2.2.1⟩
    rw [and_iff_right hwf, hfeas]
    exact (Correctness.gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w)).symm

/-- **DOMINATING SET IN PENNY GRAPHS is NP-complete.** Source: Clark, Colbourn and Johnson
(1990); de Berg et al. (2020); ISGCI (`gc_1381`); Garey and Johnson (1979), [GT2]. -/
public theorem pennyGraphDominatingSet_npComplete :
    pennyGraphDominatingSetDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pennyGraphDominatingSetDec :=
  ⟨membership, fun L hL => (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard L hL).trans
    ⟨reduce, fast, reduce_correct⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PennyGraphDominatingSet
