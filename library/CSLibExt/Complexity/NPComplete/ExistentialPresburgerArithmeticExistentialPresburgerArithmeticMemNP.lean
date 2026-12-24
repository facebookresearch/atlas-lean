/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExistentialPresburgerArithmeticDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Existential Presburger arithmetic belongs to NP

`existentialPresburgerArithmetic_mem_NP` uses a binary assignment as certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExistentialPresburgerArithmetic

section Helpers

open Cslib.Logic.LegacyPL
open NonTautology (parse valuation pushToken)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF

private abbrev Atom := List ℕ × ℕ × List ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Inst := ExistentialPresburgerArithmeticInstance

private def dot (a y : List ℕ) := (List.zipWith (· * ·) a y).sum

/-- Round a coordinate down after scaling by the fraction `t / m`. -/
private def part (m t x : ℕ) := t * x / m

private lemma part_le {m t : ℕ} (ht : t ≤ m) (x : ℕ) : part m t x ≤ x := by
  by_cases h : m = 0
  · simp [part, h]
  exact (Nat.div_le_div_right (Nat.mul_le_mul_right x ht)).trans
    (le_of_eq (Nat.mul_div_cancel_left x (by omega)))

private lemma part_mono {s t : ℕ} (h : s ≤ t) (m x : ℕ) :
    part m s x ≤ part m t x :=
  Nat.div_le_div_right (Nat.mul_le_mul_right x h)

private lemma round_bound (a y : List ℕ) {m : ℕ} (hm : 0 < m) (t : ℕ) :
    m * dot a (y.map (part m t)) ≤ t * dot a y ∧
    t * dot a y ≤ m * (dot a (y.map (part m t)) + a.sum) := by
  induction a generalizing y with
  | nil => simp [dot]
  | cons b a ih =>
    cases y with
    | nil => simp [dot]
    | cons x y =>
      obtain ⟨h, k⟩ := ih y
      have l := Nat.mul_le_mul_left b (Nat.div_mul_le_self (t * x) m)
      have u := Nat.mul_le_mul_left b (Nat.le_of_lt (Nat.lt_mul_div_succ (t * x) hm))
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons, part] at *
      constructor <;> nlinarith

/-- Orient each comparison to be true and include its nonnegative slack in the left side. -/
private def orient (p : Atom) (y : List ℕ) : Atom :=
  if atomValue p y then p else (p.2.2.1, p.2.2.2 + 1, p.1, p.2.1)

private def slack (p : Atom) (y : List ℕ) :=
  dot p.2.2.1 y + p.2.2.2 - (dot p.1 y + p.2.1)

private def holds (p : Atom) (y : List ℕ) :=
  dot p.1 y + p.2.1 ≤ dot p.2.2.1 y + p.2.2.2

private lemma orient_iff (p : Atom) (y z : List ℕ) :
    holds (orient p y) z ↔ atomValue p z = atomValue p y := by
  unfold orient
  cases h : atomValue p y <;> simp [holds, dot, atomValue, ← Nat.add_assoc]

private def weight (p : Atom) := p.1.sum + p.2.1 + p.2.2.1.sum + p.2.2.2 + 2

private def leftPart (p : Atom) (y : List ℕ) (m t : ℕ) :=
  dot p.1 (y.map (part m t)) + part m t (slack p y)

private def rightPart (p : Atom) (y : List ℕ) (m t : ℕ) :=
  dot p.2.2.1 (y.map (part m t))

private lemma error_bound (p : Atom) (y : List ℕ) (h : holds p y)
    {m t : ℕ} (hm : 0 < m) (ht : t ≤ m) :
    leftPart p y m t ≤ rightPart p y m t + weight p ∧
    rightPart p y m t ≤ leftPart p y m t + weight p := by
  have he : dot p.1 y + p.2.1 + slack p y = dot p.2.2.1 y + p.2.2.2 :=
    Nat.add_sub_of_le h
  have eq := congrArg (t * ·) he
  obtain ⟨a, b⟩ := round_bound p.1 y hm t
  obtain ⟨c, d⟩ := round_bound p.2.2.1 y hm t
  have u : m * part m t (slack p y) ≤ t * slack p y := Nat.mul_div_le _ _
  have v : t * slack p y ≤ m * (part m t (slack p y) + 1) :=
    (Nat.lt_mul_div_succ _ hm).le
  have e := Nat.mul_le_mul_right p.2.1 ht
  have f := Nat.mul_le_mul_right p.2.2.2 ht
  unfold leftPart rightPart weight
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hm <;> nlinarith

private def shrink (m s t : ℕ) (x : ℕ) := x - part m t x + part m s x

private lemma dot_shrink (a y : List ℕ) {m s t : ℕ} (ht : t ≤ m) :
    dot a (y.map (shrink m s t)) + dot a (y.map (part m t)) =
      dot a y + dot a (y.map (part m s)) := by
  induction a generalizing y with
  | nil => simp [dot]
  | cons b a ih =>
    cases y with
    | nil => simp [dot]
    | cons x y =>
      have e : shrink m s t x + part m t x = x + part m s x := by
        unfold shrink
        have := part_le ht x
        omega
      have k := congrArg (b * ·) e
      have l := ih y
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons, Nat.mul_add] at *
      omega

private lemma sum_shrink {m s t : ℕ} (hs : s < t) (ht : t ≤ m) (y : List ℕ) (hy : m ∈ y) :
    (y.map (shrink m s t)).sum < y.sum := by
  have h (x : ℕ) : shrink m s t x ≤ x := by
    have := part_le ht x
    have := part_mono hs.le m x
    unfold shrink
    omega
  have aux (l : List ℕ) : (l.map (shrink m s t)).sum ≤ l.sum := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih => exact Nat.add_le_add (h x) ih
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hy
  have hm : 0 < m := by omega
  have hm' : shrink m s t m < m := by
    simp only [shrink, part, Nat.mul_div_cancel _ hm]
    omega
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  exact Nat.add_lt_add_of_le_of_lt (aux l) (Nat.add_lt_add_of_lt_of_le hm' (aux r))

private def value (ps : List Atom) (y : List ℕ) (j : ℕ) :=
  atomValue (ps.getD j ([], 0, [], 0)) y

/-- Shift the rounding error by the row weight so the result fits in a natural number. -/
private def score (p : Atom) (y : List ℕ) (m t : ℕ) :=
  leftPart p y m t + weight p - rightPart p y m t

private lemma same_score (p : Atom) (y : List ℕ) (h : holds p y)
    {m s t : ℕ} (hs : s < t) (ht : t ≤ m)
    (he : score p y m s = score p y m t) : holds p (y.map (shrink m s t)) := by
  have hm : 0 < m := by omega
  have a := (error_bound p y h hm (hs.le.trans ht)).2
  have b := (error_bound p y h hm ht).2
  have k := part_le ht (slack p y)
  have l := dot_shrink p.1 y (s := s) ht
  have r := dot_shrink p.2.2.1 y (s := s) ht
  unfold score leftPart rightPart at he
  unfold leftPart rightPart at a b
  unfold slack at *
  unfold holds at *
  omega

/-- On a minimum-sum assignment every coordinate bounds a family of distinct error vectors. -/
private lemma small (ps : List Atom) (y : List ℕ) (d : ℕ)
    (hd : ∀ p ∈ ps, 2 * (weight p + 1) < 2 ^ d) :
    ∃ z : List ℕ, z.length = y.length ∧ value ps z = value ps y ∧
      ∀ m ∈ z, m.size ≤ d * ps.length := by
  classical
  let P (n : ℕ) := ∃ z : List ℕ, z.sum = n ∧ z.length = y.length ∧ value ps z = value ps y
  have ex : ∃ n, P n := ⟨_, y, rfl, rfl, rfl⟩
  obtain ⟨z, hz, hl, hv⟩ := Nat.find_spec ex
  refine ⟨z, hl, hv, fun m hm => Nat.size_le.mpr ?_⟩
  by_cases h0 : m = 0
  · subst m
    exact Nat.two_pow_pos _
  have hp : 0 < m := by omega
  let q (j : Fin ps.length) := orient ps[j.val] z
  have ho (j) : holds (q j) z := (orient_iff _ _ _).mpr rfl
  let f : Fin (m + 1) → Fin ps.length → Fin (2 ^ d) := fun t j =>
    ⟨score (q j) z m t.val, by
      have hw : weight (q j) ≤ weight ps[j.val] + 1 := by
        unfold q orient weight
        split
        · omega
        · simp only
          omega
      have := hd ps[j.val] (List.getElem_mem _)
      have := (error_bound _ _ (ho j) hp (Nat.le_of_lt_succ t.isLt)).1
      unfold score
      omega⟩
  have sep (s t : Fin (m + 1)) (h : s.val < t.val) (e : f s = f t) : False := by
    have ht := Nat.le_of_lt_succ t.isLt
    let w := z.map (shrink m s.val t.val)
    have ew : value ps w = value ps z := by
      funext j
      unfold value
      by_cases hj : j < ps.length
      · rw [List.getD_eq_getElem _ _ hj]
        exact (orient_iff _ _ _).mp (same_score _ _ (ho ⟨j, hj⟩) h ht
          (congrArg Fin.val (congrFun e ⟨j, hj⟩)))
      · simp [List.getD, List.getElem?_eq_none (by omega : ps.length ≤ j), atomValue]
    have hmin := Nat.find_min' ex (m := w.sum) ⟨w, rfl, by simpa [w] using hl, ew.trans hv⟩
    exact (sum_shrink h ht z hm).not_ge (hz.le.trans hmin)
  have hinj : Function.Injective f := by
    intro s t e
    rcases lt_trichotomy s.val t.val with h|h|h
    · exact (sep s t h e).elim
    · exact Fin.ext h
    · exact (sep t s h e.symm).elim
  have hc := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_fun, pow_mul] using hc

private lemma rawList {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) : ∃ bs : List Bits, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp he⟩

private lemma memberRaw {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) {a : α} (ha : a ∈ l) :
    ∃ b : Bits, bitDecode b = some a ∧ b.length ≤ x.length := by
  obtain ⟨bs, rfl, hb⟩ := rawList h
  clear h
  induction hb with
  | nil => contradiction
  | @cons b c bs cs hc _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl|ht
    · exact ⟨b, hc, by omega⟩
    obtain ⟨u, hu, hl⟩ := ih ht
    exact ⟨u, hu, by omega⟩

private lemma numSize (b : Bits) : (decodeNat b).size ≤ b.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le b

private lemma numBound {b : Bits} {x n : ℕ} (h : bitDecode b = some x)
    (hl : b.length ≤ n) : x < 2 ^ (n + 1) := by
  rw [← Nat.size_le, ← (Option.some.inj h : decodeNat b = x)]
  exact (numSize b).trans (by omega)

private lemma sumBound {b : Bits} {a : List ℕ} {n : ℕ} (h : bitDecode b = some a)
    (hl : b.length ≤ n) : a.sum ≤ 2 ^ (n + 1 + n) := by
  have aux (l : List ℕ) (hm : ∀ x ∈ l, x < 2 ^ (n + 1)) :
      l.sum ≤ 2 ^ (n + 1) * l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm _ (2 ^ _)]
      exact Nat.add_le_add (hm x (by simp)).le (ih fun z hz => hm z (by simp [hz]))
  rw [pow_add]
  refine (aux a ?_).trans (Nat.mul_le_mul_left _ ((decoded_list_length_le h).trans
    (hl.trans (Nat.lt_two_pow_self).le)))
  intro x hx
  obtain ⟨u, hu, hul⟩ := memberRaw h hx
  exact numBound hu (hul.trans hl)

private lemma atomBound {x : Bits} {p : Atom} {n : ℕ} (h : bitDecode x = some p)
    (hl : x.length ≤ n) : p.1.length ≤ n ∧ 2 * (weight p + 1) < 2 ^ (n + 1 + n + 5) := by
  rcases p with ⟨A, B, C, D⟩
  obtain ⟨ha, h'⟩ := decode_pair_fields h
  obtain ⟨hb, h''⟩ := decode_pair_fields h'
  obtain ⟨hc, he⟩ := decode_pair_fields h''
  have := length_frames x
  have := length_frames (afterFrame x)
  have := length_frames (afterFrame (afterFrame x))
  have a := sumBound ha (n := n) (by omega)
  have c := sumBound hc (n := n) (by omega)
  have b := numBound hb (n := n + n) (by omega)
  have e := numBound he (n := n + n) (by omega)
  rw [show n + n + 1 = n + 1 + n by omega] at b e
  rw [pow_add _ _ 5]
  have := decoded_list_length_le ha
  simp only [weight]
  omega

private def pack (x y z : Bits) := delimit x ++ (delimit y ++ z)

private def rest (q : Bits) := afterFrame (afterFrame q)

/-- Consume one coefficient and one variable and add their product to the accumulator. -/
private def advance (q : Bits) :=
  let a := firstFrame q
  let y := firstFrame (afterFrame q)
  pack (afterFrame a) (afterFrame y) (encodeNat (decodeNat (rest q) +
    decodeNat (firstFrame a) * decodeNat (firstFrame y)))

private lemma advance_size (q : Bits) : (advance q).length ≤ q.length + 6 := by
  have aux (a b c : Bits) :
      (decodeNat c + decodeNat a * decodeNat b).size ≤
        c.length + a.length + b.length + 4 := by
    have h (s : Bits) : decodeNat s < 2 ^ (s.length + 1) := Nat.size_le.mp (numSize s)
    have hp := Nat.mul_lt_mul_of_lt_of_lt (h a) (h b)
    rw [← pow_add] at hp
    let n := c.length + a.length + b.length + 3
    have u := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show a.length + 1 + (b.length + 1) ≤ n by unfold n; omega))
    have v := (h c).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show c.length + 1 ≤ n by unfold n; omega))
    change _ ≤ n + 1
    rw [Nat.size_le, pow_succ]
    omega
  have := length_frames q
  have := length_frames (afterFrame q)
  have := length_frames (firstFrame q)
  have := length_frames (firstFrame (afterFrame q))
  have h := aux (firstFrame (firstFrame q)) (firstFrame (firstFrame (afterFrame q)))
    (afterFrame (afterFrame q))
  simp only [advance, pack, rest, List.length_append, length_delimit,
    BinaryNatEncoding.length_encodeNat]
  omega

private def linear (a y b : Bits) :=
  let q := pack a y b
  rest (advance^[(bitEncode q).length + 1] q)

private lemma runLinear (a y : List Bits) (hl : a.length = y.length) (b : Bits)
    (k : ℕ) (hk : a.length ≤ k) :
    decodeNat (rest (advance^[k] (pack (a.map delimit).flatten (y.map delimit).flatten b))) =
      dot (a.map decodeNat) (y.map decodeNat) + decodeNat b := by
  induction a generalizing y b k with
  | nil =>
    have hy : y = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst y
    induction k generalizing b with
    | zero => simp [pack, rest, dot]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have e : advance (pack [] [] b) = pack [] [] (encodeNat (decodeNat b)) := by
        simp [advance, pack, rest, show firstFrame [] = [] from rfl,
          show afterFrame [] = [] from rfl, show decodeNat [] = 0 from rfl]
      simp only [List.map_nil, List.flatten_nil] at *
      rw [e, ih _ (by simp), decode_encodeNat]
  | cons x a ih =>
    cases y with
    | nil => simp at hl
    | cons z y =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        have e (r s : Bits) : advance (pack (delimit x ++ r) (delimit z ++ s) b) =
            pack r s (encodeNat (decodeNat b + decodeNat x * decodeNat z)) := by
          simp [advance, pack, rest]
        simp only [List.map_cons, List.flatten_cons, e]
        rw [ih y (by simpa using hl) _ k (by simpa using hk), decode_encodeNat]
        simp only [dot, List.zipWith_cons_cons, List.sum_cons]
        omega

private lemma linear_eq {a y b : Bits} {A Y : List ℕ} {B : ℕ}
    (ha : bitDecode a = some A) (hy : bitDecode y = some Y) (hb : bitDecode b = some B)
    (hl : A.length = Y.length) : decodeNat (linear a y b) = dot A Y + B := by
  rw [decode_list_nat] at ha hy
  obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [blocks_decode_sound has, blocks_decode_sound hys]
  apply (runLinear as ys (by simpa using hl) b _ ?_).trans
  · rw [(Option.some.inj hb : decodeNat b = B)]
  · have := length_le_length_flatten_delimit as
    simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
    omega

private lemma polyLinear {a y b : Bits → Bits} (ha : IsPolyTime a) (hy : IsPolyTime y)
    (hb : IsPolyTime b) : IsPolyTime fun s => linear (a s) (y s) (b s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have t := r.comp l
  have hs : IsPolyTime advance := polyPack (l.comp r) (polyPack (t.comp r)
    (by simpa only [decode_encodeNat, rest, Function.comp_apply] using
      polyEncodeAdd (r.comp r) (polyEncodeMul (l.comp l) (t.comp l))))
  have hi := hs.iterate 18 fun q => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := advance_size q
    omega
  exact ((polyPack ha (polyPack hy hb)).comp hi).comp (r.comp r)

private def lookup (ctx j : Bits) : Bool :=
  let as := firstFrame ctx
  let y := afterFrame ctx
  let p := frameAt j as
  !frameLt j as || !decide (decodeNat (linear (firstFrame (rest p)) y (afterFrame (rest p))) <
    decodeNat (linear (firstFrame p) y (firstFrame (afterFrame p))))

private lemma lookup_eq {as y : Bits} {ps : List Atom} {Y : List ℕ}
    (ha : bitDecode as = some ps) (hy : bitDecode y = some Y)
    (hl : ∀ p ∈ ps, p.1.length = Y.length ∧ p.2.2.1.length = Y.length) (j : Bits) :
    lookup (delimit as ++ y) j = value ps Y (decodeNat j) := by
  simp only [lookup, firstFrame_delimit, afterFrame_delimit, frameLt_decode ha, value]
  by_cases hj : decodeNat j < ps.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hp := frameAt_decode ha hj
    obtain ⟨a, u⟩ := decode_pair_fields hp
    obtain ⟨b, v⟩ := decode_pair_fields u
    obtain ⟨c, d⟩ := decode_pair_fields v
    obtain ⟨l, r⟩ := hl _ (List.getElem_mem hj)
    simp only [rest, linear_eq a hy b l, linear_eq c hy d r, hj, decide_true, Bool.not_true,
      Bool.false_or, ← decide_not, not_lt]
    rfl
  · simp [hj, List.getD, atomValue]

private lemma polyLookup {c j : Bits → Bits} (hc : IsPolyTime c) (hj : IsPolyTime j) :
    IsPolyTime fun x => lookup (c x) (j x) := by
  have a := hc.comp polyFirstFrame
  have y := hc.comp polyAfterFrame
  have p := polyFrameAt hj a
  have q := p.comp polyAfterFrame
  have u := q.comp polyAfterFrame
  exact combine Bool.or (polyNotB (polyFrameLt hj a)) (polyNotB (polyNatLt
    (polyLinear (u.comp polyFirstFrame) y (u.comp polyAfterFrame))
    (polyLinear (p.comp polyFirstFrame) y (q.comp polyFirstFrame))))

/-- Every valid stack ends with a marker. Underflow erases it permanently. -/
private def push (k : ℕ) (v : Bool) (s : Bits) : Bits :=
  let a := s.tail.headD false
  let b := s.headD false
  let binary := if decide (k = 2) then a && b else
    if decide (k = 3) then a || b else !a || b
  if decide (k = 0) then (if s.isEmpty then [] else v :: s)
  else if decide (k = 1) then (if s.tail.isEmpty then [] else (!b) :: s.tail)
  else if s.tail.tail.isEmpty || decide (4 < k) then [] else binary :: s.tail.tail

private def bitsOf (σ : ℕ → Bool) (s : Option (List (Proposition (WithBot ℕ)))) :=
  (s.map fun l => l.map (Proposition.evalBool (valuation σ)) ++ [true]).getD []

private lemma push_eq (σ : ℕ → Bool) (s : Option (List (Proposition (WithBot ℕ)))) (k j : ℕ) :
    push k (σ j) (bitsOf σ s) = bitsOf σ (pushToken s (k, j)) := by
  rcases k with _|_|_|_|_|k <;> rcases s with _|(_|⟨b, _|⟨a, l⟩⟩) <;>
    first | rfl | simp [push, bitsOf, pushToken, Proposition.evalBool, Proposition.neg, valuation]

private lemma polyPush {k s : Bits → Bits} {v : Bits → Bool}
    (hk : IsPolyTime k) (hs : IsPolyTime s) (hv : IsPolyTime v) :
    IsPolyTime fun x => push (decodeNat (k x)) (v x) (s x) := by
  have eq (i : ℕ) : IsPolyTime fun x => decide (decodeNat (k x) = i) := by
    simpa only [decode_encodeNat] using polyNatEq hk (polyConst (encodeNat i))
  have gt : IsPolyTime fun x => decide (4 < decodeNat (k x)) := by
    simpa only [decode_encodeNat] using polyNatLt (polyConst (encodeNat 4)) hk
  have t := hs.comp polyTail
  have u := t.comp polyTail
  have a := polyHead t
  have b := polyHead hs
  have op := polyIteB (eq 2) (combine Bool.and a b)
    (polyIteB (eq 3) (combine Bool.or a b) (combine Bool.or (polyNotB a) b))
  have put {f : Bits → Bool} {g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime fun x => f x :: g x := polyAppend (hf.comp polyEncode) hg
  exact polyIte (eq 0) (polyIte (hs.comp polyIsEmpty) (polyConst []) (put hv hs))
    (polyIte (eq 1) (polyIte (t.comp polyIsEmpty) (polyConst []) (put (polyNotB b) t))
      (polyIte (combine Bool.or (u.comp polyIsEmpty) gt) (polyConst []) (put op u)))

private def tick (q : Bits) :=
  let ts := firstFrame q
  let c := firstFrame (afterFrame q)
  let t := firstFrame ts
  let s := rest q
  pack (afterFrame ts) c (if ts.isEmpty then s else
    push (decodeNat (firstFrame t)) (lookup c (afterFrame t)) s)

private def check (ts c : Bits) :=
  let q := pack ts c [true]
  let s := rest (tick^[(bitEncode q).length + 1] q)
  s.headD false && !s.tail.isEmpty && s.tail.tail.isEmpty

private lemma polyCheck {ts c : Bits → Bits} (ht : IsPolyTime ts) (hc : IsPolyTime c) :
    IsPolyTime fun x => check (ts x) (c x) := by
  have t := polyFirstFrame.comp polyFirstFrame
  have ctx := polyAfterFrame.comp polyFirstFrame
  have s := polyAfterFrame.comp polyAfterFrame
  have step : IsPolyTime tick := polyPack (polyFirstFrame.comp polyAfterFrame)
    (polyPack ctx (polyIte (polyFirstFrame.comp polyIsEmpty) s
      (polyPush (t.comp polyFirstFrame) s (polyLookup ctx (t.comp polyAfterFrame)))))
  have bound (i : ℕ) (v : Bool) (l : Bits) : (push i v l).length ≤ l.length + 1 := by
    unfold push
    split_ifs <;> simp only [List.length_nil, List.length_cons, List.length_tail] <;> omega
  have loop := step.iterate 9 fun q => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames q
    have := length_frames (afterFrame q)
    have := length_afterFrame_le (firstFrame q)
    have hp := bound (decodeNat (firstFrame (firstFrame (firstFrame q))))
      (lookup (firstFrame (afterFrame q)) (afterFrame (firstFrame (firstFrame q)))) (rest q)
    simp only [tick, pack, rest, List.length_append, length_delimit] at *
    split <;> omega
  have out := ((polyPack ht (polyPack hc (polyConst [true]))).comp loop).comp s
  have tail := out.comp polyTail
  exact combine Bool.and (combine Bool.and (polyHead out) (polyNotB (tail.comp polyIsEmpty)))
    ((tail.comp polyTail).comp polyIsEmpty)

private lemma check_eq {c x : Bits} {ts : List (ℕ × ℕ)} {σ : ℕ → Bool}
    (ht : bitDecode x = some ts) (hc : ∀ j, lookup c j = σ (decodeNat j)) :
    check x c = true ↔ ∃ E, parse ts = some E ∧ E.evalBool (valuation σ) = true := by
  have run (bs : List Bits) (l : List (ℕ × ℕ))
      (h : List.Forall₂ (fun b t => bitDecode b = some t) bs l)
      (n : ℕ) (hn : l.length ≤ n) (s : Option (List (Proposition (WithBot ℕ)))) :
      rest (tick^[n] (pack (bs.map delimit).flatten c (bitsOf σ s))) =
        bitsOf σ (l.foldl pushToken s) := by
    induction h generalizing n s with
    | nil =>
      rw [Function.iterate_fixed (f := tick) (by simp [tick, pack, rest])]
      simp [rest, pack]
    | @cons b t bs l hb _ ih =>
      obtain ⟨i, j⟩ := t
      obtain ⟨a, d⟩ := decode_pair_fields hb
      cases n with
      | zero => simp at hn
      | succ n =>
        have one (r : Bits) :
            tick (pack (delimit b ++ r) c (bitsOf σ s)) =
              pack r c (bitsOf σ (pushToken s (i, j))) := by
          have hne : (delimit b).isEmpty = false := by cases b <;> rfl
          simp only [tick, pack, rest, firstFrame_delimit, afterFrame_delimit, List.isEmpty_append,
            hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc,
            (Option.some.inj a : decodeNat (firstFrame b) = i),
            (Option.some.inj d : decodeNat (afterFrame b) = j), push_eq]
        rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, one]
        exact ih n (by simpa using hn) _
  obtain ⟨bs, rfl, hb⟩ := rawList ht
  have hn := decoded_list_length_le ht
  have e := run bs ts hb ((bitEncode (pack (bs.map delimit).flatten c [true])).length + 1)
    (by rw [length_bitEncode_bits]; simp only [pack, List.length_append, length_delimit]; omega)
    (some [])
  change rest (tick^[_] (pack _ c [true])) = _ at e
  simp only [check, e, parse]
  rcases ts.foldl pushToken (some []) with _|(_|⟨a, _|⟨b, l⟩⟩) <;> simp [bitsOf]

private def validAtom (k p : Bits) :=
  frameCountEq k (firstFrame p) && frameCountEq k (firstFrame (rest p))

private def validToken (as t : Bits) :=
  !decide (decodeNat (firstFrame t) = 0) || frameLt (afterFrame t) as

private def verify (q : Bits × Bits) :=
  let x := q.1
  let y := q.2
  let k := firstFrame x
  let as := firstFrame (afterFrame x)
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := List ℕ) y).isSome &&
    frameCountEq k y && allF validAtom k as && allF validToken as (rest x) &&
    check (rest x) (delimit as ++ y)

private lemma polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have y := polyAfterFrame.comp unpack
  have k := x.comp polyFirstFrame
  have a := (x.comp polyAfterFrame).comp polyFirstFrame
  have t := (x.comp polyAfterFrame).comp polyAfterFrame
  have l := polyFirstFrame
  have r := polyAfterFrame
  have pa : IsPolyTime fun z => validAtom (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyFrameCountEq l (r.comp l))
      (polyFrameCountEq l (((r.comp r).comp r).comp l))
  have zero : IsPolyTime fun z => decide (decodeNat (firstFrame (afterFrame z)) = 0) := by
    simpa only [decode_encodeNat, Function.comp_apply] using
      polyNatEq (r.comp l) (polyConst (encodeNat 0))
  have pt : IsPolyTime fun z => validToken (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB zero) (polyFrameLt (r.comp r) l)
  have n := polyDecodable_nat
  have m := polyDecodable_list n
  have p := polyDecodable_prod m (polyDecodable_prod n (polyDecodable_prod m n))
  have inst : PolyDecodable Inst := polyDecodable_prod n (polyDecodable_prod
    (polyDecodable_list p) (polyDecodable_list (polyDecodable_prod n n)))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (inst _ x) (m _ y)) (polyFrameCountEq k y))
    (polyAllF pa k a)) (polyAllF pt a t)) (polyCheck t (polyPack a y))
  refine polyFromRaw h ?_
  rintro ⟨u, v⟩
  have e : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, rest]

private lemma verify_eq {x w : Bits} {i : Inst} {y : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some y) :
    verify (x, w) = true ↔ WellFormed i ∧ y.length = i.1 ∧
      ∃ E, parse i.2.2 = some E ∧ E.evalBool (valuation (value i.2.1 y)) = true := by
  rcases i with ⟨k, ps, ts⟩
  obtain ⟨hk, h⟩ := decode_pair_fields hx
  obtain ⟨ha, ht⟩ := decode_pair_fields h
  have ek : decodeNat (firstFrame x) = k := Option.some.inj hk
  have a : allF validAtom (firstFrame x) (firstFrame (afterFrame x)) =
      ps.all (fun p => decide (p.1.length = k) && decide (p.2.2.1.length = k)) := by
    apply allF_decode ha
    rintro b ⟨u, v, r, s⟩ hb
    obtain ⟨hu, hh⟩ := decode_pair_fields hb
    obtain ⟨_, hh'⟩ := decode_pair_fields hh
    obtain ⟨hr, _⟩ := decode_pair_fields hh'
    simp only [validAtom, rest, frameCountEq_decode hu, frameCountEq_decode hr, ek]
  have t : allF validToken (firstFrame (afterFrame x)) (rest x) =
      ts.all (fun p => !decide (p.1 = 0) || decide (p.2 < ps.length)) := by
    apply allF_decode ht
    rintro b ⟨u, v⟩ hb
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    simp only [validToken, frameLt_decode ha, (Option.some.inj hu : decodeNat (firstFrame b) = u),
      (Option.some.inj hv : decodeNat (afterFrame b) = v)]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true, a, t,
    frameCountEq_decode hw, ek, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or, WellFormed]
  have ev (l : y.length = k) (hp : ∀ p ∈ ps, p.1.length = k ∧ p.2.2.1.length = k) :=
    check_eq ht (lookup_eq ha hw (by rw [l]; exact hp))
  constructor
  · rintro ⟨⟨⟨l, hp⟩, hr⟩, hc⟩
    obtain ⟨E, he, he'⟩ := (ev l hp).mp hc
    exact ⟨⟨by simp [he], hr, hp⟩, l, E, he, he'⟩
  · rintro ⟨⟨_, hr, hp⟩, l, he⟩
    exact ⟨⟨⟨l, hp⟩, hr⟩, (ev l hp).mpr he⟩

/-- A valid postfix expression starts with an atom, so a coefficient row bounds the arity. -/
private lemma hasAtom {i : Inst} (hi : WellFormed i) : ∃ p, p ∈ i.2.1 := by
  have h := hi.1
  cases ht : i.2.2 with
  | nil => simp [ht, parse] at h
  | cons t ts =>
    have e : t.1 = 0 := by
      by_contra hn
      have aux (l : List (ℕ × ℕ)) : l.foldl pushToken none = none := by
        induction l with
        | nil => rfl
        | cons a l ih => exact ih
      have hp : pushToken (some []) t = none := by
        rcases t with ⟨_|k, j⟩
        · exact (hn rfl).elim
        · rcases k with _|_|_|_|k <;> rfl
      simp [ht, parse, hp, aux] at h
    have hj := hi.2.1 t (by simp [ht]) e
    exact ⟨_, List.getElem_mem hj⟩

open Polynomial in
private noncomputable def bound : Polynomial ℕ :=
  X * (C 2 * ((X + C 1 + X + C 5) * X) + C 1)

private lemma certificate {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hi : WellFormed i) (y : List ℕ) (hy : y.length = i.1) :
    ∃ z : List ℕ, z.length = i.1 ∧ value i.2.1 z = value i.2.1 y ∧
      (bitEncode z).length ≤ bound.eval x.length := by
  have ha := (decode_pair_fields (decode_pair_fields hx).2).1
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have hl : i.2.1.length ≤ x.length := (decoded_list_length_le ha).trans (by omega)
  let d := x.length + 1 + x.length + 5
  have aux (p : Atom) (hp : p ∈ i.2.1) :
      p.1.length ≤ x.length ∧ 2 * (weight p + 1) < 2 ^ d := by
    obtain ⟨b, hb, hb'⟩ := memberRaw ha hp
    exact atomBound hb (by omega)
  obtain ⟨p, hp⟩ := hasAtom hi
  have hk : i.1 ≤ x.length := (hi.2.2 p hp).1.ge.trans (aux p hp).1
  obtain ⟨z, hz, hv, hs⟩ := small i.2.1 y d (fun a h => (aux a h).2)
  refine ⟨z, hz.trans hy, hv, (list_nat_encode_length_le z _ hs).trans ?_⟩
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.mul_le_mul ((hz.trans hy).le.trans hk) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hl)) 1)

end Helpers

/-- **EXISTENTIAL PRESBURGER ARITHMETIC belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem existentialPresburgerArithmetic_mem_NP :
    existentialPresburgerArithmeticDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := ExistentialPresburgerArithmeticInstance) x with
  | none => simp [existentialPresburgerArithmeticDec, hx, verify]
  | some i =>
    simp only [existentialPresburgerArithmeticDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, E, hE, y, hy, he⟩
      obtain ⟨z, hz, hv, hl⟩ := certificate hx hi y hy
      refine ⟨_, hl, (verify_eq hx (BitstringEncoding.bitDecode_bitEncode z)).mpr
        ⟨hi, hz, E, hE, ?_⟩⟩
      rw [hv]
      exact he
    · rintro ⟨w, _, hw⟩
      cases h : BitstringEncoding.bitDecode (α := List ℕ) w with
      | none => simp [verify, h] at hw
      | some y =>
        obtain ⟨hi, hy, E, hE, he⟩ := (verify_eq hx h).mp hw
        exact ⟨hi, E, hE, y, hy, he⟩

end MetaMathlibExt.Complexity.NPComplete.ExistentialPresburgerArithmetic
