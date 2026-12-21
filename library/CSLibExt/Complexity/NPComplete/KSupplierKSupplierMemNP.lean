/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KSupplierDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# K-SUPPLIER belongs to NP

`kSupplier_mem_NP` uses a list of vertex indices and a list of payments, one per vertex.
A vertex is available as a supplier whenever its payment covers its construction cost.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KSupplier

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.Partition
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

private abbrev B := List Bool

private theorem polyId : IsPolyTime (fun x : B => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def total (x : B) := field true false (reduceToSubsetSum x)

private theorem polyTotal : IsPolyTime total :=
  MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)

private theorem total_eq {x : B} {l : List ℕ} (h : bitDecode x = some l) :
    total x = encodeNat l.sum := by
  rw [total, reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, field_delimit]

private def plus (x y : B) := encodeNat (decodeNat x + decodeNat y)

private theorem polyPlus {x y : B → B} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => plus (x s) (y s) := by
  have h := (polyPack hx (hy.comp polyDelimit)).comp polyTotal
  convert h using 2 with s
  have hd : bitDecode (α := List ℕ) (delimit (x s) ++ delimit (y s)) =
      some [decodeNat (x s), decodeNat (y s)] := by
    rw [decode_list_nat]
    simpa using congrArg (Option.map (List.map decodeNat))
      (undelimitBlocks_flatten_delimit [x s, y s])
  simp [Function.comp_apply, total_eq hd, plus]

private theorem polyLe {x y : B → B} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => decide (decodeNat (x s) ≤ decodeNat (y s)) := by
  convert polyNotB (polyNatLt hy hx) using 2 with s
  simp [← decide_not]

private theorem sizeBound (p : B) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- The accumulator includes the current multiplicand as an offset. This keeps the
-- next accumulator within three times the old one, even after many zero bits.
private def step (s : B) : B :=
  let r := firstFrame s
  let a := firstFrame (afterFrame s)
  let z := afterFrame (afterFrame s)
  if r.isEmpty then s else
    delimit r.tail ++ (delimit (plus a a) ++
      (if decide (decodeNat a ≤ decodeNat z) then
        plus z (if r.headD false then plus a a else a) else z))

private theorem polyStep : IsPolyTime step := by
  have r := polyFirstFrame
  have a := polyAfterFrame.comp polyFirstFrame
  have z := polyAfterFrame.comp polyAfterFrame
  exact polyIte (r.comp polyIsEmpty) polyId (polyPack (r.comp polyTail)
    (polyPack (polyPlus a a) (polyIte (polyLe a z)
      (polyPlus z (polyIte (polyHead r) (polyPlus a a) a)) z)))

private theorem small {n : ℕ} {x : B} (h : n ≤ 3 * decodeNat x) :
    (encodeNat n).length ≤ x.length + 3 := by
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  have hl := Nat.size_le.mp (sizeBound x)
  rw [show x.length + 3 = x.length + 1 + 2 by omega, pow_add]
  omega

private theorem growth (s : B) : (step s).length ≤ s.length + 12 := by
  have h := length_frames s
  have g := length_frames (afterFrame s)
  let a := firstFrame (afterFrame s)
  let z := afterFrame (afterFrame s)
  have ha : (plus a a).length ≤ a.length + 3 := small (by omega)
  have hz : (if decide (decodeNat a ≤ decodeNat z) then
      plus z (if (firstFrame s).headD false then plus a a else a) else z).length ≤
      z.length + 3 := by
    split
    · rename_i hl
      simp only [decide_eq_true_eq] at hl
      split
      · apply small
        rw [plus, decode_encodeNat]
        omega
      · apply small
        omega
    · omega
  unfold step
  dsimp only
  split
  · omega
  simp only [List.length_append, length_delimit, List.length_tail]
  unfold a z at *
  omega

private def finish (s k : B) : Bool :=
  decide (decodeNat (afterFrame (afterFrame s)) ≤
    decodeNat (plus k (firstFrame (afterFrame s))))

private theorem run (m : ℕ) (r a z k : B) (hl : r.length ≤ m)
    (ha : decodeNat a ≤ decodeNat z) :
    finish (step^[m] (delimit r ++ (delimit a ++ z))) k =
      decide (decodeNat z + decodeNat a * bitsVal r ≤ decodeNat k + decodeNat a) := by
  induction m generalizing r a z with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : r.length = 0)
    simp [finish, plus, decode_encodeNat, bitsVal]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | nil =>
      rw [show step (delimit [] ++ (delimit a ++ z)) = _ from
        (by simp [step] : step (delimit [] ++ (delimit a ++ z)) = delimit [] ++ (delimit a ++ z))]
      exact ih _ _ _ (by simp) ha
    | cons b r =>
      simp only [step, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, ha, decide_true, List.headD_cons]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [ih _ _ _ (by simpa using hl) (by simp only [plus, decode_encodeNat]; omega)] <;>
        simp [plus, decode_encodeNat, bitsVal, Nat.mul_add, Nat.add_mul,
          Nat.mul_left_comm (decodeNat a) 2] <;>
        omega

private def productLe (a b k : B) : Bool :=
  let s := delimit (encodeNat (decodeNat b)) ++ (delimit a ++ a)
  finish (step^[(bitEncode s).length + 1] s) k

private theorem product_eq (a b k : B) :
    productLe a b k = decide (decodeNat a * decodeNat b ≤ decodeNat k) := by
  unfold productLe
  dsimp only
  rw [run _ _ _ _ _ (by rw [length_bitEncode_bits]; simp [length_delimit]; omega) le_rfl,
    bitsVal_encodeNat]
  simp [Nat.add_comm (decodeNat a)]

private theorem polyProduct {a b k : B → B} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hk : IsPolyTime k) : IsPolyTime fun s => productLe (a s) (b s) (k s) := by
  have hn : IsPolyTime fun s => encodeNat (decodeNat (b s)) :=
    polyPlus hb (polyConst [])
  have hi := IsPolyTime.iterate polyStep 36 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := growth s
    omega
  have h := ((polyPack hn (polyPack ha ha)).comp hi).comp polyAfterFrame
  exact polyLe (h.comp polyAfterFrame) (polyPlus hk (h.comp polyFirstFrame))

private theorem at_eq {α : Type} [BitstringEncoding α] {d : α}
    (hd : bitDecode [] = some d) {x : B} {l : List α} (h : bitDecode x = some l) (j : B) :
    bitDecode (frameAt j x) = some (l.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < l.length
  · simpa [List.getD, hj] using frameAt_decode h hj
  have ht := frameLt_decode h j
  simp only [frameLt, hj, decide_false] at ht
  unfold frameAt
  cases hb : undelimitBlocks x with
  | none => simpa [List.getD, List.getElem?_eq_none (not_lt.mp hj)] using hd
  | some bs =>
    simp [hb] at ht
    simpa [List.getD, List.getElem?_eq_none ht, List.getElem?_eq_none (not_lt.mp hj)] using hd

private theorem valAt {x : B} {l : List ℕ} (h : bitDecode x = some l) (j : B) :
    decodeNat (frameAt j x) = l.getD (decodeNat j) 0 :=
  Option.some.inj (at_eq (d := 0) rfl h j)

private def dist (d a b : B) := frameAt b (frameAt a d)

private theorem dist_eq {d : B} {m : List (List ℕ)} (h : bitDecode d = some m) (a b : B) :
    decodeNat (dist d a b) = (m.getD (decodeNat a) []).getD (decodeNat b) 0 :=
  valAt (at_eq (d := []) rfl h a) b

private theorem polyDist {d a b : B → B} (hd : IsPolyTime d) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => dist (d s) (a s) (b s) :=
  polyFrameAt hb (polyFrameAt ha hd)

private def contains (j l : B) :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) j l

private theorem contains_eq {x : B} {l : List ℕ} (h : bitDecode x = some l) (j : B) :
    contains j x = true ↔ decodeNat j ∈ l := by
  unfold contains
  rw [anyF_decode (Q := fun n => decide (decodeNat j = n)) h
    (fun b n hb => by rw [show decodeNat b = n from Option.some.inj hb])]
  simp

private def indices (n l : B) :=
  (decide (decodeNat n = decodeNat []) || contains [] l) &&
    allF (fun c j => decide (decodeNat j < decodeNat (firstFrame c)) &&
      (decide (decodeNat (plus j [true]) = decodeNat (firstFrame c)) ||
        contains (plus j [true]) (afterFrame c))) (delimit n ++ l) l

private theorem indices_eq {x : B} {l : List ℕ} (h : bitDecode x = some l) (n : B) :
    indices n x = true ↔ ∀ j, j ∈ l ↔ j < decodeNat n := by
  have hz : decodeNat [] = 0 := rfl
  have ho : decodeNat [true] = 1 := rfl
  unfold indices
  rw [allF_decode (Q := fun j => decide (j < decodeNat n) &&
    (decide (j + 1 = decodeNat n) || decide (j + 1 ∈ l))) h (fun b j hb => by
      apply Bool.eq_iff_iff.mpr
      simp [contains_eq h, plus, decode_encodeNat, ho, show decodeNat b = j from
        Option.some.inj hb])]
  simp only [Bool.and_eq_true, Bool.or_eq_true, contains_eq h, hz, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨h0, hs⟩ j
    refine ⟨fun hj => (hs _ hj).1, ?_⟩
    induction j with
    | zero => exact fun hj => h0.resolve_left (by omega)
    | succ j ih =>
      intro hj
      exact (hs j (ih (by omega))).2.resolve_left (by omega)
  · intro hl
    simp only [hl]
    exact ⟨by omega, fun j hj => ⟨hj, by omega⟩⟩

private theorem polyIndices {n l : B → B} (hn : IsPolyTime n) (hl : IsPolyTime l) :
    IsPolyTime fun s => indices (n s) (l s) := by
  have hc : ∀ {a b : B → B}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => contains (a s) (b s) :=
    fun ha hb => polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
      (polyNatEq polyFirstFrame polyAfterFrame) ha hb
  have hf := polyFirstFrame.comp polyFirstFrame
  have hp := polyPlus polyAfterFrame (polyConst [true])
  unfold indices
  refine combine Bool.and (combine Bool.or (polyNatEq hn (polyConst []))
    (hc (polyConst []) hl)) (polyAllF ?_ (polyPack hn hl) hl)
  exact combine Bool.and (polyNatLt polyAfterFrame hf)
    (combine Bool.or (polyNatEq hp hf) (hc hp (polyFirstFrame.comp polyAfterFrame)))

-- A triple loop checks the triangle inequality. Each inner loop carries its
-- earlier indices in the context preceding the matrix.
private def triangle (c z : B) :=
  let b := firstFrame c
  let a := firstFrame (afterFrame c)
  let d := afterFrame (afterFrame c)
  decide (decodeNat (dist d a z) ≤ decodeNat (plus (dist d a b) (dist d b z)))

private def pairTest (c b : B) :=
  let l := firstFrame c
  let a := firstFrame (afterFrame c)
  let d := afterFrame (afterFrame c)
  decide (decodeNat (dist d a b) = decodeNat (dist d b a)) &&
    allF triangle (delimit b ++ afterFrame c) l

private def rowTest (c a : B) :=
  let l := firstFrame c
  let d := afterFrame c
  decide (decodeNat (dist d a a) = decodeNat []) &&
    allF pairTest (delimit l ++ (delimit a ++ d)) l

private def metric (d l : B) := allF rowTest (delimit l ++ d) l

private theorem polyMetric {d l : B → B} (hd : IsPolyTime d) (hl : IsPolyTime l) :
    IsPolyTime fun s => metric (d s) (l s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have b := f.comp f
  have a := (f.comp r).comp f
  have m := (f.comp r).comp r
  have ht : IsPolyTime fun s => triangle (firstFrame s) (afterFrame s) :=
    polyLe (polyDist m a r) (polyPlus (polyDist m a b) (polyDist m b r))
  have hp : IsPolyTime fun s => pairTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyDist m a r) (polyDist m r a))
      (polyAllF ht (polyPack r (f.comp r)) b)
  have hr : IsPolyTime fun s => rowTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyDist (f.comp r) r r) (polyConst []))
      (polyAllF hp (polyPack b (polyPack r (f.comp r))) b)
  exact polyAllF hr (polyPack hl hd) hl

private theorem metric_eq {d l : B} {m : List (List ℕ)} {js : List ℕ}
    (hd : bitDecode d = some m) (hl : bitDecode l = some js) :
    metric d l = true ↔ ∀ a ∈ js, (m.getD a []).getD a 0 = 0 ∧
      ∀ b ∈ js, (m.getD a []).getD b 0 = (m.getD b []).getD a 0 ∧
        ∀ z ∈ js, (m.getD a []).getD z 0 ≤
          (m.getD a []).getD b 0 + (m.getD b []).getD z 0 := by
  let D := fun a b => (m.getD a []).getD b 0
  let T := fun a b z => decide (D a z ≤ D a b + D b z)
  let P := fun a b => decide (D a b = D b a) && js.all (T a b)
  let R := fun a => decide (D a a = 0) && js.all (P a)
  unfold metric
  rw [allF_decode (Q := R) hl]
  · simp [R, P, T, D]
  intro a i hi
  simp only [rowTest, firstFrame_delimit, afterFrame_delimit, dist_eq hd,
    show decodeNat [] = 0 from rfl, show decodeNat a = i from Option.some.inj hi]
  rw [allF_decode (Q := P i) hl]
  intro b j hj
  simp only [pairTest, firstFrame_delimit, afterFrame_delimit, dist_eq hd,
    show decodeNat a = i from Option.some.inj hi, show decodeNat b = j from Option.some.inj hj]
  rw [allF_decode (Q := T i j) hl]
  intro z k hk
  simp only [triangle, firstFrame_delimit, afterFrame_delimit, plus, decode_encodeNat,
    dist_eq hd, show decodeNat a = i from Option.some.inj hi,
    show decodeNat b = j from Option.some.inj hj, show decodeNat z = k from Option.some.inj hk]
  rfl

private abbrev Cert := List ℕ × List ℕ

-- The context of the inner loop contains the vertex, the instance and the payments.
private def serves (c s : B) :=
  let v := firstFrame c
  let x := firstFrame (afterFrame c)
  let t := afterFrame (afterFrame c)
  let d := firstFrame (afterFrame x)
  let costs := firstFrame (afterFrame (afterFrame x))
  let w := firstFrame (afterFrame (afterFrame (afterFrame x)))
  let k := afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))
  decide (decodeNat (frameAt s costs) ≤ decodeNat (frameAt s t)) &&
    productLe (frameAt v w) (dist d v s) k

private def covered (c v : B) :=
  anyF serves (delimit v ++ afterFrame c) (firstFrame c)

private def cover (x l t : B) := allF covered (delimit l ++ (delimit x ++ t)) l

private theorem polyCover {x l t : B → B} (hx : IsPolyTime x) (hl : IsPolyTime l)
    (ht : IsPolyTime t) : IsPolyTime fun s => cover (x s) (l s) (t s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have v := f.comp f
  have a := ((f.comp r).comp f).comp r
  have b := a.comp r
  have c := b.comp r
  have h : IsPolyTime fun s => serves (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyLe (polyFrameAt r (b.comp f)) (polyFrameAt r ((f.comp r).comp r)))
      (polyProduct (polyFrameAt v (c.comp f)) (polyDist (a.comp f) v r) ((c.comp r).comp r))
  have g : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    polyAnyF h (polyPack r (f.comp r)) (f.comp f)
  exact polyAllF g (polyPack hl (polyPack hx ht)) hl

private theorem cover_eq {x l t : B} {i : KSupplierInstance} {js ps : List ℕ}
    (hx : bitDecode x = some i) (hl : bitDecode l = some js) (ht : bitDecode t = some ps) :
    cover x l t = true ↔ ∀ v ∈ js, ∃ s ∈ js, i.2.2.1.getD s 0 ≤ ps.getD s 0 ∧
      i.2.2.2.1.getD v 0 * distance i v s ≤ i.2.2.2.2.2 := by
  obtain ⟨n, d, costs, w, L, k⟩ := i
  obtain ⟨-, h₁⟩ := decode_pair_fields hx
  obtain ⟨hd, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hc, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hw, h₄⟩ := decode_pair_fields h₃
  obtain ⟨-, hk⟩ := decode_pair_fields h₄
  let S := fun v s => decide (costs.getD s 0 ≤ ps.getD s 0) &&
    decide (w.getD v 0 * (d.getD v []).getD s 0 ≤ k)
  unfold cover
  rw [allF_decode (Q := fun v => js.any (S v)) hl]
  · simp [S, distance]
  intro v a ha
  simp only [covered, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode (Q := S a) hl]
  intro s b hb
  simp only [serves, firstFrame_delimit, afterFrame_delimit, product_eq, valAt hc,
    valAt ht, valAt hw, dist_eq hd, show decodeNat v = a from Option.some.inj ha,
    show decodeNat s = b from Option.some.inj hb, show decodeNat _ = k from Option.some.inj hk]
  rfl

private def check (x y : B) :=
  let n := firstFrame x
  let d := firstFrame (afterFrame x)
  let c := firstFrame (afterFrame (afterFrame x))
  let w := firstFrame (afterFrame (afterFrame (afterFrame x)))
  let u := afterFrame (afterFrame (afterFrame (afterFrame x)))
  let l := firstFrame y
  let t := afterFrame y
  indices n l &&
    (frameCountEq n d && allF frameCountEq n d && frameCountEq n c && frameCountEq n w &&
      metric d l && decide (decodeNat [] < decodeNat (afterFrame u)) &&
      frameCountEq n t && decide (decodeNat (total t) ≤ decodeNat (firstFrame u)) &&
      cover x l t)

private def verify (q : B × B) :=
  (bitDecode (α := KSupplierInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && check q.1 q.2

private theorem polyCheck {x y : B → B} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => check (x s) (y s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have n := hx.comp f
  have a := hx.comp r
  have b := a.comp r
  have c := b.comp r
  have u := c.comp r
  have l := hy.comp f
  have t := hy.comp r
  have h := combine Bool.and (polyFrameCountEq n (a.comp f))
    (polyAllF (P := frameCountEq) (polyFrameCountEq f r) n (a.comp f))
  have g := combine Bool.and (combine Bool.and h (polyFrameCountEq n (b.comp f)))
    (polyFrameCountEq n (c.comp f))
  have j := combine Bool.and (combine Bool.and g (polyMetric (a.comp f) l))
    (polyNatLt (polyConst []) (u.comp r))
  have p := combine Bool.and (combine Bool.and j (polyFrameCountEq n t))
    (polyLe (t.comp polyTotal) (u.comp f))
  exact combine Bool.and (polyIndices n l) (combine Bool.and p (polyCover hx l t))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have hi : PolyDecodable KSupplierInstance :=
    polyDecodable_prod n (polyDecodable_prod (polyDecodable_list l)
      (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod n n))))
  have hc : PolyDecodable Cert := polyDecodable_prod l l
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hy)) (polyCheck hx hy)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, y⟩ := q
  have he : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private def Paid (i : KSupplierInstance) (ps : List ℕ) : Prop :=
  ps.length = i.1 ∧ ps.sum ≤ i.2.2.2.2.1 ∧ ∀ v < i.1, ∃ s < i.1,
    i.2.2.1.getD s 0 ≤ ps.getD s 0 ∧ i.2.2.2.1.getD v 0 * distance i v s ≤ i.2.2.2.2.2

private theorem verify_eq {x y : B} {i : KSupplierInstance} {js ps : List ℕ}
    (hx : bitDecode x = some i) (hy : bitDecode y = some (js, ps)) :
    verify (x, y) = true ↔ (∀ j, j ∈ js ↔ j < i.1) ∧ WellFormed i ∧ Paid i ps := by
  obtain ⟨n, d, c, w, L, k⟩ := i
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨hd, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hc, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hw, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hL, hk⟩ := decode_pair_fields h₄
  obtain ⟨hl, ht⟩ := decode_pair_fields hy
  have hr : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      d.all fun row => decide (row.length = n) := by
    apply allF_decode hd
    intro b row hb
    rw [frameCountEq_decode hb, show decodeNat (firstFrame x) = n from Option.some.inj hn]
  simp only [verify, hx, hy, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    indices_eq hl, frameCountEq_decode hd, hr, List.all_eq_true, frameCountEq_decode hc,
    frameCountEq_decode hw, metric_eq hd hl, frameCountEq_decode ht, total_eq ht,
    decode_encodeNat, cover_eq hx hl ht, decide_eq_true_eq, show decodeNat [] = 0 from rfl,
    show decodeNat _ = n from Option.some.inj hn, show decodeNat _ = L from Option.some.inj hL,
    show decodeNat _ = k from Option.some.inj hk]
  apply and_congr_right
  intro hj
  simp only [hj, WellFormed, Paid, distance, and_assoc, forall_and]

private theorem sum_entries (ps : List ℕ) :
    ∑ s ∈ Finset.range ps.length, ps.getD s 0 = ps.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simpa [Nat.add_comm] using congrArg (· + p) ih

private theorem sound {i : KSupplierInstance} {ps : List ℕ} (h : Paid i ps) :
    KSupplierFeasible i := by
  let S := (Finset.range i.1).filter fun s => i.2.2.1.getD s 0 ≤ ps.getD s 0
  refine ⟨S, fun s hs => Finset.mem_range.mp (Finset.mem_filter.mp hs).1, ?_, ?_⟩
  · calc
      _ ≤ ∑ s ∈ S, ps.getD s 0 := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
      _ ≤ ∑ s ∈ Finset.range i.1, ps.getD s 0 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ i.2.2.2.2.1 := by rw [← h.1, sum_entries]; exact h.2.1
  · intro v hv
    obtain ⟨s, hs, hp, hd⟩ := h.2.2 v hv
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hp⟩, hd⟩

private theorem complete {i : KSupplierInstance} (h : KSupplierFeasible i) :
    ∃ ps, Paid i ps := by
  obtain ⟨S, hs, hc, hd⟩ := h
  let pay := fun s => if s ∈ S then i.2.2.1.getD s 0 else 0
  let ps := (List.range i.1).map pay
  have hl : ps.length = i.1 := by simp [ps]
  have hp (s : ℕ) (h : s < i.1) : ps.getD s 0 = pay s := by
    simp [ps, List.getD, h]
  refine ⟨ps, hl, ?_, ?_⟩
  · rw [← sum_entries, hl, Finset.sum_congr rfl (g := pay)
      (fun s h => hp s (Finset.mem_range.mp h))]
    have he : (Finset.range i.1).filter (· ∈ S) = S := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨hs _ h, h⟩⟩
    simpa only [pay, ← Finset.sum_filter, he] using hc
  · intro v hv
    obtain ⟨s, h, hv⟩ := hd v hv
    refine ⟨s, hs s h, ?_, hv⟩
    rw [hp s (hs s h)]
    simp [pay, h]

private theorem member_le_sum {p : ℕ} {ps : List ℕ} (h : p ∈ ps) : p ≤ ps.sum := by
  induction ps with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · exact (ih hm).trans (Nat.le_add_left _ _)

private theorem short {x : B} {i : KSupplierInstance} {ps : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hp : Paid i ps) :
    (bitEncode (List.range i.1, ps)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, d, c, w, L, k⟩ := i
  have hn : n ≤ x.length := by
    rw [← show d.length = n from hw.1]
    exact decoded_middle_list_length_le hx
  obtain ⟨-, h₁⟩ := decode_pair_fields hx
  obtain ⟨-, h₂⟩ := decode_pair_fields h₁
  obtain ⟨-, h₃⟩ := decode_pair_fields h₂
  obtain ⟨-, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hL, -⟩ := decode_pair_fields h₄
  have hsize : L.size ≤ x.length + 1 := by
    rw [← show decodeNat _ = L from Option.some.inj hL]
    apply (sizeBound _).trans
    have := length_frames (afterFrame (afterFrame (afterFrame (afterFrame x))))
    have := length_afterFrame_le (afterFrame (afterFrame (afterFrame x)))
    have := length_afterFrame_le (afterFrame (afterFrame x))
    have := length_afterFrame_le (afterFrame x)
    have := length_afterFrame_le x
    omega
  have hps := list_nat_encode_length_le ps (x.length + 1) fun p h =>
    (Nat.size_le_size ((member_le_sum h).trans hp.2.1)).trans hsize
  have hl := bounded_nat_list_encode_length_le (List.range n) x.length
    (by simpa using hn) fun a ha => (List.mem_range.mp ha).trans_le hn
  change (delimit (bitEncode (List.range n)) ++ bitEncode ps).length ≤ _
  rw [List.length_append, length_delimit]
  have ht := hps.trans (Nat.mul_le_mul_right _ (hp.1.le.trans hn))
  nlinarith

end Helpers

open MetaMathlibExt.BitstringEncoding

/-- **K-SUPPLIER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem kSupplier_mem_NP :
    kSupplierDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KSupplierInstance) x with
  | none => simp [kSupplierDec, verify, hx]
  | some i =>
    simp only [kSupplierDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ps, hp⟩ := complete hf
      refine ⟨bitEncode (List.range i.1, ps), ?_,
        (verify_eq hx (bitDecode_bitEncode _)).mpr ⟨fun _ => List.mem_range, hw, hp⟩⟩
      simpa using short hx hw hp
    · rintro ⟨y, -, h⟩
      cases hy : bitDecode (α := Cert) y with
      | none => simp [verify, hy] at h
      | some p =>
        obtain ⟨js, ps⟩ := p
        obtain ⟨-, hw, hp⟩ := (verify_eq hx hy).mp h
        exact ⟨hw, sound hp⟩

end MetaMathlibExt.Complexity.NPComplete.KSupplier
