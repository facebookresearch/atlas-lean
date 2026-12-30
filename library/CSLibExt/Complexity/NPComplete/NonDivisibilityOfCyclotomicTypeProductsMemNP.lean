/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProductsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith

/-!
# NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS belongs to NP

Proves `nonDivisibilityOfCyclotomicTypeProducts_mem_NP`. A certificate `(d, qa, bCert)` gives a
positive divisor `d`, a list `qa` aligned with `a` (nonzero entries certify `d * q = aᵢ`; zero
entries make no divisibility claim), and a list `bCert` of pairs `(r, q)` aligned with `b`
(nonzero remainders certify `0 < r < d` and `d * q + r = bⱼ`; zero remainders count against `d`
and leave their quotient unchecked).
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProducts

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Cert := ℕ × List ℕ × List (ℕ × ℕ)

/-! ### Cyclotomic characterization of divisibility -/

-- For positive exponents, each factor `z^a - 1` is monic and factors in `ℚ[z]` as the product
-- of pairwise coprime cyclotomic polynomials `Φ_d(z)` over all divisors `d` of `a`, so
-- `∏ᵢ (z^{aᵢ} - 1)` fails to divide `∏ⱼ (z^{bⱼ} - 1)` in `ℤ[z]` iff some positive integer `d`
-- divides strictly more entries of `a` than of `b`.

private theorem binomialProduct_monic {l : List ℕ} (hl : ∀ a ∈ l, 0 < a) :
    (binomialProduct l).Monic := by
  induction l with
  | nil => simp [binomialProduct]
  | cons a l ih =>
    simp only [binomialProduct, List.map_cons, List.prod_cons]
    have ha : (Polynomial.X ^ a - 1 : Polynomial ℤ).Monic := by
      rw [← Polynomial.C_1]
      exact Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt (hl a List.mem_cons_self))
    exact ha.mul (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem map_binomialProduct_rat {S : Finset ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 0 < a) (hS : ∀ a ∈ l, a.divisors ⊆ S) :
    (binomialProduct l).map (Int.castRingHom ℚ) =
      ∏ d ∈ S, (Polynomial.cyclotomic d ℚ) ^ (l.countP fun a => decide (d ∣ a)) := by
  induction l with
  | nil => simp [binomialProduct]
  | cons a l ih =>
    have ha : 0 < a := hl a List.mem_cons_self
    have hsub : a.divisors ⊆ S := hS a List.mem_cons_self
    have hfilt : S.filter (fun d => d ∣ a) = a.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨_, hd⟩ => ⟨hd, ha.ne'⟩, fun h => ⟨hsub (Nat.mem_divisors.mpr h), h.1⟩⟩
    have hhead : (Polynomial.X ^ a - 1 : Polynomial ℚ) =
        ∏ d ∈ S, (Polynomial.cyclotomic d ℚ) ^ (if decide (d ∣ a) then 1 else 0) := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one ha ℚ, ← hfilt, Finset.prod_filter]
      refine Finset.prod_congr rfl fun d _ => ?_
      by_cases h : d ∣ a <;> simp [h]
    rw [show binomialProduct (a :: l) = (Polynomial.X ^ a - 1) * binomialProduct l from rfl,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one,
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
         (fun x hx => hS x (List.mem_cons_of_mem _ hx)),
      hhead, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [← pow_add, List.countP_cons]
    by_cases h : d ∣ a <;> simp [h, Nat.add_comm]

private theorem dvd_binomialProduct_iff {as bs : List ℕ} (hw : WellFormed (as, bs)) :
    binomialProduct as ∣ binomialProduct bs ↔
      ∀ d : ℕ, 0 < d →
        as.countP (fun a => decide (d ∣ a)) ≤ bs.countP (fun b => decide (d ∣ b)) := by
  let S : Finset ℕ := (as ++ bs).toFinset.biUnion Nat.divisors
  have hSa : ∀ a ∈ as, a.divisors ⊆ S := fun a ha =>
    Finset.subset_biUnion_of_mem Nat.divisors (List.mem_toFinset.mpr (List.mem_append_left _ ha))
  have hSb : ∀ b ∈ bs, b.divisors ⊆ S := fun b hb =>
    Finset.subset_biUnion_of_mem Nat.divisors (List.mem_toFinset.mpr (List.mem_append_right _ hb))
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective
        (binomialProduct_monic hw.1),
      map_binomialProduct_rat hw.1 hSa, map_binomialProduct_rat hw.2 hSb]
  constructor
  · intro hdvd d hd
    by_cases hmem : d ∈ S
    · have hda : (Polynomial.cyclotomic d ℚ) ^ (as.countP fun a => decide (d ∣ a)) ∣
          ∏ k ∈ S, (Polynomial.cyclotomic k ℚ) ^ (bs.countP fun b => decide (k ∣ b)) :=
        (Finset.dvd_prod_of_mem _ hmem).trans hdvd
      rw [← Finset.mul_prod_erase _ _ hmem] at hda
      have hcop : IsCoprime
          ((Polynomial.cyclotomic d ℚ) ^ (as.countP fun a => decide (d ∣ a)))
          (∏ k ∈ S.erase d,
            (Polynomial.cyclotomic k ℚ) ^ (bs.countP fun b => decide (k ∣ b))) :=
        IsCoprime.pow_left (IsCoprime.prod_right fun k hk =>
          (Polynomial.cyclotomic.isCoprime_rat (Finset.ne_of_mem_erase hk).symm).pow_right)
      have hpow := hcop.dvd_of_dvd_mul_right hda
      have hdeg := Polynomial.natDegree_le_of_dvd hpow
        (pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℚ))
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_cyclotomic] at hdeg
      exact Nat.le_of_mul_le_mul_right hdeg (Nat.totient_pos.mpr hd)
    · have hzero : as.countP (fun a => decide (d ∣ a)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha hda
        exact hmem (hSa a ha (Nat.mem_divisors.mpr ⟨of_decide_eq_true hda, (hw.1 a ha).ne'⟩))
      omega
  · intro h
    refine Finset.prod_dvd_prod_of_dvd _ _ fun d hd => ?_
    obtain ⟨_, _, hdx⟩ := Finset.mem_biUnion.mp hd
    exact pow_dvd_pow _ (h d (Nat.pos_of_mem_divisors hdx))

private theorem feasible_iff_exists_divisor {as bs : List ℕ} (hw : WellFormed (as, bs)) :
    NonDivisibilityOfCyclotomicTypeProductsFeasible (as, bs) ↔
      ∃ d : ℕ, 0 < d ∧
        bs.countP (fun b => decide (d ∣ b)) < as.countP (fun a => decide (d ∣ a)) := by
  unfold NonDivisibilityOfCyclotomicTypeProductsFeasible
  rw [dvd_binomialProduct_iff hw]
  push Not
  rfl

/-! ### Unary counting scans -/

-- Finite-state scans emit unary marks for nonzero entries of `qa` and zero-remainder entries of
-- `bCert` (correct on well-formed list encodings, including noncanonical binary payloads), and
-- `polyLengthLe` compares their lengths.

-- Emit one `false` per nonempty frame of a raw list of binary naturals.
private def countPosRaw : Bits → Bits :=
  blocks [] (fun _ => []) (fun o => if o.isSome then [false] else [])

private theorem countPosRaw_length {w : Bits} {qs : List ℕ} (hw : bitDecode w = some qs) :
    (countPosRaw w).length = qs.countP (fun q => decide (q ≠ 0)) := by
  rw [decode_list_nat] at hw
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound hp]
  clear hp hw
  induction ps with
  | nil => simp [countPosRaw]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.countP_cons]
    unfold countPosRaw at ih ⊢
    rw [blocks_frame]
    have hflat : p.flatMap (fun _ => ([] : Bits)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    rw [hflat, List.nil_append, List.nil_append, List.length_append, ih]
    have hne : p.getLast?.isSome = decide (decodeNat p ≠ 0) := by
      rw [Bool.eq_iff_iff, Option.isSome_iff_ne_none, ne_eq, List.getLast?_eq_none_iff,
        decide_eq_true_eq, ne_eq, decodeNat_eq_zero_iff]
    rw [hne]
    cases decide (decodeNat p ≠ 0) <;> simp [Nat.add_comm]

-- Four-state scan emitting one `false` per outer frame whose first payload bit is `false`.
-- For a list of encoded pairs `(r, q)`, the first payload bit of `delimit r ++ q` is `false`
-- precisely when `r` is empty, i.e., `decodeNat r = 0`.
private def zeroFirstStep : Fin 4 → Bool → Fin 4 × Bits
  | 0, false => (0, [])
  | 0, true => (1, [])
  | 1, false => (2, [false])
  | 1, true => (2, [])
  | 2, false => (0, [])
  | 2, true => (3, [])
  | 3, _ => (2, [])

private def countZeroFirst : Bits → Bits :=
  scan zeroFirstStep (fun _ => []) 0

private theorem scan_zeroFirst_tail (q rest : Bits) :
    scan zeroFirstStep (fun _ => []) 2 (delimit q ++ rest) = countZeroFirst rest := by
  induction q with
  | nil => rfl
  | cons b q ih => simp [delimit, scan, zeroFirstStep, ih]

private theorem countZeroFirst_frame (b : Bool) (q rest : Bits) :
    countZeroFirst (delimit (b :: q) ++ rest) =
      (if b then [] else [false]) ++ countZeroFirst rest := by
  cases b <;> simp [countZeroFirst, delimit, scan, zeroFirstStep, scan_zeroFirst_tail]

private theorem countZeroFirst_length {w : Bits} {ps : List (ℕ × ℕ)}
    (hw : bitDecode w = some ps) :
    (countZeroFirst w).length = ps.countP (fun p => decide (p.1 = 0)) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some ps at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb hm hw
  induction hfa with
  | nil => rfl
  | @cons p rq bs ps hp _ ih =>
    obtain ⟨r, q⟩ := rq
    obtain ⟨pr, qr, rfl, hr, -⟩ := decoded_pair_parts hp
    have hrval : decodeNat pr = r := Option.some.inj hr
    simp only [List.map_cons, List.flatten_cons, List.countP_cons]
    cases pr with
    | nil =>
      have hr0 : r = 0 := hrval.symm
      rw [show delimit [] ++ qr = false :: qr from rfl, countZeroFirst_frame]
      simp [ih, hr0, Nat.add_comm]
    | cons b pr' =>
      have hrne : r ≠ 0 := by
        rw [← hrval, ne_eq, decodeNat_eq_zero_iff]
        exact List.cons_ne_nil _ _
      rw [show delimit (b :: pr') ++ qr = true :: b :: (delimit pr' ++ qr) from rfl,
        countZeroFirst_frame]
      simp [ih, hrne]

/-! ### The raw verifier -/

private def checkA (d a q : Bits) : Bool :=
  q.isEmpty || decide (decodeNat d * decodeNat q = decodeNat a)

private def checkB (d b p : Bits) : Bool :=
  (firstFrame p).isEmpty ||
    (decide (decodeNat (firstFrame p) < decodeNat d) &&
      decide (decodeNat d * decodeNat (afterFrame p) + decodeNat (firstFrame p) = decodeNat b))

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let d := firstFrame w
  let qa := firstFrame (afterFrame w)
  let bCert := afterFrame (afterFrame w)
  (bitDecode (α := NonDivisibilityOfCyclotomicTypeProductsInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    allF (fun _ a => !a.isEmpty) [] (firstFrame x) &&
    allF (fun _ b => !b.isEmpty) [] (afterFrame x) &&
    !d.isEmpty &&
    all2 checkA d (firstFrame x) qa &&
    all2 checkB d (afterFrame x) bCert &&
    decide ((false :: countZeroFirst bCert).length ≤ (countPosRaw qa).length)

private theorem polyVerify : IsPolyTime verify := by
  have hUnframe : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := polyFirstFrame.comp hUnframe
  have hw := polyAfterFrame.comp hUnframe
  have has := hx.comp polyFirstFrame
  have hbs := hx.comp polyAfterFrame
  have hd := hw.comp polyFirstFrame
  have hqa := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hbCert := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hListNat : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have hInst : PolyDecodable NonDivisibilityOfCyclotomicTypeProductsInstance :=
    polyDecodable_prod hListNat hListNat
  have hCert : PolyDecodable Cert :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hListNat
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hPosList : IsPolyTime fun s => !(afterFrame s).isEmpty :=
    polyNotB (polyAfterFrame.comp polyIsEmpty)
  have hCheckA : IsPolyTime fun s =>
      checkA (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have fd := polyFirstFrame
    have fa := polyAfterFrame.comp polyFirstFrame
    have fq := polyAfterFrame.comp polyAfterFrame
    have h := combine Bool.or (fq.comp polyIsEmpty) (polyNatEq (polyEncodeMul fd fq) fa)
    convert h using 2 with s
    simp [checkA]
  have hCheckB : IsPolyTime fun s =>
      checkB (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have fd := polyFirstFrame
    have fb := polyAfterFrame.comp polyFirstFrame
    have fp := polyAfterFrame.comp polyAfterFrame
    have fr := fp.comp polyFirstFrame
    have fq := fp.comp polyAfterFrame
    have h := combine Bool.or (fr.comp polyIsEmpty)
      (combine Bool.and (polyNatLt fr fd)
        (polyNatEq (polyEncodeAdd (polyEncodeMul fd fq) fr) fb))
    convert h using 2 with s
    simp [checkB]
  have hCountPos : IsPolyTime countPosRaw := polyBlocks _ _ _
  have hCountZero : IsPolyTime countZeroFirst := polyScan _ _ _
  have hCountLt :=
    (polyPair (hqa.comp hCountPos)
      (polyAppend (polyConst [false]) (hbCert.comp hCountZero))).comp polyLengthLe
  have h := combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (hInst _ hx) (hCert _ hw))
              (polyAllF (P := fun _ a => !a.isEmpty) hPosList (polyConst []) has))
            (polyAllF (P := fun _ b => !b.isEmpty) hPosList (polyConst []) hbs))
          (polyNotB (hd.comp polyIsEmpty)))
        (polyAll2 hCheckA hd has hqa))
      (polyAll2 hCheckB hd hbs hbCert))
    hCountLt
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, List.singleton_append]

/-! ### Relating the verifier to decoded values -/

private theorem countP_le_of_zip {α β : Type} {l₁ : List α} {l₂ : List β}
    {p : α → Bool} {q : β → Bool} (hlen : l₁.length = l₂.length)
    (h : ∀ x ∈ l₁.zip l₂, p x.1 = true → q x.2 = true) :
    l₁.countP p ≤ l₂.countP q := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.countP_cons]
      have hhd := h (a, b) List.mem_cons_self
      have htl := ih (by simpa using hlen) fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases hp : p a <;> cases hq : q b
      · simpa using htl
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · exact absurd (hhd hp) (by simp [hq])
      · simp only [↓reduceIte]; omega

private theorem verify_iff {x w : Bits} {as bs : List ℕ} {d : ℕ} {qa : List ℕ}
    {bCert : List (ℕ × ℕ)} (hx : bitDecode x = some (as, bs))
    (hw : bitDecode w = some (d, qa, bCert)) :
    verify (x, w) = true ↔
      WellFormed (as, bs) ∧ 0 < d ∧
      as.length = qa.length ∧
      (∀ p ∈ as.zip qa, p.2 = 0 ∨ d * p.2 = p.1) ∧
      bs.length = bCert.length ∧
      (∀ p ∈ bs.zip bCert, p.2.1 = 0 ∨ (p.2.1 < d ∧ d * p.2.2 + p.2.1 = p.1)) ∧
      bCert.countP (fun p => decide (p.1 = 0)) < qa.countP (fun q => decide (q ≠ 0)) := by
  obtain ⟨has, hbs⟩ := decode_pair_fields hx
  obtain ⟨hd, hrest⟩ := decode_pair_fields hw
  obtain ⟨hqa, hbCert⟩ := decode_pair_fields hrest
  have hdval : decodeNat (firstFrame w) = d := Option.some.inj hd
  have hposA : allF (fun _ a => !a.isEmpty) [] (firstFrame x) =
      as.all (fun a => decide (0 < a)) := by
    refine allF_decode has fun p a hp => ?_
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Option.some.inj hp, ne_eq, ne_eq, decodeNat_eq_zero_iff]
  have hposB : allF (fun _ b => !b.isEmpty) [] (afterFrame x) =
      bs.all (fun b => decide (0 < b)) := by
    refine allF_decode hbs fun p b hp => ?_
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Option.some.inj hp, ne_eq, ne_eq, decodeNat_eq_zero_iff]
  have hdpos : ((!(firstFrame w).isEmpty) = true) ↔ 0 < d := by
    rw [Bool.not_eq_true', List.isEmpty_eq_false_iff, Nat.pos_iff_ne_zero, ← hdval, ne_eq, ne_eq,
      decodeNat_eq_zero_iff]
  have hA : all2 checkA (firstFrame w) (firstFrame x) (firstFrame (afterFrame w)) =
      (decide (as.length = qa.length) &&
        (as.zip qa).all fun p => decide (p.2 = 0) || decide (d * p.2 = p.1)) := by
    refine all2_decode (Q := fun a q => decide (q = 0) || decide (d * q = a)) has hqa
      fun pa pq a q hpa hpq => ?_
    have ha' : decodeNat pa = a := Option.some.inj hpa
    have hq' : decodeNat pq = q := Option.some.inj hpq
    have hqe : pq.isEmpty = decide (q = 0) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← hq', decodeNat_eq_zero_iff]
    simp [checkA, hdval, ha', hq', hqe]
  have hB : all2 checkB (firstFrame w) (afterFrame x) (afterFrame (afterFrame w)) =
      (decide (bs.length = bCert.length) &&
        (bs.zip bCert).all fun p =>
          decide (p.2.1 = 0) || (decide (p.2.1 < d) && decide (d * p.2.2 + p.2.1 = p.1))) := by
    refine all2_decode
      (Q := fun b rq => decide (rq.1 = 0) || (decide (rq.1 < d) && decide (d * rq.2 + rq.1 = b)))
      hbs hbCert fun pb pp b rq hpb hpp => ?_
    obtain ⟨r, q⟩ := rq
    obtain ⟨hr, hq⟩ := decode_pair_fields hpp
    have hb' : decodeNat pb = b := Option.some.inj hpb
    have hr' : decodeNat (firstFrame pp) = r := Option.some.inj hr
    have hq' : decodeNat (afterFrame pp) = q := Option.some.inj hq
    have hre : (firstFrame pp).isEmpty = decide (r = 0) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← hr', decodeNat_eq_zero_iff]
    simp [checkB, hdval, hb', hr', hq', hre]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    hposA, hposB, hdpos, hA, hB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.length_cons, countZeroFirst_length hbCert, countPosRaw_length hqa,
    Nat.succ_le_iff, WellFormed, and_assoc]

/-! ### Certificate length bound -/

-- Because any witnessing `d` divides some `aᵢ`, the binary lengths of `d` and of all constructed
-- quotients and remainders are bounded by the input length plus one.

private theorem size_le_of_mem_decode {x : Bits} {as : List ℕ}
    (h : bitDecode x = some as) {a : ℕ} (ha : a ∈ as) : a.size ≤ x.length + 1 := by
  have hsum := sum_le_of_decode (fun n : ℕ => n.size - 1) (fun b n hbn => by
    have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hbn] at hn
    omega) h
  have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := fun n : ℕ => n.size - 1) ha)
  omega

private theorem certificate_length {x : Bits} {as bs : List ℕ} {d : ℕ} {qa : List ℕ}
    {bCert : List (ℕ × ℕ)} (hx : bitDecode x = some (as, bs))
    (hd : d.size ≤ x.length + 1)
    (hqa_len : qa.length = as.length) (hqa : ∀ q ∈ qa, q.size ≤ x.length + 1)
    (hb_len : bCert.length = bs.length)
    (hb : ∀ p ∈ bCert, p.1.size ≤ x.length + 1 ∧ p.2.size ≤ x.length + 1) :
    (bitEncode (d, qa, bCert)).length ≤
      (Polynomial.C 20 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hlenA : qa.length ≤ x.length := hqa_len ▸ decoded_fst_list_length_le hx
  have hlenB : bCert.length ≤ x.length := hb_len ▸ decoded_snd_list_length_le hx
  have hEncA := (list_nat_encode_length_le qa (x.length + 1) hqa).trans
    (Nat.mul_le_mul_right _ hlenA)
  have hEncB :=
    (ConjunctiveBooleanQuery.length_encode_pairs_le bCert (x.length + 1) (x.length + 1) hb).trans
      (Nat.mul_le_mul_right _ hlenB)
  change (delimit (encodeNat d) ++ (delimit (bitEncode qa) ++ bitEncode bCert)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-! ### Membership in NP -/

/-- **NON-DIVISIBILITY OF CYCLOTOMIC-TYPE PRODUCTS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem nonDivisibilityOfCyclotomicTypeProducts_mem_NP :
    nonDivisibilityOfCyclotomicTypeProductsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NonDivisibilityOfCyclotomicTypeProductsInstance) x with
  | none => simp [nonDivisibilityOfCyclotomicTypeProductsDec, hx, verify]
  | some i =>
    obtain ⟨as, bs⟩ := i
    simp only [nonDivisibilityOfCyclotomicTypeProductsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨d, hd, hlt⟩ := (feasible_iff_exists_divisor hw).mp hf
      obtain ⟨has, hbs⟩ := decode_pair_fields hx
      have hlen_frames := length_frames x
      have ha_size : ∀ a ∈ as, a.size ≤ x.length + 1 := fun a ha =>
        (size_le_of_mem_decode has ha).trans (by omega)
      have hb_size : ∀ b ∈ bs, b.size ≤ x.length + 1 := fun b hb =>
        (size_le_of_mem_decode hbs hb).trans (by omega)
      have ha0_exists : ∃ a ∈ as, d ∣ a := by
        have hpos : 0 < as.countP (fun a => decide (d ∣ a)) := by omega
        obtain ⟨a, ha, hda⟩ := List.countP_pos_iff.mp hpos
        exact ⟨a, ha, of_decide_eq_true hda⟩
      obtain ⟨a0, ha0, hda0⟩ := ha0_exists
      have hd_size : d.size ≤ x.length + 1 :=
        (Nat.size_le_size (Nat.le_of_dvd (hw.1 a0 ha0) hda0)).trans (ha_size a0 ha0)
      let qa : List ℕ := as.map fun a => if d ∣ a then a / d else 0
      let bCert : List (ℕ × ℕ) := bs.map fun b => if d ∣ b then (0, 0) else (b % d, b / d)
      have hqa_count : qa.countP (fun q => decide (q ≠ 0)) =
          as.countP (fun a => decide (d ∣ a)) := by
        rw [List.countP_map]
        refine List.countP_congr fun a ha => ?_
        by_cases hda : d ∣ a
        · have hne : a / d ≠ 0 := by
            intro h0
            have := Nat.mul_div_cancel' hda
            rw [h0, mul_zero] at this
            exact (hw.1 a ha).ne' this.symm
          simp [hda, hne]
        · simp [hda]
      have hb_count : bCert.countP (fun p => decide (p.1 = 0)) =
          bs.countP (fun b => decide (d ∣ b)) := by
        rw [List.countP_map]
        refine List.countP_congr fun b _ => ?_
        by_cases hdb : d ∣ b
        · simp [hdb]
        · have hne : b % d ≠ 0 := fun h0 => hdb (Nat.dvd_of_mod_eq_zero h0)
          simp [hdb, hne]
      have hqa_size : ∀ q ∈ qa, q.size ≤ x.length + 1 := by
        intro q hq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        by_cases hda : d ∣ a
        · simpa [hda] using (Nat.size_le_size (Nat.div_le_self a d)).trans (ha_size a ha)
        · simp [hda]
      have hbCert_size : ∀ p ∈ bCert, p.1.size ≤ x.length + 1 ∧ p.2.size ≤ x.length + 1 := by
        intro p hp
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
        by_cases hdb : d ∣ b
        · simp [hdb]
        · simp only [hdb, ↓reduceIte]
          exact ⟨(Nat.size_le_size (Nat.mod_lt b hd).le).trans hd_size,
            (Nat.size_le_size (Nat.div_le_self b d)).trans (hb_size b hb)⟩
      refine ⟨bitEncode (d, qa, bCert),
        certificate_length hx hd_size (List.length_map _) hqa_size (List.length_map _) hbCert_size,
        (verify_iff hx (bitDecode_bitEncode _)).mpr ?_⟩
      refine ⟨hw, hd, by simp [qa], ?_, by simp [bCert], ?_, by rw [hqa_count, hb_count]; exact hlt⟩
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        have hiA : i < as.length := by simpa [qa] using hi
        simp only [List.getElem_zip, List.getElem_map, qa]
        by_cases hda : d ∣ as[i]'hiA
        · exact Or.inr (by simp only [hda, ↓reduceIte]; exact Nat.mul_div_cancel' hda)
        · exact Or.inl (by simp [hda])
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        have hiB : i < bs.length := by simpa [bCert] using hi
        simp only [List.getElem_zip, List.getElem_map, bCert]
        by_cases hdb : d ∣ bs[i]'hiB
        · exact Or.inl (by simp [hdb])
        · exact Or.inr (by
            simp only [hdb, ↓reduceIte]
            exact ⟨Nat.mod_lt _ hd, Nat.div_add_mod _ _⟩)
    · rintro ⟨w, -, hv⟩
      have hCertSome : (bitDecode (α := Cert) w).isSome := by
        simp only [verify, Bool.and_eq_true] at hv
        exact hv.1.1.1.1.1.1.2
      obtain ⟨⟨d, qa, bCert⟩, hwd⟩ := Option.isSome_iff_exists.mp hCertSome
      obtain ⟨hw, hd, hlenA, hokA, hlenB, hokB, hlt⟩ := (verify_iff hx hwd).mp hv
      refine ⟨hw, (feasible_iff_exists_divisor hw).mpr ⟨d, hd, ?_⟩⟩
      have hleA : qa.countP (fun q => decide (q ≠ 0)) ≤ as.countP (fun a => decide (d ∣ a)) := by
        refine countP_le_of_zip hlenA.symm fun p hp hne => ?_
        have hmem : (p.2, p.1) ∈ as.zip qa := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          simp only [List.getElem_zip]
          exact List.mem_iff_getElem.mpr ⟨i, by simpa [List.length_zip, hlenA] using hi, by simp⟩
        rcases hokA _ hmem with h0 | heq
        · exact absurd h0 (of_decide_eq_true hne)
        · exact decide_eq_true ⟨p.1, heq.symm⟩
      have hleB : bs.countP (fun b => decide (d ∣ b)) ≤
          bCert.countP (fun p => decide (p.1 = 0)) := by
        refine countP_le_of_zip hlenB fun p hp hdb => ?_
        rcases hokB p hp with h0 | ⟨hrlt, heq⟩
        · exact decide_eq_true h0
        · by_contra hne
          have hrpos : 0 < p.2.1 := Nat.pos_of_ne_zero fun h0 => hne (decide_eq_true h0)
          have hmod : p.1 % d = p.2.1 := by
            rw [← heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
          have hzero : p.1 % d = 0 := Nat.mod_eq_zero_of_dvd (of_decide_eq_true hdb)
          omega
      omega

end MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProducts
