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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Adleman
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Sipser-Gács-Lautemann

`sipser_gacs_lautemann` places BPP in both second levels of the polynomial hierarchy.
For an accepting input, one polynomial-size list of XOR shifts gives a strict majority of
accepting runs for every random tape. For a rejecting input, averaging over translations
precludes such a list. Complementation gives the universal-first formulation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SipserGacs

open Cslib.Complexity Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open PHCollapse Adleman
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.ZipXor
open Finset Polynomial

private theorem polyPair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → α} {g : Bits → β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (f s, g s)) :=
  polyDecode (polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode))

private def firstBits (s : Bits) : Bits := unframeBits (field true false s)

private def remaining (s : Bits) : Bits := field false true s

private theorem firstBits_frame (a s : Bits) :
    firstBits (delimit (bitEncode a) ++ s) = a := by
  simp [firstBits, field_delimit, unframeBits_encode]

private theorem remaining_frame (a s : Bits) : remaining (delimit a ++ s) = s := by
  simp [remaining, field_delimit]

private theorem polyFirstBits : IsPolyTime firstBits :=
  (polyField _ _).comp (polyBlocks _ _ _)

private theorem polyRemaining : IsPolyTime remaining := polyField _ _

private theorem polyNeg {α : Type} [BitstringEncoding α] {f : α → Bool}
    (hf : IsPolyTime f) : IsPolyTime (fun a => !f a) := by
  have h : IsPolyTime (fun s : Bits => s.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  exact hf.comp (polyFromRaw (compl_mem_P h) (fun b : Bool => by cases b <;> rfl))

private def translated (y a : Bits) : Bits :=
  List.zipWith xor y (a ++ List.replicate y.length false)

private def trial (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  R (firstBits q.1, translated (unframeBits (remaining q.1)) q.2)

private theorem polyTrial {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (trial R) := by
  let x := firstBits ∘ firstBits
  let y := unframeBits ∘ remaining ∘ firstBits
  let a := unframeBits ∘ remaining
  have hx : IsPolyTime x := polyFirstBits.comp polyFirstBits
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have ha : IsPolyTime a := polyRemaining.comp hu
  have hy : IsPolyTime y := polyFirstBits.comp ha
  have hz := (polyPair hy (polyAppend ha (hy.comp (polySize X)))).comp isPolyTime_zipWith_xor
  apply polyFromRaw ((polyPair hx hz).comp hR)
  rintro ⟨w, r⟩
  let s := bitEncode (w, r)
  change R (x s, List.zipWith xor (y s)
    (a s ++ List.replicate (X.eval (y s).length) false)) = _
  have he : s = delimit (bitEncode w) ++ bitEncode r := rfl
  simp only [he, x, y, a, Function.comp_apply, firstBits_frame, remaining_frame,
    unframeBits_encode, eval_X, trial, translated]

private def matrix (p : Polynomial ℕ) (R : Bits × Bits → Bool)
    (q : Bits × List Bits) : Bool :=
  let w := firstBits (bitEncode q.2)
  let y := firstBits (remaining (bitEncode q.2))
  !(decide (y.length = p.eval q.1.length)) ||
    majorityVerifier (trial R) (bitEncode (q.1, y), w)

private theorem polyMatrix (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (matrix p R) := by
  let w := firstBits ∘ remaining
  let y := firstBits ∘ remaining ∘ remaining
  have hw : IsPolyTime w := polyRemaining.comp polyFirstBits
  have hy : IsPolyTime y := polyRemaining.comp hw
  have hs := polyFirstBits.comp (polySize p)
  have hle := (polyPair hs hy).comp polyLengthLe
  have hge := (polyPair hy hs).comp polyLengthLe
  have hm := (polyPair ((polyPair polyFirstBits hy).comp polyEncode) hw).comp
    (isPolyTime_majorityVerifier (polyTrial hR))
  apply polyFromRaw (IsPolyTime.combine (fun a b => !a || b)
    (IsPolyTime.combine Bool.and hle hge) hm)
  rintro ⟨x, ws⟩
  let s := bitEncode (x, ws)
  let sz := List.replicate (p.eval (firstBits s).length) false
  change (!(decide ((y s).length ≤ sz.length) && decide (sz.length ≤ (y s).length)) ||
    majorityVerifier (trial R) (bitEncode (firstBits s, y s), w s)) = matrix p R (x, ws)
  have he : s = delimit (bitEncode x) ++ bitEncode ws := rfl
  simp only [matrix, he, sz, w, y, Function.comp_apply, firstBits_frame, remaining_frame,
    List.length_replicate, ← Bool.decide_and, le_antisymm_iff]

private theorem matrix_pair (p : Polynomial ℕ) (R : Bits × Bits → Bool) (x w y : Bits) :
    matrix p R (x, [w, y]) =
      (!(decide (y.length = p.eval x.length)) ||
        majorityVerifier (trial R) (bitEncode (x, y), w)) := by
  have he : bitEncode ([w, y] : List Bits) =
      delimit (bitEncode w) ++ (delimit (bitEncode y) ++ []) := rfl
  simp only [matrix, he, firstBits_frame, remaining_frame]

private def countTrue {α : Type} [Fintype α] (f : α → Bool) : ℕ :=
  (univ.filter fun a => f a = true).card

private theorem countTrue_ncard {α : Type} [Fintype α] (f : α → Bool) :
    countTrue f = {a | f a = true}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  unfold countTrue
  congr 1
  ext a
  simp

private theorem countTrue_neg {α : Type} [Fintype α] (f : α → Bool) :
    countTrue f + countTrue (fun a => !f a) = Fintype.card α := by
  simpa [countTrue, Bool.not_eq_true'] using
    (card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => f a = true))

private theorem countTrue_equiv {α : Type} [Fintype α] (f : α → Bool) (e : α ≃ α) :
    countTrue (f ∘ e) = countTrue f := by
  rw [countTrue_ncard, countTrue_ncard]
  change (e ⁻¹' {a | f a = true}).ncard = _
  exact Set.ncard_preimage_of_injective_subset_range e.injective (by simp)

private def flip {m : ℕ} (a : Fin m → Bool) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun y i := xor (y i) (a i)
  invFun y i := xor (y i) (a i)
  left_inv y := by
    funext i
    change xor (xor (y i) (a i)) (a i) = y i
    cases y i <;> cases a i <;> rfl
  right_inv y := by
    funext i
    change xor (xor (y i) (a i)) (a i) = y i
    cases y i <;> cases a i <;> rfl

private theorem flip_comm {m : ℕ} (a y : Fin m → Bool) : flip a y = flip y a := by
  funext i
  exact Bool.xor_comm _ _

private def mask (m : ℕ) (a : Bits) : Fin m → Bool :=
  fun i => (a[i.val]?).getD false

private theorem translated_ofFn {m : ℕ} (y : Fin m → Bool) (a : Bits) :
    translated (List.ofFn y) a = List.ofFn (flip (mask m a) y) := by
  apply List.ext_getElem
  · simp [translated, List.length_zipWith]
  · intro i hi hj
    simp only [translated, List.getElem_zipWith, List.getElem_ofFn, flip, Equiv.coe_fn_mk, mask]
    by_cases h : i < a.length
    · simp [List.getElem_append_left h, List.getElem?_eq_getElem h]
    · have hge : a.length ≤ i := by omega
      simp [List.getElem_append_right hge, List.getElem?_eq_none hge]

private theorem mask_ofFn {m : ℕ} (a : Fin m → Bool) : mask m (List.ofFn a) = a := by
  funext i
  simp [mask]

private theorem count_false_add_true (xs : List Bool) :
    xs.count false + xs.count true = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp <;> omega

-- The exponential weight 2 per failed trial factors over the independent shifts.
private theorem badTuples_lt {α : Type} [Fintype α] [Nonempty α]
    (f : α → Bool) (h : 3 * countTrue (fun a => !f a) ≤ Fintype.card α) (m : ℕ) :
    2 ^ m * ((univ : Finset (Fin (2 * (6 * (m + 1))) → α)).filter
      fun r => countTrue (f ∘ r) ≤ 6 * (m + 1)).card <
        Fintype.card (Fin (2 * (6 * (m + 1))) → α) := by
  classical
  let k := 6 * (m + 1)
  let d := Fintype.card α
  let e := countTrue (fun a => !f a)
  let wt (a : α) : ℕ := if f a then 1 else 2
  let bad : Finset (Fin (2 * k) → α) := univ.filter fun r => countTrue (f ∘ r) ≤ k
  have hsum : ∑ a, wt a = d + e := by
    have he (a : α) : wt a = 1 + if (!f a) = true then 1 else 0 := by
      cases hf : f a <;> simp [wt, hf]
    simp [he, sum_add_distrib, sum_boole, countTrue, d, e]
  have hwt (r : Fin (2 * k) → α) : ∏ i, wt (r i) = 2 ^ countTrue (fun i => !f (r i)) := by
    rw [countTrue, ← Finset.prod_const, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by
      cases hf : f (r i) <;> simp [wt, hf]
  have hb : bad.card * 2 ^ k ≤ (d + e) ^ (2 * k) := calc
    _ = ∑ _r ∈ bad, 2 ^ k := by simp
    _ ≤ ∑ r ∈ bad, ∏ i, wt (r i) := by
      apply sum_le_sum
      intro r hr
      have hbad : countTrue (f ∘ r) ≤ k := (mem_filter.mp hr).2
      have htotal : countTrue (f ∘ r) + countTrue (fun i => !f (r i)) = 2 * k := by
        simpa using countTrue_neg (f ∘ r)
      rw [hwt]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ r : Fin (2 * k) → α, ∏ i, wt (r i) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simpa [hsum] using (Fintype.prod_sum (fun _ : Fin (2 * k) => wt)).symm
  have hscale : 9 * (d + e) ^ 2 ≤ 16 * d ^ 2 := by
    have he : 3 * e ≤ d := h
    have hs : 3 * (d + e) ≤ 4 * d := by omega
    simpa [mul_pow] using Nat.pow_le_pow_left hs 2
  have hpow : 9 ^ k * (d + e) ^ (2 * k) ≤ 16 ^ k * d ^ (2 * k) := by
    simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left hscale k
  have hnum : (2 : ℕ) ^ m * 16 ^ k < 9 ^ k * 2 ^ k := by
    rw [← mul_pow, show k = 6 * (m + 1) from rfl, pow_mul 16, pow_mul (9 * 2)]
    calc
      _ < 2 ^ (m + 1) * (16 ^ 6) ^ (m + 1) := by gcongr <;> omega
      _ = (2 * 16 ^ 6) ^ (m + 1) := (mul_pow ..).symm
      _ ≤ ((9 * 2) ^ 6) ^ (m + 1) := Nat.pow_le_pow_left (by decide) _
  have hd : 0 < d := Fintype.card_pos
  have hlt : 2 ^ m * bad.card < d ^ (2 * k) := by
    apply (Nat.mul_lt_mul_right (a := 9 ^ k * 2 ^ k) (by positivity)).mp
    calc
      _ = (2 ^ m * 9 ^ k) * (bad.card * 2 ^ k) := by ac_rfl
      _ ≤ (2 ^ m * 9 ^ k) * (d + e) ^ (2 * k) := Nat.mul_le_mul_left _ hb
      _ = 2 ^ m * (9 ^ k * (d + e) ^ (2 * k)) := by ac_rfl
      _ ≤ 2 ^ m * (16 ^ k * d ^ (2 * k)) := Nat.mul_le_mul_left _ hpow
      _ = (2 ^ m * 16 ^ k) * d ^ (2 * k) := by ring
      _ < (9 ^ k * 2 ^ k) * d ^ (2 * k) := Nat.mul_lt_mul_of_pos_right hnum (by positivity)
      _ = _ := by ac_rfl
  simpa only [Fintype.card_pi_const, k, d, bad] using hlt

private theorem goodShifts {m : ℕ} (f : (Fin m → Bool) → Bool)
    (h : 3 * countTrue (fun a => !f a) ≤ 2 ^ m) :
    ∃ r : Fin (2 * (6 * (m + 1))) → (Fin m → Bool),
      ∀ y, 6 * (m + 1) < countTrue (fun i => f (flip (r i) y)) := by
  classical
  let k := 6 * (m + 1)
  let A := Fin m → Bool
  let bad (y : A) : Finset (Fin (2 * k) → A) :=
    univ.filter fun r => countTrue (fun i => f (flip (r i) y)) ≤ k
  have hbad (y : A) : 2 ^ m * (bad y).card < Fintype.card (Fin (2 * k) → A) := by
    have he : countTrue (fun a => !f (flip a y)) = countTrue (fun a => !f a) := by
      simp only [flip_comm _ y]
      exact countTrue_equiv (fun a => !f a) (flip y)
    exact badTuples_lt (fun a => f (flip a y)) (by simpa [he, A] using h) m
  obtain ⟨y, -, hy⟩ := exists_max_image (univ : Finset A) (fun a => (bad a).card) univ_nonempty
  have hcard : (univ.biUnion bad).card < (univ : Finset (Fin (2 * k) → A)).card := calc
    _ ≤ ∑ a, (bad a).card := card_biUnion_le
    _ ≤ ∑ _a : A, (bad y).card := sum_le_sum hy
    _ = 2 ^ m * (bad y).card := by simp [A]
    _ < _ := by simpa using hbad y
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨r, fun y => lt_of_not_ge fun hy => hr ?_⟩
  exact mem_biUnion.mpr ⟨y, mem_univ y, mem_filter.mpr ⟨mem_univ r, hy⟩⟩

private theorem sum_votes {α β : Type} [Fintype α] (test : α → β → Bool)
    (rows : List β) (c : ℕ) (h : ∀ a, countTrue (fun y => test y a) = c) :
    ∑ y, ((rows.map (test y)).count true) = rows.length * c := by
  classical
  induction rows with
  | nil => simp
  | cons a rows ih =>
    have hcount (y : α) : ((a :: rows).map (test y)).count true =
        (if test y a = true then 1 else 0) + (rows.map (test y)).count true := by
      cases ht : test y a <;> simp [ht, Nat.add_comm]
    simp only [hcount, sum_add_distrib, sum_boole, List.length_cons]
    change countTrue (fun y => test y a) + _ = _
    rw [h, ih, Nat.add_mul, one_mul, Nat.add_comm]

private theorem no_majority {α β : Type} [Fintype α] [Nonempty α] (test : α → β → Bool)
    (rows : List β) (c : ℕ) (h : ∀ a, countTrue (fun y => test y a) = c)
    (hc : 3 * c ≤ Fintype.card α) :
    ¬ ∀ y, ((rows.map (test y)).count false) < ((rows.map (test y)).count true) := by
  intro hv
  have hsum : (rows.length + 1) * Fintype.card α ≤ 2 * (rows.length * c) := calc
    _ = ∑ _y : α, (rows.length + 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ y, 2 * (rows.map (test y)).count true := by
      apply sum_le_sum
      intro y _
      have ht := count_false_add_true (rows.map (test y))
      simpa using (show rows.length + 1 ≤ 2 * (rows.map (test y)).count true by
        simp only [List.length_map] at ht
        have := hv y
        omega)
    _ = _ := by rw [← Finset.mul_sum, sum_votes test rows c h]
  have hc' := Nat.mul_le_mul_right rows.length (show 2 * c ≤ Fintype.card α by omega)
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  rw [Nat.add_mul, one_mul] at hsum
  rw [Nat.mul_left_comm] at hsum
  exact (by nlinarith only [hsum, hc', hpos] : False)

private theorem trial_encode (R : Bits × Bits → Bool) (x y a : Bits) :
    trial R (bitEncode (x, y), a) = R (x, translated y a) := by
  change R (firstBits (delimit (bitEncode x) ++ bitEncode y),
    translated (unframeBits (remaining (delimit (bitEncode x) ++ bitEncode y))) a) = _
  rw [firstBits_frame, remaining_frame, unframeBits_encode]

private noncomputable def shiftBound (p : Polynomial ℕ) : Polynomial ℕ :=
  C 12 * (p + 1) * (C 2 * p + 1)

private theorem shiftBound_eval (p : Polynomial ℕ) (n : ℕ) :
    (shiftBound p).eval n = 2 * (6 * (p.eval n + 1)) * (2 * p.eval n + 1) := by
  simp [shiftBound]
  ring

private theorem seed_le_shiftBound (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ (shiftBound p).eval n := by
  rw [shiftBound_eval]
  have h : 1 ≤ 2 * (6 * (p.eval n + 1)) := by omega
  exact (by omega : p.eval n ≤ 2 * p.eval n + 1).trans
    (by simpa using Nat.mul_le_mul_right (2 * p.eval n + 1) h)

private theorem bpp_subset_sigma : BPP ⊆ SigmaK 2 := by
  intro L hL
  obtain ⟨p, R, hR, h⟩ := hL
  refine ⟨shiftBound p, matrix p R, polyMatrix p hR, fun x => ?_⟩
  let m := p.eval x.length
  let f (a : Fin m → Bool) := R (x, List.ofFn a)
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  change L x = true ↔ ∃ w : Bits, w.length ≤ (shiftBound p).eval x.length ∧
    ∀ y : Bits, y.length ≤ (shiftBound p).eval x.length → matrix p R (x, [w, y]) = true
  constructor
  · intro hx
    have ha : 2 * 2 ^ m ≤ 3 * countTrue f := by simpa [countTrue_ncard, f, m] using (h x).1 hx
    have ht := countTrue_neg f
    rw [hcard] at ht
    obtain ⟨r, hr⟩ := goodShifts f (by omega)
    let rows := List.ofFn (fun i => List.ofFn (r i))
    let w := (rows.map delimit).flatten
    refine ⟨w, ?_, fun y _ => ?_⟩
    · dsimp only [w, rows]
      rw [shiftBound_eval, List.length_flatten, List.map_map, ← List.ofFn_comp']
      simp only [Function.comp_apply, length_delimit, List.length_ofFn, List.ofFn_const,
        List.sum_replicate, Nat.nsmul_eq_mul, m, le_refl]
    · rw [matrix_pair]
      by_cases hy : y.length = m
      · let a : Fin m → Bool := fun i => y[i.val]'(by simp [hy])
        have hy' : List.ofFn a = y := by
          apply List.ext_getElem
          · simpa using hy.symm
          · intro i hi hj
            simp [a]
        have hv := hr a
        have hrows : rows.map (fun b => trial R (bitEncode (x, y), b)) =
            List.ofFn (fun i => f (flip (r i) a)) := by
          rw [← List.ofFn_comp', ← hy']
          congr 1
          funext i
          simp [trial_encode, translated_ofFn, mask_ofFn, f]
        have hvote : 6 * (m + 1) < (List.ofFn (fun i => f (flip (r i) a))).count true := by
          simpa only [List.count_ofFn, beq_iff_eq, countTrue] using hv
        have htot := count_false_add_true (List.ofFn (fun i => f (flip (r i) a)))
        rw [List.length_ofFn] at htot
        change (!(decide (y.length = m)) ||
          majorityVerifier (trial R) (bitEncode (x, y), w)) = true
        have hparse : undelimitBlocks w = some rows := undelimitBlocks_flatten_delimit _
        simp only [hy, decide_true, Bool.not_true, Bool.false_or, majorityVerifier, hparse,
          Option.map_some, Option.getD_some, decide_eq_true_eq, hrows]
        omega
      · change (!(decide (y.length = m)) || _) = true
        simp [hy]
  · rintro ⟨w, _, hw⟩
    cases hx : L x
    case true => rfl
    case false =>
      exfalso
      have hc : 3 * countTrue f ≤ 2 ^ m := by simpa [countTrue_ncard, f, m] using (h x).2 hx
      have hm (a : Fin m → Bool) := hw (List.ofFn a) (by
        rw [List.length_ofFn]
        exact seed_le_shiftBound p x.length)
      have hmajor (a : Fin m → Bool) :
          majorityVerifier (trial R) (bitEncode (x, List.ofFn a), w) = true := by
        simpa only [matrix_pair, List.length_ofFn, show m = p.eval x.length from rfl,
          decide_true, Bool.not_true, Bool.false_or] using hm a
      cases hp : undelimitBlocks w with
      | none => simpa [majorityVerifier, hp] using hmajor (fun _ => false)
      | some rows =>
        apply no_majority (fun (a : Fin m → Bool) b => f (flip (mask m b) a))
          rows (countTrue f) (fun b => countTrue_equiv f (flip (mask m b))) (hcard ▸ hc)
        intro a
        simpa [majorityVerifier, hp, trial_encode, translated_ofFn, f] using hmajor a

private theorem bpp_neg {L : DecisionProblem} (hL : L ∈ BPP) :
    (fun x => !L x) ∈ BPP := by
  obtain ⟨p, R, hR, h⟩ := hL
  refine ⟨p, (fun q => !R q), polyNeg hR, fun x => ?_⟩
  let m := p.eval x.length
  let f (a : Fin m → Bool) := R (x, List.ofFn a)
  have ht := countTrue_neg f
  simp only [Fintype.card_pi_const, Fintype.card_bool] at ht
  change ((!L x) = true → 2 * 2 ^ m ≤ 3 * {a | (!f a) = true}.ncard) ∧
    ((!L x) = false → 3 * {a | (!f a) = true}.ncard ≤ 2 ^ m)
  rw [← countTrue_ncard (fun a => !f a)]
  constructor
  · intro hx
    have hc := (h x).2 (by cases hb : L x <;> simp_all)
    rw [← countTrue_ncard f] at hc
    change 3 * countTrue f ≤ 2 ^ m at hc
    omega
  · intro hx
    have hc := (h x).1 (by cases hb : L x <;> simp_all)
    rw [← countTrue_ncard f] at hc
    change 2 * 2 ^ m ≤ 3 * countTrue f at hc
    omega

/-- **Sipser-Gács-Lautemann: BPP is in $\Sigma_2^p$ and $\Pi_2^p$.** Every decision problem in
BPP lies in $\Sigma_2^p$ and in $\Pi_2^p$, the classes of the polynomial hierarchy defined by two
alternating blocks of polynomially bounded quantifiers, beginning with $\exists$ and with
$\forall$ respectively.

Source: M. Sipser, "A complexity
theoretic approach to randomness", Proceedings of the Fifteenth Annual ACM Symposium on
Theory of Computing (STOC 1983), 330-335; P. Gács (unpublished); C. Lautemann, "BPP and
the polynomial hierarchy", Information Processing Letters 17 (1983), 215-217. -/
public theorem sipser_gacs_lautemann :
    BPP ⊆ SigmaK 2 ∧ BPP ⊆ PiK 2 := by
  refine ⟨bpp_subset_sigma, fun L hL => ?_⟩
  obtain ⟨p, R, hR, h⟩ := bpp_subset_sigma (bpp_neg hL)
  refine ⟨p, (fun q => !R q), polyNeg hR, fun x => ?_⟩
  change L x = true ↔ ∀ w : Bits, w.length ≤ p.eval x.length →
    ∃ y : Bits, y.length ≤ p.eval x.length ∧ (!R (x, [w, y])) = true
  constructor
  · intro hl w hw
    classical
    by_contra hn
    have hneg : (!L x) = true := (h x).mpr ⟨w, hw, fun y hy => ?_⟩
    · simp [hl] at hneg
    · cases hv : R (x, [w, y])
      · exact False.elim (hn ⟨y, hy, by simp [hv]⟩)
      · exact hv
  · intro hpi
    cases hl : L x
    case true => rfl
    case false =>
      obtain ⟨w, hw, hall⟩ := (h x).mp (by simp [hl])
      obtain ⟨y, hy, hv⟩ := hpi w hw
      have hd : R (x, [w, y]) = true := hall y hy
      simp [hd] at hv

end MetaMathlibExt.Complexity.KeyTheorems.SipserGacs
