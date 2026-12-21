/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# From PARTITION to bounded WEAK PARTITION

Use one low digit for a control equation and one per input occurrence. In a large
power-of-two base there is no carry between these equations. The control equation
`z = K t` restricts `t` to `0, ±1`. The equation `2 K x + y = K t` for each occurrence
then forces either all zeros (when `t = 0`) or a choice `y = ±K`. Above these digits
the weighted sum of the `y` must vanish. Thus nonzero solutions encode partitions.

The bit transformation walks the input frames, keeping the zeros for the digits
already passed. Its output can be quadratic, even for inputs consisting of zeros.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

open Partition WeakPartition

/-! ### Bounded signed sums -/

-- `active` records whether an earlier coefficient was nonzero.
private def reaches (K : ℕ) (as : List ℕ) (v : ℤ) (active : Prop) : Prop :=
  ∃ f : Fin as.length → ℤ, (active ∨ f ≠ 0) ∧ (∀ i, |f i| ≤ K) ∧
    ∑ i, f i * (as.get i : ℤ) = v

private theorem reaches_nil (K : ℕ) (v : ℤ) (p : Prop) :
    reaches K [] v p ↔ p ∧ 0 = v := by
  constructor
  · rintro ⟨f, hp, _, he⟩
    exact ⟨hp.resolve_right (not_not.mpr (funext fun i => Fin.elim0 i)), by simpa using he⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨0, .inl hp, by simp, by simp⟩

private theorem reaches_cons (K a : ℕ) (as : List ℕ) (v : ℤ) (p : Prop) :
    reaches K (a :: as) v p ↔
      ∃ x : ℤ, |x| ≤ K ∧ reaches K as (v - x * a) (p ∨ x ≠ 0) := by
  constructor
  · rintro ⟨f, hp, hb, he⟩
    refine ⟨f 0, hb 0, fun i => f i.succ, ?_, fun i => hb i.succ, ?_⟩
    · by_contra! h
      refine hp.elim (fun h' => h.1.1 h') (fun hn => hn ?_)
      funext i
      refine Fin.cases h.1.2 (fun j => ?_) i
      exact congrFun h.2 j
    · erw [Fin.sum_univ_succ (n := as.length)] at he
      simpa [eq_sub_iff_add_eq', List.get_eq_getElem] using he
  · rintro ⟨x, hx, f, hp, hb, he⟩
    refine ⟨Fin.cons x f, ?_, ?_, ?_⟩
    · rcases hp with (hp | h) | h
      · exact .inl hp
      · exact .inr fun e => h (by simpa using congrFun e 0)
      · exact .inr fun e => h (funext fun j => by simpa using congrFun e j.succ)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hb j
    · erw [Fin.sum_univ_succ (n := as.length)]
      simpa [eq_sub_iff_add_eq', List.get_eq_getElem] using he

-- The target has a 1 in each of `n` places, before multiplication by K.
private def ones (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + B * ones B n

-- `d` is the place value of the next free digit.
private def rows (K B : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, a :: as => d * (2 * K) :: d * (1 + B ^ (as.length + 1) * a) :: rows K B (d * B) as

private def gadget (K B : ℕ) (as : List ℕ) : List ℕ :=
  K * ones B (as.length + 1) :: 1 :: rows K B B as

private theorem rows_pos {K B : ℕ} (hk : 1 ≤ K) (hb : 0 < B) (as : List ℕ)
    (d : ℕ) (hd : 0 < d) : WellFormed (rows K B d as) := by
  induction as generalizing d with
  | nil => simp [rows, WellFormed]
  | cons a as ih =>
    simp only [rows, WellFormed, List.mem_cons, forall_eq_or_imp]
    exact ⟨by positivity, by positivity, ih _ (by positivity)⟩

private theorem rows_dvd {K B d : ℕ} {as : List ℕ} {v : ℤ} {p : Prop}
    (h : reaches K (rows K B d as) v p) : (d : ℤ) ∣ v := by
  induction as generalizing d v p with
  | nil => rw [rows, reaches_nil] at h; rw [← h.2]; exact dvd_zero _
  | cons a as ih =>
    rw [rows, reaches_cons] at h
    obtain ⟨x, _, h⟩ := h
    rw [reaches_cons] at h
    obtain ⟨y, _, h⟩ := h
    obtain ⟨w, hw⟩ := ih h
    push_cast at hw
    refine ⟨x * (2 * K) + y * (1 + (B : ℤ) ^ (as.length + 1) * a) + B * w, ?_⟩
    linear_combination hw

private theorem low_digit {d B : ℕ} (hd : 0 < d) {r s : ℤ}
    (h : ((d * B : ℕ) : ℤ) ∣ (d : ℤ) * (r + B * s)) (hr : |r| < B) : r = 0 := by
  obtain ⟨u, hu⟩ := h
  rw [Nat.cast_mul, mul_assoc] at hu
  have he := mul_left_cancel₀ (show (d : ℤ) ≠ 0 by positivity) hu
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := B)
  · exact ⟨u - s, by linear_combination he⟩
  · rw [← Int.natCast_natAbs] at hr
    omega

private theorem choices {k x y t : ℤ} (hk : 0 < k) (ht : |t| ≤ 1) (hy : |y| ≤ k)
    (h : k * t - 2 * k * x - y = 0) :
    (x = 0 ∧ y = k * t) ∨ (x = t ∧ y = -(k * t)) := by
  have hb : |t - 2 * x| ≤ 1 := by
    apply le_of_mul_le_mul_left _ hk
    rw [mul_one, ← abs_of_pos hk, ← abs_mul, abs_of_pos hk]
    rwa [show k * (t - 2 * x) = y by linear_combination h]
  rw [abs_le] at hb ht
  rcases (show x = 0 ∨ x = t by omega) with rfl | rfl
  · left; exact ⟨rfl, by linear_combination -h⟩
  · right; exact ⟨rfl, by linear_combination -h⟩

-- After peeling off the control digit, `w` is the requested high part. Each row
-- subtracts `y * a` from it. The sublist records exactly the negative choices
-- relative to `K * t`; when `t = 0`, no row can activate the witness.
private theorem rows_iff {K B : ℕ} (hk : 1 ≤ K) (hb : 3 * (K : ℤ) * K + K < B)
    (t : ℤ) (ht : |t| ≤ 1) (as : List ℕ) (d : ℕ) (hd : 0 < d) (w : ℤ) (p : Prop) :
    reaches K (rows K B d as)
      (d * (K * t * ones B as.length + (B : ℤ) ^ as.length * w)) p ↔
    (p ∨ (t ≠ 0 ∧ as ≠ [])) ∧
      ∃ s : List ℕ, s.Sublist as ∧ w = K * t * ((as.sum : ℤ) - 2 * s.sum) := by
  have hk' : 0 < (K : ℤ) := by omega
  have hb' : 0 < B := by exact_mod_cast (show (0 : ℤ) < B by nlinarith)
  have hkt : |(K : ℤ) * t| ≤ K := by
    rw [abs_mul, abs_of_pos hk']
    simpa using mul_le_mul_of_nonneg_left ht hk'.le
  induction as generalizing d w p with
  | nil => simp [rows, reaches_nil, ones, hd.ne']
  | cons a as ih =>
    let r (x y : ℤ) := K * t - 2 * K * x - y
    let q (y : ℤ) := K * t * ones B as.length + (B : ℤ) ^ as.length * (w - y * a)
    have splitRow (x y : ℤ) :
        (d : ℤ) * (K * t * ones B (a :: as).length + (B : ℤ) ^ (a :: as).length * w) -
          x * (↑(d * (2 * K)) : ℤ) - y * (↑(d * (1 + B ^ (as.length + 1) * a)) : ℤ) =
          d * (r x y + B * q y) := by
      simp only [r, q, List.length_cons, ones]; push_cast; ring
    have tail (x y : ℤ) (he : r x y = 0) :
        reaches K (rows K B (d * B) as) (d * (r x y + B * q y)) ((p ∨ x ≠ 0) ∨ y ≠ 0) ↔
          (((p ∨ x ≠ 0) ∨ y ≠ 0) ∨ (t ≠ 0 ∧ as ≠ [])) ∧
            ∃ s : List ℕ, s.Sublist as ∧ w - y * a = K * t * ((as.sum : ℤ) - 2 * s.sum) := by
      rw [he, zero_add, ← mul_assoc, ← Nat.cast_mul]
      exact ih _ (by positivity) _ _
    simp only [rows, reaches_cons, splitRow, List.cons_ne_nil, ne_eq, not_false_eq_true,
      and_true, List.sum_cons, Nat.cast_add]
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      have hr : |r x y| < B := by
        have hx' : |2 * (K : ℤ) * x| ≤ 2 * K * K := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * K)]
          exact mul_le_mul_of_nonneg_left hx (by positivity)
        unfold r
        rw [abs_lt]; rw [abs_le] at hkt hx' hy
        constructor <;> nlinarith
      have he := low_digit hd (rows_dvd h) hr
      obtain ⟨hp, s, hs, hw⟩ := (tail x y he).mp h
      rcases choices hk' ht hy he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp_all only [ne_eq, mul_eq_zero]; tauto, s, hs.cons _, by linear_combination hw⟩
      · refine ⟨by simp_all only [ne_eq, neg_eq_zero, mul_eq_zero]; tauto, a :: s,
          hs.cons_cons _, ?_⟩
        rw [List.sum_cons, Nat.cast_add]; linear_combination hw
    · rintro ⟨hp, s, hs, hw⟩
      rcases List.sublist_cons_iff.mp hs with hs' | ⟨u, rfl, hu⟩
      · refine ⟨0, by simp, K * t, hkt, (tail _ _ (by unfold r; ring)).mpr ?_⟩
        exact ⟨by simp only [ne_eq, mul_eq_zero, hk'.ne', false_or]; tauto, s, hs',
          by linear_combination hw⟩
      · rw [List.sum_cons, Nat.cast_add] at hw
        exact ⟨t, by omega, -(K * t), by rwa [abs_neg],
          (tail _ _ (by unfold r; ring)).mpr ⟨by tauto, u, hu, by linear_combination hw⟩⟩

private theorem gadget_iff {K B : ℕ} (hk : 1 ≤ K) (hb : 3 * (K : ℤ) * K + K < B)
    (as : List ℕ) :
    WellFormed (gadget K B as) ∧ WeakPartitionBoundedCoefficientsFeasible K (gadget K B as) ↔
      PartitionFeasible as := by
  have hk' : 0 < (K : ℤ) := by omega
  have hb' : 0 < B := by exact_mod_cast (show (0 : ℤ) < B by nlinarith)
  have hpos : WellFormed (gadget K B as) := by
    simp only [gadget, WellFormed, List.mem_cons, forall_eq_or_imp]
    exact ⟨by rw [ones]; positivity, by decide, rows_pos hk hb' _ _ hb'⟩
  rw [and_iff_right hpos]
  have hr : WeakPartitionBoundedCoefficientsFeasible K (gadget K B as) ↔
      reaches K (gadget K B as) 0 False := by
    simp [WeakPartitionBoundedCoefficientsFeasible, reaches]
  rw [hr, gadget, reaches_cons]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [reaches_cons] at h
    obtain ⟨z, hz, h⟩ := h
    let t := -u
    have ht : |t| ≤ K := by rwa [show |t| = |u| by simp [t]]
    have hlow : |(K : ℤ) * t - z| < B := by
      have ht' := mul_le_mul_of_nonneg_left ht hk'.le
      rw [← abs_of_pos hk', ← abs_mul, abs_of_pos hk'] at ht'
      rw [abs_le] at ht' hz
      rw [abs_lt]; constructor <;> nlinarith
    have hsplit : 0 - u * (↑(K * ones B (as.length + 1)) : ℤ) - z * (↑(1 : ℕ) : ℤ) =
        1 * (K * t - z + B * (K * t * ones B as.length)) := by
      rw [ones]; push_cast; unfold t; ring
    rw [hsplit] at h
    have hd := rows_dvd h
    have he := low_digit (d := 1) (B := B) (s := K * t * ones B as.length)
      (by decide) (by simpa using hd) hlow
    have hz' : z = K * t := by omega
    have ht' : |t| ≤ 1 := by
      apply le_of_mul_le_mul_left _ hk'
      rw [mul_one, ← abs_of_pos hk', ← abs_mul, abs_of_pos hk', ← hz']
      exact hz
    rw [he, zero_add, one_mul] at h
    have hrows := rows_iff hk hb t ht' as B hb' 0 ((False ∨ u ≠ 0) ∨ z ≠ 0)
    rw [mul_zero, add_zero] at hrows
    obtain ⟨hp, s, hs, hw⟩ := hrows.mp h
    have ht0 : t ≠ 0 := by
      intro ht0
      have hu0 : u = 0 := by simpa [t] using ht0
      simp [ht0, hz', hu0] at hp
    have := (mul_eq_zero.mp hw.symm).resolve_left (mul_ne_zero hk'.ne' ht0)
    exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, he⟩
    refine ⟨-1, by simp; omega, (reaches_cons ..).mpr ⟨K, by simp, ?_⟩⟩
    have hrows := rows_iff hk hb 1 (by simp) as B hb' 0 ((False ∨ (-1 : ℤ) ≠ 0) ∨ (K : ℤ) ≠ 0)
    rw [ones]
    push_cast
    convert hrows.mpr ⟨by simp, s, hs, by rw [show (as.sum : ℤ) - 2 * s.sum = 0 by omega]; ring⟩
      using 1 <;> first | ring1 | simp

/-! ### Binary digits and output frames -/

open BitstringEncoding Computability ComplexityTheory Function
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp.EmitSS
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open TM2Recursive (bitsVal bitsVal_encodeNat)

private def width (K : ℕ) := 3 * K * K + 2 * K + 1

private def zeros (n : ℕ) := List.replicate n false

private def frames (ps : List Bits) := (ps.map delimit).flatten

private theorem marks_cons (m b : Bits) (ps : List Bits) :
    marks m (frames (b :: ps)) = m ++ marks m (frames ps) := by
  simp only [frames, marks_frames, List.length_cons, List.replicate_succ, List.flatten_cons]

private theorem zero_marks (w : ℕ) (ps : List Bits) :
    marks (zeros w) (frames ps) = zeros (w * ps.length) := by
  induction ps with
  | nil => simp [frames, marks, zeros]
  | cons b ps ih =>
    rw [marks_cons, ih, List.length_cons, Nat.mul_succ, add_comm]
    exact (List.replicate_add ..).symm

private theorem zero_bits (n : ℕ) : bitsVal (zeros n) = 0 :=
  bitsVal_eq_zero (by simp [zeros])

private theorem encode_ne_nil {k : ℕ} (hk : 0 < k) : encodeNat k ≠ [] := by
  intro h
  have h' := bitsVal_encodeNat k
  rw [h, bitsVal_nil] at h'
  omega

private theorem shifted (m k : ℕ) (hk : 0 < k) :
    zeros m ++ encodeNat k = encodeNat (2 ^ m * k) := by
  have h := encodeNat_bitsVal (zeros m ++ encodeNat k) (by
    rw [List.getLast?_append_of_ne_nil _ (encode_ne_nil hk)]; exact encodeNat_getLast k)
  rw [bitsVal_append, zero_bits, bitsVal_encodeNat, zero_add] at h
  simpa [zeros] using h.symm

-- Each full target digit is K padded with high zeros. The last one is unpadded.
private def targetBits (K : ℕ) (xs : Bits) : Bits :=
  marks (encodeNat K ++ zeros (width K - (encodeNat K).length)) xs ++ encodeNat K

private theorem target_correct {K : ℕ} (hk : 1 ≤ K) (ps : List Bits) :
    targetBits K (frames ps) = encodeNat (K * ones (2 ^ width K) (ps.length + 1)) := by
  have hsize : (encodeNat K).length ≤ width K := by
    unfold width; have := encodeNat_length_le K; omega
  have hv : bitsVal (targetBits K (frames ps)) = K * ones (2 ^ width K) (ps.length + 1) := by
    induction ps with
    | nil => simp [frames, targetBits, marks, ones, bitsVal_encodeNat]
    | cons p ps ih =>
      unfold targetBits at *
      rw [marks_cons, List.append_assoc, bitsVal_append, ih, bitsVal_append, bitsVal_encodeNat,
        zero_bits, List.length_append, List.length_cons, ones.eq_2 _ (ps.length + 1)]
      simp only [zeros, List.length_replicate, Nat.add_sub_of_le hsize]; ring
  rw [← hv, encodeNat_bitsVal]
  unfold targetBits
  rw [List.getLast?_append_of_ne_nil _ (encode_ne_nil hk)]
  exact encodeNat_getLast K

-- Above the single one in this row's digit comes the input value. For zero we stop
-- at the one, since the generic decoder does not ignore trailing false bits.
private def weightBits (w : ℕ) (b xs : Bits) : Bits :=
  if (normalizeNat b).isEmpty then [true]
  else [true] ++ (zeros (w - 1) ++ (marks (zeros w) xs ++ normalizeNat b))

private theorem weight_correct {w : ℕ} (hw : 0 < w) (b : Bits) (ps : List Bits) :
    weightBits w b (frames ps) = encodeNat (1 + (2 ^ w) ^ (ps.length + 1) * decodeNat b) := by
  rw [weightBits, normalizeNat_eq_encode_decode]
  by_cases h : decodeNat b = 0
  · rw [h, mul_zero, add_zero]; rfl
  have hn := encode_ne_nil (Nat.pos_of_ne_zero h)
  rw [ite_eq_right (by simp [hn]), zero_marks, ← List.append_assoc (zeros _),
    show zeros (w - 1) ++ zeros (w * ps.length) = zeros (w - 1 + w * ps.length) from
      (List.replicate_add ..).symm]
  let m := w - 1 + w * ps.length
  have hv := encodeNat_bitsVal (true :: (zeros m ++ encodeNat (decodeNat b))) (by
    change ((true :: zeros m) ++ encodeNat (decodeNat b)).getLast? ≠ _
    rw [List.getLast?_append_of_ne_nil _ hn]; exact encodeNat_getLast _)
  rw [bitsVal_cons, bitsVal_append, zero_bits, zero_add, bitsVal_encodeNat,
    show (zeros m).length = m from List.length_replicate, ← mul_assoc, ← pow_succ',
    show m + 1 = w * (ps.length + 1) by unfold m; rw [Nat.mul_succ]; omega, pow_mul] at hv
  exact hv.symm

private def emit (K : ℕ) (p b xs : Bits) : Bits :=
  delimit (p ++ encodeNat (2 * K)) ++ delimit (p ++ weightBits (width K) b xs)

private theorem encode_cons (a : ℕ) (as : List ℕ) :
    bitEncode (a :: as) = delimit (encodeNat a) ++ bitEncode as := rfl

private theorem emit_correct {K : ℕ} (hk : 1 ≤ K) (m : ℕ) (b : Bits) (ps : List Bits) :
    emit K (zeros m) b (frames ps) ++
        bitEncode (rows K (2 ^ width K) (2 ^ (m + width K)) (ps.map decodeNat)) =
      bitEncode (rows K (2 ^ width K) (2 ^ m) ((b :: ps).map decodeNat)) := by
  rw [emit, weight_correct (by unfold width; omega), shifted _ _ (by positivity),
    shifted _ _ (by positivity), List.map_cons, rows, encode_cons, encode_cons, List.length_map,
    pow_add 2 m, List.append_assoc]

/-! ### A polynomial-time loop emitting the rows -/

-- Reserve space for the remaining output so that `IsPolyTime.iterate` applies.
-- The argument of the square decreases by one digit's width per input frame.
private def state (w : ℕ) (p xs acc : Bits) : Bits :=
  let r := marks (zeros w) xs
  delimit p ++ (delimit xs ++ (delimit acc ++ zeros (16 * (p ++ r ++ r).length ^ 2)))

private def input (s : Bits) := firstFrame (afterFrame s)

private def output (s : Bits) := firstFrame (afterFrame (afterFrame s))

private def advance (K : ℕ) (s : Bits) : Bits :=
  let p := firstFrame s
  let b := firstFrame (input s)
  let xs := afterFrame (input s)
  state (width K) (p ++ zeros (width K)) xs (output s ++ emit K p b xs)

-- The guard covers arbitrary bit strings, including those without a valid space reserve.
private def step (K : ℕ) (s : Bits) : Bits :=
  if (input s).isEmpty then s
  else if decide ((advance K s).length ≤ s.length) then advance K s else s

private theorem state_length (w : ℕ) (p xs acc : Bits) :
    (state w p xs acc).length = 2 * p.length + 2 * xs.length + 2 * acc.length + 3 +
      16 * (p.length + (marks (zeros w) xs).length + (marks (zeros w) xs).length) ^ 2 := by
  simp only [state, List.length_append, length_delimit, zeros, List.length_replicate]; ring

private theorem fits (K : ℕ) (p b xs acc : Bits) (hm : marks (zeros (width K)) (delimit b ++ xs) =
    zeros (width K) ++ marks (zeros (width K)) xs) :
    (state (width K) (p ++ zeros (width K)) xs (acc ++ emit K p b xs)).length ≤
      (state (width K) p (delimit b ++ xs) acc).length := by
  have hw : 1 ≤ width K := by unfold width; omega
  have hk : (encodeNat (2 * K)).length ≤ width K := by
    have := encodeNat_length_le (2 * K); unfold width; omega
  have hweight : (weightBits (width K) b xs).length ≤
      width K + (marks (zeros (width K)) xs).length + b.length + 1 := by
    have := length_normalizeNat_le b
    unfold weightBits
    split <;> simp only [List.length_append, List.length_cons, List.length_nil,
      show ∀ n, (zeros n).length = n from fun _ => List.length_replicate] <;> omega
  rw [state_length, state_length, hm]
  simp only [List.length_append, length_delimit, emit,
    show ∀ n, (zeros n).length = n from fun _ => List.length_replicate]
  have hsq := Nat.mul_le_mul_right (width K) hw
  have hp := Nat.mul_le_mul_right p.length hw
  have hr := Nat.mul_le_mul_right (marks (zeros (width K)) xs).length hw
  nlinarith

private theorem step_state (K : ℕ) (p b acc : Bits) (ps : List Bits) :
    step K (state (width K) p (frames (b :: ps)) acc) =
      state (width K) (p ++ zeros (width K)) (frames ps) (acc ++ emit K p b (frames ps)) := by
  have hx : frames (b :: ps) = delimit b ++ frames ps := rfl
  have he : (delimit b ++ frames ps).isEmpty = false := by cases b <;> rfl
  have h := fits K p b (frames ps) acc (marks_cons _ _ _)
  have ha : advance K (state (width K) p (frames (b :: ps)) acc) =
      state (width K) (p ++ zeros (width K)) (frames ps) (acc ++ emit K p b (frames ps)) := by
    simp only [advance, input, output, state, hx, firstFrame_delimit, afterFrame_delimit]
  have hi : input (state (width K) p (frames (b :: ps)) acc) = delimit b ++ frames ps := by
    rw [input, state, afterFrame_delimit, firstFrame_delimit, hx]
  rw [← hx] at h
  simp only [step, hi, he, Bool.false_eq_true, ↓reduceIte, ha, h, decide_true]

private theorem run_rows {K : ℕ} (hk : 1 ≤ K) (ps : List Bits) (m : ℕ) (acc : Bits)
    (n : ℕ) (hn : ps.length ≤ n) :
    output ((step K)^[n] (state (width K) (zeros m) (frames ps) acc)) =
      acc ++ bitEncode (rows K (2 ^ width K) (2 ^ m) (ps.map decodeNat)) := by
  induction ps generalizing m acc n with
  | nil =>
    have hs : step K (state (width K) (zeros m) (frames []) acc) =
        state (width K) (zeros m) (frames []) acc := by
      simp only [step, input, state, afterFrame_delimit, firstFrame_delimit,
        show frames [] = [] from rfl, List.isEmpty_nil, ↓reduceIte]
    rw [iterate_fixed hs, output, state, afterFrame_delimit, afterFrame_delimit,
      firstFrame_delimit, List.map_nil, rows]
    exact (List.append_nil acc).symm
  | cons b ps ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [iterate_succ_apply, step_state, show zeros m ++ zeros (width K) = zeros (m + width K)
          from (List.replicate_add ..).symm, ih _ _ n (by simpa using hn), List.append_assoc,
        emit_correct hk]

private def start (K : ℕ) (xs : Bits) : Bits :=
  state (width K) (zeros (width K)) xs []

private def reduce (K : ℕ) (xs : Bits) : Bits :=
  if (undelimitBlocks xs).isSome then
    delimit (targetBits K xs) ++ (delimit (encodeNat 1) ++
      output ((step K)^[(bitEncode (start K xs)).length + 1] (start K xs)))
  else [true]

private theorem reduce_frames {K : ℕ} (hk : 1 ≤ K) (ps : List Bits) :
    reduce K (frames ps) = bitEncode (gadget K (2 ^ width K) (ps.map decodeNat)) := by
  have hn : ps.length ≤ (frames ps).length :=
    blocks_length_le (undelimitBlocks_flatten_delimit ps)
  have hs : ps.length ≤ (bitEncode (start K (frames ps))).length + 1 := by
    rw [length_bitEncode_bits, start, state_length]; omega
  have hf : (undelimitBlocks (frames ps)).isSome = true := by
    simp [frames, undelimitBlocks_flatten_delimit]
  rw [reduce, ite_eq_left hf, target_correct hk, gadget, encode_cons, encode_cons, List.length_map]
  rw [start] at hs ⊢
  rw [run_rows hk _ _ _ _ hs, List.nil_append]

private theorem poly_state (w : ℕ) {p xs acc : Bits → Bits}
    (hp : IsPolyTime p) (hx : IsPolyTime xs) (ha : IsPolyTime acc) :
    IsPolyTime fun s => state w (p s) (xs s) (acc s) := by
  have hr : IsPolyTime fun s => marks (zeros w) (xs s) := hx.comp (polyBlocks ..)
  have hsize : IsPolyTime fun x : Bits => zeros (16 * x.length ^ 2) := by
    convert polySize (Polynomial.C 16 * Polynomial.X ^ 2) using 2 with x
    rw [Polynomial.eval_mul_X_pow, Polynomial.eval_C]
    rfl
  exact polyPack hp (polyPack hx (polyPack ha ((polyAppend (polyAppend hp hr) hr).comp hsize)))

private theorem poly_advance (K : ℕ) : IsPolyTime (advance K) := by
  have hi : IsPolyTime input := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime output := polyAfterFrame.comp hi
  have hx : IsPolyTime fun s => afterFrame (input s) := hi.comp polyAfterFrame
  have hn : IsPolyTime fun s => normalizeNat (firstFrame (input s)) :=
    (hi.comp polyFirstFrame).comp NormalizeMachine.isPolyTime_normalizeNat
  have hm : IsPolyTime fun s => marks (zeros (width K)) (afterFrame (input s)) :=
    hx.comp (polyBlocks [] (fun _ => []) (fun _ => zeros (width K)))
  have hw : IsPolyTime fun s => weightBits (width K) (firstFrame (input s))
      (afterFrame (input s)) :=
    polyIte (hn.comp polyIsEmpty) (polyConst [true])
      (polyAppend (polyConst [true]) (polyAppend (polyConst (zeros (width K - 1)))
        (polyAppend hm hn)))
  have he : IsPolyTime fun s => emit K (firstFrame s) (firstFrame (input s))
      (afterFrame (input s)) :=
    polyPack (polyAppend polyFirstFrame (polyConst (encodeNat (2 * K))))
      ((polyAppend polyFirstFrame hw).comp polyDelimit)
  exact poly_state (width K) (polyAppend polyFirstFrame (polyConst (zeros (width K)))) hx
    (polyAppend ho he)

private theorem poly_reduce (K : ℕ) : IsPolyTime (reduce K) := by
  have hid : IsPolyTime fun s : Bits => s := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  have hi : IsPolyTime input := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime output := polyAfterFrame.comp hi
  have ha := poly_advance K
  have hstep : IsPolyTime (step K) := polyIte (hi.comp polyIsEmpty) hid
    (polyIte ((polyPair hid ha).comp polyLengthLe) ha hid)
  have hit := hstep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · omega
    · split
      · rename_i h; simp only [decide_eq_true_eq] at h; omega
      · omega)
  have hs : IsPolyTime (start K) :=
    poly_state (width K) (polyConst (zeros (width K))) hid (polyConst [])
  have ht : IsPolyTime (targetBits K) := polyAppend (polyBlocks [] (fun _ => [])
    (fun _ => encodeNat K ++ zeros (width K - (encodeNat K).length))) (polyConst (encodeNat K))
  have hloop : IsPolyTime fun xs =>
      output ((step K)^[(bitEncode (start K xs)).length + 1] (start K xs)) := by
    simpa only [comp_def] using (hs.comp hit).comp ho
  unfold reduce
  exact polyIte polyUndelimitBlocksIsSome
    (polyPack ht (polyPack (polyConst (encodeNat 1)) hloop)) (polyConst [true])

private theorem reduce_correct {K : ℕ} (hk : 1 ≤ K) (x : Bits) :
    partitionDec x = weakPartitionBoundedCoefficientsDec K (reduce K x) := by
  classical
  rw [partitionDec, decode_list_nat, weakPartitionBoundedCoefficientsDec]
  cases h : undelimitBlocks x with
  | none =>
    rw [reduce, h]
    rfl
  | some ps =>
    have hx : x = frames ps := blocks_decode_sound h
    have hb : 3 * (K : ℤ) * K + K < (↑(2 ^ width K : ℕ) : ℤ) := by
      exact_mod_cast (show 3 * K * K + K < 2 ^ width K from
        lt_of_le_of_lt (by unfold width; omega) Nat.lt_two_pow_self)
    rw [hx, reduce_frames hk, bitDecode_bitEncode]
    simp only [Option.map_some, gadget_iff hk hb]

/-- **PARTITION reduces to WEAK PARTITION with coefficients bounded by `K` for every fixed
positive integer `K`.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1982), problem [9],
comment; van Emde Boas (1981), Theorem 1. -/
public theorem partitionDec_polyManyOneRed_weakPartitionBoundedCoefficients (K : ℕ)
    (hK : 1 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      (weakPartitionBoundedCoefficientsDec K) :=
  ⟨reduce K, poly_reduce K, reduce_correct hK⟩

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
