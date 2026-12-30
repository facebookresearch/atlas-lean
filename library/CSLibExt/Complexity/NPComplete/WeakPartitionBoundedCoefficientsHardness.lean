/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Algebra.BigOperators.Fin

/-!
# From PARTITION to bounded WEAK PARTITION

Use one low digit for a control equation and one per input occurrence. In a large
power-of-two base there is no carry between these equations. The control equation
`z = K t` restricts `t` to `0, ±1`. The equation `2 K x + y = K t` for each occurrence
then forces either all zeros (when `t = 0`) or a choice `y = ±K`. Above these digits
the weighted sum of the `y` must vanish. Thus nonzero solutions encode partitions.

The bit transformation first makes the encoding of the input list canonical. The gadget is
then an explicit formula in the list, and the closure lemmas for `PolyRaw` compute it in
polynomial time. Its output can be quadratic, even for inputs consisting of zeros.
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

/-! ### The reduction in polynomial time -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (exists_raw polyPow2Nat)

private def width (K : ℕ) := 3 * K * K + 2 * K + 1

-- For `2 ≤ B`, the number with `n` digits, all 1, in base `B` is a quotient.
private theorem ones_eq {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : ones B n = (B ^ n - 1) / (B - 1) := by
  rw [← Nat.geomSum_eq hB]
  induction n with
  | zero => rfl
  | succ n ih => rw [ones, ih, geom_sum_succ, add_comm]

-- The rows without recursion, for every `K`, `B` and `d`. The exponents at position `i` are the
-- lengths of the first `i` entries and of the rest, so they are at most the length of `as` for
-- every natural number `i`, as polynomial time requires.
private theorem rows_eq (K B d : ℕ) (as : List ℕ) : rows K B d as = as.zipIdx.flatMap fun p =>
    [d * B ^ (as.take p.2).length * (2 * K),
      d * B ^ (as.take p.2).length * (1 + B ^ (as.drop p.2).length * p.1)] := by
  induction as generalizing d with
  | nil => rfl
  | cons a as ih =>
    rw [rows, ih, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map]
    simp [pow_succ', mul_assoc]

-- For every `K`, the gadget in base `2 ^ width K` is computed on encodings in polynomial time.
private theorem poly_gadget (K : ℕ) : PolyRaw (gadget K (2 ^ width K)) := by
  have hp : PolyRaw fun l : List ℕ => (2 ^ width K) ^ l.length := by
    simp only [← pow_mul]
    exact exists_raw (polyPow2Nat (PolyRaw.isPolyTime (by fun_prop))
      (Polynomial.C (width K) * Polynomial.X) fun l => by
        simpa using Nat.mul_le_mul_left (width K) (PolyRaw.length_le_encode_list l))
  have hc {α : Type} [BitstringEncoding α] {l : α → List ℕ} (hl : PolyRaw l) :
      PolyRaw fun a => (2 ^ width K) ^ (l a).length := hl.comp hp
  have hB : 2 ≤ 2 ^ width K := Nat.le_self_pow (by simp [width]) 2
  rw [show gadget K (2 ^ width K) = _ from funext fun as => by
    rw [gadget, ones_eq hB, pow_succ, rows_eq]]
  fun_prop (disch := assumption)

/-- **PARTITION reduces to WEAK PARTITION with coefficients bounded by `K` for every fixed
positive integer `K`.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1982), problem [9],
comment; van Emde Boas (1981), Theorem 1. -/
public theorem partitionDec_polyManyOneRed_weakPartitionBoundedCoefficients (K : ℕ)
    (hK : 1 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      (weakPartitionBoundedCoefficientsDec K) := by
  classical
  obtain ⟨C, hC, hCe⟩ := polyCanonical_list polyCanonical_nat
  obtain ⟨F, hF, hFe⟩ := poly_gadget K
  refine ⟨_, polyIte (polyDecodable_list polyDecodable_nat _ polyId) (hC.comp hF)
    (PolyRaw.const [true]).isPolyTime, fun x => ?_⟩
  rw [partitionDec, weakPartitionBoundedCoefficientsDec]
  cases h : bitDecode (α := List ℕ) x with
  | none => rfl
  | some as =>
    have hb : 3 * (K : ℤ) * K + K < (↑(2 ^ width K : ℕ) : ℤ) := by
      exact_mod_cast (show 3 * K * K + K < 2 ^ width K from
        lt_of_le_of_lt (by unfold width; omega) Nat.lt_two_pow_self)
    simp only [Option.isSome_some, ↓reduceIte, Function.comp_apply, hCe x as h, hFe,
      bitDecode_bitEncode, gadget_iff hK hb]

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
