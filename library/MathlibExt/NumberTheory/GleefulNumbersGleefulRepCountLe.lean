/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.GleefulNumbers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SumIntegralComparisons
import MathlibExt.NumberTheory.RemainderSetBoundsPrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# An upper bound for counting gleeful representations

`MetaMathlibExt.gleefulRepCount_le` bounds the number of consecutive prime-power sums at most
`x`, with the exponent of the prime powers at least two and a feasible length of at least six.
The proof counts short chains by their starting primes and long chains by their endpoints.

## Reference

Sara Moore and Jonathan P. Sorenson, *Explicit Bounds and Parallel Algorithms for Counting
Multiply Gleeful Numbers*, INTEGERS 26 (2026), Article A84, Theorem 1.
-/

namespace MetaMathlibExt

open Real
open scoped BigOperators

private lemma prime_index_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma twice_index_add_one_le_prime (i : ℕ) : 2 * i + 1 ≤ Nat.nth Nat.Prime i := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    cases i with
    | zero => simp [Nat.nth_prime_one_eq_three]
    | succ i =>
      have h₁ := prime_index_mono (Nat.lt_succ_self (i + 1))
      have h₂ : ∀ j : ℕ, 0 < j → Odd (Nat.nth Nat.Prime j) := by
        intro j hj
        apply (Nat.prime_nth_prime j).odd_of_ne_two
        have := prime_index_mono hj
        rw [Nat.nth_prime_zero_eq_two] at this
        omega
      obtain ⟨a, ha⟩ := h₂ (i + 1) (by omega)
      obtain ⟨b, hb⟩ := h₂ (i + 1 + 1) (by omega)
      change Nat.nth Nat.Prime (i + 1) < Nat.nth Nat.Prime (i + 1 + 1) at h₁
      change 2 * (i + 1) + 1 ≤ Nat.nth Nat.Prime (i + 1) at ih
      change 2 * (i + 1 + 1) + 1 ≤ Nat.nth Nat.Prime (i + 1 + 1)
      omega

-- The odd integers in the first m positions have average m. Apply Jensen to their powers.
private lemma length_pow_le_sum (k n m : ℕ) :
    (m : ℝ) ^ (k + 1) ≤ ∑ i ∈ Finset.range m, (Nat.nth Nat.Prime (n + i) : ℝ) ^ k := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsum (j : ℕ) : (∑ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) = (j : ℝ) ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := Finset.range m)
    (w := fun _ ↦ (m : ℝ)⁻¹) (p := fun i ↦ 2 * (i : ℝ) + 1)
    (fun _ _ ↦ by positivity) (by simp [hmR.ne'])
    (fun i _ ↦ by exact Set.mem_Ici.mpr (by positivity))
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum] at hj
  rw [show (m : ℝ)⁻¹ * (m : ℝ) ^ 2 = m by field_simp] at hj
  rw [pow_succ', ← le_inv_mul_iff₀ hmR]
  refine hj.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (twice_index_add_one_le_prime i).trans
    (prime_index_mono.monotone (Nat.le_add_left i n))

private lemma start_pow_mul_le_sum (k n m : ℕ) :
    (m : ℝ) * (Nat.nth Nat.Prime n : ℝ) ^ k ≤
      ∑ i ∈ Finset.range m, (Nat.nth Nat.Prime (n + i) : ℝ) ^ k := by
  calc
    _ = ∑ _i ∈ Finset.range m, (Nat.nth Nat.Prime n : ℝ) ^ k := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast prime_index_mono.monotone (Nat.le_add_right n i)) _

private lemma tail_sum_le (k n j m : ℕ) :
    (∑ i ∈ Finset.range m, Nat.nth Nat.Prime (n + j + i) ^ k) ≤
      ∑ i ∈ Finset.range (j + m), Nat.nth Nat.Prime (n + i) ^ k := by
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]
  exact Nat.le_add_left ..

private lemma div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a / log a ≤ b / log b := by
  have h := log_div_self_antitoneOn (exp_one_lt_three.le.trans ha)
    (exp_one_lt_three.le.trans (ha.trans hab)) hab
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := ha₀.trans_le hab
  rw [div_le_div_iff₀ hb₀ ha₀] at h
  exact (div_le_div_iff₀ (log_pos (by linarith)) (log_pos (by linarith))).mpr
    (by simpa [mul_comm] using h)

private lemma start_index_bound {k n m x : ℕ} (hk : 1 < k) (hm : 0 < m)
    (hx : (6 : ℝ) ^ (k + 1) ≤ x)
    (hchain : ∑ i ∈ Finset.range m, Nat.nth Nat.Prime (n + i) ^ k ≤ x) :
    (n : ℝ) + 1 ≤
      (13 / 10 * ((k : ℝ) + 1) * (x : ℝ) ^ (1 / (k : ℝ)) / log x) *
        (m : ℝ) ^ (-(1 / (k : ℝ))) := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hx₁ : (1 : ℝ) < x := (one_lt_pow₀ (by norm_num) (by omega)).trans_le hx
  have hlog := log_pos hx₁
  have hchainR : (∑ i ∈ Finset.range m, (Nat.nth Nat.Prime (n + i) : ℝ) ^ k) ≤ x := by
    exact_mod_cast hchain
  let t := ((x : ℝ) / m) ^ (1 / (k : ℝ))
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have htlog : log t = (log x - log m) / k := by
    dsimp [t]
    rw [log_rpow (by positivity), log_div (by positivity) hm₀.ne']
    ring
  have hlogm := log_le_log (pow_pos hm₀ (k + 1)) ((length_pow_le_sum k n m).trans hchainR)
  rw [log_pow, Nat.cast_add_one] at hlogm
  have htlog_lower : log x / ((k : ℝ) + 1) ≤ log t := by
    have h : log m ≤ log x / ((k : ℝ) + 1) :=
      (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    rw [htlog, le_div_iff₀ hk₀]
    have he : log x / ((k : ℝ) + 1) * k + log x / ((k : ℝ) + 1) = log x := by
      field_simp
    linarith
  have hlog6 := log_le_log (by positivity) hx
  rw [log_pow, Nat.cast_add_one] at hlog6
  have ht6 : 6 ≤ t := (log_le_log_iff (by norm_num) ht₀).mp
    (((le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hlog6)).trans htlog_lower)
  let p := Nat.nth Nat.Prime n
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_nth_prime n).pos
  have hp : (p : ℝ) ≤ t := by
    apply (le_rpow_iff_log_le hp₀ (by positivity)).mpr
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hk₀, mul_comm]
    exact (le_log_iff_exp_le (by positivity)).mpr (by
      rw [← log_pow, exp_log (pow_pos hp₀ _)]
      exact (le_div_iff₀ hm₀).mpr (by
        simpa only [mul_comm] using (start_pow_mul_le_sum k n m).trans hchainR))
  have hfloor : 6 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht₀.le).mpr (by simpa using ht6)
  have hfloorR : (3 : ℝ) ≤ (⌊t⌋₊ : ℕ) := by exact_mod_cast (show 3 ≤ ⌊t⌋₊ by omega)
  have hcount : n + 1 ≤ Nat.primeCounting ⌊t⌋₊ := by
    rw [← Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n]
    exact Nat.monotone_primeCounting ((Nat.le_floor_iff ht₀.le).mpr hp)
  calc
    (n : ℝ) + 1 ≤ Nat.primeCounting ⌊t⌋₊ := by exact_mod_cast hcount
    _ ≤ 13 / 10 * (⌊t⌋₊ : ℕ) / log (⌊t⌋₊ : ℕ) :=
      primeCounting_le_thirteen_tenths (by omega)
    _ ≤ 13 / 10 * t / log t := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
        (div_log_mono hfloorR (Nat.floor_le ht₀.le)) (by norm_num : (0 : ℝ) ≤ 13 / 10)
    _ ≤ 13 / 10 * t / (log x / ((k : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) htlog_lower
    _ = _ := by
      dsimp only [t]
      rw [div_rpow (by positivity) hm₀.le, rpow_neg hm₀.le, div_div_eq_mul_div]
      ring

private lemma sum_negative_powers {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), ((j : ℝ) + 1) ^ (-b)) ≤
      ((d : ℝ) + 1) ^ (1 - b) / (1 - b) - b / (1 - b) := by
  have hmono : AntitoneOn (fun t : ℝ ↦ t ^ (-b)) (Set.Icc 1 (1 + (d : ℝ))) := by
    intro a ha c hc hac
    exact (rpow_le_rpow_iff_of_neg (by linarith [hc.1]) (by linarith [ha.1])
      (by linarith)).mpr hac
  have h := hmono.sum_le_integral
  rw [integral_rpow (Or.inl (by linarith)), one_rpow,
    show -b + 1 = 1 - b by ring] at h
  have h' : (∑ j ∈ Finset.range d, ((j : ℝ) + 1 + 1) ^ (-b)) ≤
      (((d : ℝ) + 1) ^ (1 - b) - 1) / (1 - b) := by
    convert h using 1
    · apply Finset.sum_congr rfl
      intro j _
      push_cast
      congr 1
      ring
    · rw [add_comm (d : ℝ)]
  rw [Finset.sum_range_succ']
  rw [sub_div] at h'
  simp only [Nat.cast_succ, Nat.cast_zero, zero_add, one_rpow] at ⊢
  have he : 1 / (1 - b) - b / (1 - b) = 1 := by
    rw [← sub_div, div_self (by linarith)]
  linarith only [h', he]

private lemma sum_range_sub_real (r : ℕ) :
    (∑ j ∈ Finset.range r, ((r - j : ℕ) : ℝ)) = (r : ℝ) * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, Nat.cast_succ]
    ring

-- With a split after length d, remove the first j terms from a chain of length d+1+j.
-- The shifted start belongs to the same prefix of possible starts for every j.
private lemma count_split {k x : ℕ} {α b : ℝ} (hα : 0 < α)
    (hstart : ∀ n m : ℕ, 0 < m →
      (∑ i ∈ Finset.range m, Nat.nth Nat.Prime (n + i) ^ k ≤ x) →
      (n : ℝ) + 1 ≤ α * (m : ℝ) ^ (-b)) (d : ℕ) :
    ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ k ≤ x}.ncard : ℝ) ≤
      α * (∑ j ∈ Finset.range d, ((j : ℝ) + 1) ^ (-b)) +
        (⌊α * ((d : ℝ) + 1) ^ (-b)⌋₊ : ℕ) * ((⌊α * ((d : ℝ) + 1) ^ (-b)⌋₊ : ℕ) + 1) / 2 := by
  let r : ℕ := ⌊α * ((d : ℝ) + 1) ^ (-b)⌋₊
  let short := (Finset.range d).biUnion fun j ↦
    (Finset.range ⌊α * ((j : ℝ) + 1) ^ (-b)⌋₊).image (fun n ↦ (n, j + 1))
  let long := (Finset.range r).biUnion fun j ↦
    (Finset.range (r - j)).image (fun n ↦ (n, d + 1 + j))
  have hsubset : {q : ℕ × ℕ | 0 < q.2 ∧
      ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ k ≤ x} ⊆
      (↑(short ∪ long) : Set (ℕ × ℕ)) := by
    rintro ⟨n, m⟩ ⟨hm, hc⟩
    simp only [Finset.mem_coe, Finset.mem_union, short, long, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image]
    by_cases hd : m ≤ d
    · left
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      refine ⟨j, by omega, n, ?_, rfl⟩
      exact Nat.lt_of_succ_le ((Nat.le_floor_iff (by positivity)).mpr (by
        push_cast
        simpa only [Nat.cast_add, Nat.cast_one] using hstart n (j + 1) (by omega) hc))
    · right
      let j := m - (d + 1)
      have hj : m = j + (d + 1) := by dsimp [j]; omega
      have ht := tail_sum_le k n j (d + 1)
      rw [← hj] at ht
      have hn := hstart (n + j) (d + 1) (by omega) (ht.trans hc)
      have hnr : n + j + 1 ≤ r := (Nat.le_floor_iff (by positivity)).mpr (by
        push_cast
        simpa only [Nat.cast_add, Nat.cast_one] using hn)
      exact ⟨j, by omega, n, by omega, by simp only [Prod.mk.injEq, true_and]; omega⟩
  have hcard : (↑((short ∪ long).card) : ℝ) ≤ (short.card : ℝ) + long.card := by
    exact_mod_cast Finset.card_union_le (s := short) (t := long)
  have hshort : (short.card : ℝ) ≤ α * (∑ j ∈ Finset.range d, ((j : ℝ) + 1) ^ (-b)) := by
    rw [Finset.mul_sum]
    refine (show (short.card : ℝ) ≤
      ∑ j ∈ Finset.range d, ((⌊α * ((j : ℝ) + 1) ^ (-b)⌋₊ : ℕ) : ℝ) from ?_).trans ?_
    · have h : short.card ≤ ∑ j ∈ Finset.range d, ⌊α * ((j : ℝ) + 1) ^ (-b)⌋₊ := by
        dsimp only [short]
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦
          Finset.card_image_le.trans_eq (Finset.card_range _))
      exact_mod_cast h
    · exact Finset.sum_le_sum fun j _ ↦ Nat.floor_le (by positivity : 0 ≤ α * ((j : ℝ) + 1) ^ (-b))
  have hlong : (long.card : ℝ) ≤ (r : ℝ) * (r + 1) / 2 := by
    rw [← sum_range_sub_real]
    exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦
      Finset.card_image_le.trans_eq (Finset.card_range _))
  refine le_trans ?_ (hcard.trans (add_le_add hshort hlong))
  exact_mod_cast (Set.ncard_le_ncard hsubset (short ∪ long).finite_toSet).trans_eq
    (Set.ncard_coe_finset _)

-- Balance the sum of short-chain bounds against the triangular bound for long chains.
private lemma count_optimized {k x : ℕ} (hk : 1 < k) {α : ℝ} (hα : 4 ≤ α)
    (hstart : ∀ n m : ℕ, 0 < m →
      (∑ i ∈ Finset.range m, Nat.nth Nat.Prime (n + i) ^ k ≤ x) →
      (n : ℝ) + 1 ≤ α * (m : ℝ) ^ (-(1 / (k : ℝ)))) :
    ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ k ≤ x}.ncard : ℝ) ≤
      ((k : ℝ) ^ 2 / ((k : ℝ) - 1) + 5 / 8 * (k : ℝ) ^ 2) *
        (α / (k : ℝ)) ^ (2 * (k : ℝ) / ((k : ℝ) + 1)) := by
  let κ : ℝ := k
  let b : ℝ := 1 / κ
  let t : ℝ := (α / κ) ^ (κ / (κ + 1))
  let q := κ * t
  have hk₁ : 1 < κ := by dsimp [κ]; exact_mod_cast hk
  have hk₀ : 0 < κ := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b < 1 := (div_lt_one hk₀).mpr hk₁
  have hα₀ : 0 < α := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hq : 0 < q := mul_pos hk₀ ht
  have hbal : α = q * t ^ b := by
    have h : t ^ (1 + b) = α / κ := by
      dsimp only [t, b]
      rw [← rpow_mul (by positivity), show κ / (κ + 1) * (1 + 1 / κ) = 1 by
        field_simp, rpow_one]
    dsimp only [q]
    rw [mul_assoc, mul_comm t, ← rpow_add_one ht.ne' b, add_comm b 1, h]
    field_simp
  have hshort_scale : α * (t ^ (1 - b) / (1 - b)) = κ ^ 2 / (κ - 1) * t ^ 2 := by
    rw [hbal, ← mul_div_assoc, mul_assoc q, ← rpow_add ht,
      show b + (1 - b) = 1 by ring, rpow_one]
    dsimp only [q, b]
    field_simp
  let d := ⌊t⌋₊
  let r : ℕ := ⌊α * ((d : ℝ) + 1) ^ (-b)⌋₊
  have hr : (r : ℝ) ≤ q := calc
    (r : ℝ) ≤ α * ((d : ℝ) + 1) ^ (-b) := Nat.floor_le (by positivity)
    _ ≤ α * t ^ (-b) := by
      apply mul_le_mul_of_nonneg_left _ hα₀.le
      exact (rpow_le_rpow_iff_of_neg (by positivity) ht (by linarith)).mpr
        (Nat.lt_floor_add_one t).le
    _ = q := by
      rw [hbal, mul_assoc, ← rpow_add ht, add_neg_cancel, rpow_zero, mul_one]
  have hcount := count_split hα₀ hstart d
  change _ ≤ α * (∑ j ∈ Finset.range d, ((j : ℝ) + 1) ^ (-b)) +
    (r : ℝ) * (r + 1) / 2 at hcount
  have htri : (r : ℝ) * (r + 1) / 2 ≤ q * (q + 1) / 2 := by gcongr
  have hbound : α * (∑ j ∈ Finset.range d, ((j : ℝ) + 1) ^ (-b)) +
      (r : ℝ) * (r + 1) / 2 ≤ κ ^ 2 / (κ - 1) * t ^ 2 + 5 / 8 * q ^ 2 := by
    rcases d.eq_zero_or_pos with hd | hd
    · have hrα : (r : ℝ) ≤ α := by
        simpa [r, hd] using
          (Nat.floor_le (show 0 ≤ α * ((d : ℝ) + 1) ^ (-b) by positivity))
      have hαq : α ≤ q := by
        rw [hbal]
        simpa using mul_le_mul_of_nonneg_left
          (rpow_le_one ht.le (by simpa [d, hd] using (Nat.lt_floor_add_one t).le) hb.le) hq.le
      have htriα : (r : ℝ) * (r + 1) / 2 ≤ α * (α + 1) / 2 := by gcongr
      have := mul_le_mul_of_nonneg_left (show α + 1 ≤ 5 / 4 * α by linarith) hα₀.le
      have hsq := pow_le_pow_left₀ hα₀.le hαq 2
      simp only [hd, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
      nlinarith only [htriα, this, hsq, show 0 ≤ κ ^ 2 / (κ - 1) * t ^ 2 by positivity]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have hdt : ((d : ℕ) : ℝ) ≤ t := Nat.floor_le ht.le
      have ht₁ : 1 ≤ t := le_trans (by exact_mod_cast hd) hdt
      have hsum : α * (∑ j ∈ Finset.range d, ((j : ℝ) + 1) ^ (-b)) ≤
          κ ^ 2 / (κ - 1) * t ^ 2 - α / (κ - 1) := calc
        _ ≤ α * ((d : ℝ) ^ (1 - b) / (1 - b) - b / (1 - b)) := by
          refine mul_le_mul_of_nonneg_left ?_ hα₀.le
          simpa [hj, Nat.cast_add, Nat.cast_one] using sum_negative_powers hb hb₁ j
        _ ≤ α * (t ^ (1 - b) / (1 - b) - b / (1 - b)) := by
          gcongr
        _ = _ := by
          rw [mul_sub, hshort_scale]
          congr 1
          dsimp only [b]
          field_simp
      by_cases hq₄ : 4 ≤ q
      · have htri' := mul_le_mul_of_nonneg_left (show q + 1 ≤ 5 / 4 * q by linarith) hq.le
        nlinarith only [hsum, htri, htri', show 0 ≤ α / (κ - 1) by positivity]
      · have hkq : κ ≤ q := by simpa [q] using mul_le_mul_of_nonneg_left ht₁ hk₀.le
        have hk₄ : k < 4 := by exact_mod_cast (show (k : ℝ) < 4 by linarith only [hkq, hq₄])
        have hk₃ : κ ≤ 3 := by dsimp [κ]; exact_mod_cast (show k ≤ 3 by omega)
        have hqα : q ≤ α := by
          rw [hbal]
          simpa using mul_le_mul_of_nonneg_left (one_le_rpow ht₁ hb.le) hq.le
        have hmul := mul_le_mul_of_nonneg_left (show κ - 1 ≤ 2 by linarith) hq.le
        have hsave : q / 2 ≤ α / (κ - 1) :=
          (le_div_iff₀ (by linarith)).mpr (by linarith only [hqα, hmul])
        nlinarith only [hsum, htri, hsave, sq_nonneg q]
  apply hcount.trans (hbound.trans_eq ?_)
  dsimp only [q, t]
  rw [mul_pow, ← rpow_mul_natCast (by positivity)]
  push_cast
  rw [show κ / (κ + 1) * 2 = 2 * κ / (κ + 1) by ring]
  ring

private def coefficient (u : ℚ) : ℚ := (1 + 5 / 8 * (u - 1)) / (u + 1)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
-- The kernel evaluates the rational inequalities after clearing the exponents.
private lemma coefficient_small (k : ℕ) (hk : 1 < k) (hk' : k < 32) :
    coefficient k ^ (k * (k + 1)) * ((k : ℚ) + 1) ^ (k + 1) *
        (13 / 10 : ℚ) ^ (2 * k * k) * (((k : ℚ) + 1) / k) ^ (k * (k - 1)) ≤
      (125506 / 100000 : ℚ) ^ (k * (k + 1)) * 4 ^ (k - 1) := by
  have h : ∀ i : Fin 32, 1 < i.val →
      coefficient i.val ^ (i.val * (i.val + 1)) *
        ((i.val : ℚ) + 1) ^ (i.val + 1) * (13 / 10 : ℚ) ^ (2 * i.val * i.val) *
        (((i.val : ℚ) + 1) / i.val) ^ (i.val * (i.val - 1)) ≤
      (125506 / 100000 : ℚ) ^ (i.val * (i.val + 1)) * 4 ^ (i.val - 1) := by
    decide +kernel
  exact h ⟨k, hk'⟩ hk

-- Clear the exponents for small k. For large k, bound each factor separately.
private lemma normalized_coefficient_le (k : ℕ) (hk : 1 < k) :
    let κ : ℝ := k
    (1 + 5 / 8 * (κ - 1)) / (κ + 1) * (κ + 1) ^ (1 / κ) *
      (13 / 10 : ℝ) ^ (2 * κ / (κ + 1)) * ((κ + 1) / κ) ^ ((κ - 1) / (κ + 1)) ≤
        1.25506 * (4 : ℝ) ^ ((κ - 1) / (κ * (κ + 1))) := by
  intro κ
  have hk₁ : 1 < κ := by dsimp [κ]; exact_mod_cast hk
  have hk₀ : 0 < κ := by linarith
  have hk' : 0 < κ + 1 := by positivity
  by_cases hs : k < 32
  · have hn : 0 < k * (k + 1) := by positivity
    apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
    simp only [mul_pow, ← rpow_mul_natCast (by positivity : 0 ≤ κ + 1),
      ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 13 / 10),
      ← rpow_mul_natCast (by positivity : 0 ≤ (κ + 1) / κ),
      ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
    have hc : (↑(k * (k + 1)) : ℝ) = κ * (κ + 1) := by simp [κ]
    rw [hc, show 1 / κ * (κ * (κ + 1)) = κ + 1 by field_simp,
      show 2 * κ / (κ + 1) * (κ * (κ + 1)) = 2 * κ * κ by field_simp,
      show (κ - 1) / (κ + 1) * (κ * (κ + 1)) = κ * (κ - 1) by field_simp,
      show (κ - 1) / (κ * (κ + 1)) * (κ * (κ + 1)) = κ - 1 by field_simp]
    rw [← show (↑(k + 1) : ℝ) = κ + 1 by simp [κ],
      ← show (↑(2 * k * k) : ℝ) = 2 * κ * κ by simp [κ],
      ← show (↑(k * (k - 1)) : ℝ) = κ * (κ - 1) by
        simp [κ, Nat.cast_sub (by omega : 1 ≤ k)],
      ← show (↑(k - 1) : ℝ) = κ - 1 by simp [κ, Nat.cast_sub (by omega : 1 ≤ k)]]
    simp only [rpow_natCast]
    have h := Rat.cast_mono (K := ℝ) (coefficient_small k hk hs)
    simp only [coefficient, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] at h
    simpa only [κ, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ k),
      show (1.25506 : ℝ) = 125506 / 100000 by norm_num] using h
  · have h32 : (32 : ℝ) ≤ κ := by dsimp [κ]; exact_mod_cast (show 32 ≤ k by omega)
    have hpow (j : ℕ) : (j + 32 + 1 : ℕ) ≤ (9 / 8 : ℝ) ^ (j + 32) := by
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [show j + 1 + 32 = (j + 32) + 1 by omega, pow_succ]
        push_cast at ih ⊢
        nlinarith only [ih, Nat.cast_nonneg (α := ℝ) j]
    have hroot : (κ + 1) ^ (1 / κ) ≤ 9 / 8 := by
      have hbase : κ + 1 ≤ (9 / 8 : ℝ) ^ k := by
        simpa [κ, Nat.sub_add_cancel (show 32 ≤ k by omega)] using hpow (k - 32)
      have h := rpow_le_rpow (by positivity) hbase (show 0 ≤ 1 / κ by positivity)
      rw [← rpow_natCast_mul (by norm_num), show (k : ℝ) * (1 / κ) = 1 by
        change κ * (1 / κ) = 1
        field_simp, rpow_one] at h
      exact h
    have hratio : (κ + 1) / κ ≤ 33 / 32 := (div_le_iff₀ hk₀).mpr (by linarith)
    have hratio₁ : 1 ≤ (κ + 1) / κ := (one_le_div hk₀).mpr (by linarith)
    have hbase : (1 + 5 / 8 * (κ - 1)) / (κ + 1) ≤ 5 / 8 :=
      (div_le_iff₀ hk').mpr (by linarith)
    have hK : (13 / 10 : ℝ) ^ (2 * κ / (κ + 1)) ≤ (13 / 10 : ℝ) ^ (2 : ℕ) := by
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      exact (div_le_iff₀ hk').mpr (by norm_num)
    have hR : ((κ + 1) / κ) ^ ((κ - 1) / (κ + 1)) ≤ 33 / 32 := by
      have h := rpow_le_rpow_of_exponent_le hratio₁
        ((div_le_iff₀ hk').mpr (by linarith) : (κ - 1) / (κ + 1) ≤ 1)
      exact (h.trans_eq (rpow_one _)).trans hratio
    calc
      _ ≤ (5 / 8 : ℝ) * (9 / 8) * (13 / 10) ^ (2 : ℕ) * (33 / 32) := by gcongr
      _ ≤ 1.25506 * 1 := by norm_num
      _ ≤ _ := by gcongr; exact one_le_rpow (by norm_num) (by positivity)

private lemma upper_bound_coefficient (k : ℕ) (hk : 1 < k) {x : ℝ} (hx : 1 < x) :
    let κ : ℝ := k
    let α := 13 / 10 * (κ + 1) * x ^ (1 / κ) / log x
    (κ ^ 2 / (κ - 1) + 5 / 8 * κ ^ 2) * (α / κ) ^ (2 * κ / (κ + 1)) ≤
      κ ^ 2 / (κ - 1) * (κ + 1) ^ ((κ - 1) / κ) *
        (x ^ (2 / (κ + 1)) / log x ^ (2 * κ / (κ + 1))) *
        (1.25506 * (4 : ℝ) ^ ((κ - 1) / (κ * (κ + 1))) * ((κ + 1) / κ)) := by
  intro κ α
  have hk₁ : 1 < κ := by dsimp [κ]; exact_mod_cast hk
  have hk₀ : 0 < κ := by linarith
  have hlog := log_pos hx
  let X := x ^ (2 / (κ + 1)) / log x ^ (2 * κ / (κ + 1))
  let r := 2 * κ / (κ + 1)
  let s := (κ - 1) / (κ + 1)
  let a := (κ - 1) / κ
  let e := (κ - 1) / (κ * (κ + 1))
  let R := (κ + 1) / κ
  have hR : 0 < R := by dsimp [R]; positivity
  let D := (1 + 5 / 8 * (κ - 1)) / (κ + 1)
  have hD := normalized_coefficient_le k hk
  change D * (κ + 1) ^ (1 / κ) * (13 / 10 : ℝ) ^ r * R ^ s ≤ 1.25506 * 4 ^ e at hD
  have hscale : (α / κ) ^ r = (13 / 10 : ℝ) ^ r * R ^ r * X := by
    rw [show α / κ = (13 / 10) * R * (x ^ (1 / κ) / log x) by dsimp [α, R]; ring]
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by norm_num) hR.le,
      div_rpow (by positivity) hlog.le, ← rpow_mul (by positivity)]
    dsimp only [X, r]
    rw [show 1 / κ * (2 * κ / (κ + 1)) = 2 / (κ + 1) by field_simp]
  have hsr : R ^ r = R ^ s * R := by
    rw [← rpow_add_one hR.ne', show s + 1 = r by dsimp [s, r]; field_simp; ring]
  have ha : (κ + 1) ^ (1 / κ) * (κ + 1) ^ a = κ + 1 := by
    rw [← rpow_add (by positivity), show 1 / κ + a = 1 by dsimp [a]; field_simp; ring,
      rpow_one]
  change _ ≤ κ ^ 2 / (κ - 1) * (κ + 1) ^ a * X * (1.25506 * 4 ^ e * R)
  calc
    _ = κ ^ 2 / (κ - 1) * (κ + 1) ^ a * X *
        ((D * (κ + 1) ^ (1 / κ) * (13 / 10 : ℝ) ^ r * R ^ s) * R) := by
      rw [hscale, hsr]
      calc
        _ = κ ^ 2 / (κ - 1) * X *
            (D * ((κ + 1) ^ (1 / κ) * (κ + 1) ^ a) * (13 / 10 : ℝ) ^ r * R ^ s * R) := by
          rw [ha]
          dsimp only [D]
          field_simp
        _ = _ := by ring
    _ ≤ _ := by gcongr

@[expose] public section

/-- **Upper bound for the number of gleeful representations.** Let $p_1 = 2, p_2 = 3, \dots$ be
the primes in increasing order, and for natural numbers $k$ and $x$ let $s_k(x)$ be the number
of pairs $(n, m)$ of natural numbers with $m \ge 1$ and $p_{n+1}^k + \cdots + p_{n+m}^k \le x$.
Let $k > 1$, $M_0 \ge 6$ and $x$ be natural numbers with $p_1^k + \cdots + p_{M_0}^k \le x$. Put
$y = M_0$, let $\log$ be the natural logarithm, and set
$$A = \frac{\log(y/2)}{\log y},$$
$$B = \frac{\log(y+1)}{\log y} + \frac{\log\log((y+1)^2)}{\log y} \cdot \frac{k}{k+1},$$
$$C = \Big(\frac{y}{y-1}\Big)^{1/(k+1)} B^{k/(k+1)}, \qquad E = 1 + \frac{1}{(k+1)A - 1},$$
$$F = \Big(\frac{y+1}{y}\Big)^{(k-1)/k} 4^{(k-1)/(k(k+1))} C^{(k-1)/k} E,$$
$U = 1.25506\,F$ and $c_k = \frac{k^2}{k-1} (k+1)^{(k-1)/k}$. Then
$$s_k(x) \le c_k \cdot \frac{x^{2/(k+1)}}{(\log x)^{2k/(k+1)}} \cdot U.$$

The paper prints the exponent of $\log x$ as $k/(k+1)$; its proof ends with $2k/(k+1)$, which
is stated here and implies the printed bound because $\log x \ge 1$.

Source: Sara Moore and Jonathan P. Sorenson, *Explicit Bounds and Parallel
Algorithms for Counting Multiply Gleeful Numbers*, INTEGERS 26 (2026), Article A84,
Theorem 1 and its proof (`integers-2026-A84-thm-1`), with `c_k, A, B, C, E, F, U`
from Section 2. -/
public theorem gleefulRepCount_le (k M₀ x : ℕ) (hk : 1 < k) (hM₀ : 6 ≤ M₀)
    (hx : ∑ i ∈ Finset.range M₀, Nat.nth Nat.Prime i ^ k ≤ x) :
    let y : ℝ := M₀
    let κ : ℝ := k
    let A := Real.log (y / 2) / Real.log y
    let B := Real.log (y + 1) / Real.log y +
      Real.log (Real.log ((y + 1) ^ 2)) / Real.log y * (κ / (κ + 1))
    let C := (y / (y - 1)) ^ (1 / (κ + 1)) * B ^ (κ / (κ + 1))
    let E := 1 + 1 / ((κ + 1) * A - 1)
    let F := ((y + 1) / y) ^ ((κ - 1) / κ) * (4 : ℝ) ^ ((κ - 1) / (κ * (κ + 1))) *
      C ^ ((κ - 1) / κ) * E
    let U := 1.25506 * F
    let c := κ ^ 2 / (κ - 1) * (κ + 1) ^ ((κ - 1) / κ)
    ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ k ≤ x}.ncard : ℝ) ≤
      c * ((x : ℝ) ^ (2 / (κ + 1)) / Real.log x ^ (2 * κ / (κ + 1))) * U
 := by
  intro y κ A B C E F U c
  have hk₁ : 1 < κ := by dsimp [κ]; exact_mod_cast hk
  have hk₀ : 0 < κ := by linarith
  have hy : 6 ≤ y := by dsimp [y]; exact_mod_cast hM₀
  have hy₀ : 0 < y := by linarith
  have hly := log_pos (show 1 < y by linarith)
  have hsum : (∑ i ∈ Finset.range M₀, (Nat.nth Nat.Prime (0 + i) : ℝ) ^ k) ≤ x := by
    exact_mod_cast (by simpa using hx :
      ∑ i ∈ Finset.range M₀, Nat.nth Nat.Prime (0 + i) ^ k ≤ x)
  have hx6 : (6 : ℝ) ^ (k + 1) ≤ x :=
    (pow_le_pow_left₀ (by norm_num) hy _).trans ((length_pow_le_sum k 0 M₀).trans hsum)
  have hx₁ : (1 : ℝ) < x := (one_lt_pow₀ (by norm_num) (by omega)).trans_le hx6
  have hlx := log_pos hx₁
  let α := 13 / 10 * (κ + 1) * (x : ℝ) ^ (1 / κ) / log x
  have hα : 4 ≤ α := by
    let z := (x : ℝ) ^ (1 / κ)
    have hz : 0 < z := by dsimp [z]; positivity
    have hlogz : log z = log x / κ := by
      dsimp [z]
      rw [log_rpow (by positivity)]
      ring
    have hlog6 := log_le_log (by positivity) hx6
    rw [log_pow, Nat.cast_add_one] at hlog6
    have hz6 : 6 ≤ z := (log_le_log_iff (by norm_num) hz).mp (by
      rw [hlogz, le_div_iff₀ hk₀]
      nlinarith only [hlog6, log_pos (by norm_num : (1 : ℝ) < 6)])
    have hmono := div_log_mono (by norm_num : (3 : ℝ) ≤ 6) hz6
    have h6 : log 6 ≤ 19 / 10 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
      linarith [log_two_lt_d9, log_three_lt_d9]
    have hαeq : α = 13 / 10 * ((κ + 1) / κ) * (z / log z) := by
      change 13 / 10 * (κ + 1) * z / log x = _
      rw [hlogz]
      field_simp
    have hratio : 1 ≤ (κ + 1) / κ := (one_le_div hk₀).mpr (by linarith)
    calc
      4 ≤ (13 / 10 : ℝ) * (6 / log 6) := by
        rw [← mul_div_assoc, le_div_iff₀ (log_pos (by norm_num))]
        linarith
      _ ≤ 13 / 10 * ((κ + 1) / κ) * (z / log z) := by
        have hbase : 0 ≤ 6 / log 6 := by positivity
        nlinarith only [mul_le_mul hratio hmono hbase (by positivity : 0 ≤ (κ + 1) / κ)]
      _ = α := hαeq.symm
  have hA₁ : A ≤ 1 := (div_le_one hly).mpr (log_le_log (by positivity) (by linarith))
  have hA₂ : 1 / 2 ≤ A := by
    apply (le_div_iff₀ hly).mpr
    have h := log_le_log hy₀ (show y ≤ (y / 2) ^ (2 : ℕ) by nlinarith [sq_nonneg (y - 3)])
    rw [log_pow] at h
    norm_num at h
    linarith
  have hdenom : 0 < (κ + 1) * A - 1 := by
    nlinarith only [hk₁, mul_le_mul_of_nonneg_left hA₂ (by positivity : 0 ≤ κ + 1)]
  have hE : (κ + 1) / κ ≤ E := by
    calc
      _ = 1 + 1 / κ := by rw [add_div, div_self hk₀.ne']
      _ ≤ E := by
        dsimp only [E]
        gcongr
        nlinarith only [mul_le_mul_of_nonneg_left hA₁ (by positivity : 0 ≤ κ + 1)]
  have hB : 1 ≤ B := by
    have h₁ : 1 ≤ log (y + 1) / log y :=
      (one_le_div hly).mpr (log_le_log hy₀ (by linarith))
    have h₂ : 0 ≤ log (log ((y + 1) ^ (2 : ℕ))) := by
      apply log_nonneg
      rw [log_pow]
      have h := log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ y + 1 by linarith)
      norm_num
      linarith [log_two_gt_d9]
    dsimp only [B]
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  have hC : 1 ≤ C := by
    dsimp only [C]
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_rpow ((one_le_div (by linarith)).mpr (by linarith)) (by positivity)
    · exact one_le_rpow hB (by positivity)
  have hF : (4 : ℝ) ^ ((κ - 1) / (κ * (κ + 1))) * ((κ + 1) / κ) ≤ F := by
    have h₁ : 1 ≤ ((y + 1) / y) ^ ((κ - 1) / κ) :=
      one_le_rpow ((one_le_div hy₀).mpr (by linarith)) (by positivity)
    have h₂ : 1 ≤ C ^ ((κ - 1) / κ) := one_le_rpow hC (by positivity)
    dsimp only [F]
    calc
      _ = 1 * (4 : ℝ) ^ ((κ - 1) / (κ * (κ + 1))) * 1 * ((κ + 1) / κ) := by ring
      _ ≤ _ := by gcongr
  refine (count_optimized hk hα (fun n m hm hc ↦ start_index_bound hk hm hx6 hc)).trans ?_
  refine (upper_bound_coefficient k hk hx₁).trans ?_
  dsimp only [c, U]
  rw [mul_assoc (1.25506 : ℝ)]
  gcongr

end

end MetaMathlibExt
