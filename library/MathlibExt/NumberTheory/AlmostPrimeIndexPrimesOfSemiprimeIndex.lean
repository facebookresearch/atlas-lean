/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlmostPrimeIndex
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.NumberTheory.PrimeCounting.TwoTermPrimeCount
import MathlibExt.NumberTheory.PrimeCounting.TwoTermSemiprimeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Primes of semiprime index

One-based enumeration identifies the count with the semiprime count at the prime count.
We expand both logarithms of the latter argument, retaining the cancellation of the two
terms of size `log T / T` in the inner factor, where `T = log x`.
-/

namespace MetaMathlibExt

open Filter Asymptotics Real

namespace SemiprimeIndex

private lemma count {x : ℝ} (hx : 0 ≤ x) :
    Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x} =
      almostPrimeCounting 2 (Nat.primeCounting ⌊x⌋₊) := by
  let S := (Finset.Ioc 0 (Nat.primeCounting ⌊x⌋₊)).filter (Nat.IsAlmostPrime 2)
  let p (i : ℕ) := Nat.nth Nat.Prime (i - 1)
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hi (i : ℕ) (hi : 0 < i) : (p i : ℝ) ≤ x ↔ i ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.le_floor_iff hx]
    change Nat.nth Nat.Prime (i - 1) ≤ ⌊x⌋₊ ↔ i ≤ Nat.count Nat.Prime (⌊x⌋₊ + 1)
    rw [← not_iff_not, not_le, not_le, ← Nat.succ_le_iff,
      ← Nat.count_le_iff_le_nth hinf, Nat.succ_eq_add_one]
    omega
  have hset : {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x} = p '' (S : Set ℕ) := by
    have he : Nat.IsAlmostPrime 1 = Nat.Prime := funext fun _ => propext Nat.isAlmostPrime_one_iff
    ext n
    simp only [Set.mem_ofPred_eq, mem_almostPrimeIndexSet_cons, almostPrimeIndexSet_nil, he,
      Set.mem_image, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨i, h, hp, rfl⟩, hle⟩
      exact ⟨i, ⟨⟨hp, (hi i hp).mp hle⟩, h⟩, rfl⟩
    · rintro ⟨i, ⟨⟨hp, hle⟩, h⟩, rfl⟩
      exact ⟨⟨i, h, hp, rfl⟩, (hi i hp).mpr hle⟩
  have inj : Set.InjOn p (S : Set ℕ) := by
    intro i hi j hj hij
    have h := (Nat.nth_strictMono hinf).injective hij
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).1
    omega
  rw [hset, inj.ncard_image, Set.ncard_coe_finset, almostPrimeCounting_eq_card_filter]

private lemma taylor {u : ℝ} (hu : |u - 1| ≤ 1 / 2) :
    0 < u ∧ u⁻¹ ≤ 2 ∧ |u⁻¹ - 1| ≤ 2 * |u - 1| ∧ |log u| ≤ 2 * |u - 1| ∧
      |u⁻¹ - (1 - (u - 1))| ≤ 2 * |u - 1| ^ 2 ∧
      |log u - (u - 1)| ≤ 2 * |u - 1| ^ 2 := by
  have hp : 0 < u := by linarith [abs_le.mp hu]
  have hi : u⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hp]; linarith [abs_le.mp hu]
  have h1 : |u⁻¹ - 1| ≤ 2 * |u - 1| := by
    rw [show u⁻¹ - 1 = -(u⁻¹ * (u - 1)) by field_simp; ring, abs_neg, abs_mul,
      abs_of_pos (inv_pos.mpr hp)]
    gcongr
  have h2 : |u⁻¹ - (1 - (u - 1))| ≤ 2 * |u - 1| ^ 2 := by
    rw [show u⁻¹ - (1 - (u - 1)) = u⁻¹ * (u - 1) ^ 2 by field_simp; ring, abs_mul,
      abs_of_pos (inv_pos.mpr hp), abs_pow]
    gcongr
  have ha := log_le_sub_one_of_pos hp
  have hb := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hb
  refine ⟨hp, hi, h1, ?_, h2, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp h1, le_abs_self (u - 1), abs_nonneg (u - 1)]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp h2, sq_nonneg |u - 1|]

private lemma ratios {q a r v : ℝ} (hq : 0 < q) (ha : q ≤ a) (hs : a ≤ 1 / 8)
    (hr : |r - (1 + q)| ≤ a ^ 2) (hr' : |r - 1| ≤ 2 * q)
    (hv : v = 1 - a + log r * q) :
    0 < v ∧ v⁻¹ ≤ 2 ∧ |v⁻¹ - 1| ≤ 4 * a ∧ |log v| ≤ 4 * a ∧
      |log v + a| ≤ 12 * a ^ 2 ∧ |r * v⁻¹ - (1 + q + a)| ≤ 22 * a ^ 2 := by
  have hq' := hq.trans_le ha
  have ht := taylor (hr'.trans (by linarith))
  have hl : |log r * q| ≤ 4 * a ^ 2 := by
    rw [abs_mul, abs_of_pos hq, show 4 * a ^ 2 = 4 * a * a by ring]
    exact mul_le_mul (ht.2.2.2.1.trans (by linarith)) ha hq.le (by positivity)
  have hv₁ : |v - 1| ≤ 2 * a := by
    rw [hv, abs_le]
    constructor <;> nlinarith [abs_le.mp hl]
  obtain ⟨hp, hi, h₁, h₂, h₃, h₄⟩ := taylor (hv₁.trans (by linarith))
  have hb : 2 * |v - 1| ^ 2 ≤ 8 * a ^ 2 := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hv₁ 2]
  have hu : |v⁻¹ - 1| ≤ 4 * a := by linarith
  refine ⟨hp, hi, hu, by linarith, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith [abs_le.mp hl, abs_le.mp h₄]
  have hh : |(r - 1) * (v⁻¹ - 1)| ≤ 8 * a ^ 2 := by
    rw [abs_mul, show 8 * a ^ 2 = 2 * a * (4 * a) by ring]
    exact mul_le_mul (hr'.trans (by linarith)) hu (abs_nonneg _) (by positivity)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hh, abs_le.mp hl, abs_le.mp hr, abs_le.mp h₃, sq_nonneg a]

private lemma inner {L B c q a v : ℝ} (hL : 1 ≤ L) (hc : |c| ≤ L) (hq : 0 < q)
    (ha : a = L * q) (hv : 0 < v) (hi : v⁻¹ ≤ 2) (hu : |v⁻¹ - 1| ≤ 4 * a)
    (hl : |log v| ≤ 4 * a) (he : |log v + a| ≤ 12 * a ^ 2) :
    |L + log v + B + (L + log v + c) * q * v⁻¹ - (L + B + c * q)| ≤ 28 * a ^ 2 := by
  have hqa : q ≤ a := by rw [ha]; exact le_mul_of_one_le_left hq.le hL
  have hp := hq.trans_le hqa
  have h₁ : |log v * q * v⁻¹| ≤ 8 * a ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (inv_pos.mpr hv),
      show 8 * a ^ 2 = 4 * a * a * 2 by ring]
    gcongr
  have h₂ : |(L + c) * q * (v⁻¹ - 1)| ≤ 8 * a ^ 2 := by
    have hb : |L + c| * q ≤ 2 * a := by
      rw [ha, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (by rw [abs_of_nonneg (by linarith : 0 ≤ L)]; linarith)) hq.le
    rw [abs_mul, abs_mul, abs_of_pos hq, show 8 * a ^ 2 = 2 * a * (4 * a) by ring]
    exact mul_le_mul hb hu (abs_nonneg _) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp he, ha]

private lemma product {L B c q a r v : ℝ} (hL : 1 ≤ L) (hb : |B| ≤ L) (hc : |c| ≤ L)
    (hq : 0 < q) (ha : a = L * q) (hs : a ≤ 1 / 8) (hr : |r - (1 + q)| ≤ a ^ 2)
    (hr' : |r - 1| ≤ 2 * q) (hv : v = 1 - a + log r * q) :
    |r * v⁻¹ * (L + log v + B + (L + log v + c) * q * v⁻¹) -
      (L + B + ((L + B) * (L + 1) + c) * q)| ≤ 180 * (L * a ^ 2) := by
  have hqa : q ≤ a := by rw [ha]; exact le_mul_of_one_le_left hq.le hL
  have hp := hq.trans_le hqa
  have hL' : 0 < L := by linarith
  obtain ⟨hv', hi, hu, hl, he, ht⟩ := ratios hq hqa hs hr hr' hv
  have hj := inner (B := B) hL hc hq ha hv' hi hu hl he
  have hm : |r * v⁻¹| ≤ 4 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hv')]
    have h : |r| ≤ 2 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hr'])
    exact (mul_le_mul h hi (inv_pos.mpr hv').le (by norm_num)).trans_eq (by norm_num)
  have h₀ : |c * q| ≤ a := by
    rw [abs_mul, abs_of_pos hq, ha]; gcongr
  have hk : |L + B + c * q| ≤ 3 * L := (abs_add_le _ _).trans (by
    have h : |L + B| ≤ 2 * L := (abs_add_le _ _).trans (by rw [abs_of_pos hL']; linarith)
    linarith)
  let J := L + log v + B + (L + log v + c) * q * v⁻¹
  have h₁ : |r * v⁻¹ * (J - (L + B + c * q))| ≤ 4 * (28 * a ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hm hj (abs_nonneg _) (by norm_num)
  have h₂ : |(r * v⁻¹ - (1 + q + a)) * (L + B + c * q)| ≤ 22 * a ^ 2 * (3 * L) := by
    rw [abs_mul]; exact mul_le_mul ht hk (abs_nonneg _) (by positivity)
  have h₃ : |(q + a) * (c * q)| ≤ 2 * a * a := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < q + a)]
    exact mul_le_mul (by linarith) h₀ (abs_nonneg _) (by positivity)
  have h₄ : (L + B) * (L + 1) * q = (L + B) * (a + q) := by rw [ha]; ring
  have h₅ := le_mul_of_one_le_left (sq_nonneg a) hL
  unfold J at h₁
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃, h₄, h₅]

private lemma substitute {T x y N B c C D : ℝ} (ht : 2 ≤ T) (hx : 0 < x) (hT : log x = T)
    (hy : 0 < y) (hV : 1 ≤ log y) (hL : 1 ≤ log T) (hs : log T / T ≤ 1 / 8)
    (hb : |B| ≤ log T) (hc : |c| ≤ log T) (hC : C ≤ log T) (hD : 0 < D)
    (h : |y - x * (1 / T + 1 / T ^ 2)| ≤ C * (x / T ^ 3))
    (hN : |N - y / log y * (log (log y) + B + (log (log y) + c) / log y)| ≤
      D * (y * log (log y) / log y ^ 3)) :
    |N - x / T ^ 2 * (log T + B + ((log T + B) * (log T + 1) + c) / T)| ≤
      (32 * D + 180) * (x * log T ^ 3 / T ^ 4) := by
  let L := log T
  let q := 1 / T
  let a := L * q
  let r := y * T / x
  let v := log y / T
  have hp : 0 < T := by linarith
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < q := by unfold q; positivity
  have hqa : q ≤ a := le_mul_of_one_le_left hq.le hL
  have ha : a ≤ 1 / 8 := by simpa only [a, q, L, mul_one_div] using hs
  have hr₀ : |r - (1 + q)| ≤ a * q := by
    rw [show r - (1 + q) = (y - x * (1 / T + 1 / T ^ 2)) * (T / x) by
      unfold r q; field_simp, abs_mul, abs_of_pos (by positivity : 0 < T / x)]
    calc
      _ ≤ (L * (x / T ^ 3)) * (T / x) := by
        exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hC
          (by positivity))) (by positivity)
      _ = _ := by unfold a q; field_simp
  have hr : |r - (1 + q)| ≤ a ^ 2 := by
    rw [sq]; exact hr₀.trans (mul_le_mul_of_nonneg_left hqa (hq.le.trans hqa))
  have hr' : |r - 1| ≤ 2 * q := by
    have hh := hr₀.trans (mul_le_of_le_one_left hq.le (by linarith : a ≤ 1))
    rw [abs_le]; constructor <;> linarith [abs_le.mp hh]
  have hv : v = 1 - a + log r * q := by
    unfold v a L r q
    rw [log_div (by positivity) hx.ne', log_mul hy.ne' hp.ne', hT]
    field_simp; ring
  have hprod := product hL hb hc hq rfl ha hr hr' hv
  obtain ⟨hv', hi, _, hlog, _, _⟩ := ratios hq hqa ha hr hr' hv
  have hlog' : log (log y) = L + log v := by
    unfold L v; rw [log_div (by linarith) hp.ne']; ring
  have hv0 : 0 < log y := by linarith
  have hratio : r ≤ 2 := by linarith [abs_le.mp hr']
  have hlogU : log (log y) ≤ 2 * L := by
    rw [hlog']; change 1 ≤ L at hL; linarith [(abs_le.mp hlog).2]
  have herr : y * log (log y) / log y ^ 3 ≤ 32 * (x * L ^ 3 / T ^ 4) := by
    have hs' : 0 ≤ log (log y) := log_nonneg hV
    calc
      _ = x / T ^ 4 * (r * (v⁻¹) ^ 3 * log (log y)) := by unfold r v; field_simp
      _ ≤ x / T ^ 4 * (2 * (2 : ℝ) ^ 3 * (2 * L)) := by gcongr
      _ = 32 * (x * L / T ^ 4) := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hL (by decide)
  have hm : |y / log y * (log (log y) + B + (log (log y) + c) / log y) -
      x / T ^ 2 * (L + B + ((L + B) * (L + 1) + c) / T)| ≤ 180 * (x * L ^ 3 / T ^ 4) := by
    rw [hlog', show y / log y = x / T ^ 2 * (r * v⁻¹) by unfold r v; field_simp,
      mul_assoc (x / T ^ 2), ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < x / T ^ 2),
      show (L + log v + c) / log y = (L + log v + c) * q * v⁻¹ by unfold v q; field_simp,
      show ((L + B) * (L + 1) + c) / T = ((L + B) * (L + 1) + c) * q by unfold q; ring]
    exact (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ x / T ^ 2)).trans_eq
      (by unfold q L; ring)
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (hN.trans (mul_le_mul_of_nonneg_left herr hD.le)) hm).trans_eq (by unfold L; ring))

end SemiprimeIndex

/-- **Counting primes of semiprime index.** A semiprime is a product of exactly two primes counted
with multiplicity. Let $p_i$ denote the $i$th prime ($p_1 = 2$), and for real $x$ let $N_{1,2}(x)$
be the number of primes $p_i \le x$ whose index $i$ is a semiprime. Let $\beta$ be the
Meissel–Mertens constant, $\gamma$ the Euler–Mascheroni constant, $\log$ the natural logarithm, and
$$
c_1 = \beta - 1 - \gamma - \sum_{p} \frac{\log p}{p (p - 1)},
$$
the sum running over all primes $p$. Then, as $x \to \infty$,
$$
N_{1,2}(x) = \frac{x}{\log^2 x} \left( \log \log x + \beta +
\frac{(\log \log x + \beta)(\log \log x + 1) + c_1}{\log x} \right) +
O\left( \frac{x (\log \log x)^3}{\log^4 x} \right).
$$

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 1 (`integers-2024-A99-thm-1`). -/
public theorem primes_of_semiprime_index_count_asymptotic :
    (fun x : ℝ => (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x} : ℝ) -
        x / Real.log x ^ 2 * (Real.log (Real.log x) + meisselMertensConstant +
          ((Real.log (Real.log x) + meisselMertensConstant) * (Real.log (Real.log x) + 1) +
            (meisselMertensConstant - 1 - Real.eulerMascheroniConstant -
              ∑' p : Nat.Primes, Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) /
            Real.log x))
      =O[atTop] fun x => x * Real.log (Real.log x) ^ 3 / Real.log x ^ 4 := by
  obtain ⟨C, _, h⟩ := primeCounting_two_terms
  obtain ⟨D, hD, h'⟩ := semiprime_count_two_terms
  let y (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
  let c := meisselMertensConstant - 1 - eulerMascheroniConstant -
    ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))
  have hy : Tendsto y atTop atTop := tendsto_natCast_atTop_atTop.comp
    (Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop)
  have hV := tendsto_log_atTop.comp hy
  have hL : Tendsto (fun x => log (log x)) atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  refine IsBigO.of_bound (32 * D + 180) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 2,
    hL.eventually_ge_atTop 1, hL.eventually_ge_atTop C, hL.eventually_ge_atTop |c|,
    hL.eventually_ge_atTop |meisselMertensConstant|, hy.eventually_gt_atTop 0,
    hV.eventually_ge_atTop 1, hV.eventually h', tendsto_log_atTop.eventually h,
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 8))]
    with x hx ht hl hc hc' hb hp hv hn hm hs
  change 1 ≤ log (y x) at hv
  have h0 : 0 < log x := by linarith
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (log x)), id, Real.norm_of_nonneg h0.le] at hs
  rw [exp_log hx] at hm
  simp only [Function.comp_apply, exp_log hp, y, Nat.floor_natCast] at hn
  rw [SemiprimeIndex.count hx.le, Real.norm_eq_abs, Real.norm_of_nonneg
    (by positivity : 0 ≤ x * log (log x) ^ 3 / log x ^ 4)]
  exact SemiprimeIndex.substitute ht hx rfl hp hv hl ((div_le_iff₀ h0).mpr hs) hb hc' hc hD hm hn

end MetaMathlibExt
