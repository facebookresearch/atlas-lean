/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlmostPrimeIndex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.ArithmeticFunction.PrimeFactorBounds
import MathlibExt.NumberTheory.PrimeCounting.AlmostPrimeUniformUpperBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.ErdosProblem1196
import MathlibExt.NumberTheory.PrimeCounting.AverageOmegaHFree
import MathlibExt.NumberTheory.CompletelyAdditiveHeightNthPrimeOneRosserSchoenfeld

/-!
# Reciprocal sums of the primes of almost prime index
-/

namespace MetaMathlibExt

open Filter Asymptotics Topology

namespace AlmostPrimeIndexPrimeReciprocal

/-- The `n`th prime, one-based. -/
private noncomputable abbrev pr (i : ℕ) : ℝ := Nat.nth Nat.Prime (i - 1)

/-- Effective prime number theorem in the form needed (saving `(log n)^(7/8)`). -/
private lemma nth_prime_near : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
    |pr i - i * Real.log i| ≤ C * i * Real.log i ^ (1 / 8 : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := nthPrimeOne_rosser_schoenfeld
  have hlog : Tendsto (fun i : ℕ => Real.log i) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop i₀, hlog.eventually_ge_atTop 0,
    hlog.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hlog.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound one_pos)]
    with i hi h0 h1 h
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul] at h
  obtain ⟨hlo, hhi⟩ : _ ≤ pr i ∧ pr i ≤ _ := hi₀ i hi
  have hi' : (0 : ℝ) ≤ i := i.cast_nonneg
  have hle := mul_le_mul_of_nonneg_left h hi'
  have hge := mul_le_mul_of_nonneg_left h1 hi'
  rw [abs_le]
  constructor <;> linarith

private lemma rounded_sum {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 0 < C)
    (hcount : ∀ t : ℝ, 1 ≤ t → (almostPrimeCounting (k + 1) ⌊t⌋₊ : ℝ) ≤
      C * ((k : ℝ) ^ 4 / 2 ^ k) * t * Real.log t)
    (s : Finset ℕ) (hs : ∀ n ∈ s, Nat.IsAlmostPrime (k + 1) n) :
    ∑ n ∈ s, (1 : ℝ) / (n * Real.log n ^ (15 / 8 : ℝ)) ≤
      (4 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k) ^ (4 / 5 : ℝ) *
        (2 * (Real.log 2 ^ (15 / 8 : ℝ))⁻¹ * ∑' m : ℕ, 1 / (m : ℝ) ^ (43 / 40 : ℝ)) := by
  let g (n : ℕ) := (n : ℝ) * Real.log n ^ (15 / 8 : ℝ)
  let f (n : ℕ) := ⌈g n⌉₊
  have hf : Monotone f := by
    intro a b hab
    apply Nat.ceil_mono
    by_cases ha : a = 0
    · simp only [ha, g, Nat.cast_zero, zero_mul]; positivity
    have ha0 := Nat.pos_of_ne_zero ha
    unfold g; gcongr
  have hsum := AlmostPrimeIndex.finite_sum_le hk (Nat.zero_le _) hf
    (fun m _ => by simpa only [g, f, Nat.cast_pow] using Nat.le_ceil (g (2 ^ m))) hC hcount s hs
  calc
    _ ≤ ∑ n ∈ s, 2 * ((1 : ℝ) / f n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hpow := ArithmeticFunction.pow_cardFactors_le_of_le_prime_dvd (hs n hn).1 zero_le_two
        fun p hp _ => by exact_mod_cast hp.two_le
      rw [(hs n hn).2] at hpow
      have hn' : (4 : ℝ) ≤ n := by
        linarith [pow_le_pow_right₀ one_le_two (show 2 ≤ k + 1 by omega) (a := (2 : ℝ))]
      have hl : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr
        (by linarith [Real.exp_one_lt_d9])
      have hg : 1 ≤ g n := one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_rpow hl (by norm_num))
      have hf' : 0 < (f n : ℝ) := zero_lt_one.trans_le (hg.trans (Nat.le_ceil _))
      change 1 / g n ≤ _
      rw [← mul_div_assoc, div_le_div_iff₀ (zero_lt_one.trans_le hg) hf']
      unfold f; linarith [Nat.ceil_lt_add_one (zero_le_one.trans hg)]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- The polynomial loss in the uniform count costs less than the gap between `2 ^ (-4/5)` and
`3 / 5`. -/
private lemma scale_le (a : ℝ) (ha : 0 < a) : ∃ K : ℝ, ∀ᶠ j : ℕ in atTop,
    (a * (j : ℝ) ^ 4 / 2 ^ j) ^ (4 / 5 : ℝ) ≤ K * (3 / 5 : ℝ) ^ (j + 1) := by
  let q : ℝ := (3 / 5 : ℝ) ^ (5 / 4 : ℝ)
  have hq : 0 < q := by positivity
  have hq4 : q ^ 4 = (3 / 5 : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2q : 1 < 2 * q := by
    by_contra h
    rw [not_lt] at h
    have := pow_le_one₀ (by positivity) h (n := 4)
    rw [mul_pow, hq4] at this
    norm_num at this
  have hq45 : q ^ (4 / 5 : ℝ) = 3 / 5 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨(a / q) ^ (4 / 5 : ℝ), ?_⟩
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4 h2q).bound zero_lt_one]
    with j hj
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hj
  have hle : a * (j : ℝ) ^ 4 / 2 ^ j ≤ a / q * q ^ (j + 1) := by
    rw [div_le_iff₀ (by positivity), pow_succ]
    calc a * (j : ℝ) ^ 4 ≤ a * (2 * q) ^ j := by gcongr
      _ = a / q * (q ^ j * q) * 2 ^ j := by rw [mul_pow]; field_simp
  calc _ ≤ (a / q * q ^ (j + 1)) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hq.le, mul_comm ((j + 1 : ℕ) : ℝ), Real.rpow_mul hq.le, hq45,
        Real.rpow_natCast]

/-- A heavier-weighted sum over the `k`-almost primes decays at the same rate. -/
private lemma weighted_sum : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    Summable (fun n : {n : ℕ // Nat.IsAlmostPrime k n} =>
      1 / ((n : ℝ) * Real.log n ^ (15 / 8 : ℝ))) ∧
    (∑' n : {n : ℕ // Nat.IsAlmostPrime k n}, 1 / ((n : ℝ) * Real.log n ^ (15 / 8 : ℝ))) ≤
      C * (3 / 5 : ℝ) ^ k := by
  obtain ⟨C₀, hcount⟩ := almostPrime_count_le_erdos_sarkozy
  let C := |C₀| + 1
  have hC : 0 < C := by positivity
  have hcnt : ∀ j : ℕ, 1 ≤ j → ∀ t : ℝ, 1 ≤ t → (almostPrimeCounting (j + 1) ⌊t⌋₊ : ℝ) ≤
      C * ((j : ℝ) ^ 4 / 2 ^ j) * t * Real.log t := fun j hj t ht ↦
    (hcount j hj t ht).trans (by
      have hle : C₀ ≤ C := (le_abs_self _).trans (by linarith)
      have hl := Real.log_nonneg ht
      gcongr)
  let Z := 2 * (Real.log 2 ^ (15 / 8 : ℝ))⁻¹ * ∑' m : ℕ, 1 / (m : ℝ) ^ (43 / 40 : ℝ)
  have hZ : 0 ≤ Z := by positivity
  obtain ⟨K, hK⟩ := scale_le (4 * Real.log 2 * C) (by positivity)
  refine ⟨K * Z, ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (hK.and (eventually_ge_atTop 1))]
    with k ⟨hKk, hk⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hKk hk
  have hnn : ∀ n : {n : ℕ // Nat.IsAlmostPrime (j + 1) n},
      0 ≤ 1 / ((n : ℝ) * Real.log n ^ (15 / 8 : ℝ)) := fun n ↦ by positivity
  have hfin : ∀ u : Finset {n : ℕ // Nat.IsAlmostPrime (j + 1) n},
      ∑ n ∈ u, 1 / ((n : ℝ) * Real.log n ^ (15 / 8 : ℝ)) ≤ K * Z * (3 / 5 : ℝ) ^ (j + 1) := by
    intro u
    have h := rounded_sum hk hC (hcnt j hk) (u.map (Function.Embedding.subtype _)) (by
      intro n hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
      exact i.property)
    rw [Finset.sum_map] at h
    refine h.trans ?_
    rw [mul_right_comm K Z]
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc, mul_div_assoc] using hKk) hZ
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega
open MathlibExt.NumberTheory.ErdosProblem1196Wanted

private noncomputable abbrev r : ℝ := 33 / 20

private noncomputable def term (n : ℕ) : ℝ := 1 / ((n : ℝ) * Real.log n)

private noncomputable def err (n : ℕ) : ℝ := 1 / ((n : ℝ) * Real.log (max n 2 : ℕ) ^ 2)

private noncomputable def mass (n : ℕ) : ℝ := r ^ Ω n * err n

private lemma term_nonneg (n : ℕ) : 0 ≤ term n := by unfold term; positivity

private lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := by unfold mass err r; positivity

private lemma term_summable (k : ℕ) :
    Summable (fun n : {n : ℕ // Nat.IsAlmostPrime k n} => term n) := by
  obtain ⟨_, _, h⟩ := conjecture_holds
  have hp : IsPrimitive {n | Nat.IsAlmostPrime k n} := by
    intro a ha b hb hd
    obtain ⟨m, rfl⟩ := hd
    have ham := hb.2
    have hm : m ≠ 0 := right_ne_zero_of_mul hb.1
    rw [cardFactors_mul ha.1 hm, ha.2] at ham
    have he : m = 1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega)).resolve_left hm
    rw [he, mul_one]
    exact Associated.refl _
  have hs := (h 1 Nat.one_pos {n | Nat.IsAlmostPrime k n}
    (fun _ hn => Nat.pos_of_ne_zero hn.1) hp).1
  simpa only [term, mul_comm] using! hs

private lemma mass_summable : Summable mass := by
  let s (k : ℕ) := {n : ℕ | Ω n = k}
  have hs (k : ℕ) (hk : 0 < k) : s k = {n : ℕ | Nat.IsAlmostPrime k n} := by
    ext n
    simp only [s, Set.mem_ofPred_eq, Nat.IsAlmostPrime]
    exact ⟨fun h => ⟨by rintro rfl; simp at h; omega, h⟩, And.right⟩
  rw [summable_partition (f := mass) (s := s) mass_nonneg (fun n => ⟨Ω n, rfl, fun _ h => h.symm⟩)]
  constructor
  · intro k
    by_cases hk : 0 < k
    · rw [hs k hk]
      refine ((term_summable k).mul_left (r ^ k / Real.log 2)).of_nonneg_of_le
        (fun n => mass_nonneg _) ?_
      intro n
      have hn := n.property
      have hn2 : 2 ≤ n.val := cardFactors_pos_iff_one_lt.mp (by rw [hn.2]; exact hk)
      have hn0 : (0 : ℝ) < n.val := by exact_mod_cast Nat.pos_of_ne_zero hn.1
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (Nat.ofNat_le_cast.mpr hn2)
      have hl0 := h2.trans_le hl
      unfold mass err term
      rw [hn.2, max_eq_left hn2]
      have hr : 0 < r := by unfold r; norm_num
      field_simp
      exact hl
    · have he : s k = {0, 1} := by
        rw [show k = 0 by omega]
        ext; simp [s, cardFactors_eq_zero_iff_eq_zero_or_one]
      rw [he]
      exact (hasSum_fintype _).summable
  · obtain ⟨C, hC⟩ := weighted_sum
    have hgeo := summable_geometric_of_lt_one (by norm_num [r] : 0 ≤ r * (3 / 5))
      (by norm_num [r])
    refine (hgeo.mul_left C).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hC, eventually_ge_atTop 2] with k ⟨hk, hbound⟩ hk2
    rw [hs k (by omega), Real.norm_of_nonneg (tsum_nonneg (fun _ => mass_nonneg _))]
    have hr : 0 < r := by unfold r; norm_num
    have hle (n : {n : ℕ // Nat.IsAlmostPrime k n}) :
        mass n ≤ r ^ k * (1 / ((n : ℝ) * Real.log n ^ (15 / 8 : ℝ))) := by
      have hn := n.property
      have hn2 : 2 ≤ n.val := cardFactors_pos_iff_one_lt.mp (by rw [hn.2]; omega)
      have hn3 : 3 ≤ n.val := by
        by_contra! h
        have he : n.val = 2 := by omega
        have := hn.2
        rw [he, cardFactors_apply_prime Nat.prime_two] at this
        omega
      have hl : 1 ≤ Real.log n.val := (Real.le_log_iff_exp_le (by positivity)).mpr
        (le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
          (by exact_mod_cast hn3))
      unfold mass err
      rw [hn.2, max_eq_left hn2, ← Real.rpow_ofNat (Real.log n.val) 2]
      gcongr
      norm_num
    refine (((hk.mul_left (r ^ k)).of_nonneg_of_le (fun i => mass_nonneg _) hle).tsum_le_tsum
      hle (hk.mul_left _)).trans ?_
    rw [tsum_mul_left, mul_pow, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)

private lemma log_sq_summable : Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by
  have hb := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound zero_lt_one
  have hp := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  refine hp.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hn
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hn', show (1 / 2 + 3 / 2 : ℝ) = 2 by norm_num,
      Real.rpow_ofNat, one_mul]

private noncomputable def powerTerm (q : ℕ) : ℝ :=
  if 2 ≤ Ω q then r ^ Ω q * (Λ q / (q : ℝ)) else 0

private lemma powerTerm_nonneg (q : ℕ) : 0 ≤ powerTerm q := by
  unfold powerTerm r
  split
  · exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
  · exact le_rfl

private lemma powerTerm_summable : Summable powerTerm := by
  let g (x : ℕ × ℕ) := (Real.log x.1 / (x.1 : ℝ) ^ 2) * (r / 2) ^ x.2
  have hg : Summable g := log_sq_summable.mul_of_nonneg
    (summable_geometric_of_lt_one (by norm_num [r] : 0 ≤ r / 2) (by norm_num [r]))
    (fun n => by positivity) (fun n => by unfold r; positivity)
  have hg0 (x : ℕ × ℕ) : 0 ≤ g x := by unfold g r; positivity
  let f (q : ℕ) := (q.minFac, Ω q - 2)
  have he (q : ℕ) (hq : powerTerm q ≠ 0) :
      q.minFac ^ (Ω q - 2 + 2) = q ∧ powerTerm q ≤ r ^ 2 * g (f q) := by
    unfold powerTerm at hq ⊢
    split at hq
    next h =>
      rw [ite_eq_left h]
      obtain ⟨p, k, hp, hk, rfl⟩ := vonMangoldt_ne_zero_iff.mp
        (left_ne_zero_of_mul (right_ne_zero_of_mul hq))
      have hp' := Nat.prime_iff.mpr hp
      rw [cardFactors_apply_prime_pow hp'] at h ⊢
      simp only [g, f, hp'.pow_minFac hk.ne', cardFactors_apply_prime_pow hp',
        vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp', Nat.cast_pow]
      rw [Nat.sub_add_cancel h]
      refine ⟨rfl, ?_⟩
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have hpow : r ^ k * (Real.log p / (p : ℝ) ^ k) =
          r ^ 2 * (Real.log p / (p : ℝ) ^ 2 * (r / p) ^ (k - 2)) := by
        rw [div_pow r, ← Nat.sub_add_cancel h, Nat.add_sub_cancel, pow_add, pow_add]
        generalize r = R
        ring
      rw [hpow]
      have hr : 0 ≤ r := by norm_num [r]
      gcongr
    next => contradiction
  refine summable_of_sum_le powerTerm_nonneg (c := r ^ 2 * ∑' x, g x) fun s => ?_
  let t := s.filter (fun q => powerTerm q ≠ 0)
  have hinj : Set.InjOn f ↑t := by
    intro a ha b hb hab
    have h1 := (he a (mem_filter.mp ha).2).1
    have h2 := (he b (mem_filter.mp hb).2).1
    exact h1.symm.trans ((congrArg (fun x : ℕ × ℕ => x.1 ^ (x.2 + 2)) hab).trans h2)
  have htt : ∑ q ∈ s, powerTerm q = ∑ q ∈ t, powerTerm q := by
    symm
    exact sum_subset (filter_subset _ _) fun q hq h =>
      not_not.mp (fun hn => h (mem_filter.mpr ⟨hq, hn⟩))
  rw [htt]
  calc
    _ ≤ ∑ q ∈ t, r ^ 2 * g (f q) := sum_le_sum fun q hq => (he _ (mem_filter.mp hq).2).2
    _ = r ^ 2 * ∑ x ∈ t.image f, g x := by rw [sum_image hinj, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun x _ => hg0 _) (sq_nonneg _)

private noncomputable abbrev bound : ℝ := Real.log 4 + 6

private lemma bound_pos : 0 < bound := by unfold bound; positivity

private lemma inc_control {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    |(y - x) * (y ^ 2)⁻¹ - (x⁻¹ - y⁻¹)| ≤ (x ^ 2)⁻¹ - (y ^ 2)⁻¹ := by
  have hy0 := hx.trans_le hxy
  have h : (y - x) * (y ^ 2)⁻¹ - (x⁻¹ - y⁻¹) = -((y - x) ^ 2 / (x * y ^ 2)) := by
    field_simp; ring
  rw [h, abs_neg, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (y - x) / (x * y ^ 2) := by gcongr; nlinarith
    _ ≤ _ := by field_simp; nlinarith

private lemma partial_sum {L : ℝ} (hL : 0 < L) {z : ℕ} (hz : 1 ≤ z) :
    |(∑ q ∈ Icc 1 z, (Λ q / (q : ℝ)) * ((L + Real.log q) ^ 2)⁻¹) -
      (L⁻¹ - (L + Real.log z)⁻¹)| ≤ (bound + 1) * (L ^ 2)⁻¹ := by
  let x (j : ℕ) := L + Real.log j
  let a (j : ℕ) := Λ j / (j : ℝ)
  let g (j : ℕ) := (x j ^ 2)⁻¹
  let E (j : ℕ) := (∑ q ∈ Icc 1 j, a q) - Real.log j
  let D (j : ℕ) := (∑ q ∈ Icc 1 j, a q * g q) - (L⁻¹ - (x j)⁻¹) - E j * g j
  have hx (j : ℕ) : 0 < x j := by unfold x; positivity
  have hE (j : ℕ) (hj : 1 ≤ j) : |E j| ≤ bound := by
    have h := abs_sum_vonMangoldt_div_sub_log_le j (by exact_mod_cast hj)
    rw [Nat.floor_natCast] at h
    exact h
  have hh : |D z| ≤ (bound + 1) * ((L ^ 2)⁻¹ - g z) := by
    induction z, hz using Nat.le_induction with
    | base => simp [D, E, x, a, g]
    | succ j hj ih =>
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hm : x j ≤ x (j + 1) := by
        unfold x; gcongr; omega
      have h1 : x (j + 1) ≤ x j + 1 := by
        have he := Real.log_le_sub_one_of_pos (show 0 < ((j : ℝ) + 1) / j by positivity)
        rw [Real.log_div (by positivity) hj0.ne'] at he
        have hb : ((j : ℝ) + 1) / j ≤ 2 := by
          rw [div_le_iff₀ hj0]; linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj]
        simp only [x, Nat.cast_add, Nat.cast_one]; linarith
      have hmono : g (j + 1) ≤ g j := by unfold g; have := hx j; gcongr
      have he : D (j + 1) = D j + E j * (g j - g (j + 1)) +
          ((x (j + 1) - x j) * g (j + 1) - ((x j)⁻¹ - (x (j + 1))⁻¹)) := by
        simp only [D, E, sum_Icc_succ_top (Nat.le_succ_of_le hj), x]
        ring
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add ih (show _ ≤ bound * (g j - g (j + 1)) from ?_)))
        (inc_control (hx j) hm h1)).trans ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmono)]
        exact mul_le_mul_of_nonneg_right (hE j hj) (sub_nonneg.mpr hmono)
      · unfold g; ring_nf; exact le_rfl
  have hmain : |D z + E z * g z| ≤ (bound + 1) * (L ^ 2)⁻¹ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by unfold g; positivity : 0 ≤ g z)]
    have hgz : 0 ≤ g z := by unfold g; positivity
    linarith [mul_le_mul_of_nonneg_right (hE z hz) hgz]
  unfold D at hmain
  rw [sub_add_cancel] at hmain
  exact hmain

private noncomputable def edge (m q : ℕ) : ℝ :=
  Λ q / (((m * q : ℕ) : ℝ) * Real.log (m * q : ℕ) ^ 2)

private lemma edge_nonneg (m q : ℕ) : 0 ≤ edge m q :=
  div_nonneg vonMangoldt_nonneg (by positivity)

private noncomputable def part (m N : ℕ) : ℝ := 1 / ((m : ℝ) * Real.log N)

private lemma floor_control {m N : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) :
    |(Real.log m + Real.log (N / m : ℕ))⁻¹ - (Real.log N)⁻¹| ≤ (Real.log m ^ 2)⁻¹ := by
  have hm0 : 0 < m := by omega
  have hq : 1 ≤ N / m := (Nat.le_div_iff_mul_le hm0).mpr (by simpa)
  have hp : 0 < m * (N / m) := Nat.mul_pos hm0 hq
  have hle : m * (N / m) ≤ N := Nat.mul_div_le N m
  have hle' : N ≤ 2 * (m * (N / m)) := by
    have := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N / m)) hm0
    nlinarith [Nat.mul_le_mul_left m hq]
  let x := Real.log m + Real.log (N / m : ℕ)
  have he : Real.log (m * (N / m) : ℕ) = x := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hm' : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hx : Real.log m ≤ x := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hxy : x ≤ Real.log N := he ▸ Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hle)
  have hyx : Real.log N ≤ x + 1 := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (hm0.trans_le hmN))
      (Nat.cast_le (α := ℝ) |>.mpr hle')
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity), he] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx0 := hm'.trans_le hx
  have hy0 := hx0.trans_le hxy
  change |x⁻¹ - (Real.log N)⁻¹| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hy0 hx0).mpr hxy)),
    inv_sub_inv hx0.ne' hy0.ne', ← one_div (Real.log m ^ 2), pow_two]
  gcongr; linarith

private lemma row_bound {m N : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) :
    |(∑ q ∈ Icc 1 (N / m), edge m q) - (term m - part m N)| ≤ (bound + 2) * err m := by
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by positivity
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hq : 1 ≤ N / m := (Nat.le_div_iff_mul_le hm0).mpr (by simpa)
  have he (q : ℕ) (hq : q ∈ Icc 1 (N / m)) : edge m q =
      (m : ℝ)⁻¹ * (Λ q / (q : ℝ) * ((Real.log m + Real.log q) ^ 2)⁻¹) := by
    have hq' : 0 < q := (mem_Icc.mp hq).1
    rw [edge, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [sum_congr rfl he, ← mul_sum]
  have ht : term m - part m N = (m : ℝ)⁻¹ * ((Real.log m)⁻¹ - (Real.log N)⁻¹) := by
    simp only [term, part, one_div, mul_inv, mul_sub]
  rw [ht, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ)⁻¹)]
  have h := partial_sum hl hq
  have h' := floor_control hm hmN
  have he' : (bound + 2) * err m = (m : ℝ)⁻¹ *
      ((bound + 1) * (Real.log m ^ 2)⁻¹ + (Real.log m ^ 2)⁻¹) := by
    simp only [err, max_eq_left hm, one_div, mul_inv]; ring
  rw [he']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub_le _ ((Real.log m)⁻¹ - (Real.log m + Real.log (N / m : ℕ))⁻¹) _).trans ?_
  apply add_le_add h
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact h'

private noncomputable def flow (k N m : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 (N / m), if k < Ω (m * q) then edge m q else 0

private lemma flow_sum (k N : ℕ) : (∑ m ∈ Icc 1 N, flow k N m) =
    ∑ n ∈ Icc 1 N, if k < Ω n then term n else 0 := by
  let a (n q : ℕ) : ℝ := if k < Ω n then Λ q / ((n : ℝ) * Real.log n ^ 2) else 0
  have hout (n : ℕ) (hn : n ∈ Icc 1 N) :
      (if k < Ω n then term n else 0) = ∑ q ∈ n.divisors, a n q := by
    by_cases h : k < Ω n
    · simp only [a, ite_eq_left h, ← sum_div, vonMangoldt_sum, term]
      have hlog : 0 < Real.log n := Real.log_pos
        (by exact_mod_cast cardFactors_pos_iff_one_lt.mp (by omega : 0 < Ω n))
      have hn0 : 0 < n := (mem_Icc.mp hn).1
      field_simp
    · simp [a, h]
  rw [sum_congr rfl hout]
  unfold flow
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1 * x.2, x.2⟩) (fun x _ => ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, q⟩ h
    obtain ⟨hm, hq⟩ := mem_sigma.mp h
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hx : m * q ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp (mem_Icc.mp hq).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm0 hq0, hx⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, (Nat.mul_pos hm0 hq0).ne'⟩⟩
  · rintro ⟨n, q⟩ h
    obtain ⟨hn, hq⟩ := mem_sigma.mp h
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hd : q ∣ n := (Nat.mem_divisors.mp hq).1
    have hq0 := Nat.pos_of_dvd_of_pos hd hn0
    have hm : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn0 hd) hq0
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm, (Nat.div_le_self ..).trans hnN⟩,
      mem_Icc.mpr ⟨hq0, (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_div_cancel' hd]; exact hnN)⟩⟩
  · rintro ⟨m, q⟩ h
    have hq0 : 0 < q := (mem_Icc.mp (mem_sigma.mp h).2).1
    simp [Nat.mul_div_cancel _ hq0]
  · rintro ⟨n, q⟩ h
    have hd : q ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    simp [Nat.div_mul_cancel hd]
  · intros; rfl

private lemma low_flow {k N m : ℕ} (hm : 0 < m) (h : Ω m < k) :
    r ^ k * |flow k N m| ≤ mass m * ∑' q, powerTerm q := by
  have h0 : 0 ≤ flow k N m := by
    unfold flow; apply sum_nonneg; intros; split <;> [exact edge_nonneg _ _; exact le_rfl]
  rw [abs_of_nonneg h0, flow, mul_sum]
  have hr : 1 ≤ r := by norm_num [r]
  have hr0 : 0 < r := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (powerTerm_summable.sum_le_tsum (Icc 1 (N / m))
    (fun q _ => powerTerm_nonneg _)) (mass_nonneg m))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  split
  next h' =>
    rw [cardFactors_mul hm.ne' hq0.ne'] at h'
    have hq2 : 2 ≤ Ω q := by omega
    have hq' : 2 ≤ q := cardFactors_pos_iff_one_lt.mp (by omega)
    have hmax : max m 2 ≤ m * q := max_le (Nat.le_mul_of_pos_right _ hq0)
      (hq'.trans (Nat.le_mul_of_pos_left _ hm))
    have hl := Real.log_le_log (show (0 : ℝ) < (max m 2 : ℕ) by positivity)
      (Nat.cast_le.mpr hmax)
    have hp : 0 < Real.log (max m 2 : ℕ) := Real.log_pos
      (by exact_mod_cast (show 1 < max m 2 by omega))
    calc
      _ ≤ r ^ (Ω m + Ω q) * edge m q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr h'.le) (edge_nonneg _ _)
      _ ≤ r ^ (Ω m + Ω q) * (Λ q / (((m * q : ℕ) : ℝ) * Real.log (max m 2 : ℕ) ^ 2)) := by
        have hv : 0 ≤ Λ q := vonMangoldt_nonneg
        unfold edge; gcongr
      _ = _ := by
        rw [mass, err, powerTerm, ite_eq_left hq2, Nat.cast_mul, pow_add]
        simp only [div_eq_mul_inv, mul_inv]; ring
  next => rw [mul_zero]; exact mul_nonneg (mass_nonneg _) (powerTerm_nonneg _)

private noncomputable def constant : ℝ := bound + 2 + ∑' q, powerTerm q

private lemma flow_estimate {k N m : ℕ} (hk : 0 < k) (hm : m ∈ Icc 1 N) :
    r ^ k * |flow k N m - (if k ≤ Ω m then term m - part m N else 0)| ≤ constant * mass m := by
  have hm0 : 0 < m := (mem_Icc.mp hm).1
  have hc : 0 ≤ ∑' q, powerTerm q := tsum_nonneg powerTerm_nonneg
  have hb := bound_pos
  have hr : 1 ≤ r := by norm_num [r]
  split
  next h =>
    have hm2 : 2 ≤ m := cardFactors_pos_iff_one_lt.mp (hk.trans_le h)
    have he : flow k N m = ∑ q ∈ Icc 1 (N / m), edge m q := by
      apply sum_congr rfl
      intro q hq
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      by_cases he : q = 1
      · simp [he, edge]
      rw [cardFactors_mul hm0.ne' hq0.ne']
      have := cardFactors_pos_iff_one_lt.mpr (show 1 < q by omega)
      exact ite_eq_left (by omega)
    rw [he]
    calc
      _ ≤ r ^ Ω m * ((bound + 2) * err m) := by
        apply mul_le_mul (pow_le_pow_right₀ hr h) (row_bound hm2 (mem_Icc.mp hm).2)
          (abs_nonneg _) (pow_nonneg (by linarith) _)
      _ = (bound + 2) * mass m := by rw [mass]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (mass_nonneg _)
  next h =>
    rw [sub_zero, mul_comm constant]
    exact (low_flow hm0 (lt_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by linarith)) (mass_nonneg _))

private noncomputable def level (k n : ℕ) : ℝ := if Ω n = k then term n else 0

private noncomputable def high (k N n : ℕ) : ℝ := if k ≤ Ω n then part n N else 0

private lemma balance {k : ℕ} (hk : 0 < k) (N : ℕ) :
    r ^ k * |(∑ n ∈ Icc 1 N, level k n) - ∑ n ∈ Icc 1 N, high k N n| ≤
      constant * ∑' n, mass n := by
  let a (m : ℕ) := if k ≤ Ω m then term m - part m N else 0
  have he : (∑ n ∈ Icc 1 N, level k n) - ∑ n ∈ Icc 1 N, high k N n =
      ∑ m ∈ Icc 1 N, (a m - flow k N m) := by
    rw [sum_sub_distrib, flow_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    rcases lt_trichotomy k (Ω n) with h | h | h
    · simp [level, high, a, h, h.le, h.ne']
    · simp [level, high, a, h]
    · simp [level, high, a, h.ne, h.not_ge, h.not_gt]
  have hc : 0 ≤ constant := add_nonneg (by have := bound_pos; linarith)
    (tsum_nonneg powerTerm_nonneg)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by unfold r; positivity :
    0 ≤ r ^ k)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_summable.sum_le_tsum (Icc 1 N)
    fun m _ => mass_nonneg m) hc)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [abs_sub_comm]
  exact flow_estimate hk hm

private lemma level_sum (k : ℕ) : HasSum (level k)
    (∑' n : {n : ℕ // Nat.IsAlmostPrime k n}, term n) := by
  have h := (hasSum_subtype_iff_indicator (s := {n | Nat.IsAlmostPrime k n}) (f := term)).mp
    (term_summable k).hasSum
  refine h.congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, level, term, Set.indicator_apply]
  · simp [level, Set.indicator_apply, Nat.IsAlmostPrime, hn]

private lemma level_limit (k : ℕ) : Tendsto (fun N => ∑ n ∈ Icc 1 N, level k n) atTop
    (𝓝 (∑' n : {n : ℕ // Nat.IsAlmostPrime k n}, term n)) := by
  refine ((level_sum k).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr ?_
  intro N
  have he : range (N + 1) = insert 0 (Icc 1 N) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  simp [he, level, term]

private lemma low_summable (k : ℕ) : Summable (fun n : ℕ => if Ω n < k then term n else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (ih.add (level_sum k).summable).congr fun n => ?_
    dsimp only [level]
    split_ifs <;> first | omega | ring

private lemma log_lim : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma low_limit (k : ℕ) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, if Ω n < k then part n N else 0) atTop (𝓝 0) := by
  let f (N n : ℕ) := if n ∈ Icc 1 N then (if Ω n < k then part n N else 0) else 0
  let b (n : ℕ) : ℝ := if n = 1 then 1 else 0
  have hb : Summable b := summable_of_ne_finset_zero (s := {1}) fun n hn => by simpa [b] using hn
  have hlim (n : ℕ) : Tendsto (fun N => f N n) atTop (𝓝 0) := by
    by_cases hn : 1 ≤ n ∧ Ω n < k
    · have h := (tendsto_const_nhds (x := 1 / (n : ℝ))).div_atTop log_lim
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      simp [f, hn.1, hn.2, hN, part, div_mul_eq_div_div]
    · have he (N : ℕ) : f N n = 0 := by
        unfold f
        split_ifs with h h'
        · exact (hn ⟨(mem_Icc.mp h).1, h'⟩).elim
        all_goals rfl
      simpa only [he] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ n, ‖f N n‖ ≤ (if Ω n < k then term n else 0) + b n := by
    filter_upwards [log_lim.eventually_ge_atTop 1] with N hN n
    have hb0 : 0 ≤ b n := by unfold b; split <;> norm_num
    have ht : 0 ≤ term n := term_nonneg _
    unfold f
    split_ifs with h h'
    · have hn : 0 < n := (mem_Icc.mp h).1
      rw [Real.norm_of_nonneg (by unfold part; positivity)]
      by_cases hn' : n = 1
      · refine le_add_of_nonneg_of_le ht ?_
        simpa [b, hn', part] using (one_div_le_one_div_of_le zero_lt_one hN)
      · refine le_add_of_le_of_nonneg ?_ hb0
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        unfold term part; gcongr; exact (mem_Icc.mp h).2
    all_goals rw [norm_zero]; positivity
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    ((low_summable k).add hb) hlim hdom
  rw [tsum_zero] at h
  refine h.congr fun N => ?_
  rw [tsum_eq_sum (s := Icc 1 N) (fun n hn => ite_eq_right hn)]
  exact sum_congr rfl fun n hn => ite_eq_left hn

private lemma high_limit (k : ℕ) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, high k N n) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
    have hu : Tendsto (fun N : ℕ => 1 / Real.log N + 1) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop log_lim).add_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with N hN
      rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hN) : 0 < Real.log N), one_mul]
      exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr N.le_succ)).trans
        (log_add_one_le_harmonic N)
    · filter_upwards [log_lim.eventually_gt_atTop 0] with N hN
      have hv := div_le_div_of_nonneg_right (harmonic_le_one_add_log N) hN.le
      rwa [add_div, div_self hN.ne'] at hv
  have hh := h.sub (low_limit k)
  rw [sub_zero] at hh
  refine hh.congr ?_
  intro N
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [high, part, Rat.cast_inv, Rat.cast_natCast, div_mul_eq_div_div, one_div]
  rcases lt_or_ge (Ω n) k with h | h
  · simp [h, h.not_ge]
  · simp [h, h.not_gt]

private lemma erdos_sum : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    Summable (fun n : {n : ℕ // Nat.IsAlmostPrime k n} => 1 / ((n : ℝ) * Real.log n)) ∧
    |(∑' n : {n : ℕ // Nat.IsAlmostPrime k n}, 1 / ((n : ℝ) * Real.log n)) - 1| ≤
      C * (20 / 33 : ℝ) ^ k := by
  refine ⟨constant * ∑' n, mass n, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  refine ⟨term_summable k, ?_⟩
  have h := le_of_tendsto (((level_limit k).sub (high_limit k)).abs.const_mul (r ^ k))
    (Eventually.of_forall (balance hk))
  rw [show (20 / 33 : ℝ) = r⁻¹ by norm_num [r], inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by unfold r; positivity), mul_comm]
  exact h

end

/-- Reindex the target sum by the indices. -/
private lemma tsum_reindex (k : ℕ) :
    (∑' n : almostPrimeIndexSet 1 [k], (1 : ℝ) / n) =
      ∑' i : {i : ℕ // Nat.IsAlmostPrime k i}, 1 / pr i := by
  have hp : Nat.IsAlmostPrime 1 = Nat.Prime := funext fun _ ↦ propext Nat.isAlmostPrime_one_iff
  have he : almostPrimeIndexSet 1 [k] =
      (fun i ↦ Nat.nth Nat.Prime (i - 1)) '' {i | Nat.IsAlmostPrime k i} := by
    ext n
    rw [mem_almostPrimeIndexSet_cons, hp]
    exact ⟨fun ⟨i, hi, _, h⟩ ↦ ⟨i, hi, h.symm⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, Nat.pos_of_ne_zero hi.1, h.symm⟩⟩
  have hinj : Set.InjOn (fun i ↦ Nat.nth Nat.Prime (i - 1)) {i | Nat.IsAlmostPrime k i} := by
    intro i hi j hj h
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    have hi0 := Nat.pos_of_ne_zero hi.1
    have hj0 := Nat.pos_of_ne_zero hj.1
    omega
  rw [he, tsum_image (fun n : ℕ ↦ (1 : ℝ) / n) hinj]
  rfl

/-- Pointwise comparison of `1 / p_i` with `1 / (i log i)`. -/
private lemma inv_sub_le {C i : ℝ} (hC : 0 ≤ C) (hi : 0 < i) {L x : ℝ} (hL : 0 < L)
    (h1 : |x - i * L| ≤ C * i * L ^ (1 / 8 : ℝ)) (h2 : 2 * C ≤ L ^ (7 / 8 : ℝ)) :
    |1 / x - 1 / (i * L)| ≤ 2 * C * (1 / (i * L ^ (15 / 8 : ℝ))) := by
  have h14 : L ^ (1 / 8 : ℝ) * L ^ (7 / 8 : ℝ) = L := by
    rw [← Real.rpow_add hL]; norm_num
  have h74 : L ^ (1 / 8 : ℝ) * L ^ (15 / 8 : ℝ) = L ^ 2 := by
    rw [← Real.rpow_add hL, show (1 / 8 + 15 / 8 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hq := Real.rpow_nonneg hL.le (1 / 8 : ℝ)
  have hs := Real.rpow_pos_of_pos hL (15 / 8 : ℝ)
  have hx : i * L / 2 ≤ x := by
    have := (abs_le.mp h1).1
    have : C * i * L ^ (1 / 8 : ℝ) ≤ i * L / 2 := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hi.le hq)
      nlinarith
    linarith
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hiL : 0 < i * L := mul_pos hi hL
  rw [div_sub_div _ _ hxpos.ne' hiL.ne', abs_div, abs_of_pos (mul_pos hxpos hiL), one_mul,
    mul_one, abs_sub_comm, div_le_iff₀ (mul_pos hxpos hiL),
    show 2 * C * (1 / (i * L ^ (15 / 8 : ℝ))) * (x * (i * L)) =
      2 * C * x * i * L / (i * L ^ (15 / 8 : ℝ)) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  calc |x - i * L| * (i * L ^ (15 / 8 : ℝ)) ≤ C * i * L ^ (1 / 8 : ℝ) * (i * L ^ (15 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * i * L * (i * L) := by rw [show C * i * L ^ (1 / 8 : ℝ) * (i * L ^ (15 / 8 : ℝ)) =
        C * i * i * (L ^ (1 / 8 : ℝ) * L ^ (15 / 8 : ℝ)) by ring, h74]; ring
    _ ≤ 2 * C * x * i * L := by
      have h := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * C * i * L)
      nlinarith

/-- Combination of the three estimates. -/
private lemma main_bound : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    |(∑' i : {i : ℕ // Nat.IsAlmostPrime k i}, 1 / pr i) - 1| ≤ C * (20 / 33 : ℝ) ^ k := by
  obtain ⟨C, hC, hnear⟩ := nth_prime_near
  obtain ⟨CF, hF⟩ := erdos_sum
  obtain ⟨CE, hE⟩ := weighted_sum
  have hL : Tendsto (fun i : ℕ => Real.log i) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL' : ∀ᶠ i : ℕ in atTop, 2 * C ≤ Real.log i ^ (7 / 8 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp hL).eventually_ge_atTop _
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hnear.and (hL'.and (hL.eventually_gt_atTop 0)))
  refine ⟨2 * C * |CE| + CF, ?_⟩
  filter_upwards [hF, hE,
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually_ge_atTop i₀]
    with k ⟨hFs, hFb⟩ ⟨hEs, hEb⟩ hk2
  have hEb' : (∑' n : {n : ℕ // Nat.IsAlmostPrime k n},
      1 / ((n : ℝ) * Real.log n ^ (15 / 8 : ℝ))) ≤ |CE| * (20 / 33 : ℝ) ^ k := by
    exact hEb.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by norm_num)
      (by norm_num) k) (by positivity) (abs_nonneg _))
  have hb : ∀ i : {i : ℕ // Nat.IsAlmostPrime k i},
      ‖1 / pr i - 1 / ((i : ℝ) * Real.log i)‖ ≤
        2 * C * (1 / ((i : ℝ) * Real.log i ^ (15 / 8 : ℝ))) := by
    intro i
    have hpow := ArithmeticFunction.pow_cardFactors_le_of_le_prime_dvd i.2.1 zero_le_two
      fun p hp _ => by exact_mod_cast hp.two_le
    rw [i.2.2] at hpow
    obtain ⟨h1, h2, h3⟩ := hi₀ i (hk2.trans (by exact_mod_cast hpow))
    exact inv_sub_le hC.le (by exact_mod_cast Nat.pos_of_ne_zero i.2.1) h3 h1 h2
  have hd := (hEs.mul_left (2 * C)).of_norm_bounded hb
  have hsplit : (∑' i : {i : ℕ // Nat.IsAlmostPrime k i}, 1 / pr i) =
      (∑' i : {i : ℕ // Nat.IsAlmostPrime k i}, (1 / pr i - 1 / ((i : ℝ) * Real.log i))) +
        ∑' i : {i : ℕ // Nat.IsAlmostPrime k i}, 1 / ((i : ℝ) * Real.log i) := by
    rw [← hd.tsum_add hFs]; simp
  have hdb := tsum_of_norm_bounded ((hEs.hasSum).mul_left (2 * C)) hb
  rw [hsplit, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [← Real.norm_eq_abs]
  have hr : (0 : ℝ) ≤ (20 / 33 : ℝ) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hEb' (by positivity : (0 : ℝ) ≤ 2 * C)]

private lemma rate_le_exp : (fun k : ℕ => (20 / 33 : ℝ) ^ k) =O[atTop]
    fun k : ℕ => Real.exp (-(k : ℝ) / 2) := by
  have hlog : Real.log (20 / 33) ≤ -1 / 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp (1 / 2) ≤ 33 / 20 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  refine IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    ← Real.exp_log (show (0 : ℝ) < 20 / 33 by norm_num), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

end AlmostPrimeIndexPrimeReciprocal

open AlmostPrimeIndexPrimeReciprocal in
/-- **Reciprocal sum of the primes of $k$-almost prime index.** For $k \ge 0$ let $N_{1k}$ be
the set of primes $p_i$ (indexed from $p_1 = 2$) whose index $i$ is a $k$-almost prime, that is,
has exactly $k$ prime factors counted with multiplicity. Then
$\sum_{n \in N_{1k}} 1/n = 1 + O(e^{-k/2})$ as $k \to \infty$.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 7 (`integers-2024-A99-thm-7`). -/
public theorem tsum_inv_primes_of_almostPrime_index_sub_one_isBigO :
    (fun k : ℕ => (∑' n : almostPrimeIndexSet 1 [k], (1 : ℝ) / n) - 1)
      =O[atTop] fun k : ℕ => Real.exp (-(k : ℝ) / 2) := by
  obtain ⟨C, hC⟩ := main_bound
  refine (IsBigO.of_bound C ?_).trans rate_le_exp
  filter_upwards [hC] with k h
  rw [tsum_reindex k, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact h

end MetaMathlibExt
