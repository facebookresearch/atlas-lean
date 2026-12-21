/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.NumberTheory.DistinctMultiplesInterval
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.NumberTheory.SmoothNumbers
import MathlibExt.NumberTheory.DistinctMultiplesIntervalMul
import MathlibExt.NumberTheory.PrimeNumberTheorem
import MathlibExt.NumberTheory.PrimeCounting.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal intervals containing distinct multiples

In the upper bound, give an edge from `i` to `p * i` weight `log p`. Its total weight at
an output `y` is at most `log y`, since the product of its distinct prime factors divides `y`.

For the lower bound, maximize `Ψ(x, Y) / xˢ` over integer scales, where `Ψ` counts smooth
numbers. The mean of each prime valuation is bounded by its geometric tail. This places the
maximizing scale well below `n`, so it can be dilated to an obstruction at `n`. Taking
`Y` asymptotic to `4 log n / log log n` gives the constant `2 / √e`.
-/

open Finset Filter Real
open scoped Asymptotics Topology

namespace MetaMathlibExt

private lemma theta_dyadic (a : ℝ) (ha : 0 < a) : ∀ᶠ u : ℕ in atTop,
    (1 - a) * u ≤ ∑ p ∈ (2 * u).primesLE \ u.primesLE, log p := by
  have hf := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have hp := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
  have hθ := Chebyshev.theta_isEquivalent_of_primeCounting_isEquivalent
    ((hp.comp_tendsto (tendsto_nat_floor_atTop (α := ℝ))).trans (hf.div (hf.log tendsto_id)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hθ.isLittleO.bound (show 0 < a / 3 by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop N] with u hu
  have h₁ := hN u hu
  have h₂ := hN (2 * u) (by linarith [u.cast_nonneg (α := ℝ)])
  change ‖Chebyshev.theta u - u‖ ≤ _ * ‖(u : ℝ)‖ at h₁
  change ‖Chebyshev.theta (2 * u) - 2 * u‖ ≤ _ * ‖2 * (u : ℝ)‖ at h₂
  rw [Real.norm_eq_abs, abs_le, Real.norm_of_nonneg u.cast_nonneg] at h₁
  rw [Real.norm_eq_abs, abs_le, Real.norm_of_nonneg (by positivity)] at h₂
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono (show u ≤ 2 * u by omega)),
    ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log]
  push_cast
  linarith [h₁.2, h₂.1]

-- A set of inputs carries at least its cardinality times the row budget. Interchanging the
-- sums bounds this by the same budget times the number of outputs; this is Hall's condition.
private lemma prime_matching {m M : ℕ} (hM : 1 < M)
    (hrow : ∀ i : Fin m, log (2 * (M : ℝ)) ≤
      ∑ p ∈ (2 * (M / (i.val + 1))).primesLE \ (M / (i.val + 1)).primesLE, log p) :
    distinctMultiplesIntervalLength m M ≤ M := by
  classical
  let v (i : Fin m) := i.val + 1
  let P (i : Fin m) := (2 * (M / v i)).primesLE \ (M / v i).primesLE
  let R (i : Fin m) := (P i).image (fun p => p * v i)
  have hv (i : Fin m) : 0 < v i := Nat.succ_pos _
  have edge {i : Fin m} {y : ℕ} (hy : y ∈ R i) :
      M < y ∧ y ≤ 2 * M ∧ y / v i ∈ y.primeFactors ∧ y / v i * v i = y := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨hh, hl⟩ := mem_sdiff.mp hp
    obtain ⟨hh, hprime⟩ := Nat.mem_primesLE.mp hh
    have hlow : M / v i < p := lt_of_not_ge fun he => hl (Nat.mem_primesLE.mpr ⟨he, hprime⟩)
    rw [Nat.mul_div_cancel _ (hv i)]
    refine ⟨(Nat.div_lt_iff_lt_mul (hv i)).mp hlow, ?_,
      Nat.mem_primeFactors.mpr ⟨hprime, dvd_mul_right _ _, (Nat.mul_pos hprime.pos (hv i)).ne'⟩,
        rfl⟩
    calc
      _ ≤ 2 * (M / v i) * v i := Nat.mul_le_mul_right _ hh
      _ ≤ 2 * M := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  let w (i : Fin m) (y : ℕ) := if y ∈ R i then log (y / v i : ℕ) else 0
  let C := log (2 * (M : ℝ))
  have hMr : (1 : ℝ) < M := by exact_mod_cast hM
  have hC : 0 < C := log_pos (by linarith)
  obtain ⟨f, hf, hR⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp (by
    intro s
    let t := s.biUnion R
    have row (i) (hi : i ∈ s) : C ≤ ∑ y ∈ t, w i y := calc
      C ≤ ∑ p ∈ P i, log p := hrow i
      _ = ∑ y ∈ R i, w i y := by
        rw [show R i = _ from rfl, Finset.sum_image (
          fun a _ b _ he => Nat.eq_of_mul_eq_mul_right (hv i) he)]
        apply sum_congr rfl
        intro p hp
        simp [w, show p * v i ∈ R i from mem_image_of_mem _ hp, Nat.mul_div_cancel _ (hv i)]
      _ = _ := sum_subset (fun y hy => mem_biUnion.mpr ⟨i, hi, hy⟩)
        (fun y _ hy => by simp only [w, ite_eq_right hy])
    have col (y) (hy : y ∈ t) : ∑ i ∈ s, w i y ≤ C := by
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp hy
      let b := s.filter fun i => y ∈ R i
      have hinj : Set.InjOn (fun i : Fin m => y / v i) b := by
        intro i hi j hj he
        have h₁ := edge (mem_filter.mp hi).2
        have h₂ := edge (mem_filter.mp hj).2
        change y / v i = y / v j at he
        rw [he] at h₁
        exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left
          (Nat.prime_of_mem_primeFactors h₂.2.2.1).pos (h₁.2.2.2.trans h₂.2.2.2.symm)))
      calc
        _ = ∑ i ∈ b, log (y / v i : ℕ) := by simp [b, sum_filter, w]
        _ = ∑ p ∈ b.image (fun i => y / v i), log p := by rw [sum_image hinj]
        _ ≤ ∑ p ∈ y.primeFactors, log p := by
          apply sum_le_sum_of_subset_of_nonneg
          · rintro _ hp
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
            exact (edge (mem_filter.mp hi).2).2.2.1
          · intro p hp _
            exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
        _ = log ((∏ p ∈ y.primeFactors, p : ℕ) : ℝ) := by
          push_cast
          exact (Real.log_prod (fun p hp => by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)).symm
        _ ≤ C := by
          apply log_le_log
            (by exact_mod_cast prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
          exact_mod_cast (Nat.le_of_dvd ((Nat.zero_le M).trans_lt (edge hj).1)
            (Nat.prod_primeFactors_dvd y)).trans (edge hj).2.1
    have h : (s.card : ℝ) * C ≤ (t.card : ℝ) * C := calc
      _ = ∑ _i ∈ s, C := by simp
      _ ≤ _ := sum_le_sum row
      _ = _ := sum_comm
      _ ≤ ∑ _y ∈ t, C := sum_le_sum col
      _ = _ := by simp
    exact_mod_cast (le_of_mul_le_mul_right h hC))
  apply distinctMultiplesIntervalLength_le_iff.mpr
  refine ⟨f, hf, fun i => ?_⟩
  have H := edge (hR i)
  exact ⟨H.1, by omega, ⟨_, by rw [mul_comm]; exact H.2.2.2.symm⟩⟩

-- Round up to a multiple of K to use the diagonal-to-shifted inequality; then restrict
-- the resulting matching back to its first n inputs.
private lemma upper_fin {n K : ℕ} (hK : 1 < K) {a : ℝ} (ha : a ≤ 1)
    (hrow : ∀ u : ℕ, K ^ 2 ≤ u → (1 - a) * u ≤ ∑ p ∈ (2 * u).primesLE \ u.primesLE, log p)
    (hcap : log (2 * ((K ^ 2 * (n / K + 1) : ℕ) : ℝ)) ≤ (1 - a) * (K : ℝ) ^ 2) :
    distinctMultiplesIntervalLength n n ≤ 2 * (K ^ 2 * (n / K + 1)) := by
  let m := n / K + 1
  have hnK : n ≤ K * m := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mp (Nat.lt_succ_self (n / K))
    simpa [m, mul_comm] using this.le
  have hm : 0 < m := Nat.succ_pos _
  have hM : 1 < K ^ 2 * m := by nlinarith [Nat.mul_le_mul_left (K ^ 2) hm]
  have hs : distinctMultiplesIntervalLength m (K ^ 2 * m) ≤ K ^ 2 * m := by
    apply prime_matching hM
    intro i
    have hu : K ^ 2 ≤ K ^ 2 * m / (i.val + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (Nat.mul_le_mul_left _ i.isLt)
    exact hcap.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by linarith)).trans
      (hrow _ hu))
  have hmul := distinctMultiplesIntervalLength_mul_le (by omega : 0 < K) hm
  obtain ⟨f, hf, h⟩ :=
    hasDistinctMultiplesInInterval_distinctMultiplesIntervalLength (K * m) (K * m)
  apply distinctMultiplesIntervalLength_le_iff.mpr
  refine ⟨fun i => f (Fin.castLE hnK i), hf.comp (Fin.castLE_injective _), fun i => ?_⟩
  obtain ⟨hl, hh, hd⟩ := h (Fin.castLE hnK i)
  change n < f (Fin.castLE hnK i) ∧ f (Fin.castLE hnK i) ≤ n + 2 * (K ^ 2 * m) ∧ _
  exact ⟨hnK.trans_lt hl, by omega, hd⟩

private lemma diag_upper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (distinctMultiplesIntervalLength n n : ℝ) < (2 + ε) * n * sqrt (log n) := by
  let a := min (ε / 16) (1 / 16)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : a ≤ 1 / 16 := min_le_right _ _
  have haε : 16 * a ≤ ε := by linarith [show a ≤ ε / 16 from min_le_left _ _]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (theta_dyadic a ha)
  have hnTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxTop := tendsto_log_atTop.comp hnTop
  have htTop := tendsto_sqrt_atTop.comp hxTop
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < a / 8 by positivity)
  filter_upwards [eventually_ge_atTop 2, htTop.eventually_ge_atTop (2 + N + 1 / a : ℝ),
    hxTop.eventually_ge_atTop (16 / a), hnTop.eventually hlog, hxTop.eventually hlog]
    with n hn ht hx hxn hlx
  let x := log (n : ℝ)
  let t := sqrt x
  change 2 + (N : ℝ) + 1 / a ≤ t at ht
  change 16 / a ≤ x at hx
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht1 : 1 ≤ t := by linarith [div_pos zero_lt_one ha, N.cast_nonneg (α := ℝ)]
  have hx0 : 0 < x := (div_pos (by norm_num) ha).trans_le hx
  have htsq : t ^ 2 = x := Real.sq_sqrt hx0.le
  have htx : t ≤ x := by nlinarith [sq_nonneg (t - 1)]
  change ‖x‖ ≤ _ * ‖(n : ℝ)‖ at hxn
  change ‖log x‖ ≤ _ * ‖x‖ at hlx
  rw [Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg hn'.le] at hxn
  rw [Real.norm_of_nonneg hx0.le] at hlx
  have hlogx := (le_abs_self (log x)).trans hlx
  let K := ⌈(1 + 3 * a) * t⌉₊
  have hKlo : (1 + 3 * a) * t ≤ K := Nat.le_ceil _
  have hat : 1 ≤ a * t := by
    have hi : 1 / a ≤ t := by linarith [N.cast_nonneg (α := ℝ)]
    linarith [(div_le_iff₀ ha).mp hi]
  have hKhi : (K : ℝ) ≤ (1 + 4 * a) * t := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ (1 + 3 * a) * t by positivity)
    change (K : ℝ) < _ at hh
    linarith
  have hK : 1 < K := by exact_mod_cast (show (1 : ℝ) < K by nlinarith)
  have hKx : (K : ℝ) ≤ 2 * x := by nlinarith [mul_le_mul_of_nonneg_right ha' (by linarith : 0 ≤ t)]
  have hKn : (K : ℝ) ≤ a * n := by linarith
  have hKN : N ≤ K ^ 2 := by
    have hlo : (N : ℝ) ≤ K := by nlinarith [div_pos zero_lt_one ha]
    exact (show N ≤ K by exact_mod_cast hlo).trans
      (by rw [sq]; exact Nat.le_mul_of_pos_left K (by omega))
  let m := n / K + 1
  have hKm : K * m ≤ n + K := by
    dsimp only [m]; rw [Nat.mul_add, mul_one, mul_comm K (n / K)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hKmr : (K : ℝ) * m ≤ (1 + a) * n := by
    have h : (K : ℝ) * m ≤ n + K := by exact_mod_cast hKm
    linarith
  have hM : 2 * ((K ^ 2 * m : ℕ) : ℝ) ≤ (8 * x) * n := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hKmr (K.cast_nonneg (α := ℝ)),
      mul_le_mul_of_nonneg_right hKx (by positivity : (0 : ℝ) ≤ (1 + a) * n),
      mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ x * n)]
  have hcap : log (2 * ((K ^ 2 * m : ℕ) : ℝ)) ≤ (1 - a) * (K : ℝ) ^ 2 := by
    have hm : 0 < m := Nat.succ_pos _
    have h := log_le_log (by positivity) hM
    rw [log_mul (by positivity) hn'.ne', log_mul (by norm_num) hx0.ne'] at h
    have hx16 : 16 ≤ x * a := (div_le_iff₀ ha).mp hx
    have hbase : (1 + 3 * a) ^ 2 * x ≤ (K : ℝ) ^ 2 := by
      rw [← htsq, ← mul_pow]
      gcongr
    have hz : 1 + 2 * a ≤ (1 - a) * (1 + 3 * a) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 3 - 9 * a by linarith)]
    change _ ≤ _ + _ + x at h
    nlinarith only [h, hlogx, hx16, log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num),
      mul_le_mul_of_nonneg_right hz hx0.le,
      mul_le_mul_of_nonneg_left hbase (show 0 ≤ 1 - a by linarith)]
  have hfin := upper_fin (n := n) hK (by linarith : a ≤ 1) (fun u hu => hN u (hKN.trans hu)) hcap
  have hr : (distinctMultiplesIntervalLength n n : ℝ) ≤ 2 * ((K : ℝ) ^ 2 * m) := by
    exact_mod_cast hfin
  have hc : 2 * (1 + 4 * a) * (1 + a) < 2 + ε := by
    nlinarith [mul_le_mul_of_nonneg_right ha' ha.le]
  change _ < (2 + ε) * n * t
  nlinarith only [hr, mul_le_mul_of_nonneg_left hKmr (K.cast_nonneg (α := ℝ)),
    mul_le_mul_of_nonneg_right hKhi (by positivity : 0 ≤ (1 + a) * n),
    mul_lt_mul_of_pos_right hc (by positivity : 0 < (n : ℝ) * t)]

-- The extremal smooth-number count supplies a scale at which the lower shell has more
-- elements than its possible images. Work with real cutoffs to retain the endpoints.
private noncomputable def sm (Y : ℕ) (x : ℝ) : Finset ℕ :=
  Nat.smoothNumbersUpTo ⌊x⌋₊ (Y + 1)

private lemma sm_mem {Y m : ℕ} {x : ℝ} (hx : 0 ≤ x) : m ∈ sm Y x ↔
    0 < m ∧ (m : ℝ) ≤ x ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ Y := by
  rw [sm, Nat.mem_smoothNumbersUpTo, Nat.le_floor_iff hx, Nat.mem_smoothNumbers']
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨?_, h, fun p hpr hd => Nat.le_of_lt_succ (hp p hpr hd)⟩
    by_contra! hm
    have he : m = 0 := by omega
    obtain ⟨p, hpY, hpr⟩ := Nat.exists_infinite_primes (Y + 1)
    exact (hp p hpr (he ▸ dvd_zero _)).not_ge hpY
  · rintro ⟨-, h, hp⟩
    exact ⟨h, fun p hpr hd => Nat.lt_succ_of_le (hp p hpr hd)⟩

private lemma sm_mono {Y : ℕ} {x z : ℝ} (h : x ≤ z) : sm Y x ⊆ sm Y z := by
  intro m hm
  rw [sm, Nat.mem_smoothNumbersUpTo] at hm ⊢
  exact ⟨hm.1.trans (Nat.floor_mono h), hm.2⟩

private lemma maximal_scale (Y B : ℕ) (hB : 1 ≤ B) (s : ℝ) (hs : 0 < s) :
    ∃ x : ℕ, 0 < x ∧ x ≤ B ∧ ∀ z : ℝ, 0 < z → z ≤ B →
      ((sm Y z).card : ℝ) ≤ (sm Y x).card * exp (s * (log z - log x)) := by
  classical
  let score (k : ℕ) := ((sm Y k).card : ℝ) / exp (s * log k)
  obtain ⟨x, hx, hmax⟩ := (Icc 1 B).exists_max_image score ⟨1, mem_Icc.mpr ⟨le_rfl, hB⟩⟩
  obtain ⟨hx1, hxb⟩ := mem_Icc.mp hx
  refine ⟨x, hx1, hxb, fun z hz hzb => ?_⟩
  let k := ⌊z⌋₊
  have he : sm Y z = sm Y k := by simp [sm, k]
  rw [he]
  by_cases hk : k = 0
  · rw [hk, show sm Y (0 : ℕ) = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      have H := (sm_mem (show (0 : ℝ) ≤ (0 : ℕ) by simp)).mp hm
      have : m ≤ 0 := by exact_mod_cast H.2.1
      omega, card_empty, Nat.cast_zero]
    positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hkz : (k : ℝ) ≤ z := Nat.floor_le hz.le
  have h := hmax k (mem_Icc.mpr ⟨by omega, by exact_mod_cast hkz.trans hzb⟩)
  dsimp only [score] at h
  rw [div_le_div_iff₀ (exp_pos _) (exp_pos _)] at h
  rw [mul_sub, exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (log_le_log hk' hkz) hs.le)) (Nat.cast_nonneg _))

private lemma log_factor_sum {m Y : ℕ} {x : ℝ} (hx : 0 ≤ x) (hm : m ∈ sm Y x) :
    log m = ∑ p ∈ Y.primesLE, (m.factorization p : ℝ) * log p := by
  have hm' := (sm_mem hx).mp hm
  have hs : m.primeFactors ⊆ Y.primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨hm'.2.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
      Nat.prime_of_mem_primeFactors hp⟩
  have he : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm'.1.ne'
  conv_lhs => rw [he, Real.log_prod (fun p hp => pow_ne_zero _
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp_rw [log_pow]
  apply sum_subset hs
  intro p _ hp
  have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [hz]

-- On a finite set, the sum of a natural-valued function is the sum of its tail counts.
-- Geometric tails bound the latter sum without a passage to an infinite series.
private lemma geometric_tails (S : Finset ℕ) (f : ℕ → ℕ) {D b : ℝ} (hD : 0 ≤ D) (hb : 0 < b)
    (ht : ∀ j : ℕ, (((S.filter (fun m => j < f m)).card : ℕ) : ℝ) ≤
      D * exp (-((j + 1 : ℕ) : ℝ) * b)) :
    (∑ m ∈ S, (f m : ℝ)) * b ≤ D := by
  classical
  let J := S.sup f
  have hsum : (∑ m ∈ S, (f m : ℝ)) = ∑ j ∈ range J, ((S.filter (fun m => j < f m)).card : ℝ) := by
    simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have he : (range J).filter (fun j => j < f m) = range (f m) := by
      ext j; simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun h => h.trans_le (le_sup hm)
    have hcard := congrArg (fun k : ℕ => (k : ℝ)) (congrArg card he)
    simpa only [card_filter, card_range, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      using hcard.symm
  have hgeom (k : ℕ) : (∑ j ∈ range k, exp (-((j + 1 : ℕ) : ℝ) * b)) * (exp b - 1) =
      1 - exp (-(k : ℝ) * b) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih]
      push_cast
      have he : exp (-((k : ℝ) + 1) * b) * exp b = exp (-(k : ℝ) * b) := by
        rw [← exp_add]; congr 1; ring
      linarith only [he]
  have hsum' := sum_le_sum (s := range J) (fun j _ => ht j)
  rw [← hsum, ← mul_sum] at hsum'
  have hpos : 0 ≤ ∑ j ∈ range J, exp (-((j + 1 : ℕ) : ℝ) * b) :=
    sum_nonneg (fun _ _ => (exp_pos _).le)
  have hsmall : (∑ j ∈ range J, exp (-((j + 1 : ℕ) : ℝ) * b)) * b ≤ 1 := by
    nlinarith only [hgeom J, exp_pos (-(J : ℝ) * b),
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) hpos]
  nlinarith only [mul_le_mul_of_nonneg_right hsum' hb.le, mul_le_mul_of_nonneg_left hsmall hD]

-- At a maximizing scale, the fraction divisible by p^j is at most p^(-sj). Thus the
-- mean of s log m is at most π(Y). Meanwhile, at most exp(-A) of the mass lies below
-- x exp(-A/s). Combining these two estimates gives an upper bound on s log x.
private lemma size_at_max {Y B x : ℕ} (hx : 0 < x) (hxb : x ≤ B) {s A : ℝ} (hs : 0 < s) (hA : 0 < A)
    (hmax : ∀ z : ℝ, 0 < z → z ≤ B →
      ((sm Y z).card : ℝ) ≤ (sm Y x).card * exp (s * (log z - log x))) :
    s * log x ≤ A + (Y.primeCounting : ℝ) / (1 - exp (-A)) := by
  classical
  let S := sm Y x
  let C : ℝ := S.card
  have hxr : 0 < (x : ℝ) := by exact_mod_cast hx
  have h1 : 1 ∈ S := (sm_mem hxr.le).mpr ⟨by decide, by exact_mod_cast hx,
    fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  have hlog (p : ℕ) (hp : p ∈ Y.primesLE) :
      (∑ m ∈ S, (m.factorization p : ℝ)) * (s * log p) ≤ C := by
    have hpp := (Nat.mem_primesLE.mp hp).2
    apply geometric_tails S _ hC.le (mul_pos hs (log_pos (by exact_mod_cast hpp.one_lt)))
    intro j
    let q := p ^ (j + 1)
    have hq : 0 < q := pow_pos hpp.pos _
    have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
    have hin {m : ℕ} (h : m ∈ S.filter (fun m => j < m.factorization p)) : q ∣ m :=
      (hpp.pow_dvd_iff_le_factorization ((sm_mem hxr.le).mp (mem_filter.mp h).1).1.ne').mpr
        (mem_filter.mp h).2
    have hcard := card_le_card_of_injOn (fun m : ℕ => m / q)
      (s := S.filter (fun m => j < m.factorization p)) (t := sm Y (x / (q : ℝ))) (by
        intro m hm
        have h := (sm_mem hxr.le).mp (mem_filter.mp hm).1
        have he := Nat.div_mul_cancel (hin hm)
        apply (sm_mem (by positivity)).mpr
        refine ⟨Nat.div_pos (Nat.le_of_dvd h.1 (hin hm)) hq, (le_div_iff₀ hqr).mpr ?_,
          fun r hr hd => h.2.2 r hr (hd.trans (Nat.div_dvd_of_dvd (hin hm)))⟩
        exact_mod_cast he.le.trans (show m ≤ x by exact_mod_cast h.2.1)) (by
        intro m hm n hn he
        exact (Nat.div_mul_cancel (hin hm)).symm.trans
          ((congrArg (· * q) he).trans (Nat.div_mul_cancel (hin hn))))
    have hbound := hmax ((x : ℝ) / q) (by positivity)
      ((div_le_self hxr.le (by exact_mod_cast hq)).trans (by exact_mod_cast hxb))
    rw [Real.log_div hxr.ne' hqr.ne'] at hbound
    have hlq : log (q : ℝ) = (j + 1 : ℕ) * log p := by simp [q, Real.log_pow]
    rw [hlq] at hbound
    dsimp only [C, S]
    convert (show ((S.filter (fun m => j < m.factorization p)).card : ℝ) ≤ _ by
      exact_mod_cast hcard).trans hbound using 1
    ring_nf
  have htot : s * (∑ m ∈ S, log m) ≤ C * Y.primeCounting := calc
    _ = ∑ p ∈ Y.primesLE, (∑ m ∈ S, (m.factorization p : ℝ)) * (s * log p) := by
      rw [sum_congr rfl (fun m hm => log_factor_sum hxr.le hm), sum_comm, mul_sum]
      apply sum_congr rfl; intro p _
      rw [sum_mul, mul_sum]
      apply sum_congr rfl; intro m _; ring
    _ ≤ ∑ _p ∈ Y.primesLE, C := sum_le_sum hlog
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting, mul_comm]
  let z := (x : ℝ) * exp (-A / s)
  have hz : 0 < z := mul_pos hxr (exp_pos _)
  have hzx : z ≤ x := by
    apply (mul_le_of_le_one_right hxr.le)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) hs.le)
  have hlz : log z = log x - A / s := by
    dsimp only [z]
    rw [log_mul hxr.ne' (exp_pos _).ne', log_exp]; ring
  have hsz := hmax z hz (hzx.trans (by exact_mod_cast hxb))
  have hE : s * (log z - log x) = -A := by rw [hlz]; field_simp; ring
  rw [hE] at hsz
  have hden : 0 < 1 - exp (-A) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  by_cases hsign : log z ≤ 0
  · rw [hlz] at hsign
    have := (le_div_iff₀ hs).mp (show log x ≤ A / s by linarith)
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) Y.primeCounting) hden.le]
  have hsub : sm Y z ⊆ S := sm_mono hzx
  have hl : ∀ m ∈ S \ sm Y z, log z ≤ log m := by
    intro m hm
    obtain ⟨hm, hnz⟩ := mem_sdiff.mp hm
    have h := (sm_mem hxr.le).mp hm
    exact log_le_log hz (le_of_not_ge (fun hle => hnz ((sm_mem hz.le).mpr ⟨h.1, hle, h.2.2⟩)))
  have hsum : ((S \ sm Y z).card : ℝ) * log z ≤ ∑ m ∈ S, log m := calc
    _ = ∑ _m ∈ S \ sm Y z, log z := by simp
    _ ≤ _ := sum_le_sum hl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun m hm _ => log_nonneg (by exact_mod_cast ((sm_mem hxr.le).mp hm).1))
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)] at hsum
  change _ ≤ C * _ at hsz
  change (C - _) * _ ≤ _ at hsum
  have hfin : C * ((1 - exp (-A)) * (s * log z)) ≤ C * Y.primeCounting := by
    nlinarith only [htot, mul_le_mul_of_nonneg_left hsum hs.le,
      mul_le_mul_of_nonneg_right hsz (mul_nonneg hs.le (le_of_not_ge hsign))]
  have hfin' := (mul_le_mul_iff_right₀ hC).mp hfin
  suffices hh : s * log x - A ≤ (Y.primeCounting : ℝ) / (1 - exp (-A)) by linarith
  apply (le_div_iff₀ hden).mpr
  rw [hlz] at hfin'
  have hcancel := div_mul_cancel₀ A hs.ne'
  nlinarith only [hfin', hcancel, congrArg (· * exp (-A)) hcancel]

-- Divide the assigned multiple of d*i by d. If i > T*x/Y, its multiplier is at most Y,
-- so it cannot leave the smooth numbers. The assignments are distinct even after division.
private lemma shell_card {n L Y x d : ℕ} {T : ℝ} (hx : 0 < x) (hd : 0 < d) (hY : 0 < Y)
    (hT : 1 ≤ T) (hTy : T ≤ Y) (hdx : d * x ≤ n) (hcap : (n : ℝ) + L ≤ d * (T * x))
    (h : HasDistinctMultiplesInInterval n n L) :
    2 * ((sm Y x).card : ℝ) ≤ (sm Y (T * x)).card + (sm Y (T * x / Y)).card := by
  classical
  obtain ⟨f, hf, hmem⟩ := h
  have hxr : 0 < (x : ℝ) := by exact_mod_cast hx
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hyr : 0 < (Y : ℝ) := by exact_mod_cast hY
  let S := sm Y x \ sm Y (T * x / Y)
  let idx (i : S) : Fin n := ⟨d * i.val - 1, by
    have hi := (sm_mem hxr.le).mp (mem_sdiff.mp i.property).1
    have hi' : i.val ≤ x := by exact_mod_cast hi.2.1
    have := (Nat.mul_le_mul_left d hi').trans hdx
    have := Nat.mul_pos hd hi.1
    omega⟩
  have hidx (i : S) : (idx i).val + 1 = d * i.val := by
    have := Nat.mul_pos hd ((sm_mem hxr.le).mp (mem_sdiff.mp i.property).1).1
    dsimp [idx]; omega
  have hi_inj : Function.Injective idx := by
    intro i j he
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hd ((hidx i).symm.trans
      ((congrArg (fun k : Fin n => k.val + 1) he).trans (hidx j))))
  let g (i : S) := f (idx i) / d
  have gspec (i : S) : g i ∈ sm Y (T * x) \ sm Y x ∧ g i * d = f (idx i) := by
    have hi := (sm_mem hxr.le).mp (mem_sdiff.mp i.property).1
    obtain ⟨hlo, hhi, hdvd⟩ := hmem (idx i)
    rw [hidx] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have he : f (idx i) = (i.val * q) * d := hq.trans (by ring)
    have hg : g i = i.val * q := by simp [g, he, Nat.mul_div_cancel _ hd]
    have hxg : x < g i := (Nat.mul_lt_mul_right hd).mp (by
      rw [hg, ← he]; simpa [mul_comm] using hdx.trans_lt hlo)
    have hg' : (g i : ℝ) ≤ T * x := by
      apply le_of_mul_le_mul_left ?_ hdr
      rw [mul_comm (d : ℝ)]; apply le_trans _ hcap
      exact_mod_cast (show g i * d ≤ n + L by rw [hg, ← he]; exact hhi)
    have hloi : T * x / Y < i.val := lt_of_not_ge (fun he' => (mem_sdiff.mp i.property).2
      ((sm_mem (by positivity)).mpr ⟨hi.1, he', hi.2.2⟩))
    have hqY : q ≤ Y := by
      by_contra! hqY
      have he' : T * x < (i.val : ℝ) * Y := (div_lt_iff₀ hyr).mp hloi
      rw [hg, Nat.cast_mul] at hg'
      have hi' : (0 : ℝ) < i.val := by exact_mod_cast hi.1
      linarith [mul_lt_mul_of_pos_left (show (Y : ℝ) < q by exact_mod_cast hqY) hi']
    refine ⟨mem_sdiff.mpr ⟨(sm_mem (by positivity)).mpr ⟨by omega, hg', fun p hp hp' => ?_⟩,
      fun hsm => hxg.not_ge (by exact_mod_cast ((sm_mem hxr.le).mp hsm).2.1)⟩, by rw [hg, ← he]⟩
    rw [hg] at hp'
    rcases hp.dvd_mul.mp hp' with hi' | hq'
    · exact hi.2.2 p hp hi'
    · have hqpos : 0 < q := by
        by_contra! hq0
        have : q = 0 := by omega
        simp [hg, this] at hxg
      exact (Nat.le_of_dvd hqpos hq').trans hqY
  have hc := card_le_card_of_injOn g (s := univ) (t := sm Y (T * x) \ sm Y x)
    (fun i _ => (gspec i).1) (fun i _ j _ he => hi_inj (hf ((gspec i).2.symm.trans
        ((congrArg (· * d) he).trans (gspec j).2))))
  have h₁ : sm Y (T * x / Y) ⊆ sm Y x := sm_mono ((div_le_iff₀ hyr).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hTy hxr.le]))
  have h₂ : sm Y x ⊆ sm Y (T * x) := sm_mono (by nlinarith [mul_le_mul_of_nonneg_right hT hxr.le])
  simp only [card_univ, Fintype.card_coe, S, card_sdiff_of_subset h₁, card_sdiff_of_subset h₂] at hc
  exact_mod_cast (show 2 * (sm Y x).card ≤ (sm Y (T * x)).card + (sm Y (T * x / Y)).card by
    have := card_le_card h₁; have := card_le_card h₂; omega)

-- The normalized sizes of the two possible shells involve exponentials symmetric about
-- s(t - y/2). The Gaussian bound for cosh controls their sum with the sharp quadratic term.
private lemma shell_exp {t y s : ℝ} (hs : 0 < s) (h : t < y / 2 - s * y ^ 2 / 8) :
    exp (s * t) + exp (s * (t - y)) < 2 := by
  have he : exp (s * t) + exp (s * (t - y)) = 2 * exp (s * (t - y / 2)) * cosh (s * y / 2) := by
    rw [Real.cosh_eq]
    have H (a b c : ℝ) : 2 * a * ((b + c) / 2) = a * b + a * c := by ring
    rw [H, ← exp_add, ← exp_add]
    rw [show s * (t - y / 2) + s * y / 2 = s * t by ring,
      show s * (t - y / 2) + -(s * y / 2) = s * (t - y) by ring]
  rw [he]
  have hb := Real.cosh_le_exp_half_sq (s * y / 2)
  have hh : s * (t - y / 2) + (s * y / 2) ^ 2 / 2 < 0 := by
    nlinarith only [mul_lt_mul_of_pos_left h hs]
  calc
    _ ≤ 2 * exp (s * (t - y / 2)) * exp ((s * y / 2) ^ 2 / 2) := by gcongr
    _ < 2 := by rw [mul_assoc, ← exp_add]; linarith [exp_lt_one_iff.mpr hh]

-- The slack A controls the contribution of small elements to the mean logarithm.
private lemma lower_fin {n Y : ℕ} {T s A : ℝ} (hn : 0 < n) (hY : 0 < Y)
    (hT : 1 ≤ T) (hTY : T ≤ Y) (hs : 0 < s) (hA : 0 < A) {X : ℝ} (hX : 0 < X)
    (hsize : A + (Y.primeCounting : ℝ) / (1 - exp (-A)) ≤ s * log X)
    (hTX : T * X ≤ n) (hgap : log T < log Y / 2 - s * (log Y) ^ 2 / 8) :
    T * ((n : ℝ) - X) - n < distinctMultiplesIntervalLength n n := by
  by_contra! hf
  let L := distinctMultiplesIntervalLength n n
  obtain ⟨x, hx, hxb, hmax⟩ := maximal_scale Y n hn s hs
  have hxr : 0 < (x : ℝ) := by exact_mod_cast hx
  have hyr : 0 < (Y : ℝ) := by exact_mod_cast hY
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hxX : (x : ℝ) ≤ X := (log_le_log_iff hxr hX).mp
    ((mul_le_mul_iff_right₀ hs).mp ((size_at_max hx hxb hs hA hmax).trans hsize))
  let d := n / x
  have hd : 0 < d := Nat.div_pos hxb hx
  have hdx : d * x ≤ n := Nat.div_mul_le_self _ _
  have hdx' : n < d * x + x := by
    have := (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_self (n / x))
    dsimp [d]
    nlinarith
  have hc : (n : ℝ) + L ≤ d * (T * x) := by
    have hr : (n : ℝ) < d * x + x := by exact_mod_cast hdx'
    change (L : ℝ) ≤ _ at hf
    nlinarith only [hf, mul_lt_mul_of_pos_left hr ht, mul_le_mul_of_nonneg_left hxX ht.le]
  have hsh := shell_card hx hd hY hT hTY hdx hc
    (hasDistinctMultiplesInInterval_distinctMultiplesIntervalLength n n)
  have htx := (mul_le_mul_of_nonneg_left hxX ht.le).trans hTX
  have hy1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have h₁ := hmax (T * x) (by positivity) htx
  have h₂ := hmax (T * x / Y) (by positivity) ((div_le_self (by positivity) hy1).trans htx)
  rw [log_mul ht.ne' hxr.ne', add_sub_cancel_right] at h₁
  rw [log_div (by positivity) hyr.ne', log_mul ht.ne' hxr.ne',
    show log T + log x - log Y - log x = log T - log Y by ring] at h₂
  have h1 : 1 ∈ sm Y x := (sm_mem hxr.le).mpr ⟨by decide, by exact_mod_cast hx,
    fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have hpos : (0 : ℝ) < (sm Y x).card := by exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  nlinarith only [hsh, h₁, h₂, mul_lt_mul_of_pos_left (shell_exp hs hgap) hpos]

-- Optimize Y at 4 log n / log log n. Write z = log log n; the exponential weight
-- s = 4a/z² may have any fixed a > 1. Then the logarithmic loss in the shell is a/2.
private lemma diag_lower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (2 / sqrt (exp 1) - ε) * n * sqrt (log n / log (log n)) <
      distinctMultiplesIntervalLength n n := by
  let b := 2 / sqrt (exp 1)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨c, hc₀, hcb⟩ := exists_between (max_lt (show b - ε < b by linarith) hb)
  have hc : 0 < c := (le_max_right _ _).trans_lt hc₀
  have hbc : b - ε < c := (le_max_left _ _).trans_lt hc₀
  have hlc : log c - log 4 / 2 < -(1 / 2 : ℝ) := by
    have h := log_lt_log hc hcb
    rw [show b = 2 / sqrt (exp 1) from rfl, log_div (by norm_num) (by positivity),
      log_sqrt (exp_pos _).le, log_exp] at h
    have hh : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith
  obtain ⟨a, ha, ha'⟩ := exists_between (show (1 : ℝ) < -2 * (log c - log 4 / 2) by linarith)
  have ha0 : 0 < a := zero_lt_one.trans ha
  let A := log (2 * a / (a - 1))
  have hA : 0 < A := log_pos ((lt_div_iff₀ (by linarith)).mpr (by linarith))
  let D := 1 - exp (-A)
  have hD : 0 < D := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have had : 1 < a * D := by
    dsimp [D, A]; rw [exp_neg, exp_log (by positivity : 0 < 2 * a / (a - 1)), inv_div]
    field_simp; nlinarith [sq_pos_of_pos (show 0 < a - 1 by linarith)]
  let x (n : ℕ) := log (n : ℝ)
  let z (n : ℕ) := log (x n)
  let t (n : ℕ) := x n / z n
  let Y (n : ℕ) := ⌊4 * t n⌋₊
  let U (n : ℕ) := (Y n : ℝ) / t n
  let V (n : ℕ) := log (Y n) / z n
  let P (n : ℕ) := ((Y n).primeCounting : ℝ) / ((Y n : ℝ) / log (Y n))
  have hnt : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxt : Tendsto x atTop atTop := tendsto_log_atTop.comp hnt
  have hzt : Tendsto z atTop atTop := tendsto_log_atTop.comp hxt
  have hzx : Tendsto (fun n => z n / x n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hxt
  have htt : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hxt.eventually_gt_atTop 0, hzt.eventually_gt_atTop 0,
      hzx.eventually_lt_const (show (0 : ℝ) < 1 / (|k| + 1) by positivity)] with n hx hz he
    have h := (div_lt_div_iff₀ hx (by positivity)).mp he
    exact (le_abs_self k).trans ((le_div_iff₀ hz).mpr (by nlinarith))
  have h4t := htt.const_mul_atTop (show (0 : ℝ) < 4 by norm_num)
  have hYt : Tendsto Y atTop atTop := tendsto_nat_floor_atTop.comp h4t
  have hyr : Tendsto (fun n => (Y n : ℝ)) atTop atTop := hnt.comp hYt
  have hfloor := ((Asymptotics.isEquivalent_iff_tendsto_one
      (tendsto_id.eventually_ne_atTop (0 : ℝ))).mp
    (Asymptotics.isEquivalent_nat_floor (R := ℝ))).comp h4t
  have hu : Tendsto U atTop (𝓝 4) := by
    convert hfloor.mul_const 4 using 1
    · ext n; change (Y n : ℝ) / t n = (Y n : ℝ) / (4 * t n) * 4; ring_nf
    · norm_num
  have hlogu : Tendsto (fun n => log (U n)) atTop (𝓝 (log 4)) :=
    (continuousAt_log (by norm_num)).tendsto.comp hu
  have hlzz := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hzt
  have hv : Tendsto V atTop (𝓝 1) := by
    have h := ((hlogu.div_atTop hzt).add (tendsto_const_nhds (x := (1 : ℝ)))).sub hlzz
    apply Tendsto.congr' (f₁ := fun n => log (U n) / z n + 1 - log (z n) / z n) _ (by simpa using h)
    filter_upwards [hxt.eventually_gt_atTop 0, hzt.eventually_gt_atTop 0,
      hyr.eventually_gt_atTop 0] with n hx hz hy
    dsimp [V, U, t]; rw [log_div hy.ne' (div_pos hx hz).ne', log_div hx.ne' hz.ne']
    change (_ - (z n - _)) / z n + 1 - _ = _
    field_simp
    ring
  have hp : Tendsto P atTop (𝓝 1) := by
    apply Tendsto.comp (g := fun k : ℕ => (k.primeCounting : ℝ) / ((k : ℝ) / log k)) _ hYt
    apply (Asymptotics.isEquivalent_iff_tendsto_one _).mp
      MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
    filter_upwards [hnt.eventually_gt_atTop 1] with n hn
    exact (div_pos (zero_lt_one.trans hn) (log_pos hn)).ne'
  -- The three ratios P, U, V tend to 1, 4, 1; together they estimate the prime count
  -- in the scale bound. The gap inequality uses only the normalized logarithm V.
  have hsmall : Tendsto (fun n => (z n) ^ 2 / x n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (s := 1) zero_lt_one).tendsto_div_nhds_zero.comp hxt
    simpa only [Function.comp_def, Pi.div_apply, rpow_ofNat, rpow_one, x, z] using h
  have hsize : ∀ᶠ n in atTop, A * (z n ^ 2 / x n) + (P n * U n / V n) / D <
      4 * a * (1 - z n / x n) := by
    apply Filter.Tendsto.eventually_lt
      ((hsmall.const_mul A).add (((hp.mul hu).div hv (by norm_num)).div_const D))
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hzx).const_mul (4 * a))
    norm_num
    apply (div_lt_iff₀ hD).mpr; linarith
  have hgap : ∀ᶠ n in atTop, log c - log (U n) / 2 + (a / 2) * (V n) ^ 2 < 0 := by
    apply Filter.Tendsto.eventually_lt_const _
      (((tendsto_const_nhds (x := log c)).sub (hlogu.div_const 2)).add
        ((hv.pow 2).const_mul (a / 2)))
    norm_num
    linarith
  have hroot : Tendsto (fun n => sqrt (t n)) atTop atTop := tendsto_sqrt_atTop.comp htt
  have hlast : ∀ᶠ n in atTop, b - ε < c * (1 - 1 / x n) - 1 / sqrt (t n) := by
    apply Filter.Tendsto.eventually_const_lt _ ((((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hxt.const_div_atTop 1)).const_mul c).sub (hroot.const_div_atTop 1))
    simpa using hbc
  filter_upwards [hnt.eventually_gt_atTop 1, hxt.eventually_gt_atTop 1,
    hzt.eventually_gt_atTop 1, hyr.eventually_gt_atTop 1,
    hu.eventually_const_lt (by norm_num : (1 : ℝ) < 4),
    hroot.eventually_ge_atTop (1 / c + c + 1), hsize, hgap, hlast]
    with n hn hx hz hy hu' hr hsize hgap hlast
  have hxp : 0 < x n := zero_lt_one.trans hx
  have hzp : 0 < z n := zero_lt_one.trans hz
  have htp : 0 < t n := div_pos hxp hzp
  have hyp : 0 < (Y n : ℝ) := zero_lt_one.trans hy
  have hyl : 0 < log (Y n) := log_pos hy
  have hn0 := zero_lt_one.trans hn
  let T := c * sqrt (t n)
  let s := 4 * a / (z n) ^ 2
  have hsq := Real.sq_sqrt htp.le
  have hrtc : c ≤ sqrt (t n) := by linarith [div_pos zero_lt_one hc]
  have hT1 : 1 ≤ T := by
    dsimp [T]
    nlinarith [(div_le_iff₀ hc).mp (show 1 / c ≤ sqrt (t n) by linarith)]
  have hTt : T ≤ t n := by
    dsimp [T]
    nlinarith [mul_le_mul_of_nonneg_right hrtc (sqrt_nonneg (t n))]
  have hTY : T ≤ Y n := hTt.trans (by
    change 1 < (Y n : ℝ) / t n at hu'
    linarith [(lt_div_iff₀ htp).mp hu'])
  have hss : 0 < s := div_pos (by linarith) (sq_pos_of_pos hzp)
  have hID : P n * U n / V n = (Y n).primeCounting * ((z n) ^ 2 / x n) := by
    dsimp [P, U, V, t]; field_simp
  have hW : 0 < (n : ℝ) / x n := div_pos hn0 hxp
  have hWs : A + ((Y n).primeCounting : ℝ) / D ≤ s * log ((n : ℝ) / x n) := by
    rw [hID] at hsize
    rw [log_div hn0.ne' hxp.ne']
    change _ ≤ 4 * a / (z n) ^ 2 * (x n - z n)
    field_simp [hxp.ne', hzp.ne', hD.ne'] at hsize ⊢
    nlinarith only [hsize.le]
  have hlg : log T < log (Y n) / 2 - s * (log (Y n)) ^ 2 / 8 := by
    dsimp [T, s]; rw [log_mul hc.ne' (sqrt_pos.2 htp).ne', log_sqrt htp.le]
    dsimp [U, V] at hgap
    rw [log_div hyp.ne' htp.ne'] at hgap
    field_simp at hgap ⊢; linarith
  have hTW : T * ((n : ℝ) / x n) ≤ n := by
    have htx : t n ≤ x n := div_le_self hxp.le hz.le
    rw [← mul_div_assoc, div_le_iff₀ hxp]
    nlinarith [mul_le_mul_of_nonneg_left (hTt.trans htx) hn0.le]
  have hf := lower_fin (show 0 < n by exact_mod_cast hn0) (show 0 < Y n by exact_mod_cast hyp)
    hT1 hTY hss hA hW hWs hTW hlg
  change (b - ε) * (n : ℝ) * sqrt (t n) < _
  apply lt_trans _ hf
  dsimp [T]
  have h := mul_lt_mul_of_pos_right hlast (mul_pos hn0 (sqrt_pos.2 htp))
  field_simp at h ⊢; nlinarith only [h]

/-- **Erdős–Pomerance bounds for the diagonal interval length.** For natural numbers $n$ and $m$,
let $f(n, m)$ be the least natural number $L$ such that the interval $(m, m + L]$ contains
distinct multiples of $1, \dots, n$. For every real $\varepsilon > 0$ and all sufficiently large
natural numbers $n$,
$$
\left(\frac{2}{\sqrt{e}} - \varepsilon\right) n \sqrt{\frac{\log n}{\log \log n}} < f(n, n) <
(2 + \varepsilon)\, n \sqrt{\log n}.
$$

Source: the constants are read from the paper text (arXiv:2601.16972, same paper, Lemma 3),
since the record's are garbled; they agree with the record's `√2e > 1.21` remark
(`2/√e ≈ 1.213`).

Source: Wouter van Doorn, *On the Length of an Interval That Contains Distinct Multiples of the
First n Positive Integers*, INTEGERS 26 (2026), Article A7, Lemma 3
(`integers-2026-A7-lem-3`), quoting Erdős and Pomerance. -/
public theorem distinctMultiplesIntervalLength_diag_bounds (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 / Real.sqrt (Real.exp 1) - ε) * n * Real.sqrt (Real.log n / Real.log (Real.log n)) <
          distinctMultiplesIntervalLength n n ∧
        (distinctMultiplesIntervalLength n n : ℝ) < (2 + ε) * n * Real.sqrt (Real.log n) :=
  (diag_lower ε hε).and (diag_upper ε hε)

end MetaMathlibExt
