/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.MaynardSieve.RiemannSums
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorCountRpowBound
import MathlibExt.NumberTheory.MaynardSieve.TotientSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# From the von Mangoldt function to primes in Maynard's sieve

Maynard's sieve weights the number of primes among the translates `n + h_m`. This module compares
that count with the von Mangoldt function `Λ`: it bounds the contribution of the proper prime
powers, and gives the prime number theorem for `Λ` on `[N + h, 2N + h)`.

## Main results

* `eventually_sum_vonMangoldt_mul_sieveWeight_le`: for `R = N^e` with `e ≤ 1`, the sum of
  `∑_m Λ(n + h_m)` against the sieve weights is eventually at most `log(2N + H₀)` times that of the
  number of primes among the `n + h_m`, up to `ε N`.
* `eventually_abs_sum_vonMangoldt_Ico_sub_le`: `|∑_{N ≤ n < 2N} Λ(n + h) - N| ≤ ε N` eventually.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology
open MathlibExt.NumberTheory.GPYMaynard

/-- The von Mangoldt function restricted to proper prime powers: `Λ(n)` if `n` is not prime, and `0`
if it is. -/
private noncomputable def vonMangoldtProperPow (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

/-- **Counting primes with logarithmic weights.** For distinct shifts `hᵢ ≤ H₀` and `n < 2N`,
`∑_m (Λ(n + h_m) - Λ_{pp}(n + h_m)) ≤ #{m : n + h_m prime} log(2N + H₀)`, where `Λ_{pp}` is the von
Mangoldt function restricted to proper prime powers. -/
private theorem sum_vonMangoldt_sub_le_primeShiftCount_mul_log {k : ℕ} (h : Fin k → ℕ)
    (hh : Function.Injective h) {H₀ N n : ℕ} (hH : ∀ i, h i ≤ H₀) (hn : n < 2 * N) :
    ∑ m, ((ArithmeticFunction.vonMangoldt (n + h m) : ℝ) - vonMangoldtProperPow (n + h m)) ≤
      (primeShiftCount (Finset.univ.image h) n : ℝ) * Real.log (2 * N + H₀) := by
  classical
  have hcount : primeShiftCount (Finset.univ.image h) n =
      (Finset.univ.filter fun m => (n + h m).Prime).card := by
    unfold primeShiftCount
    rw [Finset.filter_image, Finset.card_image_of_injective _ hh]
  have hterm : ∀ m, (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) -
      vonMangoldtProperPow (n + h m) ≤
        if (n + h m).Prime then Real.log (2 * N + H₀) else 0 := by
    intro m
    unfold vonMangoldtProperPow
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_zero]
      apply Real.log_le_log (by exact_mod_cast hp.pos)
      have := hH m
      have h2 : n + h m ≤ 2 * N + H₀ := by omega
      exact_mod_cast h2
    · simp
  calc ∑ m, ((ArithmeticFunction.vonMangoldt (n + h m) : ℝ) - vonMangoldtProperPow (n + h m))
      ≤ ∑ m, (if (n + h m).Prime then Real.log (2 * N + H₀) else 0) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = ((Finset.univ.filter fun m => (n + h m).Prime).card : ℝ) * Real.log (2 * N + H₀) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [hcount]

/-- **Proper prime powers are rare.** At most `⌊√X⌋ ⌊log₂ X⌋` numbers `m ≤ X` are prime powers
that are not prime. -/
private theorem card_properPrimePow_le (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.sqrt X * Nat.log 2 X := by
  classical
  set f : ℕ → ℕ × ℕ := fun m => (m.minFac, m.factorization m.minFac) with hf
  have hrep : ∀ m ∈ (Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime),
      ∃ p a, p.Prime ∧ 2 ≤ a ∧ p ^ a = m := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hm.2.1
    refine ⟨p, a, hp, ?_, rfl⟩
    by_contra h2
    have : a = 1 := by omega
    subst this
    exact hm.2.2 (by simpa using hp)
  have hfval : ∀ p a, p.Prime → 0 < a → f (p ^ a) = (p, a) := by
    intro p a hp ha
    simp only [hf, Nat.Prime.pow_minFac hp ha.ne', hp.factorization_pow, Finsupp.single_eq_same]
  have hmaps : ∀ m ∈ (Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime),
      f m ∈ Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X) := by
    intro m hm
    obtain ⟨p, a, hp, ha, rfl⟩ := hrep m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [hfval p a hp (by omega), Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hpa : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have h2a : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
    refine ⟨⟨hp.one_le, Nat.le_sqrt.mpr (by nlinarith [hm.1.2])⟩, ha, ?_⟩
    exact Nat.le_log_of_pow_le (by norm_num) (le_trans h2a hm.1.2)
  have hinj : Set.InjOn f (((Finset.Icc 1 X).filter
      (fun m => IsPrimePow m ∧ ¬ m.Prime)) : Set ℕ) := by
    intro m hm m' hm' hmm
    obtain ⟨p, a, hp, ha, rfl⟩ := hrep m hm
    obtain ⟨p', a', hp', ha', rfl⟩ := hrep m' hm'
    rw [hfval p a hp (by omega), hfval p' a' hp' (by omega)] at hmm
    simp only [Prod.mk.injEq] at hmm
    rw [hmm.1, hmm.2]
  calc ((Finset.Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card
      ≤ (Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ Nat.sqrt X * Nat.log 2 X := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        exact Nat.mul_le_mul (by omega) (by omega)

/-- **Pointwise bound for `Λ_pp(n + h_m) w_n`.** It vanishes unless `n + h_m` is a proper prime
power, and is then at most `log X` times the bound of `sieveWeight_le`, for `n + h_m ≤ X`. -/
private theorem vonMangoldtProperPow_mul_sieveWeight_le {k : ℕ} (W v₀ : ℕ) (h : Fin k → ℕ)
    (F : (Fin k → ℝ) → ℝ) {B : ℝ} (hB : ∀ x, |F x| ≤ B) (R : ℝ) (m : Fin k) {n X : ℕ}
    (hn : 0 < n) (hX : n + h m ≤ X) :
    vonMangoldtProperPow (n + h m) * sieveWeight W v₀ h F R n ≤
      (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then Real.log X else 0) *
        (B * (∑ t ∈ Finset.Icc 1 ⌊R⌋₊, (1 : ℝ) / Nat.totient t) ^ k *
          ∏ i, ((n + h i).divisors.card : ℝ)) ^ 2 := by
  have hw := sieveWeight_le W v₀ h F hB R hn
  have hw0 := sieveWeight_nonneg W v₀ h F R n
  unfold vonMangoldtProperPow
  by_cases hp : (n + h m).Prime
  · simp [hp]
  · by_cases hpp : IsPrimePow (n + h m)
    · rw [ite_eq_right hp,
        ite_eq_left (show IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime from ⟨hpp, hp⟩)]
      have hlog : ArithmeticFunction.vonMangoldt (n + h m) ≤ Real.log X := by
        refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
        exact Real.log_le_log (by exact_mod_cast (show 0 < n + h m by omega))
          (by exact_mod_cast hX)
      have h0 : 0 ≤ ArithmeticFunction.vonMangoldt (n + h m) :=
        ArithmeticFunction.vonMangoldt_nonneg
      exact mul_le_mul hlog hw hw0 (le_trans h0 hlog)
    · have : ArithmeticFunction.vonMangoldt (n + h m) = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      rw [ite_eq_right hp, this, zero_mul, ite_eq_right (fun h' => hpp h'.1), zero_mul]

/-- **Few shifted proper prime powers.** For `h₀ ≤ N`, at most `⌊√(3N)⌋ ⌊log₂(3N)⌋` of the
`n ∈ [N, 2N)` have `n + h₀` a proper prime power. -/
private theorem card_Ico_properPrimePow_le (N h₀ : ℕ) (hN : h₀ ≤ N) :
    ((Finset.Ico N (2 * N)).filter (fun n => IsPrimePow (n + h₀) ∧ ¬ (n + h₀).Prime)).card ≤
      Nat.sqrt (3 * N) * Nat.log 2 (3 * N) := by
  classical
  refine le_trans ?_ (card_properPrimePow_le (3 * N))
  refine Finset.card_le_card_of_injOn (fun n => n + h₀) (fun n hn => ?_)
    (fun a _ b _ hab => by simpa using hab)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
  have := hn.2.1.one_lt
  exact ⟨⟨by omega, by omega⟩, hn.2⟩

/-- **Proper prime powers are negligible.** For a Lipschitz profile `F`, `R = N^e` with `e ≤ 1` and
every `ε > 0`, the sum `∑_{N ≤ n < 2N} Λ_{pp}(n + h_m) w_n`, where `w_n = sieveWeight W v₀ h F R n`
and `Λ_{pp}` is the von Mangoldt function restricted to proper prime powers, is at most `ε N` for
all large `N`. -/
private theorem eventually_sum_vonMangoldtProperPow_mul_sieveWeight_le {k : ℕ} (h : Fin k → ℕ)
    {W v₀ : ℕ} (F : (Fin k → ℝ) → ℝ) (hF : IsLipschitzProfile k F) {e : ℝ} (he1 : e ≤ 1)
    (m : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∑ n ∈ Finset.Ico N (2 * N),
          vonMangoldtProperPow (n + h m) * sieveWeight W v₀ h F ((N : ℝ) ^ e) n ≤ ε * N := by
  classical
  obtain ⟨B, hB0, hB⟩ := hF.exists_bound
  set H₀ := Finset.univ.sup h with hH₀
  have hH : ∀ i, h i ≤ H₀ := fun i => Finset.le_sup (Finset.mem_univ i)
  set ε₁ : ℝ := 1 / (8 * ((k : ℝ) + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨C₁, hC₁⟩ := MathlibExt.NumberTheory.ArithmeticFunction.card_divisors_le_rpow hε₁0
  have hC₁1 : 1 ≤ C₁ := by simpa using hC₁ 1
  set K : ℝ := B ^ 2 * (2 * Real.exp 2) ^ (2 * k) * C₁ ^ (2 * k) / Real.log 2 with hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := by positivity
  have hlo := isLittleO_log_rpow_rpow_atTop ((2 * k + 2 : ℕ) : ℝ) (s := 1 / 4) (by norm_num)
  have hb := hlo.bound (show 0 < ε / (3 * (K + 1)) by positivity)
  have h3N : Tendsto (fun N : ℕ => (3 : ℝ) * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [h3N.eventually hb, eventually_ge_atTop (max 3 H₀)] with N hN hN3
  have hN3' : 3 ≤ N := le_trans (le_max_left _ _) hN3
  have hNH : H₀ ≤ N := le_trans (le_max_right _ _) hN3
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3'
  have hNpos : (0 : ℝ) < N := by linarith
  set x : ℝ := 3 * N with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    have := Real.exp_one_lt_three
    rw [hx]; nlinarith
  set Rn : ℝ := (N : ℝ) ^ e with hRn
  set S := ∑ t ∈ Finset.Icc 1 ⌊Rn⌋₊, (1 : ℝ) / Nat.totient t with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ => by positivity
  have hS1 : S ≤ 2 * Real.exp 2 * Real.log x := by
    have h1 := sum_inv_totient_le ⌊Rn⌋₊
    have hRle : Rn ≤ N := by
      rw [hRn]; exact Real.rpow_le_self_of_one_le (by linarith) he1
    have h2 : Real.log ⌊Rn⌋₊ ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos ⌊Rn⌋₊ with h0 | h0
      · rw [h0]; simp; linarith
      · refine Real.log_le_log (by exact_mod_cast h0) ?_
        have := Nat.floor_le (show 0 ≤ Rn by positivity)
        rw [hx]; linarith
    have : Real.exp 2 * (1 + Real.log ⌊Rn⌋₊) ≤ Real.exp 2 * (2 * Real.log x) := by
      gcongr; linarith
    linarith
  clear_value S
  -- τ bound
  have hτ : ∀ n ∈ Finset.Ico N (2 * N), ∏ i, ((n + h i).divisors.card : ℝ) ≤
      (C₁ * x ^ ε₁) ^ k := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    calc ∏ i, ((n + h i).divisors.card : ℝ) ≤ ∏ _i : Fin k, C₁ * x ^ ε₁ := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          refine (hC₁ (n + h i)).trans ?_
          gcongr
          have := hH i
          have hle : n + h i ≤ 3 * N := by omega
          rw [hx]; exact_mod_cast hle
      _ = (C₁ * x ^ ε₁) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set T : ℝ := B * (2 * Real.exp 2 * Real.log x) ^ k * (C₁ * x ^ ε₁) ^ k with hT
  have hT0 : 0 ≤ T := by
    rw [hT]; have : 0 ≤ Real.log x := by linarith
    positivity
  set P := (Finset.Ico N (2 * N)).filter
    (fun n => IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime) with hP
  have hterm : ∀ n ∈ Finset.Ico N (2 * N),
      vonMangoldtProperPow (n + h m) * sieveWeight W v₀ h F Rn n ≤
        (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then Real.log x else 0) * T ^ 2 := by
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    have hle : n + h m ≤ 3 * N := by have := hH m; omega
    have h1 := vonMangoldtProperPow_mul_sieveWeight_le W v₀ h F hB Rn m (by omega : 0 < n) hle
    have hcast : Real.log ((3 * N : ℕ) : ℝ) = Real.log x := by rw [hx]; push_cast; ring_nf
    rw [hcast, ← hS] at h1
    refine h1.trans ?_
    have hite : 0 ≤ (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then Real.log x else 0) := by
      split_ifs <;> linarith
    refine mul_le_mul_of_nonneg_left ?_ hite
    have hprod0 : 0 ≤ ∏ i, ((n + h i).divisors.card : ℝ) :=
      Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    have hbase0 : 0 ≤ B * S ^ k * ∏ i, ((n + h i).divisors.card : ℝ) :=
      mul_nonneg (mul_nonneg hB0 (pow_nonneg hS0 k)) hprod0
    refine pow_le_pow_left₀ hbase0 ?_ 2
    have hlx0 : 0 ≤ 2 * Real.exp 2 * Real.log x := by
      have := Real.exp_pos 2
      have : (0 : ℝ) ≤ Real.log x := by linarith
      positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS1 k) hB0) (hτ n hn) hprod0
      (mul_nonneg hB0 (pow_nonneg hlx0 k))
  have hsum : ∑ n ∈ Finset.Ico N (2 * N),
      vonMangoldtProperPow (n + h m) * sieveWeight W v₀ h F Rn n ≤
        (P.card : ℝ) * (Real.log x * T ^ 2) := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, ← hP]
    ring
  have hcard : (P.card : ℝ) ≤ Real.sqrt x * (Real.log x / Real.log 2) := by
    have h1 := card_Ico_properPrimePow_le N (h m) (le_trans (hH m) hNH)
    have h2 : (Nat.sqrt (3 * N) : ℝ) ≤ Real.sqrt x := by
      rw [hx]; exact_mod_cast Real.nat_sqrt_le_real_sqrt
    have h3 : (Nat.log 2 (3 * N) : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2, ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      have := Nat.pow_log_le_self 2 (show 3 * N ≠ 0 by omega)
      rw [hx]; exact_mod_cast this
    calc (P.card : ℝ) ≤ ((Nat.sqrt (3 * N) * Nat.log 2 (3 * N) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Nat.sqrt (3 * N) : ℝ) * (Nat.log 2 (3 * N) : ℝ) := by push_cast; ring
      _ ≤ Real.sqrt x * (Real.log x / Real.log 2) := by gcongr
  have hlx0 : 0 ≤ Real.log x := by linarith
  have hN' : Real.log x ^ (2 * k + 2) ≤ ε / (3 * (K + 1)) * x ^ (1 / 4 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast,
      abs_of_nonneg (pow_nonneg hlx0 _), abs_of_nonneg (by positivity)] at hN
    exact hN
  have hpow : Real.sqrt x * (x ^ ε₁) ^ (2 * k) ≤ x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le,
      ← Real.rpow_add hxpos]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    rw [hε₁]
    push_cast
    have hk : (0 : ℝ) ≤ k := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_add_div _ _ (by norm_num) (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hPc0 : (0 : ℝ) ≤ P.card := by positivity
  have hT2 : T ^ 2 = B ^ 2 * (2 * Real.exp 2) ^ (2 * k) * C₁ ^ (2 * k) *
      (Real.log x ^ (2 * k) * (x ^ ε₁) ^ (2 * k)) := by
    rw [hT]; ring
  have hKdef : K * Real.log 2 = B ^ 2 * (2 * Real.exp 2) ^ (2 * k) * C₁ ^ (2 * k) := by
    rw [hK]; field_simp
  calc ∑ n ∈ Finset.Ico N (2 * N),
        vonMangoldtProperPow (n + h m) * sieveWeight W v₀ h F Rn n
      ≤ (P.card : ℝ) * (Real.log x * T ^ 2) := hsum
    _ ≤ (Real.sqrt x * (Real.log x / Real.log 2)) * (Real.log x * T ^ 2) := by
        gcongr
    _ = K * (Real.sqrt x * (x ^ ε₁) ^ (2 * k)) * Real.log x ^ (2 * k + 2) := by
        rw [hT2, ← hKdef]
        field_simp
        ring
    _ ≤ K * x ^ (3 / 4 : ℝ) * (ε / (3 * (K + 1)) * x ^ (1 / 4 : ℝ)) := by
        gcongr
    _ = K / (K + 1) * ε * N := by
        rw [show K * x ^ (3 / 4 : ℝ) * (ε / (3 * (K + 1)) * x ^ (1 / 4 : ℝ)) =
          K * ε / (3 * (K + 1)) * (x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) by ring,
          ← Real.rpow_add hxpos]
        norm_num
        rw [hx]
        field_simp
    _ ≤ ε * N := by
        have : K / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have : 0 ≤ ε * N := by positivity
        nlinarith

/-- **From the von Mangoldt function to primes.** Let `F` be a Lipschitz profile, let the shifts
`hᵢ ≤ H₀` be distinct, and let `R = N^e` with `e ≤ 1`. For every `ε > 0` and all large `N`,
`∑_m ∑_{N ≤ n < 2N} Λ(n + h_m) w_n ≤ log(2N + H₀) ∑_{N ≤ n < 2N} P(n) w_n + ε N`, where
`w_n = sieveWeight W v₀ h F R n` and `P(n)` is the number of `m` with `n + h_m` prime. -/
theorem eventually_sum_vonMangoldt_mul_sieveWeight_le {k : ℕ} (h : Fin k → ℕ)
    (hh : Function.Injective h) {H₀ : ℕ} (hH : ∀ i, h i ≤ H₀) {W v₀ : ℕ} (F : (Fin k → ℝ) → ℝ)
    (hF : IsLipschitzProfile k F) {e : ℝ} (he1 : e ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∑ m, ∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) *
          sieveWeight W v₀ h F ((N : ℝ) ^ e) n ≤
        Real.log (2 * N + H₀) * ∑ n ∈ Finset.Ico N (2 * N),
          (primeShiftCount (Finset.univ.image h) n : ℝ) *
            sieveWeight W v₀ h F ((N : ℝ) ^ e) n + ε * N := by
  filter_upwards [eventually_all.2 fun m : Fin k =>
    eventually_sum_vonMangoldtProperPow_mul_sieveWeight_le h (W := W) (v₀ := v₀) F hF he1 m
      (show 0 < ε / (k + 1) by positivity)] with N hN
  set w := sieveWeight W v₀ h F ((N : ℝ) ^ e) with hw
  set ℓ := Real.log (2 * N + H₀) with hℓ
  have hsplit : ∑ m, ∑ n ∈ Finset.Ico N (2 * N),
      (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) * w n =
      ∑ n ∈ Finset.Ico N (2 * N), (∑ m, ((ArithmeticFunction.vonMangoldt (n + h m) : ℝ) -
        vonMangoldtProperPow (n + h m))) * w n +
      ∑ m, ∑ n ∈ Finset.Ico N (2 * N), vonMangoldtProperPow (n + h m) * w n := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.Ico N (2 * N)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    calc _ ≤ (primeShiftCount (Finset.univ.image h) n : ℝ) * ℓ * w n :=
          mul_le_mul_of_nonneg_right (sum_vonMangoldt_sub_le_primeShiftCount_mul_log h hh hH
            (Finset.mem_Ico.mp hn).2) (sieveWeight_nonneg W v₀ h F _ n)
      _ = ℓ * ((primeShiftCount (Finset.univ.image h) n : ℝ) * w n) := by ring
  · calc _ ≤ ∑ _m : Fin k, ε / (k + 1) * (N : ℝ) := Finset.sum_le_sum fun m _ => hN m
      _ = k / (k + 1) * (ε * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 1 * (ε * N) := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = ε * N := one_mul _

/-- **The prime number theorem on `[N + h, 2N + h)`.** For every natural number `h` and every
`ε > 0`, `|∑_{N ≤ n < 2N} Λ(n + h) - N| ≤ ε N` for all large `N`. -/
theorem eventually_abs_sum_vonMangoldt_Ico_sub_le (h₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h₀) : ℝ) - N| ≤
        ε * N := by
  set f : ℕ → ℝ := fun M => ∑ n ∈ Finset.range M, (ArithmeticFunction.vonMangoldt n : ℝ) with hf
  have hfψ : ∀ M : ℕ, 1 ≤ M → f M = Chebyshev.psi ((M : ℝ) - 1) := by
    intro M hM
    have hfl : ⌊(M : ℝ) - 1⌋₊ = M - 1 := by
      rw [show (M : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hM]; ring]
      exact Nat.floor_natCast _
    rw [Chebyshev.psi_eq_sum_Icc, hfl]
    change ∑ n ∈ Finset.range M, (ArithmeticFunction.vonMangoldt n : ℝ) =
      ∑ n ∈ Finset.Icc 0 (M - 1), (ArithmeticFunction.vonMangoldt n : ℝ)
    rw [show Finset.range M = Finset.Icc 0 (M - 1) by
      ext n
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega]
  have hlim : Tendsto (fun M : ℕ => f M / M) atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ => Chebyshev.psi ((M : ℝ) - 1) / ((M : ℝ) - 1)) atTop (𝓝 1) :=
      Chebyshev.tendsto_psi_div_atTop.comp
        (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop |>.congr
          (fun M => by ring))
    have h2 : Tendsto (fun M : ℕ => ((M : ℝ) - 1) / M) atTop (𝓝 1) := by
      have : Tendsto (fun M : ℕ => 1 - 1 / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 1)
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have : (M : ℝ) ≠ 0 := by positivity
      field_simp
    have := h1.mul h2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM1 : (M : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    rw [hfψ M (by omega)]
    field_simp
  have hev : ∀ᶠ M : ℕ in atTop, |f M - M| ≤ ε / 4 * M := by
    have := (hlim.sub_const 1)
    rw [sub_self] at this
    filter_upwards [this.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 4 by positivity)),
      eventually_ge_atTop 1] with M hM hM1
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    rw [dist_zero_right, Real.norm_eq_abs] at hM
    have : f M / M - 1 = (f M - M) / M := by field_simp
    rw [this, abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos] at hM
    exact hM.le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop (M₀ + 2 * h₀ + 1)] with N hN
  have hsum : ∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h₀) : ℝ) =
      f (2 * N + h₀) - f (N + h₀) := by
    rw [Finset.sum_Ico_add', hf, Finset.sum_Ico_eq_sub _ (by omega)]
  rw [hsum]
  have h1 := hM₀ (2 * N + h₀) (by omega)
  have h2 := hM₀ (N + h₀) (by omega)
  have hNh : (2 * h₀ : ℝ) ≤ N := by exact_mod_cast (show 2 * h₀ ≤ N by omega)
  push_cast at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith

end MathlibExt.NumberTheory.MaynardSieve
