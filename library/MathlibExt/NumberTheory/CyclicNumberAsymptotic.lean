/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The divisor-antidiagonal reindexing in `lambert_identity` adapts the argument in
`Mathlib/NumberTheory/TsumDivisorsAntidiagonal.lean` (Mathlib).
Copyright (c) 2025 Chris Birkbeck. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Author: Chris Birkbeck.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.NumberTheory.OppermannCyclicNumbers
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup
import MathlibExt.NumberTheory.CyclicNumberGaps
import MathlibExt.NumberTheory.TotientSigmaDistribution
import MathlibExt.NumberTheory.FareyNumeratorFormula
import MathlibExt.NumberTheory.PollackPomeranceSieve
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshUniform

/-!
# Asymptotic count of cyclic numbers

The counts of cyclic numbers and of composite cyclic numbers up to `x` are both asymptotic to
`x * exp (-γ) / log (log (log x))` as `x` tends to infinity.

## References

* [J. M. Campbell and J. E. Cohen, *Cyclic Numbers and Gaps* (Lemma 1)][campbellCohen2025Cyclic].
-/

open Filter Finset Asymptotics Topology
namespace MetaMathlibExt

private noncomputable def cyclicSet (n : ℕ) := by
  classical exact (Icc 1 n).filter IsCyclicNumber

private noncomputable def compositeSet (n : ℕ) := by
  classical exact (Icc 1 n).filter (fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬ m.Prime)

private lemma card_split {n : ℕ} (hn : 1 ≤ n) :
    (cyclicSet n).card = 1 + n.primeCounting + (compositeSet n).card := by
  classical
  have hset : cyclicSet n = insert 1 (n.primesLE ∪ compositeSet n) := by
    ext p
    simp only [cyclicSet, compositeSet, mem_filter, mem_Icc, mem_insert, mem_union,
      Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp₁, hpn⟩, hC⟩
      by_cases h : p = 1
      · exact Or.inl h
      by_cases hP : p.Prime
      · exact Or.inr (Or.inl ⟨hpn, hP⟩)
      · exact Or.inr (Or.inr ⟨⟨hp₁, hpn⟩, hC, by omega, hP⟩)
    · rintro (rfl | ⟨hpn, hp⟩ | ⟨hI, hC, _⟩)
      · exact ⟨⟨le_rfl, hn⟩, by simp [IsCyclicNumber]⟩
      · exact ⟨⟨hp.pos, hpn⟩, cyclicNumber_gap_isLittleO_of_riemannHypothesis.prime_cyclic hp⟩
      · exact ⟨hI, hC⟩
  have hdis : Disjoint n.primesLE (compositeSet n) :=
    disjoint_left.mpr fun p hp hc => (mem_filter.mp hc).2.2.2 (Nat.prime_of_mem_primesLE hp)
  rw [hset, card_insert_of_notMem (by simp [Nat.mem_primesLE, Nat.not_prime_one, compositeSet]),
    card_union_of_disjoint hdis, Nat.primesLE_card_eq_primeCounting]
  omega

private lemma prime_error : ∀ᶠ x : ℝ in atTop,
    (1 + (⌊x⌋₊.primeCounting : ℝ)) * Real.log x ≤ 3 * x := by
  filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ := zero_lt_one.trans hx₁
  have h := (le_div_iff₀ (Real.log_pos hx₁)).mp hx
  have hl : Real.log 4 + 1 / 2 ≤ 2 := by linarith [Real.log_four_eq, Real.log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_right hl hx₀.le, Real.log_le_self hx₀.le]

end MetaMathlibExt

open Asymptotics Filter Finset Topology Real
namespace MetaMathlibExt

private noncomputable def W (y : ℝ) : ℝ := ∏ p ∈ ⌊y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)

private lemma weight_pos (y : ℝ) : 0 < W y :=
  prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))

private lemma weight_limit :
    Tendsto (fun y => W y * log y) atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  open MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsupWanted in
  have H := tendsto_sum_log_inv_one_sub_inv_sub_log_log
  refine ((Real.continuous_exp.tendsto _).comp H.neg).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  dsimp only [Function.comp_apply, Pi.neg_apply]
  rw [sum_neg_distrib, neg_sub, sub_neg_eq_add, exp_add, exp_log (log_pos hy), mul_comm]
  congr 1
  rw [← Real.log_prod]
  · exact exp_log (weight_pos y)
  · exact fun p hp => (sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))).ne'

private noncomputable def rough (x y : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter (primorial ⌊y⌋₊).Coprime

-- The Möbius remainder in the coprime count is at most the number of divisors of the primorial.
private lemma rough_err (x y : ℝ) :
    |(#(rough x y) : ℝ) - (⌊x⌋₊ : ℝ) * W y| ≤ primorial ⌊y⌋₊ := by
  let P := primorial ⌊y⌋₊
  have hP : 0 < P := primorial_pos _
  have h := MathlibExt.NumberTheory.FareyNumeratorWanted.card_coprime_Ioc_mul_lower
      P ⌊x⌋₊ 0 hP (by simp)
  simp only [zero_mul, Nat.cast_zero, sub_zero] at h
  have ht := Nat.totient_eq_mul_prod_factors P
  rw [show P.primeFactors = ⌊y⌋₊.primesLE from primeFactors_primorial _] at ht
  rw [ht, mul_comm (P : ℚ), ← mul_assoc, mul_div_cancel_right₀ _ (by exact_mod_cast hP.ne')] at h
  have hd : ∀ d ∈ P.divisors,
      |(ArithmeticFunction.moebius d : ℚ) * ((↑(⌊x⌋₊ % d) : ℚ) / d)| ≤ 1 := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hpos : (0 : ℚ) ≤ (↑(⌊x⌋₊ % d) : ℚ) / d := by positivity
    rw [abs_mul, abs_of_nonneg hpos]
    calc
      _ ≤ 1 * ((↑(⌊x⌋₊ % d) : ℚ) / d) := mul_le_mul_of_nonneg_right (by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))) hpos
      _ ≤ 1 := by
        rw [one_mul, div_le_one (by exact_mod_cast hd0 : (0 : ℚ) < d)]
        exact_mod_cast (Nat.mod_lt ⌊x⌋₊ hd0).le
  have he : |(#(rough x y) : ℚ) - ⌊x⌋₊ * ∏ p ∈ ⌊y⌋₊.primesLE, (1 - (p : ℚ)⁻¹)| ≤ P := by
    change |(#{b ∈ Ioc 0 ⌊x⌋₊ | P.Coprime b} : ℚ) - _| ≤ _
    rw [h, sub_sub_cancel_left, abs_neg]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum hd).trans ?_)
    simpa using (Nat.cast_le (α := ℚ)).mpr (Nat.card_divisors_le_self P)
  have hreal := (Rat.cast_le (K := ℝ)).mpr he
  push_cast at hreal
  exact hreal

private lemma primorial_small {Y : ℝ → ℝ} (hY : Y =o[atTop] log) :
    ∀ᶠ x : ℝ in atTop, (primorial ⌊Y x⌋₊ : ℝ) ≤ sqrt x := by
  have hθ : 0 < log 4 := log_pos (by norm_num)
  filter_upwards [hY.bound (show 0 < 1 / (2 * log 4) by positivity), eventually_gt_atTop (1 : ℝ)]
    with x hx hx₁
  have hx₀ : 0 < x := zero_lt_one.trans hx₁
  have hprim := primorial_le_four_pow ⌊Y x⌋₊
  have hle : (primorial ⌊Y x⌋₊ : ℝ) ≤ (4 : ℝ) ^ ⌊Y x⌋₊ := by exact_mod_cast hprim
  apply hle.trans
  rw [← log_le_log_iff (by positivity) (sqrt_pos.mpr hx₀), log_pow, log_sqrt hx₀.le]
  have hfloor : (⌊Y x⌋₊ : ℝ) ≤ ‖Y x‖ := by
    rcases le_or_gt 0 (Y x) with h | h
    · simpa [Real.norm_of_nonneg h] using Nat.floor_le h
    · simp [Nat.floor_of_nonpos h.le]
  rw [Real.norm_of_nonneg (log_pos hx₁).le] at hx
  have := mul_le_mul_of_nonneg_right (hfloor.trans hx) hθ.le
  calc
    _ ≤ _ := this
    _ = _ := by field_simp

private lemma rough_limit {Y : ℝ → ℝ} (hy : Tendsto Y atTop atTop) (hY : Y =o[atTop] log) :
    Tendsto (fun x => (#(rough x (Y x)) : ℝ) * log (Y x) / x) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  have hmain := (tendsto_nat_floor_div_atTop (R := ℝ)).mul (weight_limit.comp hy)
  rw [one_mul] at hmain
  have hzero : Tendsto (fun x : ℝ => log x / sqrt x) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  let E (x : ℝ) := (#(rough x (Y x)) - (⌊x⌋₊ : ℝ) * W (Y x)) * log (Y x) / x
  have herr : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hzero
    filter_upwards [primorial_small hY, hy.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ),
      hY.bound one_pos] with x hp hy₁ hx hbound
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hy₀ : 0 < Y x := zero_lt_one.trans_le hy₁
    rw [Real.norm_of_nonneg hy₀.le, Real.norm_of_nonneg (log_pos hx).le, one_mul] at hbound
    have hlog := log_le_log hy₀ (hbound.trans (log_le_self hx₀.le))
    change ‖(_ - _) * log (Y x) / x‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hx₀, abs_of_nonneg (log_nonneg hy₁)]
    calc
      _ ≤ sqrt x * log x / x := by
        apply div_le_div_of_nonneg_right _ hx₀.le
        exact mul_le_mul ((rough_err x _).trans hp) hlog (log_nonneg hy₁) (sqrt_nonneg _)
      _ = _ := by field_simp [(sqrt_pos.mpr hx₀).ne', hx₀.ne']; nlinarith [sq_sqrt hx₀.le]
  have H := hmain.add herr
  rw [add_zero] at H
  exact H.congr fun x => by dsimp [E]; ring


end MetaMathlibExt

namespace MetaMathlibExt
open Finset Real

private def prog (p n : ℕ) := n.primesLE.filter (fun q => q ≡ 1 [MOD p])

private lemma prog_le_square {p : ℕ} (hp : p.Prime) :
    ∑ q ∈ prog p (p ^ 2), (q : ℝ)⁻¹ ≤ (1 + log p) / p := by
  classical
  have hsub : prog p (p ^ 2) ⊆ (Icc 1 p).image (fun k => p * k + 1) := by
    intro q hq
    obtain ⟨h, hmod⟩ := mem_filter.mp hq
    obtain ⟨hqp, hQ⟩ := Nat.mem_primesLE.mp h
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hQ.pos).mp hmod.symm
    have he : q = p * k + 1 := by have := hQ.pos; omega
    have hk0 : 0 < k := by contrapose! hQ; simp_all [Nat.not_prime_one]
    have hkle : k ≤ p := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      nlinarith
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk0, hkle⟩, he.symm⟩
  calc
    _ ≤ ∑ q ∈ (Icc 1 p).image (fun k => p * k + 1), (q : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = ∑ k ∈ Icc 1 p, (↑(p * k + 1) : ℝ)⁻¹ :=
      sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h))
    _ ≤ ∑ k ∈ Icc 1 p, (k : ℝ)⁻¹ / p := by
      apply sum_le_sum
      intro k hk
      have hk0 : 0 < k := (mem_Icc.mp hk).1
      rw [div_eq_mul_inv, ← mul_inv_rev]
      push_cast
      have hp0 := hp.pos
      apply inv_anti₀ (by positivity) (by linarith)
    _ = (harmonic p : ℝ) / p := by simp [sum_div, harmonic_eq_sum_Icc]
    _ ≤ _ := div_le_div_of_nonneg_right (harmonic_le_one_add_log p) (by positivity)

private def endpoint (p j : ℕ) := 2 ^ j * p ^ 2

-- Above p², sum Brun–Titchmarsh over dyadic intervals. Below p², count all multiples plus one.
private lemma dyadic_upper {C : ℝ} (hC : 0 < C)
    (hbt : ∀ X k ell : ℕ, 2 ≤ X → 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) →
      (Nat.primeCountingMod X k ell : ℝ) < C * X / (k.totient * log ((X : ℝ) / k)))
    {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ∑ q ∈ prog p (endpoint p (j + 1)) \ prog p (endpoint p j), (q : ℝ)⁻¹ ≤
      (4 * C / log 2) / p * (↑(j + 1) : ℝ)⁻¹ := by
  let t := endpoint p j
  let X := endpoint p (j + 1)
  have hX : X = 2 * t := by dsimp [X, t, endpoint]; ring
  have ht : p ^ 2 ≤ t := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  have hp₂ := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp₂
  have hp0 : (0 : ℝ) < p := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by nlinarith)
  have hX₂ : 2 ≤ X := by rw [hX]; nlinarith
  have hsub := (show prog p X \ prog p t ⊆ prog p X from sdiff_subset)
  have hc : (#(prog p X \ prog p t) : ℝ) ≤ Nat.primeCountingMod X p 1 :=
    Nat.cast_le.mpr (card_le_card hsub)
  have hbt' := hbt X p 1 hX₂ hp.pos (by
    rw [← sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (show p ^ 2 ≤ X by rw [hX]; omega))
  have hlog : (↑(j + 1) : ℝ) * log 2 ≤ log ((X : ℝ) / p) := by
    have heq : (X : ℝ) / p = (2 : ℝ) ^ (j + 1) * p := by dsimp [X, endpoint]; push_cast; field_simp
    rw [heq, log_mul (by positivity) hp0.ne', log_pow]
    linarith [log_nonneg (by linarith : (1 : ℝ) ≤ p)]
  have hφ : (p : ℝ) / 2 ≤ p.totient := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.pos]
    push_cast
    linarith
  have hj : 0 < (↑(j + 1) : ℝ) := by positivity
  have hden := mul_le_mul hφ hlog (by positivity) (le_trans (by positivity) hφ)
  calc
    _ ≤ ∑ _q ∈ prog p X \ prog p t, (t : ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
      obtain ⟨h1, hm⟩ := mem_filter.mp h1
      have hQ := Nat.prime_of_mem_primesLE h1
      have hqt : t < q := by
        contrapose! h2
        exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h2, hQ⟩, hm⟩
      exact inv_anti₀ ht0 (by exact_mod_cast hqt.le)
    _ ≤ (C * X / (p.totient * log ((X : ℝ) / p))) * (t : ℝ)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_right (hc.trans hbt'.le) (inv_nonneg.mpr ht0.le)
    _ ≤ (C * X / ((p / 2 : ℝ) * ((↑(j + 1) : ℝ) * log 2))) * (t : ℝ)⁻¹ := by
      gcongr
    _ = _ := by rw [hX, Nat.cast_mul]; push_cast; field_simp; ring

private lemma prog_mono (p : ℕ) {u v : ℕ} (h : u ≤ v) : prog p u ⊆ prog p v :=
  filter_subset_filter _ (Nat.primesLE_mono h)

private lemma reciprocal_upper : ∃ B : ℝ, 0 < B ∧ ∀ {p n : ℕ}, p.Prime → 4 ≤ n →
    ∑ q ∈ prog p n, (q : ℝ)⁻¹ ≤ (1 + log p + B * (3 + log (log n))) / p := by
  open MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshUniformWanted in
  obtain ⟨C, hC, hbt⟩ := brun_titchmarsh_uniform
    (1 / 2) (by norm_num) (by norm_num)
  let B := 4 * C / log 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro p n hp hn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsum (j : ℕ) : ∑ q ∈ prog p (endpoint p j), (q : ℝ)⁻¹ ≤
      (1 + log p) / p + (B / p) * (harmonic j : ℝ) := by
    induction j with
    | zero => simpa [endpoint] using prog_le_square hp
    | succ j ih =>
      have hsub := prog_mono p (u := endpoint p j) (v := endpoint p (j + 1)) (by
        unfold endpoint; rw [pow_succ (2 : ℕ)]; gcongr; omega)
      rw [← sum_sdiff hsub (f := fun q : ℕ => (q : ℝ)⁻¹)]
      have hb := dyadic_upper hC hbt hp j
      change _ ≤ B / p * _ at hb
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      linarith
  let J := Nat.log 2 n + 1
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hlog2 : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hlog4 : log 4 ≤ 2 := by linarith [log_four_eq, log_two_lt_d9]
  have hlogn : 1 ≤ log n := by linarith [log_le_log (by norm_num : (0 : ℝ) < 4) hn', log_four_eq]
  have hJ : (J : ℝ) ≤ 4 * log n := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0.ne'
    have hl := log_le_log (by positivity) hpow
    rw [log_pow] at hl
    simp only [J, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  have hH : (harmonic J : ℝ) ≤ 3 + log (log n) := by
    have h := log_le_log (by dsimp [J]; positivity : 0 < (J : ℝ)) hJ
    rw [log_mul (by norm_num) (by linarith)] at h
    linarith [harmonic_le_one_add_log J]
  have hnJ : n ≤ endpoint p J := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (prog_mono p hnJ) (by intros; positivity)
    _ ≤ _ := hsum J
    _ ≤ (1 + log p) / p + B / p * (3 + log (log n)) := by gcongr
    _ = _ := by ring

open Classical in
private noncomputable def exceptions (n z : ℕ) :=
  (Ioc 0 n).filter (fun m => (primorial z).Coprime m ∧ ¬IsCyclicNumber m)

private def largePrimes (n z : ℕ) := (Ioc z n).filter Nat.Prime

private lemma bad_form {m : ℕ} (hm : 0 < m) (hb : ¬IsCyclicNumber m) :
    (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m) ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≡ 1 [MOD p] ∧ p * q ∣ m := by
  by_cases hsq : Squarefree m
  · right
    obtain ⟨p, hp, hd, hφ⟩ := Nat.Prime.not_coprime_iff_dvd.mp (fun h => hb ⟨hm, h⟩)
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self hm, one_mul] at hφ
    obtain ⟨q, hq, h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hφ
    have hQ := Nat.prime_of_mem_primeFactors hq
    have hpq : p < q := by
      have hq₂ := hQ.two_le
      exact (Nat.le_of_dvd (show 0 < q - 1 by omega) h).trans_lt (by omega)
    exact ⟨p, q, hp, hQ, ((Nat.modEq_iff_dvd' hQ.pos).mpr h).symm,
      ((Nat.coprime_primes hp hQ).mpr hpq.ne).mul_dvd_of_dvd_of_dvd hd
          (Nat.dvd_of_mem_primeFactors hq)⟩
  · left
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    simpa [pow_two] using hsq

-- Count multiples of each forbidden prime square or prime pair; overlaps only enlarge the bound.
private lemma exception_count (n z : ℕ) :
    (#(exceptions n z) : ℝ) ≤ n * ∑ p ∈ largePrimes n z,
      ((p : ℝ)⁻¹ ^ 2 + (p : ℝ)⁻¹ * ∑ q ∈ prog p n, (q : ℝ)⁻¹) := by
  classical
  let M (d : ℕ) := (Ioc 0 n).filter (d ∣ ·)
  let cover (p : ℕ) := M (p ^ 2) ∪ (prog p n).biUnion (fun q => M (p * q))
  have hsub : exceptions n z ⊆ (largePrimes n z).biUnion cover := by
    intro m hm
    obtain ⟨hI, hr, hb⟩ := mem_filter.mp hm
    obtain ⟨hm₀, hmn⟩ := mem_Ioc.mp hI
    have hlp {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : p ∈ largePrimes n z := by
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, (Nat.le_of_dvd hm₀ hd).trans hmn⟩, hp⟩
      by_contra! hz
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_primorial_iff.mpr hz) hd hr
    rcases bad_form hm₀ hb with ⟨p, hp, hd⟩ | ⟨p, q, hp, hq, hmod, hd⟩
    · exact mem_biUnion.mpr ⟨p, hlp hp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd),
        mem_union_left _ (mem_filter.mpr ⟨hI, hd⟩)⟩
    · have hqle := (Nat.le_of_dvd hm₀ ((dvd_mul_left q p).trans hd)).trans hmn
      exact mem_biUnion.mpr ⟨p, hlp hp ((dvd_mul_right p q).trans hd), mem_union_right _
        (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hmod⟩,
          mem_filter.mpr ⟨hI, hd⟩⟩)⟩
  have hM (d : ℕ) : (#(M d) : ℝ) ≤ (n : ℝ) / d := by
    dsimp only [M]; rw [Nat.Ioc_filter_dvd_card_eq_div]; exact Nat.cast_div_le
  calc
    _ ≤ ∑ p ∈ largePrimes n z, (#(cover p) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      have hcard : (#(cover p) : ℝ) ≤ #(M (p ^ 2)) + ∑ q ∈ prog p n, (#(M (p * q)) : ℝ) := by
        exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
      apply hcard.trans
      calc
        _ ≤ (n : ℝ) / (p ^ 2 : ℕ) + ∑ q ∈ prog p n, (n : ℝ) / (p * q : ℕ) :=
          add_le_add (hM _) (sum_le_sum fun q _ => hM _)
        _ = _ := by push_cast; simp [div_eq_mul_inv, mul_add, ← mul_sum, mul_comm]

open Filter Asymptotics Topology

private lemma log_cube_summable : Summable fun k : ℕ => log (k : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
  apply Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => (k : ℝ) ^ (-(3 / 2) : ℝ))
    (Real.summable_nat_rpow.mpr (by norm_num))
  have hb := ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
      eventually_ge_atTop (1 : ℕ)] with k h hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog := log_nonneg hk'
  have he : (-(3 / 2) : ℝ) = 1 / 2 - 2 := by norm_num
  rw [he, rpow_sub hk0, Real.rpow_two, Real.norm_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [Real.rpow_natCast, Real.norm_of_nonneg hlog, abs_of_nonneg hlog,
    Real.norm_of_nonneg (rpow_nonneg hk0.le _)] using h

private lemma exception_bound : ∃ B D : ℝ, 0 < B ∧ ∀ n z : ℕ, 4 ≤ n → 2 ≤ z → z ≤ n →
    (#(exceptions n z) : ℝ) ≤ n * ((2 + B * (3 + log (log n))) / z + D / (log z) ^ 2) := by
  obtain ⟨B, hB, hprog⟩ := reciprocal_upper
  let D := ∑' k : ℕ, log (k : ℝ) ^ 3 / (k : ℝ) ^ 2
  refine ⟨B, D, hB, ?_⟩
  intro n z hn hz hzn
  have hz₁ : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hL := log_pos hz₁
  let s := largePrimes n z
  let F := 2 + B * (3 + log (log n))
  have hln : 1 ≤ log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [log_le_log (by norm_num : (0 : ℝ)<4) h4, log_four_eq, log_two_gt_d9]
  have hF : 0 ≤ F := by dsimp [F]; have := log_nonneg hln; positivity
  have hsq : ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ (Ioc z n)) (by intros; positivity)).trans
    exact (sum_Ioc_inv_sq_le_sub (by omega) hzn).trans (sub_le_self _ (by positivity))
  have hlog : ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ D / (log z) ^ 2 := by
    rw [le_div_iff₀ (by positivity), sum_mul]
    calc
      _ ≤ ∑ p ∈ s, log (p : ℝ) ^ 3 / (p : ℝ) ^ 2 := by
        apply sum_le_sum
        intro p hp
        have hzp : z < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
        have hlogp := log_le_log (zero_lt_one.trans hz₁) (by exact_mod_cast hzp.le : (z : ℝ) ≤ p)
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hlogp 2) (hL.le.trans hlogp)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [this]) (by positivity)
      _ ≤ _ := log_cube_summable.sum_le_tsum s fun k _ => by
        rcases k with _ | k
        · simp
        · have := log_nonneg (show (1 : ℝ) ≤ ↑(k + 1) by exact_mod_cast Nat.le_add_left 1 k)
          positivity
  apply (exception_count n z).trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _))
  change (∑ p ∈ s, _) ≤ F / z + D / (log z) ^ 2
  calc
    _ ≤ ∑ p ∈ s, (F * ((p : ℝ) ^ 2)⁻¹ + log p / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p hp
      have hpr : p.Prime := (mem_filter.mp hp).2
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hprog hpr hn) (by positivity))).trans
      dsimp [F]; simp only [div_eq_mul_inv, inv_pow]; ring_nf; exact le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, div_eq_mul_inv F]
      exact add_le_add (mul_le_mul_of_nonneg_left hsq hF) hlog

private noncomputable def U (x : ℝ) := log (log x)
private noncomputable def L (x : ℝ) := log (U x)
private noncomputable def Y (x : ℝ) := U x * L x ^ 2

private lemma tendsto_U : Tendsto U atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
private lemma tendsto_L : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_U
private lemma tendsto_Y : Tendsto Y atTop atTop :=
  tendsto_U.atTop_mul_atTop₀ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_L)

private lemma cutoff_small : Y =o[atTop] log := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto tendsto_log_atTop
  refine (IsBigO.of_bound' (g := fun x : ℝ => U x ^ 3) ?_).trans_isLittleO h
  filter_upwards [tendsto_U.eventually_ge_atTop 1] with x hx
  have h := log_le_self (zero_le_one.trans hx)
  have hL : 0 ≤ L x := log_nonneg hx
  rw [Real.norm_of_nonneg (by dsimp only [Y]; positivity), Real.norm_of_nonneg (by positivity)]
  unfold Y
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL h 2) (zero_le_one.trans hx)]

private lemma rough_main : Tendsto (fun x => (#(rough x (Y x)) : ℝ) * L x / x)
    atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_L).const_mul 2
  have hh : Tendsto (fun x => log (Y x) / L x) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add hl
    rw [mul_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [tendsto_U.eventually_gt_atTop 0, tendsto_L.eventually_gt_atTop 0] with x hu hl
    change 1 + 2 * (log (L x) / L x) = log (U x * L x ^ 2) / L x
    rw [log_mul hu.ne' (pow_pos hl _).ne', log_pow, ← show L x = log (U x) from rfl]
    field_simp
    push_cast
    ring
  have h := (rough_limit tendsto_Y cutoff_small).div hh (by norm_num)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_Y.eventually_gt_atTop 1, tendsto_L.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with x hx hL hx₀
  change _ * _ / x / (log (Y x) / L x) = _
  field_simp [(log_pos hx).ne', hL.ne', hx₀.ne']

private lemma exception_negligible : Tendsto (fun x : ℝ =>
    (#(exceptions ⌊x⌋₊ ⌊Y x⌋₊) : ℝ) * L x / x) atTop (𝓝 0) := by
  obtain ⟨B, D, hB, h⟩ := exception_bound
  let K := 2 + 4 * B
  have hK : 0 < K := by dsimp [K]; positivity
  have hmajor : Tendsto (fun x => (2 * K+|D|) / L x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_L.eventually_gt_atTop 0] with x hx hL
    positivity
  filter_upwards [eventually_ge_atTop (4 : ℝ), tendsto_U.eventually_ge_atTop 2,
    tendsto_L.eventually_ge_atTop 2, cutoff_small.bound one_pos] with x hx hu hl hcut
  let z := ⌊Y x⌋₊
  let n := ⌊x⌋₊
  have hx₀ : 0 < x := by linarith
  have hu₀ : 0 < U x := by linarith
  have hl₀ : 0 < L x := by linarith
  have hy₀ : 0 ≤ Y x := by dsimp [Y]; positivity
  have hyl : 2 * U x ≤ Y x := by
    dsimp [Y]; nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ L x ^ 2 by nlinarith) hu₀.le]
  have hz' := Nat.lt_floor_add_one (Y x)
  change Y x < (z : ℝ) + 1 at hz'
  have hzu : U x ≤ z := by linarith
  have hzy : Y x / 2 ≤ z := by linarith
  have hz₂ : 2 ≤ z := by exact_mod_cast (hu.trans hzu : (2 : ℝ) ≤ z)
  have hzL : L x ≤ log z := log_le_log hu₀ hzu
  have hzn : z ≤ n := by
    apply Nat.floor_le_floor
    rw [Real.norm_of_nonneg hy₀, Real.norm_of_nonneg (log_nonneg (by linarith)), one_mul] at hcut
    exact hcut.trans (log_le_self hx₀.le)
  have hn₄ : 4 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnX : (n : ℝ) ≤ x := Nat.floor_le hx₀.le
  have hnU : log (log n) ≤ U x := log_le_log (log_pos hn₁) (log_le_log (by linarith) hnX)
  have hF : 2 + B * (3 + log (log n)) ≤ K * U x := by
    dsimp [K]; nlinarith [mul_le_mul_of_nonneg_left hnU hB.le, mul_le_mul_of_nonneg_left hu hB.le]
  have hypos : 0 < Y x / 2 := by linarith
  have hA : (2 + B * (3 + log (log n))) / z ≤ (2 * K) / (L x) ^ 2 := calc
    _ ≤ K * U x / (Y x / 2) := by
      apply (div_le_div_of_nonneg_right hF (by positivity)).trans
      exact div_le_div_of_nonneg_left (by positivity) hypos hzy
    _ = _ := by dsimp [Y]; field_simp
  have hD : D / (log z) ^ 2 ≤ |D| / (L x) ^ 2 := by
    apply (div_le_div_of_nonneg_right (le_abs_self D) (sq_nonneg _)).trans
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hl₀)
        (pow_le_pow_left₀ hl₀.le hzL 2)
  have he := (h n z hn₄ hz₂ hzn).trans
      (mul_le_mul_of_nonneg_left (add_le_add hA hD) (Nat.cast_nonneg n))
  rw [← add_div] at he
  have he' := he.trans (mul_le_mul_of_nonneg_right hnX (by positivity))
  change (#(exceptions n z) : ℝ) * L x / x ≤ _
  calc
    _ ≤ x * ((2 * K+|D|) / (L x) ^ 2) * L x / x := by gcongr
    _ = _ := by field_simp

private lemma omitted_negligible : Tendsto (fun x : ℝ =>
    (1 + (⌊x⌋₊.primeCounting : ℝ)) * L x / x) atTop (𝓝 0) := by
  have r := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hr : Tendsto (fun x : ℝ => 3 * (U x / log x)) atTop (𝓝 0) := by
    simpa [U] using r.const_mul 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_L.eventually_gt_atTop 0] with x hx hL
    positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_U.eventually_gt_atTop 0,
      prime_error] with x hx hu hp
  have hx₀ := zero_lt_one.trans hx
  have hlx := log_pos hx
  have hLu : L x ≤ U x := log_le_self hu.le
  calc
    _ ≤ (1 + (⌊x⌋₊.primeCounting : ℝ)) * U x / x := by gcongr
    _ ≤ (3 * x / log x) * U x / x := by
      gcongr
      exact (le_div_iff₀ hlx).mpr hp
    _ = _ := by field_simp

open Classical in
private theorem composite_lower (c : ℝ) (hc : c < exp (-eulerMascheroniConstant)) :
    ∀ᶠ x : ℝ in atTop,
      c ≤ (((Finset.Icc 1 ⌊x⌋₊).filter fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬m.Prime).card : ℝ) *
        log (log (log x)) / x := by
  have h := (rough_main.sub exception_negligible).sub omitted_negligible
  rw [sub_zero, sub_zero] at h
  filter_upwards [h.eventually_const_le hc, eventually_gt_atTop (1 : ℝ),
    tendsto_L.eventually_gt_atTop 0] with x hh hx hL
  let n := ⌊x⌋₊
  let z := ⌊Y x⌋₊
  have hsub : rough x (Y x) ⊆ cyclicSet n ∪ exceptions n z := by
    intro m hm
    obtain ⟨hI, hr⟩ := mem_filter.mp hm
    by_cases hC : IsCyclicNumber m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr (mem_Ioc.mp hI), hC⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hI, hr, hC⟩)
  have hcard : #(rough x (Y x)) ≤ 1 + n.primeCounting + #(compositeSet n) + #(exceptions n z) := by
    rw [← card_split (Nat.floor_pos.mpr hx.le)]
    exact (card_le_card hsub).trans (card_union_le ..)
  have hcardR : (#(rough x (Y x)) : ℝ) - #(exceptions n z) - (1 + n.primeCounting)
      ≤ #(compositeSet n) := by
    have h' : (#(rough x (Y x)) : ℝ) ≤ 1 + n.primeCounting + #(compositeSet n)
        + #(exceptions n z) := by
      exact_mod_cast hcard
    linarith
  change _ ≤ (#(compositeSet n) : ℝ) * L x / x
  apply hh.trans
  rw [← sub_div, ← sub_div, ← sub_mul, ← sub_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR hL.le)
      (zero_le_one.trans hx.le)

private noncomputable def Z (x : ℝ) := U x / (L x) ^ 2

private lemma Z_bounds : ∀ᶠ x : ℝ in atTop, 0 < Z x ∧ Z x ≤ U x ∧ U x ≤ log x := by
  filter_upwards [tendsto_U.eventually_gt_atTop 0, tendsto_L.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 0] with x hu hl hlog
  exact ⟨div_pos hu (sq_pos_of_pos (zero_lt_one.trans_le hl)),
    div_le_self hu.le (by nlinarith : 1 ≤ L x ^ 2), log_le_self hlog⟩

private lemma rough_small : Tendsto (fun x => (#(rough x (Z x)) : ℝ) * L x / x)
    atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have hZ : Tendsto Z atTop atTop := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_U
    have ht : Tendsto (fun x => (L x) ^ 2 / U x) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨h, ?_⟩
      filter_upwards [tendsto_U.eventually_gt_atTop 0, tendsto_L.eventually_gt_atTop 0] with x hu hl
      exact div_pos (sq_pos_of_pos hl) hu
    unfold Z
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp ht
  have hz : Z =o[atTop] log := by
    have hU : U =o[atTop] log := isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop
    apply (IsBigO.of_bound' (g := U) ?_).trans_isLittleO hU
    filter_upwards [Z_bounds] with x hx
    simpa [Real.norm_of_nonneg hx.1.le, Real.norm_of_nonneg (hx.1.le.trans hx.2.1)] using hx.2.1
  have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_L).const_mul 2
  have hh : Tendsto (fun x => log (Z x) / L x) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub hl
    rw [mul_zero, sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [tendsto_U.eventually_gt_atTop 0, tendsto_L.eventually_gt_atTop 0] with x hu hl
    change 1 - 2 * (log (L x) / L x) = log (U x / L x ^ 2) / L x
    rw [log_div hu.ne' (pow_pos hl _).ne', log_pow, ← show L x = log (U x) from rfl]
    field_simp
    push_cast
    ring
  have h := (rough_limit hZ hz).div hh (by norm_num)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hZ.eventually_gt_atTop 1, tendsto_L.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with x hx hL hx₀
  change _ * _ / x / (log (Z x) / L x) = _
  field_simp [(log_pos hx).ne', hL.ne', hx₀.ne']

private def UniformLower : Prop := ∀ᶠ x : ℝ in atTop, ∀ p ∈ ⌊Z x⌋₊.primesLE,
  2 * L x ≤ ∑ q ∈ prog p ⌊x⌋₊, (q : ℝ)⁻¹

private lemma sieve_upper (hAP : UniformLower) : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    (#(cyclicSet ⌊x⌋₊) : ℝ) ≤ #(rough x (Z x)) + C * x / U x := by
  classical
  obtain ⟨C, hC, hpp⟩ := card_free_of_prime_set_le_exp_neg_sum_inv
  refine ⟨C, ?_⟩
  filter_upwards [hAP, Z_bounds, eventually_gt_atTop (1 : ℝ)] with x hx hZ hx₁
  let n := ⌊x⌋₊
  let s := ⌊Z x⌋₊.primesLE
  let P (p : ℕ) : Set ℕ := {q | q.Prime ∧ q ≡ 1 [MOD p]}
  let F (p : ℕ) := (Icc 1 n).filter (fun m => ∀ q ∈ P p, ¬q ∣ m)
  have hsub : cyclicSet n ⊆ rough x (Z x) ∪ s.biUnion F := by
    intro m hm
    obtain ⟨hI, hC⟩ := mem_filter.mp hm
    by_cases h : (primorial ⌊Z x⌋₊).Coprime m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp hI), h⟩)
    obtain ⟨p, hp, hprim, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    apply mem_union_right _ (mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr
        ⟨hp.dvd_primorial_iff.mp hprim, hp⟩, ?_⟩)
    refine mem_filter.mpr ⟨hI, fun q hq hqm => ?_⟩
    have hdiv := Nat.totient_dvd_of_dvd hqm
    rw [Nat.totient_prime hq.1] at hdiv
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm
      (((Nat.modEq_iff_dvd' hq.1.pos).mp hq.2.symm).trans hdiv) hC.2
  have hcard : (#(cyclicSet n) : ℝ) ≤ #(rough x (Z x)) + ∑ p ∈ s, (#(F p) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
        ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  refine hcard.trans (add_le_add le_rfl ?_)
  have hU : 0 < U x := hZ.1.trans_le hZ.2.1
  have hs : (#s : ℝ) ≤ U x := by
    have hs' : #s ≤ ⌊Z x⌋₊ := by
      have hsub : s ⊆ Ioc 0 ⌊Z x⌋₊ := fun q hq => mem_Ioc.mpr
        ⟨(Nat.prime_of_mem_primesLE hq).pos, Nat.le_of_mem_primesLE hq⟩
      simpa using card_le_card hsub
    exact (Nat.cast_le.mpr hs').trans ((Nat.floor_le hZ.1.le).trans hZ.2.1)
  calc
    _ ≤ ∑ _p ∈ s, C * x * exp (-(2 * L x)) := by
      refine sum_le_sum fun p hp => (hpp (P p) (fun q hq => hq.1) x hx₁).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      apply neg_le_neg
      refine (hx p hp).trans (le_of_eq (sum_congr ?_ (by simp [one_div])))
      ext q; simp only [mem_filter, mem_Iic, Nat.mem_primesLE, prog, P, Set.mem_ofPred_eq]; tauto
    _ ≤ (U x) * (C * x * exp (-(2 * L x))) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by
      rw [show -(2 * L x) = -L x + -L x by ring, exp_add, exp_neg,
          show exp (L x) = U x from exp_log hU]
      field_simp

private lemma composite_limit_of_progressions (hAP : UniformLower) :
    Tendsto (fun x => (#(compositeSet ⌊x⌋₊) : ℝ) * L x / x) atTop
        (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨C, hC⟩ := sieve_upper hAP
  have he : Tendsto (fun x => C * (L x / U x)) atTop (𝓝 0) := by
    simpa [L] using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_U).const_mul C
  have hupper := rough_small.add he
  rw [add_zero] at hupper
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨c', hcc, hc'⟩ := exists_between hc
    exact (composite_lower c' hc').mono fun _ hx => hcc.trans_le hx
  · intro c hc
    filter_upwards [hupper.eventually_lt_const hc, hC, eventually_gt_atTop (1 : ℝ),
      tendsto_L.eventually_gt_atTop 0] with x hh hb hx hL
    have hc' : #(compositeSet ⌊x⌋₊) ≤ #(cyclicSet ⌊x⌋₊) := by
      rw [card_split (Nat.floor_pos.mpr hx.le)]
      omega
    apply lt_of_le_of_lt _ hh
    have hx₀ := zero_lt_one.trans hx
    calc
      _ ≤ (#(rough x (Z x)) + C * x / U x) * L x / x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc').trans hb)
            hL.le) hx₀.le
      _ = _ := by field_simp [hx₀.ne']

end MetaMathlibExt

noncomputable section
open Filter Finset Complex MeasureTheory Asymptotics
open scoped Topology
namespace MetaMathlibExt

open MetaMathlibExt.card_totient_sigma_ge_div_isBigO

-- Subtract the Lambert weight from its pole. The remainder has total variation at most one.
private def remKernel (y : ℝ) := y⁻¹ - (Real.exp y - 1)⁻¹

private lemma kernel_bounds {y : ℝ} (hy : 0 < y) : 0 ≤ remKernel y ∧ remKernel y ≤ 1 := by
  have he : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  refine ⟨sub_nonneg.mpr (inv_anti₀ hy (by linarith [Real.add_one_le_exp y])), ?_⟩
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero y)] at h
  unfold remKernel
  field_simp
  linarith

private lemma kernel_antitone : AntitoneOn remKernel (Set.Ioi 0) := by
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt remKernel
      (-(y ^ 2)⁻¹ + Real.exp y / (Real.exp y - 1) ^ 2) y := by
    have he : Real.exp y - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne'
    convert (hasDerivAt_inv hy.ne').sub (((Real.hasDerivAt_exp y).sub_const 1).inv he) using 1
    · rfl
    · simp [div_eq_mul_inv, sub_eq_add_neg]
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
  intro y hy
  have hy' : 0 < y := interior_subset hy
  rw [(hd y hy').deriv]
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ y / 2 by positivity)
  rw [Real.sinh_eq, Real.exp_neg] at h
  have hE : 0 < Real.exp (y / 2) := Real.exp_pos _
  have hEs : Real.exp (y / 2) ^ 2 = Real.exp y := by rw [sq, ← Real.exp_add]; congr 1; ring
  have he : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy')
  have hle : y * Real.exp (y / 2) ≤ Real.exp y - 1 := by
    field_simp at h
    nlinarith only [h, hEs]
  have hle' := pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, hEs] at hle'
  rw [neg_add_nonpos_iff, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos he) (sq_pos_of_pos hy')]
  linarith

open scoped ComplexOrder

set_option backward.isDefEq.respectTransparency.types false in
private lemma coeff_formula {p : ℕ} (χ : DirichletCharacter ℂ p) (n : ℕ) :
    χ.zetaMul n = ∑ d ∈ n.divisors, χ d := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  exact sum_congr rfl fun d hd =>
      (χ.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hd).ne').symm

private lemma square_coeff {p : ℕ} {χ : DirichletCharacter ℂ p} (hχ : χ ^ 2 = 1)
    {m : ℕ} (hm : 0 < m) : 1 ≤ χ.zetaMul (m ^ 2) := by
  rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ (pow_ne_zero _ hm.ne')]
  apply Finset.one_le_prod₀
  intro q hq
  have hQ := Nat.prime_of_mem_primeFactors hq
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  change 1 ≤ χ.zetaMul (q ^ (2 * m.factorization q))
  rw [coeff_formula χ _, Nat.sum_divisors_prime_pow hQ]
  simp only [Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ q with h | h | h
  · simp [h, zero_pow_eq]
  · simp [h, Complex.le_def]
  · simp [h, neg_one_geom_sum]

private lemma lambert_identity (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasSum (fun n : ℕ+ => (∑ d ∈ (n : ℕ).divisors, a d) * r ^ (n : ℕ))
      (∑' d : ℕ+, a d * (r ^ (d : ℕ) / (1 - r ^ (d : ℕ)))) := by
  let F (t : ℕ+ × ℕ+) := a t.1.val * r ^ (t.1.val * t.2.val)
  have hf : Summable F := by
    have hh : Summable fun t : ℕ+ × ℕ+ => r ^ (t.1.val * t.2.val) := by
      simpa using (summable_prod_mul_pow 0 (r := r) (by rwa [Real.norm_of_nonneg hr.le]))
    exact hh.of_norm_bounded fun t => by
      dsimp [F]; rw [abs_mul, abs_of_nonneg (pow_nonneg hr.le _)]
      exact mul_le_of_le_one_left (by positivity) (ha _)
  have he (d : ℕ+) : ∑' k : ℕ+, F (d, k) = a d * (r ^ (d : ℕ) / (1 - r ^ (d : ℕ))) := by
    have hrp : ‖r ^ (d : ℕ)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_lt_one₀ hr.le hr' d.pos.ne'
    simp only [F, pow_mul, tsum_mul_left, tsum_pnat_eq_tsum_succ, pow_succ',
      tsum_geometric_of_norm_lt_one hrp, div_eq_mul_inv]
  have htotal := sigmaAntidiagonalEquivProd.hasSum_iff.mpr hf.hasSum
  have h := htotal.sigma (fun n => hasSum_fintype (fun i => F (sigmaAntidiagonalEquivProd ⟨n, i⟩)))
  rw [hf.tsum_prod, show (fun d : ℕ+ => ∑' k : ℕ+, F (d, k)) = _ from funext he] at h
  refine h.congr_fun fun n => ?_
  simp only [F, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
    Finset.univ_eq_attach, PNat.mk_coe,
        Finset.sum_attach _ (fun t : ℕ × ℕ => a t.1 * r ^ (t.1 * t.2))]
  rw [Nat.sum_divisorsAntidiagonal (fun d k => a d * r ^ (d * k)), sum_mul]
  exact sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

private def lamp (T : ℝ) (n : ℕ) : ℝ := (Real.exp (n / T) - 1)⁻¹

private lemma lamp_geom {T : ℝ} (hT : 0 < T) (n : ℕ) :
    lamp T n = (Real.exp (-1 / T)) ^ n / (1 - (Real.exp (-1 / T)) ^ n) := by
  have h : (Real.exp (-1 / T)) ^ n = (Real.exp (n / T))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  rw [h, lamp]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have he := Real.one_lt_exp_iff.mpr (div_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) hT)
  field_simp [ne_of_gt he, (sub_pos.mpr he).ne', Real.exp_ne_zero _]

private lemma lamp_nonneg {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 ≤ lamp T n :=
  inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (Nat.cast_nonneg _) hT.le)))

private lemma lamp_summable {T : ℝ} (hT : 0 < T) : Summable (lamp T) := by
  have hr : ‖Real.exp (-1 / T)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hT
  change Summable fun n : ℕ => lamp T n
  simpa only [lamp_geom hT, pow_zero, one_mul] using
      summable_norm_pow_mul_geometric_div_one_sub 0 hr

-- For a quadratic character the convolution with one is nonnegative and at least one on squares.
private lemma lamp_lower {p : ℕ} (χ : DirichletCharacter ℂ p) (hχ : χ ^ 2 = 1)
    (M : ℕ) (hM : 0 < M) :
    (M : ℝ) / 3 ≤ ∑' j : ℕ, (χ (j + 1 : ℕ)).re * lamp ((M : ℝ) ^ 2) (j + 1) := by
  let T := (M : ℝ) ^ 2
  let r := Real.exp (-1 / T)
  have hT : 0 < T := by dsimp [T]; positivity
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr
      (by dsimp [T]; exact div_neg_of_neg_of_pos (by norm_num) hT)
  let a (n : ℕ) := (χ n).re
  have ha (n : ℕ) : |a n| ≤ 1 := (abs_re_le_norm _).trans (χ.norm_le_one _)
  have H := lambert_identity a ha hr hr'
  have hcoeff (n : ℕ) : ∑ d ∈ n.divisors, a d = (χ.zetaMul n).re := by
    rw [coeff_formula, Complex.re_sum]
  simp only [hcoeff] at H
  let f (i : ℕ) : ℕ+ := ⟨(i + 1) ^ 2, by positivity⟩
  have hinj : Function.Injective f := by
    intro i j h
    have he : (i + 1) ^ 2 = (j + 1) ^ 2 := congrArg Subtype.val h
    nlinarith
  have hb (i : ℕ) (hi : i ∈ range M) : 1 / 3 ≤ (χ.zetaMul (f i)).re * r ^ (f i).val := by
    have hiM : i + 1 ≤ M := mem_range.mp hi
    have hs : 1 ≤ (χ.zetaMul (f i)).re := (square_coeff (m := i + 1) hχ (by omega)).1
    have hrpow : 1 / 3 ≤ r ^ (f i).val := by
      rw [show r ^ (f i).val = Real.exp ((f i).val * (-1 / T)) from (Real.exp_nat_mul ..).symm]
      calc
        _ ≤ Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have hsq : ((f i).val : ℝ) ≤ T := by
            dsimp [f, T]; exact_mod_cast Nat.pow_le_pow_left hiM 2
          field_simp; linarith
    exact (by norm_num : 1 / 3 = 1 * (1 / 3 : ℝ)) ▸ mul_le_mul hs hrpow (by norm_num) (by linarith)
  calc
    _ = ∑ _i ∈ range M, (1 / 3 : ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum hb
    _ = ∑ d ∈ (range M).image f, (χ.zetaMul d).re * r ^ d.val :=
        (sum_image (f := fun d : ℕ+ => (χ.zetaMul d).re * r ^ d.val)
      (fun _ _ _ _ h => hinj h)).symm
    _ ≤ _ := H.summable.sum_le_tsum _ fun n _ =>
        mul_nonneg (DirichletCharacter.zetaMul_nonneg hχ _).1 (pow_nonneg hr.le _)
    _ = _ := by
      rw [H.tsum_eq, tsum_pnat_eq_tsum_succ (f := fun d : ℕ => a d * (r ^ d / (1 - r ^ d)))]
      simp [a, lamp_geom hT, r, T]

private def aRe {p : ℕ} (χ : DirichletCharacter ℂ p) (j : ℕ) := (χ (j + 1 : ℕ)).re
private def tilt (t : ℝ) (j : ℕ) := ((j + 1 : ℕ) : ℝ) ^ (1 - t)

private lemma tilt_bound {t : ℝ} (ht : 1 ≤ t) (j : ℕ) : 0 ≤ tilt t j ∧ tilt t j ≤ 1 :=
  ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast j.succ_pos) (by linarith)⟩

private lemma re_L_sum {p : ℕ} (χ : DirichletCharacter ℂ p) {t : ℝ} (ht : 1 < t) :
    HasSum (fun j : ℕ => aRe χ j * ((j + 1 : ℕ) : ℝ) ^ (-t))
      (LSeries (fun n : ℕ => χ n) (t : ℂ)).re := by
  have h := Complex.hasSum_re (χ.LSeriesSummable_of_one_lt_re (show 1 < (t : ℂ).re by simpa)).hasSum
  have h' := (hasSum_nat_add_iff
      (f := fun n => (LSeries.term (fun n : ℕ => χ n) (t : ℂ) n).re) 1).mpr
    (by simpa [LSeries.term, LSeries] using h :
        HasSum _ ((LSeries (fun n : ℕ => χ n) (t : ℂ)).re + _))
  refine h'.congr_fun fun j => ?_
  rw [LSeries.term_of_ne_zero (by omega), div_eq_mul_inv, ← Complex.cpow_neg]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp [aRe, Complex.mul_re]

private lemma weighted_lamp_upper {p : ℕ} [NeZero p] [Fact (1 < p)] (χ : DirichletCharacter ℂ p)
    (hne : χ ≠ 1) {T t : ℝ} (hT : 0 < T) (ht : 1 < t) :
    ∑' j : ℕ, aRe χ j * tilt t j * lamp T (j + 1) ≤
        T * ‖LSeries (fun n : ℕ => χ n) (t : ℂ)‖ + p := by
  let g (j : ℕ) := tilt t j * remKernel ((j + 1 : ℕ) / T)
  have hg0 (j : ℕ) : 0 ≤ g j := mul_nonneg (tilt_bound ht.le j).1
    (kernel_bounds (div_pos (Nat.cast_pos.mpr j.succ_pos) hT)).1
  have hga : Antitone g := by
    intro i j hij
    have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hij
    apply mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hij' (by linarith : 1 - t ≤ 0))
      (kernel_antitone (div_pos (by positivity) hT) (div_pos (by positivity) hT)
          (div_le_div_of_nonneg_right hij' hT.le))
      (kernel_bounds (div_pos (by positivity) hT)).1 (tilt_bound ht.le i).1
  have hAbel (N : ℕ) : |∑ j ∈ range N, aRe χ j * g j| ≤ p := by
    apply (abs_sum_mul_le_mul_of_abs_sum_range_le (M := (p : ℝ))
        (g := g) ?_ hg0 (hga.antitoneOn _)).trans
    · apply mul_le_of_le_one_right (by positivity)
      exact (mul_le_of_le_one_right (tilt_bound ht.le 0).1
          (kernel_bounds (div_pos (by positivity) hT)).2).trans (tilt_bound ht.le 0).2
    · intro k _
      have h := char_partial_sums χ hne k
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] at h
      simpa [aRe, Complex.re_sum, Nat.add_comm 1] using
        (abs_re_le_norm _).trans h
  have he (j : ℕ) : aRe χ j * tilt t j * lamp T (j + 1) =
      T * (aRe χ j * ((j + 1 : ℕ) : ℝ) ^ (-t)) - aRe χ j * g j := by
    have hx : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    simp only [g, tilt, remKernel, lamp, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
    field_simp; ring
  have hs : Summable (fun j : ℕ => aRe χ j * tilt t j * lamp T (j + 1)) := by
    apply ((summable_nat_add_iff 1).mpr (lamp_summable hT)).of_norm_bounded
    intro j
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (tilt_bound ht.le j).1,
        Real.norm_of_nonneg (lamp_nonneg hT _)]
    apply mul_le_of_le_one_left (lamp_nonneg hT _)
    exact (mul_le_of_le_one_right (norm_nonneg _) (tilt_bound ht.le j).2).trans
        ((abs_re_le_norm _).trans (χ.norm_le_one _))
  have hb (N : ℕ) : ∑ j ∈ range N, aRe χ j * tilt t j * lamp T (j + 1) ≤
      T * ∑ j ∈ range N, aRe χ j * ((j + 1 : ℕ) : ℝ) ^ (-t) + p := by
    simp_rw [he]; rw [sum_sub_distrib, ← mul_sum]; linarith [(abs_le.mp (hAbel N)).1]
  have hlim := le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat
    (((re_L_sum χ ht).tendsto_sum_nat.const_mul T).add_const (p : ℝ)) hb
  exact hlim.trans (add_le_add (mul_le_mul_of_nonneg_left (re_le_norm _) hT.le) le_rfl)

-- Abel summation controls the pole-subtracted series, uniformly as the exponent decreases to one.
private lemma lamp_upper {p : ℕ} [NeZero p] [Fact (1 < p)] (χ : DirichletCharacter ℂ p)
    (hne : χ ≠ 1) {T s : ℝ} (hT : 0 < T) (hs : 1 < s) :
    ∑' j : ℕ, aRe χ j * lamp T (j + 1) ≤
        T * (‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ + 2 * p * (s - 1)) + p := by
  have hlim : Tendsto (fun t : ℝ => ∑' j : ℕ, aRe χ j * tilt t j * lamp T (j + 1)) (𝓝[>] 1)
      (𝓝 (∑' j : ℕ, aRe χ j * lamp T (j + 1))) := by
    apply tendsto_tsum_of_dominated_convergence ((summable_nat_add_iff 1).mpr (lamp_summable hT))
    · intro j
      have hpow : Tendsto (fun t : ℝ => tilt t j) (𝓝[>] 1) (𝓝 (tilt 1 j)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds
        exact tendsto_const_nhds.rpow (tendsto_const_nhds.sub tendsto_id) (.inl (by positivity))
      simpa [tilt] using (hpow.const_mul (aRe χ j)).mul_const (lamp T (j + 1))
    · filter_upwards [self_mem_nhdsWithin] with t ht j
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (tilt_bound (le_of_lt ht) j).1,
        Real.norm_of_nonneg (lamp_nonneg hT _)]
      apply mul_le_of_le_one_left (lamp_nonneg hT _)
      exact (mul_le_of_le_one_right (norm_nonneg _) (tilt_bound (le_of_lt ht) j).2).trans
        ((abs_re_le_norm _).trans (χ.norm_le_one _))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with t ht hts
  refine (weighted_lamp_upper χ hne hT ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ hT.le) le_rfl)
  have hdiff := norm_char_series_sub_le χ hne ht hts.le
  have hn := norm_sub_norm_le (LSeries (fun n : ℕ => χ n) (t : ℂ))
      (LSeries (fun n : ℕ => χ n) (s : ℂ))
  have hpos : 1 < t := ht
  linarith [mul_le_mul_of_nonneg_left (show s - t ≤ s - 1 by linarith)
      (by positivity : 0 ≤ 2 * (p : ℝ))]

private lemma character_lower {p : ℕ} [NeZero p] [Fact (1 < p)] (χ : DirichletCharacter ℂ p)
    (hne : χ ≠ 1) {s : ℝ} (hs : 1 < s) (hsmall : 2 * (16 * (p : ℝ)) ^ 2 * (s - 1) ≤ 1) :
    ((16 : ℝ) * p)⁻¹ ^ 8 ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ := by
  by_cases hχ : χ ^ 2 = 1
  · have hp0 : 0 < p := p.pos_of_neZero
    let M := 12 * p
    have hM : 0 < M := Nat.mul_pos (by decide) hp0
    have hlo := lamp_lower χ hχ M hM
    have hup := lamp_upper χ hne (T := (M : ℝ) ^ 2) (by positivity) hs
    have h := hlo.trans hup
    dsimp [M] at h
    push_cast at h
    have h₁ : 2 * (12 * (p : ℝ)) ^ 2 * (s - 1) ≤ 1 := by
      refine le_trans ?_ hsmall
      gcongr; norm_num
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) p)
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp0
    have h3 : (144 * (p : ℝ))⁻¹ ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      apply le_of_mul_le_mul_left (a := (p : ℝ)) _ (by positivity)
      nlinarith only [h, h₂, Nat.cast_nonneg (α := ℝ) p]
    apply le_trans _ h3
    rw [inv_pow]
    apply inv_anti₀ (by positivity)
    calc
      144 * (p : ℝ) ≤ (16 * p : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hpR (Nat.cast_nonneg (α := ℝ) p)]
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith) (by decide : 2 ≤ 8)
  · exact norm_even_series_lower χ hne hχ hs

private def charError : ℝ := ∑' r : Nat.Primes, (r.val : ℝ) ^ (-2 : ℝ)

-- At the residue one, orthogonality averages the real prime sums with no signs.
private lemma series_lower {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) (hs₂ : s ≤ 2)
    (hsmall : 2 * (16 * (p : ℝ)) ^ 2 * (s - 1) ≤ 1) :
    -Real.log (s - 1) / p - (Real.log 2 + 8 * Real.log (16 * p) + charError) ≤
      ∑' r : Nat.Primes, if (r.val : ZMod p) = 1 then (r.val : ℝ) ^ (-s) else 0 := by
  classical
  let instPrime : Fact p.Prime := ⟨hp⟩
  let w (r : Nat.Primes) := (r.val : ℝ) ^ (-s)
  let F (χ : DirichletCharacter ℂ p) (r : Nat.Primes) := (χ r.val).re * w r
  let B := Real.log 2 + 8 * Real.log (16 * p) + charError
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (16 * (p : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlog2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hw := Nat.Primes.summable_rpow.mpr (show -s < -1 by linarith)
  have hF (χ : DirichletCharacter ℂ p) : Summable (F χ) := by
    apply hw.of_norm_bounded
    intro r
    change ‖(χ (r.val : ZMod p)).re * (r.val : ℝ) ^ (-s)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_of_le_one_left (by positivity) ((abs_re_le_norm _).trans (χ.norm_le_one _))
  have hterm (χ : DirichletCharacter ℂ p) :
      (if χ = 1 then -Real.log (s - 1) else 0) - B ≤ ∑' r, F χ r := by
    have he : |(∑' r, F χ r) - Real.log ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖| ≤ charError :=
        prime_char_sum_approx χ hs
    have he' := (abs_le.mp he).1
    dsimp only [B]
    split_ifs with hχ
    · subst χ
      have h := Real.log_le_log (by positivity) (norm_one_series_lower hp.primeFactors hp hs)
      rw [Real.log_div (inv_ne_zero (by linarith)) (by norm_num), Real.log_inv] at h
      linarith
    · have h := Real.log_le_log (by positivity) (character_lower χ hχ hs hsmall)
      rw [Real.log_pow, Real.log_inv, Nat.cast_ofNat] at h
      linarith
  have horth (r : Nat.Primes) : ∑ χ : DirichletCharacter ℂ p, F χ r =
      (p.totient : ℝ) * (if (r.val : ZMod p) = 1 then w r else 0) := by
    have H := congrArg Complex.re
      (DirichletCharacter.sum_char_inv_mul_char_eq ℂ
        (isUnit_one : IsUnit (1 : ZMod p)) (r.val : ZMod p))
    change (∑ χ : DirichletCharacter ℂ p, χ (1 : ZMod p)⁻¹ * χ (r.val : ZMod p)).re =
      (if (1 : ZMod p) = r.val then (p.totient : ℂ) else 0).re at H
    simp only [inv_one, map_one, one_mul, Complex.re_sum] at H
    dsimp only [F]; rw [← sum_mul, H]
    by_cases h : (r.val : ZMod p) = 1 <;> simp [h, eq_comm (a := (1 : ZMod p))]
  have H := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ p))) (fun χ _ => hterm χ)
  have hc : Fintype.card (DirichletCharacter ℂ p) = p.totient := Nat.card_eq_fintype_card.symm.trans
    (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p)
  rw [sum_sub_distrib, sum_const, card_univ, hc, nsmul_eq_mul,
      ← Summable.tsum_finsetSum (fun χ _ => hF χ)] at H
  simp only [sum_ite_eq', mem_univ, ite_true, horth, tsum_mul_left] at H
  have hφ : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hpos : 0 ≤ -Real.log (s - 1) := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  apply (sub_le_sub_right (div_le_div_of_nonneg_left hpos hφ
      (by exact_mod_cast Nat.totient_le p)) _).trans
  apply le_of_mul_le_mul_left (a := (p.totient : ℝ)) _ hφ
  rw [mul_sub, mul_comm (p.totient : ℝ) (_ / _), div_mul_cancel₀ _ hφ.ne']
  exact H

private lemma reciprocal_lower {q : ℕ} (hp : q.Prime) {x : ℝ} (hx : Real.exp 4 ≤ x)
    (hsmall : 2 * (16 * (q : ℝ)) ^ 2 * (Real.sqrt (Real.log x))⁻¹ ≤ 1) :
    Real.log (Real.log x) / (2 * q) - (Real.log 2 + 8 * Real.log (16 * q) + charError + 5) ≤
      ∑ p ∈ (⌊x⌋₊.primesLE).filter (fun p : ℕ => (p : ZMod q) = 1), (p : ℝ)⁻¹ := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog4 : 4 ≤ Real.log x := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos _) hx
  let z := Real.sqrt (Real.log x)
  have hz : 2 ≤ z := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hz0 : 0 < z := by linarith
  let d := z⁻¹
  have hd0 : 0 < d := inv_pos.mpr hz0
  have hd : d ≤ 1 / 2 := (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hz).trans_eq (by norm_num)
  let s := 1 + d
  have hs : 1 < s := by dsimp [s]; linarith
  have hs' : s ≤ 3 / 2 := by dsimp [s]; linarith
  have hlogd : -Real.log (s - 1) = Real.log (Real.log x) / 2 := by
    rw [show s - 1 = d by dsimp [s]; ring, show d = (Real.sqrt (Real.log x))⁻¹ from rfl,
      Real.log_inv, neg_neg, Real.log_sqrt (by linarith)]
  have hs0 : s - 1 = d := by dsimp [s]; ring
  have h := series_lower hp hs (by linarith) (by rwa [hs0])
  rw [hlogd, div_div] at h
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (-s)
  let W (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = 1 then w n else 0
  have hW : Summable W := (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).of_nonneg_of_le
    (fun n => by unfold W; split_ifs <;> positivity)
    (fun n => by unfold W w; split_ifs <;> first | exact le_rfl | positivity)
  have hrewrite : (∑' p : Nat.Primes, if (p.val : ZMod q) = 1 then w p.val else 0) =
      ∑' n : ℕ, W n := by
    let G (n : ℕ) : ℝ := if (n : ZMod q) = 1 then w n else 0
    calc
      _ = ∑' n : ℕ, {n | n.Prime}.indicator G n :=
        _root_.tsum_subtype {n : ℕ | n.Prime} G
      _ = _ := by
        apply tsum_congr
        intro n
        by_cases hn : n.Prime <;> simp [Set.indicator, W, G, hn]
  change _ ≤ (∑' p : Nat.Primes, if (p.val : ZMod q) = 1 then w p.val else 0) at h
  rw [hrewrite, ← hW.sum_add_tsum_nat_add (⌊x⌋₊ + 1)] at h
  let v (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 + d / 2))
  have hv : Summable v := Real.summable_nat_rpow.mpr (by linarith)
  have hxpow : x ^ (-(d / 2)) = Real.exp (-(z / 2)) := by
    rw [Real.rpow_def_of_pos hx0, ← show z ^ 2 = Real.log x from Real.sq_sqrt (by linarith)]
    congr 1
    change z ^ 2 * -(z⁻¹ / 2) = -(z / 2)
    field_simp [hz0.ne']
  have htail : (∑' n : ℕ, W (n + (⌊x⌋₊ + 1))) ≤ 5 := by
    have h0 : 0 ≤ x ^ (-(d / 2)) := Real.rpow_nonneg hx0.le _
    have hv' : Summable (fun n : ℕ => v (n + (⌊x⌋₊ + 1))) := (summable_nat_add_iff _).mpr hv
    have hbound (k : ℕ) : W (k + (⌊x⌋₊ + 1)) ≤ x ^ (-(d / 2)) * v (k + (⌊x⌋₊ + 1)) := by
      let n := k + (⌊x⌋₊ + 1)
      have hn : x ≤ (n : ℝ) := (Nat.lt_floor_add_one x).le.trans (by dsimp [n]; push_cast; linarith)
      have hn0 := hx0.trans_le hn
      have hpow := Real.rpow_le_rpow_of_nonpos hx0 hn (show -(d / 2) ≤ 0 by linarith)
      change W n ≤ x ^ (-(d / 2)) * v n
      have hwle : W n ≤ w n := by unfold W w; split_ifs <;> first | exact le_rfl | positivity
      refine hwle.trans ?_
      rw [show w n = (n : ℝ) ^ (-s) from rfl,
        show -s = -(d / 2) + -(1 + d / 2) by dsimp [s]; ring, Real.rpow_add hn0]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have hsum_v : (∑' n : ℕ, v (n + (⌊x⌋₊ + 1))) ≤ ∑' n : ℕ, v n := by
      rw [← hv.sum_add_tsum_nat_add (⌊x⌋₊ + 1)]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by dsimp [v]; positivity)
    have hvbound : (∑' n : ℕ, v n) ≤ 1 + 2 * z := by
      have hh := (zeta_sum_bounds (s := 1 + d / 2) (by linarith)).2
      rw [show 1 + d / 2 - 1 = d / 2 by ring] at hh
      change _ ≤ 1 + 2 * z
      convert hh using 1
      simp [d, div_eq_mul_inv, mul_comm]
    calc
      _ ≤ ∑' n : ℕ, x ^ (-(d / 2)) * v (n + (⌊x⌋₊ + 1)) :=
        ((summable_nat_add_iff _).mpr hW).tsum_le_tsum hbound (hv'.mul_left _)
      _ ≤ x ^ (-(d / 2)) * (1 + 2 * z) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hsum_v.trans hvbound) h0
      _ ≤ 5 := by
        rw [hxpow]
        have hh : 1 + 2 * z ≤ 5 * Real.exp (z / 2) := by
          linarith [Real.add_one_le_exp (z / 2)]
        calc
          _ ≤ Real.exp (-(z / 2)) * (5 * Real.exp (z / 2)) :=
            mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
          _ = _ := by rw [Real.exp_neg]; field_simp
  have hhead : (∑ n ∈ range (⌊x⌋₊ + 1), W n) ≤
      ∑ p ∈ (⌊x⌋₊.primesLE).filter (fun p : ℕ => (p : ZMod q) = 1), (p : ℝ)⁻¹ := by
    rw [show (⌊x⌋₊.primesLE).filter (fun p : ℕ => (p : ZMod q) = 1) =
      (range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = 1) from by
        ext n; simp [Nat.mem_primesLE, and_assoc]]
    rw [sum_filter]
    apply sum_le_sum
    intro n _
    rw [show W n = if n.Prime ∧ (n : ZMod q) = 1 then w n else 0 from rfl]
    split_ifs with hn
    · rw [show w n = (n : ℝ) ^ (-s) from rfl, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.1.one_le) (by linarith)
    · rfl
  linarith only [h, htail, hhead]

end MetaMathlibExt

end

open Filter Finset Asymptotics Topology Real
namespace MetaMathlibExt

private lemma enough_progressions : UniformLower := by
  let E := log 2 + 8 * log 16 + charError + 5
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 512))
  filter_upwards [Z_bounds, tendsto_U.eventually_ge_atTop 1,
    tendsto_L.eventually_ge_atTop (max 22 (E + 1)), eventually_ge_atTop (exp 4),
    tendsto_log_atTop.eventually hsmall] with x hz hu hl hx hsmall p hp
  have hP := Nat.prime_of_mem_primesLE hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hP.pos
  have hpZ : (p : ℝ) ≤ Z x := (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans
      (Nat.floor_le hz.1.le)
  have hpU := hpZ.trans hz.2.1
  have hL₂ : 22 ≤ L x := (le_max_left ..).trans hl
  have hLE : E + 1 ≤ L x := (le_max_right ..).trans hl
  have hLpos : 0 < L x := by linarith
  have hlogx := hu.trans hz.2.2
  have hsqrt := sqrt_pos.mpr (zero_lt_one.trans_le hlogx)
  have hpow : U x ^ (2 : ℕ) ≤ (1 / 512) * sqrt (log x) := by
    change ‖U x ^ (2 : ℝ)‖ ≤ (1 / 512) * ‖log x ^ (1 / 2 : ℝ)‖ at hsmall
    simpa only [Real.rpow_two, ← sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sqrt_nonneg _)] using hsmall
  have hδ : 2 * (16 * (p : ℝ)) ^ 2 * (sqrt (log x))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hsqrt]
    nlinarith [pow_le_pow_left₀ hp₀.le hpU 2]
  have h := reciprocal_lower hP hx hδ
  have hset : (⌊x⌋₊.primesLE).filter (fun r : ℕ => (r : ZMod p) = 1) = prog p ⌊x⌋₊ := by
    apply filter_congr
    intro r _
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff r 1 p
  rw [hset] at h
  refine le_trans ?_ h
  have h1 : (L x) ^ 2 / 2 ≤ U x / (2 * p) := by
    have := (le_div_iff₀ (sq_pos_of_pos hLpos)).mp hpZ
    rw [le_div_iff₀ (by positivity)]
    linarith only [this]
  have h2 := log_le_log hp₀ hpU
  change log (p : ℝ) ≤ L x at h2
  rw [log_mul (by norm_num : (16 : ℝ) ≠ 0) hp₀.ne']
  change 2 * L x ≤ U x / (2 * p) - _
  dsimp [E] at hLE
  nlinarith [mul_nonneg (sub_nonneg.mpr hL₂) hLpos.le]

private lemma same_limit :
    (fun x : ℝ => (#(cyclicSet ⌊x⌋₊) : ℝ)) ~[atTop] fun x => (#(compositeSet ⌊x⌋₊) : ℝ) := by
  have hcc := composite_limit_of_progressions enough_progressions
  have hA := hcc.add omitted_negligible
  rw [add_zero] at hA
  have h := hA.div hcc (exp_ne_zero _)
  rw [div_self (exp_ne_zero _)] at h
  apply isEquivalent_of_tendsto_one
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_L.eventually_gt_atTop 0] with x hx hl
  have hs : (#(cyclicSet ⌊x⌋₊) : ℝ) = 1 + ⌊x⌋₊.primeCounting + #(compositeSet ⌊x⌋₊) := by
    exact_mod_cast card_split (Nat.floor_pos.mpr hx.le)
  change (_ * L x / x + _ * L x / x) / (_ * L x / x) = (#(cyclicSet ⌊x⌋₊) : ℝ) / _
  rw [hs, ← add_div, ← add_mul, div_div_div_cancel_right₀ (zero_lt_one.trans hx).ne',
    mul_div_mul_right _ _ hl.ne']
  congr 1
  ring

open Classical in
/-- **Asymptotic count of cyclic and composite cyclic numbers.** For real $x$, let $A(x)$ be the
number of cyclic numbers $m$ with $1 \le m \le x$, and let $cc(x)$ be the number of composite
cyclic numbers $m \le x$, that is, cyclic numbers $m > 1$ that are not prime. Then, as
$x \to \infty$, $A(x) \sim cc(x)$ and $cc(x) \sim x e^{-\gamma} / \log \log \log x$, where
$\gamma$ is the Euler–Mascheroni constant.

Source: John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Lemma 1 (`integers-2025-A23-lem-1`). -/
public theorem cyclicCount_isEquivalent_compositeCyclicCount :
    let A : ℝ → ℝ := fun x => (((Finset.Icc 1 ⌊x⌋₊).filter IsCyclicNumber).card : ℝ)
    let cc : ℝ → ℝ := fun x =>
      (((Finset.Icc 1 ⌊x⌋₊).filter fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬m.Prime).card : ℝ)
    IsEquivalent atTop A cc ∧
      IsEquivalent atTop cc (fun x => x * Real.exp (-Real.eulerMascheroniConstant) /
        Real.log (Real.log (Real.log x))) := by
  refine ⟨same_limit, isEquivalent_of_tendsto_one ?_⟩
  have h := (composite_limit_of_progressions enough_progressions).div_const
    (exp (-eulerMascheroniConstant))
  rw [div_self (exp_ne_zero _)] at h
  refine h.congr' ?_
  filter_upwards [tendsto_L.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with x hl hx
  change (#(compositeSet ⌊x⌋₊) : ℝ) * L x / x / _ = _ / (x * exp _ / L x)
  field_simp [hl.ne', hx.ne', exp_ne_zero _]
  rfl

end MetaMathlibExt
