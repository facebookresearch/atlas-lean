/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.DyadicScales
public import MathlibExt.NumberTheory.SquareInterval.Transfer
public import Mathlib.NumberTheory.Primorial
import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic

/-!
# Prime sums for logarithmic cutoffs

Compare the exponential of the reciprocal prime sum with the logarithm,
and with the reciprocal of the unit density of a primorial. A difference
of two such prime sums gives the mass for a scale on an interval of primes.
-/

open Finset Real Filter MetaMathlibExt
open Nat.SquareInterval (density density_pos)

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- Exponential of the sum of reciprocals of the primes up to `n`. -/
@[expose] public def primeExp (n : ℕ) : ℝ :=
  exp (∑ p ∈ n.primesLE, 1 / (p : ℝ))

/-- By `DuffinSchaeffer.cast_totient_eq_mul_prod`, the sieve density at `n` equals the
fraction of units modulo the primorial of `n`. -/
public theorem density_eq_totient_div_primorial (n : ℕ) :
    density n = (primorial n).totient / (primorial n : ℝ) := by
  rw [density, DuffinSchaeffer.cast_totient_eq_mul_prod, primeFactors_primorial,
    mul_div_cancel_left₀ _ (by exact_mod_cast primorial_ne_zero n)]

/-- The unit density is at most the exponential of the negative reciprocal prime sum. -/
public theorem unitDensity_le (n : ℕ) : density n ≤ 1 / primeExp n := by
  rw [density, primeExp, one_div, ← exp_neg, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ ?_ (fun p _ => by linarith [add_one_le_exp (-(1 / (p : ℝ)))])
  intro p hp
  have h : 1 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact sub_nonneg.mpr (div_le_self (by norm_num) h.le)

private lemma density_inv (n : ℕ) :
    (density n)⁻¹ = ∏ p ∈ n.primesLE, (p : ℝ) / (p - 1 : ℝ) := by
  rw [density, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h : 1 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have h' : 0 < (p : ℝ) := by linarith
  field_simp

/-- For some absolute `C ≥ 8` and all sufficiently large `n`, both the
exponential of the reciprocal prime sum and the inverse primorial unit
density lie between `log n / C` and `C log n`, in that order. -/
public theorem prime_moments :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ᶠ n : ℕ in atTop, log n / C ≤ primeExp n ∧
      primeExp n ≤ (density n)⁻¹ ∧ (density n)⁻¹ ≤ C * log n := by
  obtain ⟨D, hD, hprod⟩ := DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  let B := |meisselMertensConstant| + 1
  let C := 8 + D + exp B
  have hC : 8 ≤ C := by unfold C; linarith [exp_pos B]
  refine ⟨C, hC, ?_⟩
  have h : ∀ᶠ n : ℕ in atTop, |(∑ p ∈ n.primesLE, 1 / (p : ℝ)) - log (log n)| ≤ B :=
    tendsto_sum_primesLE_one_div_sub_log_log.abs.eventually (ge_mem_nhds (by unfold B; linarith))
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn'
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans (b := log n / exp B)
    · exact div_le_div_of_nonneg_left hl.le (exp_pos _) (by unfold C; linarith)
    rw [div_le_iff₀ (exp_pos _), primeExp, ← exp_add]
    exact (log_le_iff_le_exp hl).mp (by linarith [(abs_le.mp hn).1])
  · have hp : 0 < primeExp n := exp_pos _
    rw [le_inv_comm₀ hp (density_pos n)]
    simpa [one_div] using unitDensity_le n
  · rw [density_inv]
    exact (hprod n hn').trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [exp_pos B]) hl.le)

/-- Primes in the half-open interval `(w,R]`. -/
@[expose] public def gapPrimes (w R : ℕ) : Finset ℕ :=
  R.primesLE \ w.primesLE

/-- Membership is equivalent to primality and the two endpoint inequalities `w < p ≤ R`. -/
public theorem mem_gapPrimes {w R p : ℕ} :
    p ∈ gapPrimes w R ↔ p.Prime ∧ w < p ∧ p ≤ R := by
  rw [gapPrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  grind

private lemma scale_prime_sum {w R : ℕ} {t : ℝ} (ht : t ≤ log R) (hR : 0 < R)
    (f : ℕ → ℝ) :
    scaleSum (fun p : gapPrimes w R => p.val) (fun p => f p.val) t =
      ∑ p ∈ gapPrimes w ⌊exp t⌋₊, f p / p := by
  have he : {p ∈ gapPrimes w R | log (p : ℕ) ≤ t} = gapPrimes w ⌊exp t⌋₊ := by
    ext p
    rw [mem_filter, mem_gapPrimes, mem_gapPrimes, Nat.le_floor_iff (exp_pos _).le]
    have hle (hp : p.Prime) := log_le_iff_le_exp (y := t) (by exact_mod_cast hp.pos : 0 < (p : ℝ))
    have h : exp t ≤ R := (le_log_iff_exp_le (by positivity : 0 < (R : ℝ))).mp ht
    constructor
    · rintro ⟨⟨hp, hw, -⟩, ht'⟩
      exact ⟨hp, hw, (hle hp).mp ht'⟩
    · rintro ⟨hp, hw, ht'⟩
      exact ⟨⟨hp, hw, by exact_mod_cast ht'.trans h⟩, (hle hp).mpr ht'⟩
  rw [← he, sum_filter, sum_subtype _ (fun _ => Iff.rfl)]
  rfl

private lemma floor_exp_bound {t : ℝ} (ht : 2 ≤ t) :
    0 < ⌊exp t⌋₊ ∧ t / 2 ≤ log ⌊exp t⌋₊ ∧ log ⌊exp t⌋₊ ≤ t := by
  have h : 1 ≤ exp (t / 2) := one_le_exp_iff.mpr (by linarith)
  have hd : 2 ≤ exp (t / 2) := by linarith [add_one_le_exp (t / 2)]
  have he : exp (t / 2) ≤ ⌊exp t⌋₊ := by
    have hx : exp (t / 2) * exp (t / 2) = exp t := by rw [← exp_add, add_halves]
    linarith [Nat.lt_floor_add_one (exp t), mul_le_mul_of_nonneg_right hd (exp_pos (t / 2)).le]
  have hp : 0 < (⌊exp t⌋₊ : ℝ) := lt_of_lt_of_le (exp_pos _) he
  exact ⟨by exact_mod_cast hp, (le_log_iff_exp_le hp).mpr he,
    (log_le_iff_le_exp hp).mpr (Nat.floor_le (exp_pos t).le)⟩

/-- Let `C ≥ 8` give two-sided bounds `log n / C ≤ primeExp n ≤ C log n`
for every `n ≥ w`. Suppose the initial cutoff `b ≥ 2` satisfies `w ≤ exp b`,
there are `m > 0` scales, and `2ᵐ b ≤ log R` for positive `R`. Then the
primes in `(w,R]` satisfy `LevelBounds` with base mass
`b / (2 C primeExp w)` and constant `2 C²`. -/
public theorem prime_level_bounds {C b : ℝ} {w R m : ℕ} (hC : 8 ≤ C)
    (hp : ∀ n : ℕ, w ≤ n → log n / C ≤ primeExp n ∧ primeExp n ≤ C * log n)
    (hb : 2 ≤ b) (hw : (w : ℝ) ≤ exp b) (hm : 0 < m) (hR : 0 < R)
    (hc : 2 ^ m * b ≤ log R) :
    LevelBounds (fun p : gapPrimes w R => p.val) m b (b / (2 * C * primeExp w)) (2 * C ^ 2) := by
  have hc' : 0 < C := by linarith
  have hb' : 0 < b := by linarith
  have hw' : 0 < primeExp w := exp_pos _
  have h (u : Fin m) : b ≤ level b u ∧ level b u ≤ log R := by
    unfold level
    exact ⟨le_mul_of_one_le_left hb'.le (one_le_pow₀ (by norm_num)),
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) u.isLt.le) hb'.le) hc⟩
  have eq (u : Fin m) :
      exp (scaleSum (fun p : gapPrimes w R => p.val) (fun _ => 1) (level b u)) =
        primeExp ⌊exp (level b u)⌋₊ / primeExp w ∧ w ≤ ⌊exp (level b u)⌋₊ := by
    have hwu := Nat.le_floor (hw.trans (exp_le_exp.mpr (h u).1))
    refine ⟨?_, hwu⟩
    rw [scale_prime_sum (w := w) (h u).2 hR (fun _ => 1), gapPrimes,
      sum_sdiff_eq_sub (Nat.primesLE_mono hwu), exp_sub]
    rfl
  have hd : 8 ≤ 2 * C ^ 2 := by nlinarith
  refine ⟨hb', by positivity, by linarith, hm, ?_, ?_, ?_⟩
  · intro u
    rw [(eq u).1]
    have hl := (floor_exp_bound (hb.trans (h u).1)).2.1
    refine le_trans ?_ (div_le_div_of_nonneg_right (hp _ (eq u).2).1 hw'.le)
    unfold level at hl ⊢
    field_simp
    linarith
  · intro u
    rw [(eq u).1]
    have hl := (floor_exp_bound (hb.trans (h u).1)).2.2
    refine le_trans (div_le_div_of_nonneg_right
      ((hp _ (eq u).2).2.trans (mul_le_mul_of_nonneg_left hl hc'.le)) hw'.le) ?_
    unfold level
    field_simp
    exact le_rfl
  · intro u
    rw [scale_prime_sum (w := w) (h u).2 hR (fun p => log p)]
    refine (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ =>
      div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _))).trans ?_
    exact (Nat.sum_primesLE_log_div_le _).trans (mul_le_mul hd
      (floor_exp_bound (hb.trans (h u).1)).2.2 (log_natCast_nonneg _) (by positivity))

end

end MathlibExt.NumberTheory.GapCover
