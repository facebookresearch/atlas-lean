/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Moments
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Lower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two evaluations of a sum of log factorials

Expanding the logarithm as a divisor sum gives the signed floor sum as the
coefficient of the von Mangoldt function. Stirling bounds give a second
evaluation in terms of the two moments of the divisor lists.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

open Finset Real
open ArithmeticFunction (vonMangoldt)
open MathlibExt.NumberTheory.BreuschWanted.Internal (log_fact_lower log_fact_upper)

/-- Sum over the list of the logarithm of the factorial of `⌊y / d⌋₊`. -/
@[expose] public noncomputable def logFacts (l : List ℕ) (y : ℝ) : ℝ :=
  (l.map fun d : ℕ => log (⌊y / d⌋₊.factorial : ℝ)).sum

private theorem expand_one (y : ℝ) (d : ℕ) :
    log (⌊y / d⌋₊.factorial : ℝ) =
      ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * ((⌊y⌋₊ / k / d : ℕ) : ℝ) := by
  rw [Nat.floor_div_natCast]
  let N := ⌊y⌋₊ / d
  have hl (n : ℕ) : log (n.factorial : ℝ) = ∑ k ∈ Ioc 0 n, log k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
        (by exact_mod_cast (Nat.factorial_pos n).ne'), ih, sum_Ioc_succ_top (Nat.zero_le n),
        add_comm]
  rw [hl, ← show (∑ k ∈ Ioc 0 N, (vonMangoldt * (ArithmeticFunction.zeta :
      ArithmeticFunction ℝ)) k) = ∑ k ∈ Ioc 0 N, log k by
        simp only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply],
      ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  have hs : Ioc 0 N ⊆ Ioc 0 ⌊y⌋₊ := Ioc_subset_Ioc_right (Nat.div_le_self _ _)
  have hd (k : ℕ) : ⌊y⌋₊ / k / d = N / k := by
    unfold N
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp_rw [hd]
  apply sum_subset hs
  intro k hk h
  have hlt : N < k := lt_of_not_ge fun hle => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, hle⟩)
  simp [Nat.div_eq_of_lt hlt]

/-- Expanding the logarithm by
`ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum`, the coefficient of Λ(k) for
`1 ≤ k ≤ ⌊y⌋₊` is the sum of quotients of `⌊y⌋₊ / k` by entries of `l`. -/
public theorem logFacts_eq (l : List ℕ) (y : ℝ) :
    logFacts l y =
      ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * (floors l (⌊y⌋₊ / k) : ℝ) := by
  induction l with
  | nil => simp [logFacts, floors]
  | cons d l ih =>
    simp only [logFacts, floors, List.map_cons, List.sum_cons, Int.cast_add,
      Int.cast_natCast, mul_add, sum_add_distrib] at ih ⊢
    rw [expand_one, ih]

-- Apply the two Stirling inequalities in Breusch.Lower at the integer part,
-- and bound the loss from moving the main term from the integer to the real.
private theorem factorial_error {x : ℝ} (hx : 1 ≤ x) (hx' : log x ≤ 46) :
    |log (⌊x⌋₊.factorial : ℝ) - (x * log x - x)| ≤ 48 := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx₀ : 0 < x := by linarith
  have h₁ := log_fact_lower hn
  have h₂ := log_fact_upper hn
  have h₃ := log_le_log hn₀ hnx
  have h₄ := log_le_sub_one_of_pos (div_pos hx₀ hn₀)
  rw [log_div hx₀.ne' hn₀.ne'] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ hn₀.le
  rw [mul_sub (n : ℝ) (x / n), mul_div_cancel₀ _ hn₀.ne'] at h₅
  have h₆ := mul_le_mul_of_nonneg_right (show x - (n : ℝ) ≤ 1 by linarith)
    (log_nonneg hx)
  have h₇ := mul_le_mul_of_nonneg_left h₃ hn₀.le
  have h₈ := mul_le_mul_of_nonneg_right hnx (log_nonneg hx)
  rw [abs_le]
  constructor <;> linarith

private theorem logFacts_error (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d ∧ d ≤ 5738)
    {y : ℝ} (hy : 10 ^ 16 ≤ y) (hy' : log y ≤ 46) :
    |logFacts l y - y * ((log y - 1) * weight l - logWeight l)| ≤ 48 * l.length := by
  induction l with
  | nil => simp [weight, logWeight, logFacts]
  | cons d l ih =>
    specialize ih fun e he => hl e (List.mem_cons_of_mem _ he)
    obtain ⟨hd, hd'⟩ := hl d List.mem_cons_self
    have hd₀ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hd₁ : (d : ℝ) ≤ 5738 := by exact_mod_cast hd'
    have hd₂ : 0 < (d : ℝ) := by linarith
    have hy₀ : 0 < y := by linarith
    have hx : 1 ≤ y / d := by rw [le_div_iff₀ hd₂]; linarith
    have hx' : log (y / d) ≤ 46 :=
      (log_le_log (by linarith) (div_le_self hy₀.le hd₀)).trans hy'
    have h := factorial_error hx hx'
    rw [log_div hy₀.ne' hd₂.ne'] at h
    have he : logFacts (d :: l) y - y * ((log y - 1) * weight (d :: l) - logWeight (d :: l)) =
        (log (⌊y / d⌋₊.factorial : ℝ) - (y / d * (log y - log d) - y / d)) +
          (logFacts l y - y * ((log y - 1) * weight l - logWeight l)) := by
      simp only [weight, logWeight, logFacts, List.map_cons, List.sum_cons]
      ring
    rw [he, List.length_cons, Nat.cast_succ, mul_add, mul_one, add_comm (48 * _)]
    exact (abs_add_le _ _).trans (add_le_add h ih)

/-- For `y ≥ 10^16` with `log y ≤ 46`, the signed logarithms of factorials
give at least `0.99977 * y`. -/
public theorem logFacts_lower {y : ℝ} (hy : 10 ^ 16 ≤ y) (hy' : log y ≤ 46) :
    0.99977 * y ≤ logFacts pos y - logFacts neg y := by
  have hp := (abs_le.mp (logFacts_error pos pos_bounds hy hy')).1
  have hm := (abs_le.mp (logFacts_error neg neg_bounds hy hy')).2
  rw [lengths.1] at hp
  rw [lengths.2.1] at hm
  push_cast at hp hm
  have h₂ := mul_le_mul_of_nonneg_right hy' (neg_nonneg.mpr mass_bounds.2)
  have h₄ : 0.999779 ≤ (log y - 1) * (weight pos - weight neg) +
      (logWeight neg - logWeight pos) := by
    linarith only [h₂, mass_bounds.1, mass_bounds.2, logWeight_bound]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ y by linarith)
  linarith only [h₅, hp, hm, hy]

end MetaMathlibExt.LogPrimeEnvelope
