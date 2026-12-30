/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.PrimitiveNondeficient
import MathlibExt.Analysis.SpecialFunctions.Log.Zelinsky
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Prime reciprocal sums of odd perfect and primitive non-deficient numbers

Lower bound on the prime reciprocal sum of a primitive non-deficient number in terms of
its least prime factor and abundancy surplus, after Joshua Zelinsky, *The Sum of the
Reciprocals of the Prime Divisors of an Odd Perfect or Odd Primitive Non-deficient
Number*, INTEGERS 25 (2025), Article A59 (arXiv:2402.14234v5), Proposition 3.
-/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

namespace MetaMathlibExt

/-- Derivative of `t ↦ log (1 + t) - t + t ^ 2 / 2`: `x ^ 2 / (1 + x)`. -/
private theorem hasDerivAt_phi (x : ℝ) (hx : (0 : ℝ) < 1 + x) :
    HasDerivAt (fun t => Real.log (1 + t) - t + t ^ 2 / 2) (x ^ 2 / (1 + x)) x := by
  have hne : (1 : ℝ) + x ≠ 0 := ne_of_gt hx
  have hlog : HasDerivAt (fun t => Real.log (1 + t)) ((1 + x)⁻¹) x := by
    have hcomp := (Real.hasDerivAt_log hne).comp x ((hasDerivAt_id x).const_add 1)
    simpa [Function.comp_def] using hcomp
  have hsub := hlog.sub (hasDerivAt_id x)
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    simpa using h
  have hadd := hsub.add hsq
  have hval : (1 + x)⁻¹ - 1 + x = x ^ 2 / (1 + x) := by field_simp; ring
  rw [hval] at hadd
  exact hadd

/-- If `x ≥ 0`, `f 0 = 0` and `f` has nonnegative derivative throughout `[0, x]`,
then `f x ≥ 0`. -/
private lemma remainder_nonneg {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 x, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : 0 ≤ f x := by
  have hdiff : DifferentiableOn ℝ f (Set.Icc 0 x) := fun t ht =>
    (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hdiff.continuousOn
    (hdiff.mono interior_subset) fun t ht => by
      obtain ⟨d, hd', hd0⟩ := hd t (interior_subset ht)
      exact hd'.deriv.symm ▸ hd0
  exact h0 ▸ hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

/-- Quadratic lower bound for the logarithm: `s - s ^ 2 / 2 ≤ log (1 + s)` for `s ≥ 0`. -/
private theorem sub_sq_div_two_le_log_one_add {s : ℝ} (hs : 0 ≤ s) :
    s - s ^ 2 / 2 ≤ Real.log (1 + s) := by
  let φ : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2
  have h : 0 ≤ φ s := by
    refine remainder_nonneg hs φ (by simp [φ]) ?_
    intro x hx
    have hx1 := add_pos_of_pos_of_nonneg one_pos hx.1
    exact ⟨_, hasDerivAt_phi x hx1, div_nonneg (sq_nonneg x) hx1.le⟩
  unfold φ at h
  linarith

/-- Derivative of the surplus remainder `T ↦ log (2 + T) - log 2 - T / 2 + T ^ 2 / 4`. -/
private theorem hasDerivAt_sig (x : ℝ) (hx : (0 : ℝ) < 2 + x) :
    HasDerivAt (fun t => Real.log (2 + t) - Real.log 2 - t / 2 + t ^ 2 / 4)
      (x * (x + 1) / (2 * (2 + x))) x := by
  have hne : (2 : ℝ) + x ≠ 0 := ne_of_gt hx
  have hlog : HasDerivAt (fun t => Real.log (2 + t)) ((2 + x)⁻¹) x := by
    have hcomp := (Real.hasDerivAt_log hne).comp x ((hasDerivAt_id x).const_add 2)
    simpa [Function.comp_def] using hcomp
  have hadd := ((hlog.sub_const (Real.log 2)).sub
    ((hasDerivAt_id x).div_const 2)).add ((hasDerivAt_pow 2 x).div_const 4)
  have hval : ((2 + x)⁻¹ - 1 / 2) + ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 4
      = x * (x + 1) / (2 * (2 + x)) := by
    norm_num
    field_simp
    ring
  rw [hval] at hadd
  exact hadd

/-- Quadratic minorant of the surplus remainder: `S ^ 2 / 8 ≤ slack S` for `S ≥ 0`. -/
private theorem sq_div_eight_le_slack {S : ℝ} (hS : 0 ≤ S) :
    S ^ 2 / 8 ≤ Real.log (2 + S) - Real.log 2 - S / 2 + S ^ 2 / 4 := by
  have hA := sub_sq_div_two_le_log_one_add (show (0 : ℝ) ≤ S / 2 by linarith)
  have hlog : Real.log (2 + S) - Real.log 2 = Real.log (1 + S / 2) := by
    have h2 : (2 : ℝ) + S ≠ 0 := by linarith
    rw [← Real.log_div h2 (by norm_num)]
    congr 1
    field_simp
  have hsq : (S / 2) ^ 2 / 2 = S ^ 2 / 8 := by ring
  rw [hlog]
  linarith

/-- For every real $S \ge -1$, the surplus remainder satisfies
$0 \le \log(2+S) - \log 2 - S/2 + S^2/4$. -/
public theorem slack_nonneg {S : ℝ} (hS : -1 ≤ S) :
    0 ≤ Real.log (2 + S) - Real.log 2 - S / 2 + S ^ 2 / 4 := by
  rcases le_total (0 : ℝ) S with h0 | h0
  · exact (div_nonneg (sq_nonneg S) (by norm_num : (0 : ℝ) ≤ 8)).trans
      (sq_div_eight_le_slack h0)
  · let σ : ℝ → ℝ := fun t => Real.log (2 + t) - Real.log 2 - t / 2 + t ^ 2 / 4
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hdiff : DifferentiableOn ℝ σ (Set.Icc S 0) := by
      intro x hx
      have hx2 : (0 : ℝ) < 2 + x := by
        have hxS : S ≤ x := hx.1
        linarith
      exact (hasDerivAt_sig x hx2).differentiableAt.differentiableWithinAt
    have hle : ∀ x ∈ interior (Set.Icc S 0), deriv σ x ≤ 0 := by
      rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_sig x (by linarith [hx.1, hS])).deriv]
      have hx0 : x < 0 := hx.2
      have hxS : S < x := hx.1
      have hx1 : (0 : ℝ) < x + 1 := by linarith
      have hx2 : (0 : ℝ) < 2 * (2 + x) := by
        have : (0 : ℝ) < 2 + x := by linarith
        positivity
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx0.le hx1.le) hx2.le
    have h := (convex_Icc S 0).image_sub_le_mul_sub_of_deriv_le
      hdiff.continuousOn (hdiff.mono interior_subset) hle S (Set.left_mem_Icc.mpr h0) 0
      (Set.right_mem_Icc.mpr h0) h0
    rw [hσ0] at h
    simp only [σ, zero_mul] at h
    linarith

/-- Derivative of `t ↦ t ^ 2 / 2 + t ^ 3 / 3 / (1 - t) + log (1 - t) + t`. -/
private theorem hasDerivAt_psi (x : ℝ) (hx1 : x < 1) :
    HasDerivAt (fun t => t ^ 2 / 2 + t ^ 3 / 3 / (1 - t) + Real.log (1 - t) + t)
      (x ^ 3 / (3 * (1 - x) ^ 2)) x := by
  have hne : (1 : ℝ) - x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    simpa using h
  have hnum : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    have h := (hasDerivAt_pow 3 x).div_const 3
    simpa using h
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_id' x).const_sub (1 : ℝ)
    simpa using h
  have hdiv := hnum.div hden hne
  have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * -1) x := by
    have hcomp := (Real.hasDerivAt_log hne).comp x hden
    simpa [Function.comp_def] using hcomp
  have h := ((h1.add hdiv).add hlog).add (hasDerivAt_id x)
  have hval : x + (x ^ 2 * (1 - x) - x ^ 3 / 3 * -1) / (1 - x) ^ 2 + (1 - x)⁻¹ * -1 + 1
      = x ^ 3 / (3 * (1 - x) ^ 2) := by
    field_simp
    ring
  rw [hval] at h
  exact h

/-- Cubic upper bound for `-log (1 - x) - x` on `[0, 1)`. -/
private theorem excess_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) - x ≤ x ^ 2 / 2 + x ^ 3 / 3 / (1 - x) := by
  let ψ : ℝ → ℝ := fun t => t ^ 2 / 2 + t ^ 3 / 3 / (1 - t) + Real.log (1 - t) + t
  have h : 0 ≤ ψ x := by
    refine remainder_nonneg hx0 ψ (by simp [ψ]) ?_
    intro t ht
    exact ⟨_, hasDerivAt_psi t (ht.2.trans_lt hx1),
      div_nonneg (pow_nonneg ht.1 3) (mul_nonneg (by norm_num) (sq_nonneg (1 - t)))⟩
  unfold ψ at h
  linarith

/-- Per-prime excess of `log (p / (p - 1))` over `1 / p`. -/
private theorem log_div_sub_one_sub_inv_le {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ)
      ≤ 1 / (p : ℝ) ^ 2 * (1 / 2 + 1 / (3 * ((p : ℝ) - 1))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have h1p : (1 : ℝ) / p < 1 := (div_lt_one hp0).mpr hp1
  have h := excess_le (show (0 : ℝ) ≤ 1 / p by positivity) h1p
  have hlog : -Real.log (1 - 1 / (p : ℝ)) = Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hp0' : (p : ℝ) ≠ 0 := ne_of_gt hp0
    have hpm : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < p := hp1
      linarith
    have heq : (1 : ℝ) - 1 / p = ((p : ℝ) - 1) / p := by field_simp
    rw [heq, ← Real.log_inv]
    congr 1
    field_simp
  have hrhs : (1 / (p : ℝ)) ^ 2 / 2 + (1 / (p : ℝ)) ^ 3 / 3 / (1 - 1 / (p : ℝ))
      = 1 / (p : ℝ) ^ 2 * (1 / 2 + 1 / (3 * ((p : ℝ) - 1))) := by
    have hp0' : (p : ℝ) ≠ 0 := ne_of_gt hp0
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith [hp1]
    field_simp
  rw [hlog, hrhs] at h
  linarith [h]

/-- Weierstrass product inequality: `1 + ∑ x ≤ ∏ (1 + x)` for nonnegative `x`. -/
private theorem one_add_sum_le_prod (s : Finset ℕ) (x : ℕ → ℝ) :
    (∀ i ∈ s, 0 ≤ x i) → 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.induction with
  | empty => intro; simp
  | insert a s has ih =>
    intro hx
    have hx' : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have ha : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx'
    have h1 : (0 : ℝ) ≤ 1 + x a := by linarith
    have h2 : (0 : ℝ) ≤ ∏ i ∈ s, (1 + x i) - (1 + ∑ i ∈ s, x i) := by
      linarith [ih hx']
    have h3 : (0 : ℝ) ≤ x a * ∑ i ∈ s, x i := mul_nonneg ha hsum
    rw [Finset.sum_insert has, Finset.prod_insert has]
    nlinarith [mul_nonneg h1 h2, h3]

/-- For every natural number $n$, the rational number `abundancySup n` coerced to $\mathbb R$
equals the real product of $p/(p-1)$ over the distinct prime factors $p$ of $n$.
For $n=0$ the product is empty and equals $1$. -/
public theorem abundancySup_cast (n : ℕ) :
    ((abundancySup n : ℚ) : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  unfold abundancySup
  rw [Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro p _
  push_cast
  ring_nf

/-- Each factor `p / (p - 1)` is at least one for `p ≥ 2`. -/
private theorem one_le_div_sub_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ p / (p - 1) := by
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  rw [le_div_iff₀ hp1]
  linarith

/-- For every natural number $n$, the product $H(n)$ of $p/(p-1)$ over its distinct prime
factors, viewed as a real number, satisfies $1 \le H(n)$. At $n=0$ the product is empty. -/
public theorem one_le_abundancySup (n : ℕ) :
    1 ≤ ((abundancySup n : ℚ) : ℝ) := by
  rw [abundancySup_cast]
  apply Finset.one_le_prod₀
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  exact one_le_div_sub_one hp2

/-- For `p ≥ 2`, the logarithmic excess is at most half of `1 / (p * (p - 1))`. -/
private lemma log_excess_le_half {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p : ℝ) / (p - 1)) - 1 / p ≤ (1 / ((p : ℝ) * (p - 1))) / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm : (0 : ℝ) < p - 1 := by linarith
  apply (log_div_sub_one_sub_inv_le hp).trans
  field_simp
  linarith

/-- Per-prime excess bounded by half the square of `1 / (p - 1)`. -/
private theorem log_div_sub_one_sub_inv_le_sq {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ) ≤ (1 / ((p : ℝ) - 1)) ^ 2 / 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpm : (0 : ℝ) < p - 1 := by linarith
  apply (log_excess_le_half hp).trans
  rw [div_pow, one_pow, sq]
  exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (mul_pos hpm hpm)
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hpm.le)) (by norm_num)

/-- The excess bound at `p = 2` from Zelinsky's `25 / 32` lemma. -/
private theorem log_two_sub_half_le : Real.log 2 - 1 / (2 : ℝ) ≤ 25 / 128 := by
  have h := log_one_add_one_div_sub_one_le 2 (by norm_num)
  norm_num at h
  linarith [h]

/-- If `q` is a prime factor of `n`, then `q / (q - 1)` times the quantity
`1 + ∑ 1 / (p - 1)` over the remaining prime factors is at most `abundancySup n`. -/
private lemma factor_mul_one_add_sum_le_abundancySup {n q : ℕ} (hq : q ∈ n.primeFactors) :
    (q : ℝ) / (q - 1) * (1 + ∑ p ∈ n.primeFactors.erase q, 1 / ((p : ℝ) - 1)) ≤
      (abundancySup n : ℝ) := by
  rw [abundancySup_cast, ← Finset.mul_prod_erase _ _ hq]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (one_le_div_sub_one hq2))
  have hpos : ∀ p ∈ n.primeFactors.erase q, (0 : ℝ) < p - 1 := by
    intro p hp
    exact sub_pos.mpr (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_lt)
  refine (one_add_sum_le_prod _ _ fun p hp => one_div_nonneg.mpr (hpos p hp).le).trans_eq ?_
  apply Finset.prod_congr rfl
  intro p hp
  have := hpos p hp
  field_simp
  ring

/-- For every natural `n`, the surplus remainder at `abundancySup n - 2` is nonnegative. -/
private lemma abundancySup_slack_nonneg (n : ℕ) :
    0 ≤ Real.log (abundancySup n : ℝ) - Real.log 2 - ((abundancySup n : ℝ) - 2) / 2
      + ((abundancySup n : ℝ) - 2) ^ 2 / 4 := by
  simpa only [add_sub_cancel] using
    slack_nonneg (S := (abundancySup n : ℝ) - 2) (by linarith [one_le_abundancySup n])

/-- For `0 ≤ a ≤ H - 2`, the surplus remainder at `H - 2` is at least `a ^ 2 / 8`. -/
private lemma sq_le_slack_of_le_surplus {a H : ℝ} (ha : 0 ≤ a) (hle : a ≤ H - 2) :
    a ^ 2 / 8 ≤ Real.log H - Real.log 2 - (H - 2) / 2 + (H - 2) ^ 2 / 4 := by
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hle 2) (by norm_num : (0 : ℝ) ≤ 8)).trans
  simpa only [add_sub_cancel] using sq_div_eight_le_slack (ha.trans hle)

/-- Excess estimate when `2` divides `n`: the odd part is controlled by the surplus. -/
private theorem excess_le_of_mem_two {n : ℕ} (hmem : 2 ∈ n.primeFactors) :
    ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
      ≤ 25 / 128 + (Real.log ((abundancySup n : ℚ) : ℝ) - Real.log 2
        - (((abundancySup n : ℚ) : ℝ) - 2) / 2
        + (((abundancySup n : ℚ) : ℝ) - 2) ^ 2 / 4) := by
  classical
  let O := n.primeFactors.erase 2
  have hprime : ∀ p ∈ O, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hx_nonneg : ∀ p ∈ O, (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := fun p hp =>
    one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hprime p hp).one_lt.le))
  have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [← Finset.add_sum_erase _ _ hmem, h2, Nat.cast_ofNat]
  apply add_le_add log_two_sub_half_le
  have hS : 2 * ∑ p ∈ O, 1 / ((p : ℝ) - 1) ≤ (abundancySup n : ℝ) - 2 := by
    have h := factor_mul_one_add_sum_le_abundancySup hmem
    rw [h2] at h
    unfold O
    linarith only [h]
  have h8 := sq_le_slack_of_le_surplus (mul_nonneg (by norm_num) (Finset.sum_nonneg hx_nonneg)) hS
  refine le_trans (Finset.sum_le_sum fun p hp => log_div_sub_one_sub_inv_le_sq
    (hprime p hp).two_le) (le_trans ?_ h8)
  rw [← Finset.sum_div]
  linarith only [Finset.sum_sq_le_sq_sum_of_nonneg hx_nonneg]

/-- Prime factors of an odd number are odd. -/
private theorem odd_of_mem_primeFactors_of_odd {n p : ℕ} (hodd : Odd n)
    (hp : p ∈ n.primeFactors) : Odd p := by
  exact Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_primeFactors hp) hodd.coprime_two_left)

/-- Excess estimate for odd `n` with least prime factor `3`. -/
private theorem excess_le_of_minFac_eq_three {n : ℕ} (hodd : Odd n) (hmf : n.minFac = 3) :
    ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
      ≤ 25 / 192 + (Real.log ((abundancySup n : ℚ) : ℝ) - Real.log 2
        - (((abundancySup n : ℚ) : ℝ) - 2) / 2
        + (((abundancySup n : ℚ) : ℝ) - 2) ^ 2 / 4) := by
  classical
  have h3mem : 3 ∈ n.primeFactors := by
    apply Nat.prime_three.mem_primeFactors _ hodd.pos.ne'
    rw [← hmf]
    exact Nat.minFac_dvd n
  set P' := n.primeFactors.erase 3 with hP'def
  have hprime : ∀ p ∈ P', p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hpodd : ∀ p ∈ P', Odd p :=
    fun p hp => odd_of_mem_primeFactors_of_odd hodd (Finset.mem_of_mem_erase hp)
  have hp5 : ∀ p ∈ P', 5 ≤ p := by
    intro p hp
    have hp2 := (hprime p hp).two_le
    have hne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    obtain ⟨k, hk⟩ := hpodd p hp
    omega
  rw [← Finset.add_sum_erase _ _ h3mem, ← hP'def]
  have he3 : Real.log ((((3 : ℕ) : ℝ)) / ((((3 : ℕ) : ℝ)) - 1)) - 1 / (((3 : ℕ) : ℝ))
      ≤ 1 / 12 := by
    have h := log_excess_le_half (p := 3) (by norm_num)
    norm_num at h ⊢
    exact h
  have hsum : ∑ p ∈ P', (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
      ≤ (∑ p ∈ P', 1 / ((p : ℝ) * ((p : ℝ) - 1))) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun p hp => log_excess_le_half (hprime p hp).two_le
  have hU5 : ∑ p ∈ P', 1 / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ (∑ p ∈ P', 1 / ((p : ℝ) - 1)) / 5 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5 p hp
    have hpm : (0 : ℝ) < p - 1 := by linarith
    rw [div_div, mul_comm _ (5 : ℝ)]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hp5r hpm.le)
  have hSge : (15 * ∑ p ∈ P', 1 / ((p : ℝ) * ((p : ℝ) - 1))) / 2 - 1 / 2
      ≤ ((abundancySup n : ℚ) : ℝ) - 2 := by
    have h := factor_mul_one_add_sum_le_abundancySup h3mem
    rw [← hP'def] at h
    norm_num only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] at h
    linarith only [h, hU5]
  set U' := ∑ p ∈ P', 1 / ((p : ℝ) * ((p : ℝ) - 1)) with hU'def
  rcases lt_or_ge U' (3 / 32) with hU | hU
  · linarith only [hsum, he3, abundancySup_slack_nonneg n, hU]
  · have hApos : (0 : ℝ) < 15 * U' / 2 - 1 / 2 := by linarith [hU]
    have h8 := sq_le_slack_of_le_surplus hApos.le hSge
    have hsos : U' / 2 - 3 / 64 - (15 * U' / 2 - 1 / 2) ^ 2 / 8 ≤ 0 := by
      nlinarith [sq_nonneg (U' - 23 / 225)]
    linarith only [hsum, he3, h8, hsos]

/-- Reciprocal squares over odd numbers are bounded by a telescoping sum. -/
private theorem odd_sq_sum_le {P : Finset ℕ} {m : ℕ} (hmpos : 0 < m) (hoddm : Odd m)
    (hmem : ∀ p ∈ P, m ≤ p) (hodd : ∀ p ∈ P, Odd p) :
    ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 + 1 / (2 * (m : ℝ)) := by
  classical
  have hmposr : (0 : ℝ) < m := by exact_mod_cast hmpos
  by_cases hP : P = ∅
  · rw [hP, Finset.sum_empty]
    positivity
  · have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
    have hrep : ∀ p ∈ P, p = m + 2 * ((p - m) / 2) := by
      intro p hp
      obtain ⟨i, hi⟩ := Nat.Odd.sub_odd (hodd p hp) hoddm
      have hle := hmem p hp
      omega
    set N := P.sum id + 1 with hNdef
    have hbound : ∀ p ∈ P, (p - m) / 2 < N := by
      intro p hp
      have h1 : (p - m) / 2 ≤ p := by omega
      have h2 : p ≤ P.sum id := by
        have h := Finset.single_le_sum (s := P) (f := id) (a := p)
          (fun i _ => Nat.zero_le i) hp
        simpa using h
      omega
    have hinj : Set.InjOn (fun p => (p - m) / 2) (↑P : Set ℕ) := by
      intro x hx y hy hxy
      have hxP : x ∈ P := Finset.mem_coe.mp hx
      have hyP : y ∈ P := Finset.mem_coe.mp hy
      have hx2 := hrep x hxP
      have hy2 := hrep y hyP
      have hxy2 : (x - m) / 2 = (y - m) / 2 := hxy
      rw [hx2, hy2, hxy2]
    have himg : P.image (fun p => (p - m) / 2) ⊆ Finset.range N := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hbound p hp)
    have hcongr : ∀ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
        = 1 / (((m : ℝ) + 2 * ((((p - m) / 2 : ℕ)) : ℝ)) ^ 2) := by
      intro p hp
      have hcast : (p : ℝ) = (m : ℝ) + 2 * ((((p - m) / 2 : ℕ)) : ℝ) := by
        have h3 : (p : ℝ) = ((m + 2 * ((p - m) / 2) : ℕ) : ℝ) := by
          exact_mod_cast hrep p hp
        rw [h3]
        norm_cast
      rw [hcast]
    have hterm : ∀ i : ℕ, 1 / (((m : ℝ) + 2 * ((i : ℝ) + 1)) ^ 2)
        ≤ (1 / 2) * ((1 / ((m : ℝ) + 2 * (i : ℝ)))
          - (1 / ((m : ℝ) + 2 * ((i : ℝ) + 1)))) := by
      intro i
      have hA : (0 : ℝ) < (m : ℝ) + 2 * (i : ℝ) := by positivity
      have hB : (0 : ℝ) < (m : ℝ) + 2 * ((i : ℝ) + 1) := by positivity
      have hAB : (m : ℝ) + 2 * (i : ℝ) ≤ (m : ℝ) + 2 * ((i : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (i : ℝ) := by positivity
        linarith
      have e : (1 / 2) * ((1 / ((m : ℝ) + 2 * (i : ℝ)))
          - (1 / ((m : ℝ) + 2 * ((i : ℝ) + 1))))
          = 1 / (((m : ℝ) + 2 * (i : ℝ)) * ((m : ℝ) + 2 * ((i : ℝ) + 1))) := by
        field_simp
        ring
      rw [e]
      apply one_div_le_one_div_of_le
      · positivity
      · nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hAB)]
    have htail : ∀ Nn : ℕ, 1 ≤ Nn →
        ∑ i ∈ Finset.range Nn, 1 / (((m : ℝ) + 2 * (i : ℝ)) ^ 2)
          ≤ 1 / (m : ℝ) ^ 2 + 1 / (2 * (m : ℝ)) := by
      intro Nn hNn
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nn ≠ 0)
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / (((m : ℝ) + 2 * (((0 : ℕ) : ℝ))) ^ 2) = 1 / (m : ℝ) ^ 2 := by
        norm_num
      rw [h0]
      have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N') => hterm i)
      have hsumhalf : ∑ i ∈ Finset.range N', (1 / 2) * ((1 / ((m : ℝ) + 2 * (i : ℝ)))
          - (1 / ((m : ℝ) + 2 * ((i : ℝ) + 1))))
          = (1 / 2) * ((1 / (m : ℝ)) - (1 / ((m : ℝ) + 2 * ((N' : ℕ) : ℝ)))) := by
        have htel := Finset.sum_range_sub' (fun i => 1 / ((m : ℝ) + 2 * (i : ℝ))) N'
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero] at htel
        rw [← Finset.mul_sum, htel]
      have hfn : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2 * ((N' : ℕ) : ℝ)) := by positivity
      rw [hsumhalf] at hle
      have hfin : (1 / 2) * ((1 / (m : ℝ)) - (1 / ((m : ℝ) + 2 * ((N' : ℕ) : ℝ))))
          ≤ 1 / (2 * (m : ℝ)) := by
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmposr
        field_simp
        linarith [hfn, hmposr, mul_nonneg hfn hmposr.le]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [hle, hfin]
    calc ∑ p ∈ P, 1 / (p : ℝ) ^ 2
        = ∑ p ∈ P, 1 / (((m : ℝ) + 2 * ((((p - m) / 2 : ℕ)) : ℝ)) ^ 2) :=
          Finset.sum_congr rfl hcongr
      _ = ∑ i ∈ P.image (fun p => (p - m) / 2),
            1 / (((m : ℝ) + 2 * ((i : ℝ))) ^ 2) :=
          (Finset.sum_image (s := P) (g := fun p => (p - m) / 2)
            (f := fun (i : ℕ) => 1 / (((m : ℝ) + 2 * ((i : ℝ))) ^ 2)) hinj).symm
      _ ≤ ∑ i ∈ Finset.range N, 1 / (((m : ℝ) + 2 * ((i : ℝ))) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => by positivity)
      _ ≤ 1 / (m : ℝ) ^ 2 + 1 / (2 * (m : ℝ)) := htail N (by omega)

/-- Excess estimate for odd `n` with least prime factor at least `5`. -/
private theorem excess_le_of_minFac_ge_five {n : ℕ} (hodd : Odd n) (hn2 : 2 ≤ n)
    (hmf : 5 ≤ n.minFac) :
    ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
      ≤ 25 / (64 * (n.minFac : ℝ)) + (Real.log ((abundancySup n : ℚ) : ℝ) - Real.log 2
        - (((abundancySup n : ℚ) : ℝ) - 2) / 2
        + (((abundancySup n : ℚ) : ℝ) - 2) ^ 2 / 4) := by
  classical
  have hmodd : Odd n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).odd_iff.mpr (by omega)
  have hprime : ∀ p ∈ n.primeFactors, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hpodd : ∀ p ∈ n.primeFactors, Odd p :=
    fun p hp => odd_of_mem_primeFactors_of_odd hodd hp
  have hge : ∀ p ∈ n.primeFactors, n.minFac ≤ p := by
    intro p hp
    have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
    exact Nat.minFac_le_of_dvd (hprime p hp).two_le hpdvd
  have hslack := abundancySup_slack_nonneg n
  have hcoeff : ∀ p ∈ n.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ)
      ≤ (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1))) * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have h := log_div_sub_one_sub_inv_le hp2
    have hpm : n.minFac ≤ p := hge p hp
    have hm5 : (5 : ℝ) ≤ n.minFac := by exact_mod_cast hmf
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast le_trans hmf hpm
    have hpm0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hmm0 : (0 : ℝ) < (n.minFac : ℝ) - 1 := by linarith
    have hle1 : (1 : ℝ) / (3 * ((p : ℝ) - 1)) ≤ 1 / (3 * ((n.minFac : ℝ) - 1)) := by
      apply one_div_le_one_div_of_le
      · positivity
      · have hcast : (n.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpm
        linarith
    have hpos : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
    have h3 : (1 / (p : ℝ) ^ 2) * (1 / 2 + 1 / (3 * ((p : ℝ) - 1)))
        ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1))) :=
      mul_le_mul_of_nonneg_left (by linarith [hle1]) hpos
    have hring : (1 / (p : ℝ) ^ 2) * (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1)))
        = (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1))) * (1 / (p : ℝ) ^ 2) := by ring
    rw [hring] at h3
    linarith [h, h3]
  have hE : ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
      ≤ (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1)))
        * ∑ p ∈ n.primeFactors, 1 / (p : ℝ) ^ 2 := by
    have hle := Finset.sum_le_sum hcoeff
    rw [← Finset.mul_sum] at hle
    exact hle
  obtain ⟨k, hk⟩ := hmodd
  have hsplit : n.minFac = 5 ∨ 7 ≤ n.minFac := by omega
  rcases hsplit with h5 | h7
  · have hQsplit : ∑ p ∈ n.primeFactors, 1 / (p : ℝ) ^ 2
        = ∑ p ∈ n.primeFactors.filter (· ≤ 5), 1 / (p : ℝ) ^ 2
          + ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 5), 1 / (p : ℝ) ^ 2 := by
      have h := Finset.sum_filter_add_sum_filter_not n.primeFactors (· ≤ 5)
        (fun p => 1 / (p : ℝ) ^ 2)
      exact h.symm
    have hsmall : ∑ p ∈ n.primeFactors.filter (· ≤ 5), 1 / (p : ℝ) ^ 2 ≤ 1 / 25 := by
      have hsub : n.primeFactors.filter (· ≤ 5) ⊆ ({5} : Finset ℕ) := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        have h5le : 5 ≤ p := by
          have hle := hge p hp.1
          omega
        simp only [Finset.mem_singleton]
        omega
      calc ∑ p ∈ n.primeFactors.filter (· ≤ 5), 1 / (p : ℝ) ^ 2
          ≤ ∑ p ∈ ({5} : Finset ℕ), 1 / (p : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        _ = 1 / 25 := by norm_num [Finset.sum_singleton]
    have hbig : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 5), 1 / (p : ℝ) ^ 2
        ≤ 1 / 49 + 1 / 14 := by
      have hmem7 : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 5), 7 ≤ p := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        have hpgt : 6 ≤ p := by omega
        obtain ⟨j, hj⟩ := hpodd p hp.1
        omega
      have hoddf : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 5), Odd p :=
        fun p hp => hpodd p (Finset.mem_of_mem_filter p hp)
      have h := odd_sq_sum_le (P := n.primeFactors.filter (fun p => ¬ p ≤ 5)) (m := 7)
        (by norm_num) ⟨3, rfl⟩ hmem7 hoddf
      norm_num at h ⊢
      linarith [h]
    have hQ : ∑ p ∈ n.primeFactors, 1 / (p : ℝ) ^ 2 ≤ 1 / 25 + 1 / 49 + 1 / 14 := by
      rw [hQsplit]
      linarith [hsmall, hbig]
    have hC5 : (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1))) = 7 / 12 := by
      rw [h5]
      norm_num
    have hnum : (7 / 12 : ℝ) * (1 / 25 + 1 / 49 + 1 / 14) ≤ 25 / 320 := by norm_num
    have hbud : (25 : ℝ) / (64 * (n.minFac : ℝ)) = 25 / 320 := by
      rw [h5]
      norm_num
    rw [hC5] at hE
    rw [hbud]
    have hE2 : ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
        ≤ (7 / 12) * (1 / 25 + 1 / 49 + 1 / 14) := by
      have hmul := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 7 / 12)
      linarith [hE, hmul]
    linarith [hE2, hnum, hslack]
  · have hQ := odd_sq_sum_le (P := n.primeFactors) (m := n.minFac) (by omega) ⟨k, hk⟩ hge
      hpodd
    have hm7 : (7 : ℝ) ≤ n.minFac := by exact_mod_cast h7
    have hmpos : (0 : ℝ) < n.minFac := by linarith
    have hmm : (0 : ℝ) < (n.minFac : ℝ) - 1 := by linarith
    have hCnn : (0 : ℝ) ≤ 1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1)) := by positivity
    have hE2 : ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
        ≤ (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1)))
          * (1 / (n.minFac : ℝ) ^ 2 + 1 / (2 * (n.minFac : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hQ hCnn
      linarith [hE, hmul]
    have hCbound : (1 / 2 + 1 / (3 * ((n.minFac : ℝ) - 1)))
          * (1 / (n.minFac : ℝ) ^ 2 + 1 / (2 * (n.minFac : ℝ)))
          ≤ 25 / (64 * (n.minFac : ℝ)) := by
      have eC : (1 / 2 : ℝ) + 1 / (3 * ((n.minFac : ℝ) - 1))
          = (3 * (n.minFac : ℝ) - 1) / (6 * ((n.minFac : ℝ) - 1)) := by
        field_simp
        ring
      have eQ : (1 / (n.minFac : ℝ) ^ 2) + (1 / (2 * (n.minFac : ℝ)))
          = ((n.minFac : ℝ) + 2) / (2 * (n.minFac : ℝ) ^ 2) := by
        field_simp
        ring
      have d1 : (0 : ℝ) < 6 * ((n.minFac : ℝ) - 1) * (2 * (n.minFac : ℝ) ^ 2) :=
        mul_pos (mul_pos (by norm_num) hmm) (mul_pos (by norm_num) (pow_pos hmpos 2))
      have d2 : (0 : ℝ) < 64 * (n.minFac : ℝ) := by positivity
      rw [eC, eQ, div_mul_div_comm, div_le_div_iff₀ d1 d2]
      nlinarith [sq_nonneg ((n.minFac : ℝ) - 7), hm7, hmpos]
    linarith [hE2, hCbound, hslack]

/-- **Lower bound on the prime reciprocal sum of a primitive non-deficient number.** Let $n$ be a
primitive non-deficient number with least prime factor $p_1$, let $T(n) = \sum_{p \mid n} 1/p$
and $H(n) = \prod_{p \mid n} p/(p-1)$, with the sum and product over the primes $p$ dividing $n$,
and let $S = H(n) - 2$ be the surplus of $n$. Then
$T(n) \ge \log 2 - \frac{25}{64 p_1} + \frac{S}{2} - \frac{S^2}{4}$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 3 (`integers-2025-A59-prop-3`). -/
public theorem primitiveNondeficient_primeReciprocalSum_ge
    (n : ℕ) (hn : IsPrimitiveNondeficient n) :
    Real.log 2 - 25 / (64 * (n.minFac : ℝ)) + ((abundancySup n : ℝ) - 2) / 2 -
        ((abundancySup n : ℝ) - 2) ^ 2 / 4 ≤
      ∑ p ∈ n.primeFactors, (1 : ℝ) / p := by
  classical
  have hne : ∀ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact (zero_lt_one.trans_le (one_le_div_sub_one hp2)).ne'
  have hlogH : Real.log ((abundancySup n : ℚ) : ℝ)
      = ∑ p ∈ n.primeFactors, (1 : ℝ) / p
        + ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ)) := by
    rw [abundancySup_cast, Real.log_prod hne, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  suffices hE : ∑ p ∈ n.primeFactors, (Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / (p : ℝ))
      ≤ 25 / (64 * (n.minFac : ℝ)) + (Real.log ((abundancySup n : ℚ) : ℝ) - Real.log 2
        - (((abundancySup n : ℚ) : ℝ) - 2) / 2
        + (((abundancySup n : ℚ) : ℝ) - 2) ^ 2 / 4) by
    linarith [hlogH, hE]
  have hn0 : n ≠ 0 := hn.1.1
  have hn1 : n ≠ 1 := by
    rintro rfl
    simpa using hn.1.2
  by_cases h2mem : 2 ∈ n.primeFactors
  · rw [(Nat.minFac_eq_two_iff n).2 (Nat.dvd_of_mem_primeFactors h2mem)]
    norm_num only [Nat.cast_ofNat, show (64 : ℝ) * 2 = 128 by norm_num]
    exact excess_le_of_mem_two h2mem
  · have hodd : Odd n := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
      fun hd => h2mem (Nat.prime_two.mem_primeFactors hd hn0))
    have hmodd := odd_of_mem_primeFactors_of_odd hodd
      ((Nat.minFac_prime hn1).mem_primeFactors (Nat.minFac_dvd n) hn0)
    have hmf3 := (Nat.minFac_prime hn1).odd_iff.mp hmodd
    obtain ⟨k, hk⟩ := hmodd
    rcases (by omega : n.minFac = 3 ∨ 5 ≤ n.minFac) with h3 | h5
    · rw [h3]
      norm_num only [Nat.cast_ofNat, show (64 : ℝ) * 3 = 192 by norm_num]
      exact excess_le_of_minFac_eq_three hodd h3
    · exact excess_le_of_minFac_ge_five hodd (by omega) h5

end MetaMathlibExt
