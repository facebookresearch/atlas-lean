/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import MathlibExt.NumberTheory.ErdosProblem729

/-!
# Factorials dividing `n!` times powers of small primes (Erdős Problem 401)

There is `f` with `f(r) → ∞` such that for every `r ≥ 1` infinitely many `n` have positive `a`, `b`
with `a + b > n + f(r) log n` and `a! b! ∣ n! (p₁ ⋯ p_r) ^ n`, where `p_i` is the `i`-th prime.

This is a consequence of Erdős Problem 729 (`ErdosProblem729Wanted.conjecture_holds`), which gives
infinitely many triples `(a, b, n)` with `a + b > n + C log n` such that `v_p(a! b!) ≤ v_p(n!)` for
all primes `p` above a bound `K(C)`. Legendre's formula for one such prime gives
`a + b ≤ n + O(log n)`, so `2 (a + b) ≤ 3 n` if `a + b` is large (`exists_add_le`). For all `p`
this implies `v_p(a! b!) ≤ v_p(n!) + n`. So `f(r)` can be the largest `C ≤ r` with `K(C) < r`.

The theorem is due to K. Barreto and Leeham (using ChatGPT), by the construction of their solution
to Problem 729.

## References

* T. F. Bloom, Erdős Problems, Problem #401, https://www.erdosproblems.com/401.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FactorialProductDivisibilityErdosProblem401Wanted

/-- Erdős Problem 401: there is `f` with `f(r) → ∞` such that for every `r ≥ 1` there are
infinitely many `n` admitting positive `a₁, a₂` with `a₁ + a₂ > n + f(r) log n` and
`a₁! a₂! ∣ n! 2ⁿ 3ⁿ ⋯ p_rⁿ`, where `p_r` is the `r`-th prime. -/
def factorialProductDivisibility : Prop :=
  ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop ∧ ∀ r : ℕ, 1 ≤ r →
    {n : ℕ | ∃ a₁ a₂ : ℕ, 0 < a₁ ∧ 0 < a₂ ∧ (n : ℝ) + f r * Real.log n < a₁ + a₂ ∧
      Nat.factorial a₁ * Nat.factorial a₂ ∣
        Nat.factorial n * (∏ i ∈ Finset.range r, Nat.nth Nat.Prime i) ^ n}.Infinite

open Filter Finset
open scoped Nat

/-- If `p` does not divide the denominator of `x / d`, then `v_p(d) ≤ v_p(x)`. -/
private lemma factorization_le_of_den {p x d : ℕ} (hx : x ≠ 0) (hd : d ≠ 0) (hp : p.Prime)
    (h : padicValNat p ((x : ℚ) / d).den = 0) : d.factorization p ≤ x.factorization p := by
  have h1 : ((x : ℚ) / d).den = d / d.gcd x := by
    simp [Rat.natCast_div_eq_divInt, Rat.den_mkRat, hd]
  rw [h1, Nat.padicValNat_def, ← Nat.factorization_def _ hp,
    Nat.factorization_div (Nat.gcd_dvd_left d x), Nat.factorization_gcd hd hx] at h
  exact Nat.sub_eq_zero_iff_le.1 (by simpa using h) |>.trans (min_le_right _ _)

/-- By Legendre's formula, `a - (p - 1) * v_p(a!)` is the sum of the base-`p` digits of `a`, so it
is at most `p` times the number of digits. -/
private lemma le_mul_factorization_factorial_add {p : ℕ} (hp : p.Prime) (a : ℕ) :
    a ≤ (p - 1) * (a !).factorization p + p * (Nat.log p a + 1) := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  have h := (p.digits a).sum_le_length_nsmul p fun d hd ↦ (Nat.digits_lt_base hp.one_lt hd).le
  rw [Nat.length_digits p a hp.one_lt ha, smul_eq_mul, mul_comm] at h
  rw [Nat.sub_one_mul_factorization_factorial hp]
  omega

/-- If `v_p(a! b!) ≤ v_p(n!)` for one prime `p`, then `a + b` is not much larger than `n`. -/
private lemma exists_add_le {p : ℕ} (hp : p.Prime) : ∃ M : ℕ, ∀ a b n : ℕ, M < a + b →
    (a ! * b !).factorization p ≤ (n !).factorization p → 2 * (a + b) ≤ 3 * n := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((Real.isLittleO_log_id_atTop.bound (show 0 < Real.log p / (12 * p) by
      have := Real.log_pos (Nat.one_lt_cast.2 hp.one_lt); have := hp.pos; positivity)).and
      (eventually_ge_atTop (12 * p : ℝ)))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨M, fun a b n hab h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hM _ hab.le
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hl : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)
  have h3 : 6 * (2 * (p * (Nat.log p (a + b) + 1))) ≤ 2 * (a + b) := by
    have h4 := Real.natLog_le_logb (a + b) p
    rw [Real.logb, le_div_iff₀ hl] at h4
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), id, Real.norm_natCast] at h1
    have h5 : (Nat.log p (a + b) : ℝ) * (12 * p) ≤ (a + b : ℕ) := by
      refine le_of_mul_le_mul_right ?_ hl
      calc _ = Nat.log p (a + b) * Real.log p * (12 * p) := by ring
        _ ≤ Real.log p / (12 * p) * (a + b : ℕ) * (12 * p) :=
          mul_le_mul_of_nonneg_right (h4.trans h1) (by positivity)
        _ = _ := by field_simp
    have h6 : (6 * (2 * (p * (Nat.log p (a + b) + 1))) : ℝ) ≤ 2 * (a + b : ℕ) := by linarith
    exact_mod_cast h6
  have ha := le_mul_factorization_factorial_add hp a
  have hb := le_mul_factorization_factorial_add hp b
  have hn := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have h7 := Nat.mul_le_mul_left (p - 1) h
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, mul_add] at h7
  have h8 := Nat.mul_le_mul_left p (Nat.log_mono_right (b := p) (Nat.le_add_right a b))
  have h9 := Nat.mul_le_mul_left p (Nat.log_mono_right (b := p) (Nat.le_add_left b a))
  simp only [mul_add] at *
  omega

/--
Resolved true: Barreto and Leeham (using ChatGPT) proved the statement with this quantifier order,
with a Lean proof (plby/lean-proofs, `Erdos401.lean`); Sothanaphan refuted the variant with "for all
large `n`". erdosproblems.com/401 lists the problem as proved. Source: T. F. Bloom, Erdős Problems,
Problem #401, https://www.erdosproblems.com/401 (status PROVED (LEAN)); resolution: K. Barreto and
Leeham (using ChatGPT), erdosproblems.com/401; formal proof plby/lean-proofs,
src/v4.29.1/ErdosProblems/Erdos401.lean, proof of the stated problem, by the construction of their
solution to Problem 729,
https://github.com/plby/lean-proofs/blob/1d7b3f00780b85ed0462e79a1cd5650ee9055655/src/v4.29.1/ErdosProblems/Erdos401.lean.
-/
theorem factorialProductDivisibility_holds : factorialProductDivisibility := by
  choose K _ hK using fun C : ℕ ↦ ErdosProblem729Wanted.conjecture_holds (C + 1) (by positivity)
  let f r := Nat.findGreatest (fun C ↦ K C < r) r
  refine ⟨fun r ↦ f r, tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun C ↦
    eventually_atTop.2 ⟨C + K C + 1, fun r hr ↦ Nat.le_findGreatest (by omega) (by omega)⟩),
    fun r _ ↦ Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain h0 | h0 := eq_or_ne (f r) 0
  · exact ⟨N + 1, ⟨N + 1, 1, by omega, one_pos, by simp [h0], by simp⟩, by omega⟩
  obtain ⟨q, hqK, hq⟩ := Nat.exists_infinite_primes (K (f r) + 1)
  obtain ⟨M, hM⟩ := exists_add_le hq
  obtain ⟨⟨a, b, n⟩, ⟨ha, hb, -, hlog, hden⟩, hT⟩ :=
    (hK (f r)).exists_notMem_finite (Set.finite_Iic (M + 2 * N, M + 2 * N, M + 2 * N))
  have hl := Real.log_natCast_nonneg n
  have hnab : n ≤ a + b := by
    have : (n : ℝ) ≤ a + b := by nlinarith [(f r).cast_nonneg (α := ℝ)]
    exact_mod_cast this
  have hab : M + 2 * N < a + b := by
    by_contra! h
    exact hT (by simp only [Set.mem_Iic, Prod.mk_le_mk]; omega)
  have hv {p : ℕ} (hp : p.Prime) (hpK : K (f r) < p) :=
    factorization_le_of_den (by positivity) (by positivity) hp
      (by simpa using hden p hp hpK : padicValNat p ((n ! : ℚ) / (a ! * b ! : ℕ)).den = 0)
  have h2 := hM a b n (by omega) (hv hq hqK)
  have hP : ∏ i ∈ range r, Nat.nth Nat.Prime i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ (Nat.prime_nth_prime i).ne_zero
  refine ⟨n, ⟨a, b, ha, hb, by linarith, (Nat.factorization_prime_le_iff_dvd
    (by positivity) (by positivity)).1 fun p hp ↦ ?_⟩, by omega⟩
  rw [Nat.factorization_mul n.factorial_ne_zero (pow_ne_zero _ hP), Nat.factorization_pow]
  by_cases hpP : p ∣ ∏ i ∈ range r, Nat.nth Nat.Prime i
  · refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left n
      ((hp.dvd_iff_one_le_factorization hP).1 hpP)) _)
    have h3 := Nat.factorization_factorial_le_div_pred hp a
    have h4 := Nat.factorization_factorial_le_div_pred hp b
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
    obtain rfl | hp2 := hp.eq_two_or_odd'
    · have h5 := (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).2
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n 2)) 2 hp
      rw [Nat.factorization_factorial_mul hp] at h5
      omega
    · have := hp.two_le
      have h5 : 2 ≤ p - 1 := by grind
      have := Nat.div_le_div_left h5 two_pos (a := a)
      have := Nat.div_le_div_left h5 two_pos (a := b)
      omega
  · refine (hv hp ((Nat.findGreatest_of_ne_zero rfl h0).trans_le ?_)).trans (Nat.le_add_right _ _)
    exact (not_lt.1 fun h ↦ hpP (Nat.nth_count hp ▸ dvd_prod_of_mem (Nat.nth Nat.Prime)
      (mem_range.2 h))).trans (Nat.count_le _)

end MathlibExt.NumberTheory.FactorialProductDivisibilityErdosProblem401Wanted
