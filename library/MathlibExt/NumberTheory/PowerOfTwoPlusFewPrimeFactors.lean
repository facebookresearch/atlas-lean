/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev

/-!
# Integers `2 ^ k + m` with few prime factors (Erdős Problem 205)

Let `Ω(m)` be the number of prime factors of `m` with multiplicity. If `g(m) ≤ c log log m` for all
large `m`, then infinitely many `n` are not of the form `2 ^ k + m` with `m > 0` and `Ω(m) < g(m)`
(`not_eventually_isRepresentable`). This answers the three questions of Erdős Problem 205.

Let `p₀ = 2, p₁, …, p_t` be the first primes. By the Chinese remainder theorem there is an `n` with
`n ≡ 3 * 2 ^ t` modulo `2 ^ (t + 2)` and `n ≡ 2 ^ i` modulo `p_{i + 1} ^ (t + 2)` for `i < t`. Then
`n` is not a power of two, and `n - 2 ^ k` is a multiple of `2 ^ t` for `k ≥ t` and of
`p_{k + 1} ^ t` for `k < t`. So `Ω(n - 2 ^ k) ≥ t`, while `p_t ≤ t ^ 2` gives `log n ≤ 4 * t ^ 3`.

The theorem is due to K. Barreto and Leeham (with ChatGPT and Aristotle). T. Tao and B. Alexeev
gave the lower bound `c (log n / log log n) ^ (1 / 2)` for the number of prime factors, which is not
proved here.

## References

* T. F. Bloom, Erdős Problems, Problem #205, https://www.erdosproblems.com/205.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PowerOfTwoPlusFewPrimeFactorsErdosProblem205Wanted

open Filter Asymptotics

/-- `n = 2 ^ k + m` for some `k ≥ 0` and positive `m` with `Ω(m) < g(m)`, where `Ω(m)` counts the
prime factors of `m` with multiplicity. -/
def IsRepresentable (g : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ k m : ℕ, 0 < m ∧ n = 2 ^ k + m ∧ (ArithmeticFunction.cardFactors m : ℝ) < g m

/-- Erdős Problem 205, first question: every sufficiently large `n` is `2 ^ k + m` with
`Ω(m) < log log m`. -/
def eventuallyRepresentableLogLog : Prop :=
  ∀ᶠ n in atTop, IsRepresentable (fun m => Real.log (Real.log m)) n

/-- Erdős Problem 205, second question: for some `ε > 0`, every sufficiently large `n` is
`2 ^ k + m` with `Ω(m) < ε log log m`. -/
def eventuallyRepresentableEpsLogLog : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, IsRepresentable (fun m => ε * Real.log (Real.log m)) n

/-- Erdős Problem 205, third question: for some function `g(m) = o(log log m)`, every sufficiently
large `n` is `2 ^ k + m` with `Ω(m) < g(m)`. -/
def eventuallyRepresentableSlowerFunction : Prop :=
  ∃ g : ℕ → ℝ, g =o[atTop] (fun m => Real.log (Real.log m)) ∧
    ∀ᶠ n in atTop, IsRepresentable g n

open Finset Real ArithmeticFunction.Omega

/-- A multiple `m ≠ 0` of `p ^ t` is large and has many prime factors. -/
private lemma large {p t m : ℕ} (hp : p.Prime) (h : p ^ t ∣ m) (hm : m ≠ 0) :
    2 ^ t ≤ m ∧ t ≤ Ω m := by
  refine ⟨(Nat.pow_le_pow_left hp.two_le t).trans (Nat.le_of_dvd (by omega) h), ?_⟩
  obtain ⟨c, rfl⟩ := h
  rw [ArithmeticFunction.cardFactors_mul (by grind) (by grind),
    ArithmeticFunction.cardFactors_apply_prime_pow hp]
  omega

/-- A weak Chebyshev bound for the primes `p 0 = 2, p 1 = 3, …`. -/
private lemma nth_prime_le_sq {i t : ℕ} (ht : 5 ≤ t) (hi : i ≤ t) :
    Nat.nth Nat.Prime i ≤ t ^ 2 := by
  have h : t ^ 2 < 2 ^ t := Nat.le_induction (motive := fun t _ ↦ t ^ 2 < 2 ^ t) (by norm_num)
    (fun t _ _ ↦ by rw [pow_succ 2]; nlinarith) t ht
  refine Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count (hi.trans_lt ?_))
  have h1 := Chebyshev.pi_ge_of_four_le (n := t ^ 2) (by nlinarith)
  have h2 := log_lt_log (by positivity) (Nat.cast_lt (α := ℝ).2 h)
  rw [div_le_iff₀ (log_pos (by norm_cast; nlinarith))] at h1
  change t < Nat.primeCounting (t ^ 2)
  by_contra! h3
  have := Nat.cast_le (α := ℝ).2 h3
  have : (0 : ℝ) < t := by positivity
  simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h1 h2
  nlinarith [log_natCast_nonneg t]

/-- There is an `n`, not too large, such that all `n - 2 ^ k > 0` have at least `t` prime
factors. -/
private lemma exists_forall_le_cardFactors {t : ℕ} (ht : 5 ≤ t) :
    ∃ n : ℕ, 2 ^ t < n ∧ log n ≤ 4 * t ^ 3 ∧ ∀ k m, n = 2 ^ k + m → 2 ^ t ≤ m ∧ t ≤ Ω m := by
  have hp := Nat.prime_nth_prime
  obtain ⟨⟨n, hn⟩, hlt⟩ : ∃ n : {n // ∀ i ∈ range (t + 1),
      n ≡ (if i = 0 then 3 * 2 ^ t else 2 ^ (i - 1)) [MOD Nat.nth Nat.Prime i ^ (t + 2)]},
      n.1 < ∏ i ∈ range (t + 1), Nat.nth Nat.Prime i ^ (t + 2) :=
    ⟨_, Nat.chineseRemainderOfFinset_lt_prod _ _ (fun i _ ↦ pow_ne_zero _ (hp i).ne_zero)
      fun i _ j _ h ↦ Nat.coprime_pow_primes _ _ (hp i) (hp j)
        ((Nat.nth_injective Nat.infinite_setOfPred_prime).ne h)⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 ^ t * (4 * j + 3) := by
    have h := hn 0 (by simp)
    rw [ite_eq_left rfl, Nat.nth_prime_zero_eq_two, Nat.ModEq, pow_add,
      Nat.mod_eq_of_lt (a := 3 * 2 ^ t) (by have := Nat.two_pow_pos t; omega)] at h
    exact ⟨n / (2 ^ t * 2 ^ 2), by linarith [Nat.mod_add_div n (2 ^ t * 2 ^ 2)]⟩
  have h0 : 2 ^ t < 2 ^ t * (4 * j + 3) :=
    (Nat.lt_mul_iff_one_lt_right (Nat.two_pow_pos t)).2 (by omega)
  refine ⟨_, h0, ?_, fun k m hm ↦ ?_⟩
  · have h := log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 (hlt.le.trans
      (prod_le_pow_card _ _ ((t ^ 2) ^ (t + 2)) fun i hi ↦
        Nat.pow_le_pow_left (nth_prime_le_sq ht (by grind)) _)))
    have h3 : ((t : ℝ) + 1) * (t + 2) ≤ 2 * t ^ 2 := by norm_cast; nlinarith
    simp only [card_range, Nat.cast_pow, log_pow] at h
    refine h.trans ?_
    push_cast
    calc ((t : ℝ) + 1) * ((t + 2) * (2 * log t)) = (t + 1) * (t + 2) * (2 * log t) := by ring
      _ ≤ 2 * t ^ 2 * (2 * t) := by
        gcongr
        exact log_le_self t.cast_nonneg
      _ = _ := by ring
  · obtain hk | hk := lt_or_ge k t
    · have h := hn (k + 1) (by simp; omega)
      rw [hm] at h
      exact large (hp (k + 1)) ((pow_dvd_pow _ (by omega)).trans
        (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ h)))
        (by linarith [Nat.pow_lt_pow_right one_lt_two hk])
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add] at hm
      refine large Nat.prime_two ((Nat.dvd_add_right ⟨_, rfl⟩).1 ⟨_, hm.symm⟩) fun h ↦ ?_
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) (h ▸ hm)
      cases r <;> grind

/-- If `c > 0` and `g(m) ≤ c log log m` for all large `m`, then infinitely many `n` are not of the
form `2 ^ k + m` with `m > 0` and `Ω(m) < g(m)`. -/
theorem not_eventually_isRepresentable {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ m : ℕ in atTop, g m ≤ c * log (log m)) : ¬ ∀ᶠ n in atTop, IsRepresentable g n := by
  intro h
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hg.and h)
  obtain ⟨t, h1, ht⟩ := (((isLittleO_pow_exp_pos_mul_atTop (k := 3) (inv_pos.2 hc)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 / 4 by norm_num)).and
      (eventually_ge_atTop (M + 5)) |>.exists
  obtain ⟨n, h2, h3, h4⟩ := exists_forall_le_cardFactors (t := t) (by omega)
  have h5 : t < 2 ^ t := Nat.lt_two_pow_self
  obtain ⟨k, m, -, hm, h6⟩ := (hM n (by omega)).2
  obtain ⟨h7, h8⟩ := h4 k m hm
  have h9 : log (log m) ≤ c⁻¹ * t := by
    refine (log_le_iff_le_exp (log_pos (by norm_cast; omega))).2 ?_
    have h10 := log_le_log (by norm_cast; omega) (Nat.cast_le (α := ℝ).2 (hm ▸ Nat.le_add_left m _))
    simp only [Function.comp, norm_eq_abs, abs_exp, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) ^ 3)]
      at h1
    linarith
  have h11 := mul_le_mul_of_nonneg_left h9 hc.le
  rw [mul_inv_cancel_left₀ hc.ne'] at h11
  linarith [(hM m (by omega)).1, (Nat.cast_le (α := ℝ)).2 h8]

/--
The negative answer to the first question of Erdős Problem 205: it is not the case that every
sufficiently large `n` is `2 ^ k + m` with `k ≥ 0`, `0 < m` and `Ω(m) < log log m`, where `Ω(m)`
counts the prime factors of `m` with multiplicity; equivalently, infinitely many `n` have no such
representation. An AI-assisted argument and forum discussion recorded on erdosproblems.com/205,
by K. Barreto and Leeham (with ChatGPT and Aristotle) and quantified by T. Tao and B. Alexeev in
the problem's comments, claim this negative answer, with the bound that for infinitely many `n`,
every `n - 2^k` with `2^k < n` has at least `c (log n / log log n)^{1/2}` prime factors, for a
constant `c > 0`. Source: T. F. Bloom, Erdős Problems, Problem #205,
https://www.erdosproblems.com/205; claimed resolution: an AI-assisted argument and forum discussion
recorded there.
-/
theorem eventuallyRepresentableLogLog_refuted : ¬ eventuallyRepresentableLogLog :=
  not_eventually_isRepresentable one_pos (.of_forall fun _ ↦ (one_mul _).ge)

/--
The negative answer to the second question of Erdős Problem 205: there is no `ε > 0` such that every
sufficiently large `n` is `2 ^ k + m` with `k ≥ 0`, `0 < m` and `Ω(m) < ε log log m`, where `Ω(m)`
counts the prime factors of `m` with multiplicity; equivalently, for every `ε > 0`, infinitely many
`n` have no such representation. An AI-assisted argument and forum discussion recorded on
erdosproblems.com/205 claim a negative answer to the problem, with the bound that for infinitely
many `n`, every `n - 2^k` with `2^k < n` has at least `c (log n / log log n)^{1/2}` prime factors,
for a constant `c > 0`. Source: T. F. Bloom, Erdős Problems, Problem #205,
https://www.erdosproblems.com/205; claimed resolution: an AI-assisted argument and forum discussion
recorded there.
-/
theorem eventuallyRepresentableEpsLogLog_refuted : ¬ eventuallyRepresentableEpsLogLog :=
  fun ⟨_, hε, h⟩ ↦ not_eventually_isRepresentable hε (.of_forall fun _ ↦ le_rfl) h

/--
The negative answer to the third question of Erdős Problem 205: there is no `g : ℕ → ℝ` with
`g(m) = o(log log m)` such that every sufficiently large `n` is `2 ^ k + m` with `k ≥ 0`, `0 < m`
and `Ω(m) < g(m)`, where `Ω(m)` counts the prime factors of `m` with multiplicity; equivalently, for
every such `g`, infinitely many `n` have no such representation. An AI-assisted argument and forum
discussion recorded on erdosproblems.com/205 claim a negative answer to the problem, with the bound
that for infinitely many `n`, every `n - 2^k` with `2^k < n` has at least
`c (log n / log log n)^{1/2}` prime factors, for a constant `c > 0`. Source: T. F. Bloom, Erdős
Problems, Problem #205, https://www.erdosproblems.com/205; claimed resolution: an AI-assisted
argument and forum discussion recorded there.
-/
theorem eventuallyRepresentableSlowerFunction_refuted :
    ¬ eventuallyRepresentableSlowerFunction := by
  rintro ⟨g, hg, h⟩
  refine not_eventually_isRepresentable one_pos ?_ h
  filter_upwards [hg.bound one_pos, (tendsto_log_atTop.comp (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop 0] with m h1 h2
  exact (le_abs_self _).trans (h1.trans_eq (congrArg _ (norm_of_nonneg h2)))

end MathlibExt.NumberTheory.PowerOfTwoPlusFewPrimeFactorsErdosProblem205Wanted
