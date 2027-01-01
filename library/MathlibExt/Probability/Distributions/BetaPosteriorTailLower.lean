/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Lower bounds on the tails of an integer-shape Beta posterior

For natural numbers `s` and `f`, put `m = s + f + 1`, and let `d(x, y)` be the binary relative
entropy in nats (`binaryRelativeEntropy`). For `0 < y < 1`, a `Beta(s + 1, f + 1)` draw is above
`y` with probability at least `exp(-m d(s / m, y)) / (m + 1)`, and at most `y` with probability
at least `exp(-m d((s + 1) / m, y)) / (m + 1)` (`betaMeasure_nat_real_tails_ge_exp`). The first
bound complements `main`'s upper bound `betaMeasure_nat_real_Ioi_le_exp_binaryRelativeEntropy`.

## Implementation notes

By `main`'s `betaMeasure_nat_real_Iic`, the two tails are binomial probabilities with `m` trials
and success probability `y`: of at most `s` successes and of at least `s + 1` successes. Each is
at least one binomial term, the term of `k = s` or `k = s + 1` successes. That term equals the
same term at the success probability `k / m` times `exp(-m d(k / m, y))`, and at `k / m` it is the
largest of the `m + 1` terms, so at least `1 / (m + 1)` (`main`'s `central_term_ge`).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory Real Set InformationTheory
open MathlibExt.InformationTheory.HammingBallVolume (central_term_ge)

-- A binomial term at `y` is the same term at `x = k / m` times `exp(-m d(x, y))`.
private lemma choose_mul_pow_eq_mul_exp {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) {x y : unitInterval}
    (hx : (x : ℝ) = k / m) (hy0 : 0 < (y : ℝ)) (hy1 : (y : ℝ) < 1) :
    (m.choose k : ℝ) * (y : ℝ) ^ k * (1 - (y : ℝ)) ^ (m - k) =
      (m.choose k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (m - k) *
        exp (-(m : ℝ) * (binaryRelativeEntropy x y).toReal) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hy1' : 0 < 1 - (y : ℝ) := sub_pos.2 hy1
  have hyne0 : y ≠ 0 := fun h => by simp [h] at hy0
  have hyne1 : y ≠ 1 := fun h => by simp [h] at hy1
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- `x = 0`: `d(0, y) = log (1 / (1 - y))`.
    have hx0 : x = 0 := Subtype.ext (by simpa using hx)
    subst hx0
    have h := (binaryRelativeEntropy_spec 0 y).2.2.2.2.1
    simp only [hyne1, ↓reduceIte] at h
    rw [h, EReal.toReal_coe, one_div, log_inv, neg_mul_neg, exp_nat_mul,
      exp_log hy1']
    simp
  rcases eq_or_lt_of_le hk with rfl | hkm
  · -- `x = 1`: `d(1, y) = log (1 / y)`.
    have hx1 : x = 1 := Subtype.ext (by simpa [div_self hm'.ne'] using hx)
    subst hx1
    have h := (binaryRelativeEntropy_spec 1 y).2.2.2.2.2.1
    simp only [hyne0, ↓reduceIte] at h
    rw [h, EReal.toReal_coe, one_div, log_inv, neg_mul_neg, exp_nat_mul,
      exp_log hy0]
    simp
  · -- `0 < x < 1`: the two-term formula.
    have hx0 : 0 < (x : ℝ) := by rw [hx]; exact div_pos (by exact_mod_cast hk0) hm'
    have hx1 : (x : ℝ) < 1 := by
      rw [hx, div_lt_one hm']; exact_mod_cast hkm
    have hx1' : 0 < 1 - (x : ℝ) := sub_pos.2 hx1
    rw [(binaryRelativeEntropy_spec x y).2.2.2.1 hx0 hx1 hy0 hy1, EReal.toReal_coe]
    have hmx : (m : ℝ) * x = k := by rw [hx]; field_simp
    have hmx' : (m : ℝ) * (1 - x) = ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk, mul_sub, mul_one, hmx]
    have he : -(m : ℝ) * ((x : ℝ) * log (x / y) + (1 - (x : ℝ)) * log ((1 - x) / (1 - y))) =
        k * log (y / x) + ((m - k : ℕ) : ℝ) * log ((1 - y) / (1 - x)) := by
      rw [← hmx, ← hmx', log_div hx0.ne' hy0.ne', log_div hy0.ne' hx0.ne',
        log_div hx1'.ne' hy1'.ne', log_div hy1'.ne' hx1'.ne']
      ring
    rw [he, exp_add, exp_nat_mul, exp_nat_mul, exp_log (div_pos hy0 hx0),
      exp_log (div_pos hy1' hx1'), div_pow, div_pow]
    field_simp

-- The binomial upper tail is at most `1`.
private lemma binomTail_le_one (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail n k p ≤ 1 := by
  induction k with
  | zero => exact (binomTail_zero n p).le
  | succ k ih => exact (binomTail_succ_le n k hp0 hp1).trans ih

-- The binomial upper tail is nonnegative.
private lemma binomTail_nonneg (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTail n k p :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.2 hp1) _)

/-- **Lower bounds on the tails of an integer-shape Beta posterior.** Let $s$ and $f$ be
nonnegative integers and put $m = s + f + 1$. For $x, y \in [0, 1]$, let
$$d(x, y) = x \log\frac{x}{y} + (1 - x) \log\frac{1 - x}{1 - y}$$
be the Bernoulli relative entropy in nats, with $0 \log 0 = 0$. Let $0 < y < 1$. Then a
$\mathrm{Beta}(s + 1, f + 1)$ draw $\theta$ satisfies
1. $\Pr(\theta > y) \ge e^{-m\, d(s/m,\, y)} / (m + 1)$;
2. $\Pr(\theta \le y) \ge e^{-m\, d((s+1)/m,\, y)} / (m + 1)$.

Source: derived here. Background: E. Kaufmann, N. Korda and R. Munos, "Thompson Sampling: An
Asymptotically Optimal Finite-Time Analysis", in *Algorithmic Learning Theory (ALT 2012)*, Lecture
Notes in Computer Science 7568, Springer, 2012, 199–213 (not read; unverified). -/
theorem betaMeasure_nat_real_tails_ge_exp (s f : ℕ) {y : unitInterval} (hy0 : 0 < (y : ℝ))
    (hy1 : (y : ℝ) < 1) :
    (∀ x : unitInterval, (x : ℝ) = s / ((s + f + 1 : ℕ) : ℝ) →
      exp (-((s + f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) /
          (((s + f + 1 : ℕ) : ℝ) + 1) ≤
        (betaMeasure ((s : ℝ) + 1) ((f : ℝ) + 1)).real (Ioi (y : ℝ))) ∧
    ∀ x : unitInterval, (x : ℝ) = ((s : ℝ) + 1) / ((s + f + 1 : ℕ) : ℝ) →
      exp (-((s + f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) /
          (((s + f + 1 : ℕ) : ℝ) + 1) ≤
        (betaMeasure ((s : ℝ) + 1) ((f : ℝ) + 1)).real (Iic (y : ℝ)) := by
  set m := s + f + 1 with hmdef
  have hm : 0 < m := by omega
  let := isProbabilityMeasureBeta (α := (s : ℝ) + 1) (β := (f : ℝ) + 1)
    (by positivity) (by positivity)
  have hIic := betaMeasure_nat_real_Iic s f y.2
  have hy0' : 0 ≤ (y : ℝ) := hy0.le
  have hy1' : (y : ℝ) ≤ 1 := hy1.le
  -- A binomial term at `y` with `k ≤ m` successes is at least `exp(-m d(k / m, y)) / (m + 1)`.
  have key : ∀ k : ℕ, k ≤ m → ∀ x : unitInterval, (x : ℝ) = (k : ℝ) / m →
      exp (-(m : ℝ) * (binaryRelativeEntropy x y).toReal) / ((m : ℝ) + 1) ≤
        (m.choose k : ℝ) * (y : ℝ) ^ k * (1 - (y : ℝ)) ^ (m - k) := by
    intro k hk x hx
    rw [choose_mul_pow_eq_mul_exp hk hm hx hy0 hy1, hx, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (central_term_ge hm hk) (exp_pos _).le
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hIic]
    refine (key s (by omega) x hx).trans ?_
    have h := binomTail_eq_mass_add_of_le (n := m) (k := s) (by omega) (y : ℝ)
    linarith [binomTail_le_one m s hy0' hy1']
  · rw [hIic]
    refine (key (s + 1) (by omega) x (by rw [hx]; push_cast; ring)).trans ?_
    have h := binomTail_eq_mass_add_of_le (n := m) (k := s + 1) (by omega) (y : ℝ)
    linarith [binomTail_nonneg m (s + 1 + 1) hy0' hy1']

end ProbabilityTheory
