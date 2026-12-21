/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Rational logarithms of integers

## References

* Y. Bugeaud, [*Effective irrationality measures for quotients of logarithms of rational numbers*](https://hrj.episciences.org/1359/pdf),
  Hardy–Ramanujan Journal 38 (2015), §1, p. 45.
* S. Chow and B. Wei, [*Rationality and power*](https://arxiv.org/pdf/1409.3790v1#page=2),
  Lemma 2.1, p. 2.
-/

namespace Real

/-- **Rational logarithms and common integer bases.** For integers $m,n>1$, the logarithm
$\log_m n$ is rational if and only if $m=c^u$ and $n=c^v$ for an integer $c>1$ and positive
integers $u,v$.

Source: Y. Bugeaud, [*Effective irrationality measures for quotients of logarithms of rational numbers*](https://hrj.episciences.org/1359/pdf),
§1, p. 45 before Theorem 1.1, for the relation to multiplicative dependence; the common-base characterisation is derived here using Chow and Wei, [*Rationality and power*](https://arxiv.org/pdf/1409.3790v1#page=2),
Lemma 2.1, p. 2. -/
public theorem logb_nat_mem_rat_iff_common_pow {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    (∃ q : ℚ, logb m n = (q : ℝ)) ↔
      ∃ c u v : ℕ, 1 < c ∧ 0 < u ∧ 0 < v ∧ m = c ^ u ∧ n = c ^ v := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨q, hq⟩
    have hpos : 0 < q := by exact_mod_cast (hq ▸ logb_pos hm' hn' : 0 < (q : ℝ))
    have ha := Rat.num_pos.mpr hpos
    have hc : (q.num.natAbs : ℝ) = q.num := by
      exact (Int.cast_natCast q.num.natAbs).symm.trans
        (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg ha.le))
    rw [logb, Rat.cast_def,
      div_eq_div_iff (log_pos hm').ne' (by exact_mod_cast q.den_pos.ne')] at hq
    have H : (m : ℝ) ^ q.num.natAbs = (n : ℝ) ^ q.den := by
      apply log_injOn_pos (pow_pos (zero_lt_one.trans hm') _) (pow_pos (zero_lt_one.trans hn') _)
      rw [log_pow, log_pow, hc]; linarith
    obtain ⟨c, h₁, h₂⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow q.reduced
      (show m ^ q.num.natAbs = n ^ q.den by exact_mod_cast H)
    have hbig : 1 < c := by
      by_contra! h
      have : c ^ q.den ≤ 1 := pow_le_one₀ (Nat.zero_le c) h
      omega
    exact ⟨c, q.den, q.num.natAbs, hbig, q.den_pos, Int.natAbs_pos.mpr ha.ne', h₁, h₂⟩
  · rintro ⟨c, u, v, hc, hu, _, rfl, rfl⟩
    refine ⟨(v : ℚ) / u, ?_⟩
    have H := log_pos (show (1 : ℝ) < c by exact_mod_cast hc)
    rw [logb, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
    push_cast; field_simp

end Real
