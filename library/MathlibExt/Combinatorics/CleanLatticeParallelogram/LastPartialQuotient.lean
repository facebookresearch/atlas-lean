/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CleanLatticeParallelogram

/-!
# The last partial quotient of `n / a`

For natural numbers `1 ≤ a < n`, `partialQuotient_last_ge_two` shows that the last partial quotient
`q_m` of the regular continued fraction `n / a = [q_0; q_1, …, q_m]` is at least `2`. The proof
works for every rational number `x > 1`. If `m = 0`, then `x = q_0` is an integer greater than `1`.
If `m ≥ 1`, then `q_m` is the inverse of the last fractional part the algorithm produces, which lies
in `(0, 1)`, and this inverse is an integer because the algorithm stops after it. The source argues
instead with the remainders of Euclid's algorithm on coprime `n` and `a`.

## References

* [G. Khan, M. R. Khan, R. R. Khan, and P. Zhao, *A Geometric Relationship between Continued
  Fractions and Clean Lattice Parallelograms* (Lemma 7, p. 10)][khan2026clean], INTEGERS 26
  (2026), Article A10.
-/

namespace MetaMathlibExt

namespace partialQuotient_last_ge_two

open GenContFract
open GenContFract (of)

/-- The last partial quotient of a rational number `x > 1` is at least `2`. -/
private theorem two_le_of_one_lt {x : ℚ} (hx : 1 < x) {m : ℕ}
    (hm : IsLeast {k | (of x).TerminatedAt k} m) : 2 ≤ partialQuotient x m := by
  rcases m with _ | j
  · -- the expansion stops at once, so `x = ⌊x⌋ = q_0`
    have hc := of_correctness_of_terminatedAt hm.1
    rw [zeroth_conv_eq_h, of_h_eq_floor] at hc
    rw [(convergentVec_initial x).2.2.2]
    have : (1 : ℤ) < ⌊x⌋ := by exact_mod_cast hc ▸ hx
    exact_mod_cast this
  have hj : ¬(of x).TerminatedAt j := fun h => by have := hm.2 h; omega
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt terminatedAt_iff_partDen_none.mpr hj)
  have hq : partialQuotient x (j + 1) = b := by simp [partialQuotient, hb]
  obtain ⟨gp, hs, rfl⟩ := exists_s_b_of_partDen hb
  obtain ⟨p, hp, hpb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨r, hr, hr0, rfl⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hp
  -- the last stream entry is an integer, the inverse of a fractional part in `(0, 1)`
  have hp0 : (IntFractPair.of r.fr⁻¹).fr = 0 := by
    rcases IntFractPair.succ_nth_stream_eq_none_iff.mp
      (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp hm.1) with h | ⟨p', hp', h'⟩
    · simp [hp] at h
    · rw [hp] at hp'; cases hp'; exact h'
  have hinv : 1 < r.fr⁻¹ := (one_lt_inv₀ ((IntFractPair.nth_stream_fr_nonneg hr).lt_of_ne'
    hr0)).mpr (IntFractPair.nth_stream_fr_lt_one hr)
  have hb' : ((IntFractPair.of r.fr⁻¹).b : ℚ) = r.fr⁻¹ := by
    have := Int.fract_add_floor r.fr⁻¹; simp only [IntFractPair.of] at hp0 ⊢; linarith
  have : (1 : ℤ) < (IntFractPair.of r.fr⁻¹).b := by exact_mod_cast hb' ▸ hinv
  rw [hq, ← hpb]; exact_mod_cast (show (2 : ℤ) ≤ _ from this)

end partialQuotient_last_ge_two

/-- **The last partial quotient of $n/a$ is at least $2$.** Let $a$ and $n$ be natural numbers
with $1 \le a < n$ (derived here for $\gcd(a, n) \ne 1$; the source assumes $\gcd(a, n) = 1$),
and let $n/a = [q_0; q_1, \dots, q_m]$ be the regular continued fraction of
$n/a$, where $q_0 = \lfloor n/a \rfloor$ and $m$ is the number of partial quotients after $q_0$
produced by the continued fraction algorithm (so $m = 0$ exactly when $a$ divides $n$). Then
$q_m \ge 2$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Lemma 7 (`integers-2026-A10-lem-7`). -/
public theorem partialQuotient_last_ge_two {a n m : ℕ} (ha : 1 ≤ a) (han : a < n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m) :
    2 ≤ partialQuotient ((n : ℚ) / a) m :=
  partialQuotient_last_ge_two.two_le_of_one_lt
    (by rw [lt_div_iff₀ (by exact_mod_cast (by omega : 0 < a)), one_mul]; exact_mod_cast han) hm

end MetaMathlibExt
