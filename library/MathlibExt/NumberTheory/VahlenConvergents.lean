/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Tactic.LinearCombination

/-!
# Vahlen's inequality for two successive convergents

## References

* A. Bourla, [*Symmetry in the Sequence of Approximation Coefficients*](https://arxiv.org/pdf/1110.3005v9#page=2),
  §1, equation (1), p. 2.
-/

namespace GenContFract

open GenContFract (of)

/-- **Vahlen's inequality.** For each pair of neighboring convergents $p_n/q_n,p_{n+1}/q_{n+1}$
of an irrational real number, at least one approximation coefficient $q_i|q_ix-p_i|$ is strictly
less than $1/2$.

Source: A. Bourla, [*Symmetry in the Sequence of Approximation Coefficients*](https://arxiv.org/pdf/1110.3005v9#page=2),
§1, equation (1), p. 2; the text notes that translating by an integer leaves the coefficients
unchanged. -/
public theorem vahlen_min_approximation_coeff_lt {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := of x
    let θ := fun i ↦ g.dens i * |g.dens i * x - g.nums i|
    min (θ n) (θ (n + 1)) < 1 / 2 := by
  intro g θ
  have hnt (k : ℕ) : ¬g.TerminatedAt k := by
    intro h
    obtain ⟨r, hr⟩ := exists_rat_eq_of_terminates ⟨k, h⟩
    exact hx ⟨r, hr.symm⟩
  have hb (k : ℕ) : 0 < g.dens k := (Nat.cast_pos.mpr (Nat.fib_pos.mpr k.succ_pos)).trans_le
    (succ_nth_fib_le_of_nth_den (Or.inr (hnt _)))
  obtain ⟨next, hn⟩ := Option.ne_none_iff_exists'.mp
    (mt of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr (hnt (n + 1)))
  obtain ⟨s, hs, hs₀, _⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hn
  let t := s.fr⁻¹
  have ht : 1 < t := one_lt_inv_iff₀.mpr
    ⟨(IntFractPair.nth_stream_fr_nonneg hs).lt_of_ne' hs₀, IntFractPair.nth_stream_fr_lt_one hs⟩
  let q := g.dens n
  let Q := g.dens (n + 1)
  let u := Q * x - g.nums (n + 1)
  let v := q * x - g.nums n
  have hq : 0 < q := hb n
  have hQ : 0 < Q := hb _
  have he : x = (t * g.nums (n + 1) + g.nums n) / (t * Q + q) := by
    change x = (t * (g.contsAux (n + 1 + 1)).a + (g.contsAux (n + 1)).a) /
      (t * (g.contsAux (n + 1 + 1)).b + (g.contsAux (n + 1)).b)
    simpa [GenContFract.compExactValue, hs₀, nextConts, nextNum, nextDen, g, t] using
      compExactValue_correctness_of_stream_eq_some hs
  have ht₀ := zero_lt_one.trans ht
  have hden : 0 < t * Q + q := by positivity
  have hrel : v = -t * u := by
    dsimp [v, u]; linear_combination (eq_div_iff hden.ne').mp he
  have hd := (SimpContFract.of x).determinant (hnt n)
  have hsign : (t * Q + q) * u = (-1 : ℝ) ^ (n + 1) := by
    change g.nums n * Q - q * g.nums (n + 1) = _ at hd
    dsimp [u]; linear_combination Q * (eq_div_iff hden.ne').mp he + hd
  have habs := congrArg abs hsign
  simp only [abs_mul, abs_of_pos hden, abs_pow, abs_neg, abs_one, one_pow] at habs
  change min (q * |v|) (Q * |u|) < _
  rw [hrel, abs_mul, abs_neg, abs_of_pos ht₀]
  by_contra! h
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h
  have hu : 0 < |u| := lt_of_le_of_ne (abs_nonneg _) (fun hz ↦ by
    rw [← hz, mul_zero] at habs; norm_num at habs)
  have h₃ : (Q - q) * (t - 1) * |u| ≤ 0 := by nlinarith
  have heq : q = Q := by
    by_contra hneq
    exact h₃.not_gt (mul_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne of_den_mono hneq))
      (sub_pos.mpr ht)) hu)
  rw [← heq] at habs h₂
  nlinarith [mul_pos (sub_pos.mpr ht) (mul_pos hq hu)]

end GenContFract
