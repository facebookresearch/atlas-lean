/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.EnvelopeBound
public import MathlibExt.NumberTheory.RobinCriterion.LogDivisors
public import MathlibExt.NumberTheory.RobinCriterion.PrimeDeficit
import MathlibExt.NumberTheory.EvenPseudoprimeSum.BoxBound

/-!
# Reduction at large logarithms to a sum over primes

For a positive integer `n` and `x = log n ≥ 450`, summation restores the total price
subtracted from the individual gains. Nonnegativity outside a chosen finite set of primes in
`(√(2x),x/2]` allows a lower bound from that set alone.
-/

namespace MetaMathlibExt.Robin

/-- For positive `n` with `log n > 1`, the strict divisor inequality is equivalent
to the strict upper bound `γ + log (log (log n))` on the log ratio. -/
public theorem logSigma_lt_iff {n : ℕ} (hn : 0 < n) (hx : 1 < Real.log n) :
    logSigma n < Real.eulerMascheroniConstant + Real.log (Real.log (Real.log n)) ↔
      (ArithmeticFunction.sigma 1 n : ℝ) <
        Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  have hp : 0 < (n : ℝ) := by positivity
  have hs : 0 < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 n hn.ne'
  have hl := Real.log_pos hx
  rw [logSigma, ← Real.log_exp Real.eulerMascheroniConstant,
    ← Real.log_mul (Real.exp_pos _).ne' hl.ne', Real.log_lt_log_iff (by positivity)
      (by positivity), div_lt_iff₀ hp, Real.log_exp]
  ring_nf

private theorem total_deficit {x : ℝ} {n N : ℕ} (hn : 0 < n) (hx : Real.log n = x)
    (hnN : n ≤ N) (hxN : ⌊x⌋₊ ≤ N) :
    ∑ p ∈ Nat.primesLE N, primeDeficit x p (n.factorization p) =
      primeError x + Real.log (Real.log x) + Real.eulerMascheroniConstant - logSigma n := by
  have hs : n.primeFactors ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans hnN, hp⟩
  have hprice (a : ℕ → ℕ) :
      (∑ p ∈ Nat.primesLE N, (a p : ℝ) * (price x * Real.log p)) =
        price x * ∑ p ∈ Nat.primesLE N, (a p : ℝ) * Real.log p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hz (p : ℕ) (hp : p ∈ Nat.primesLE N) (hp' : p ∉ Nat.primesLE ⌊x⌋₊) :
      Nat.log p ⌊x⌋₊ = 0 :=
    Nat.log_of_lt (lt_of_not_ge fun h => hp' (Nat.mem_primesLE.mpr
      ⟨h, Nat.prime_of_mem_primesLE hp⟩))
  have ha : primePowerSum x = ∑ p ∈ Nat.primesLE N, primePrefix p (Nat.log p ⌊x⌋₊) := by
    rw [primePowerSum_eq]
    exact Finset.sum_subset (Nat.primesLE_mono hxN) fun p hp hp' =>
      by simp [hz p hp hp', primePrefix]
  have hb : Chebyshev.psi x =
      ∑ p ∈ Nat.primesLE N, (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_sum_mul_log_prime]
    exact Finset.sum_subset (Nat.primesLE_mono hxN) fun p hp hp' => by simp [hz p hp hp']
  simp only [primeDeficit, Finset.sum_sub_distrib]
  rw [hprice (fun p => Nat.log p ⌊x⌋₊), hprice n.factorization, ← ha, ← hb,
    ← logSigma_eq hn.ne' hs, ← MathlibExt.NumberTheory.EvenPseudoprimeSum.log_expand hs,
    hx, primeError]
  ring

/-- For positive `n` with `log n = x ≥ 450`, the centered log ratio plus the
savings from any finite set of primes in `(√(2x),x/2]` is bounded by the centered
prime-power envelope. -/
public theorem logSigma_add_saving {x : ℝ} {n : ℕ} (hn : 0 < n) (he : Real.log n = x)
    (hx : 450 ≤ x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Real.sqrt (2 * x) < p ∧ (p : ℝ) ≤ x / 2) :
    logSigma n + 0.48 * (∑ p ∈ s, (p : ℝ)⁻¹ ^ 2) ≤
      primeError x + Real.log (Real.log x) + Real.eulerMascheroniConstant := by
  let N := max n ⌊x⌋₊
  have hsub : s ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨h, _, hu⟩ := hs p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor (show (p : ℝ) ≤ x by linarith)).trans
      (le_max_right _ _), h⟩
  rw [add_comm, ← le_sub_iff_add_le, ← total_deficit hn he (le_max_left n ⌊x⌋₊) (le_max_right _ _),
    Finset.mul_sum]
  refine (Finset.sum_le_sum (fun p hp => primeDeficit_lower hx (hs p hp).2.1 (hs p hp).2.2
    (n.factorization p))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
    primeDeficit_nonneg (by linarith) (Nat.two_le_of_mem_primesLE hp) _

/-- Assume the Riemann hypothesis and let `n > 0` have `log n = x ≥ 450`. For a finite set `s`
of primes in `(√(2x),x/2]`, if `0.48 (∑ p ∈ s, 1/p²) √x log x` exceeds
`(0.1 + 2.1/√x)(1 + 1/log x)`, then Robin's strict inequality holds at `n`. -/
public theorem robin_of_prime_sum (rh : RiemannHypothesis) {x : ℝ} {n : ℕ}
    (hn : 0 < n) (he : Real.log n = x) (hx : 450 ≤ x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Real.sqrt (2 * x) < p ∧ (p : ℝ) ≤ x / 2)
    (hb : (0.1 + 2.1 / Real.sqrt x) * (1 + 1 / Real.log x) <
      0.48 * (∑ p ∈ s, (p : ℝ)⁻¹ ^ 2) * Real.sqrt x * Real.log x) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  have hx' : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  have ht : logWeight x * (0.1 / Real.sqrt x + 2.1 / x) <
      0.48 * (∑ p ∈ s, (p : ℝ)⁻¹ ^ 2) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (Real.sqrt_pos.mpr hx0) hl).le
    rw [← mul_assoc _ (Real.sqrt x) (Real.log x), ← mul_assoc _ (Real.sqrt x) (Real.log x)]
    refine lt_of_eq_of_lt ?_ hb
    unfold logWeight
    field_simp
    ring_nf
    rw [Real.sq_sqrt hx0.le]
  rw [← logSigma_lt_iff hn (he.symm ▸ hx'), he]
  linarith [logSigma_add_saving hn he hx s hs, primeError_le rh hx']

end MetaMathlibExt.Robin
