/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.IncrementBounds
public import MathlibExt.NumberTheory.RobinCriterion.PrimeCertificate
import MathlibExt.NumberTheory.EvenPseudoprimeSum.BoxBound

/-!
# A finite price bound for all integers above 5040

The logarithmic growth of the divisor ratio telescopes in each exponent. An integer `n > 5040`
cannot divide 5040, so at least one of its prime powers incurs the extra charge. Under
`HighPrice z d` the resulting affine bound holds for every such `n`.
-/

namespace MetaMathlibExt.Robin

/-- Total integer charges for the first twelve steps at all primes up to 600. -/
@[expose] public def chargeSum (z d : ℕ) : ℕ :=
  ((List.range 601).map fun p =>
    if smallPrime p then ((List.range 12).map fun j => charge p j z d).sum else 0).sum

private theorem chargeSum_eq (z d : ℕ) :
    (chargeSum z d : ℝ) = ∑ p ∈ Nat.primesLE 600, ∑ j ∈ Finset.range 12, (charge p j z d : ℝ) := by
  have he : Nat.primesLE 600 = (Finset.range 601).filter (fun p => smallPrime p) := by
    ext p
    rw [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range, smallPrime_iff]
    exact ⟨fun h => ⟨by omega, h.2, by omega⟩, fun h => ⟨by omega, h.2.1⟩⟩
  rw [he, Finset.sum_filter, chargeSum, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  split <;> simp

private theorem sum_increments_le {z d : ℕ} (hz : HighPrice z d) (n : ℕ) :
    ∑ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p), netIncrement p j z d ≤
      (chargeSum z d : ℝ) := by
  let c := fun p : ℕ => ∑ j ∈ Finset.range 12, (charge p j z d : ℝ)
  rw [chargeSum_eq]
  refine le_trans (b := ∑ p ∈ n.primeFactors with p ≤ 600, c p) ?_ ?_
  · rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p hp
    have ht := (Nat.mem_primeFactors.mp hp).1.two_le
    split
    next h =>
      refine le_trans (b := ∑ j ∈ Finset.range (n.factorization p) with j < 12,
        (charge p j z d : ℝ)) ?_ ?_
      · rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ => ?_
        split
        · exact netIncrement_le ht j z d
        next h' => exact netIncrement_nonpos ht hz (.inr (le_of_not_gt h'))
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intros; positivity
    next h =>
      exact Finset.sum_nonpos fun _ _ => netIncrement_nonpos ht hz (.inl (lt_of_not_ge h))
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp', (Nat.mem_primeFactors.mp hp).1⟩
    · exact fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity

private theorem extra_charge {n : ℕ} (hn : 5040 < n) (d : ℕ) :
    (d : ℝ) ≤ ∑ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p),
      (excess p j d : ℝ) := by
  have h : ¬n ∣ 5040 := fun h => hn.not_ge (Nat.le_of_dvd (by norm_num) h)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p, k, hp, hd, hnd⟩ := h
  cases k with
  | zero => simp at hnd
  | succ j =>
    have hn' : n ≠ 0 := by omega
    have hmem := Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero j)) hd, hn'⟩
    refine le_trans ?_ (Finset.single_le_sum
      (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) hmem)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (show j < n.factorization p from
        (hp.pow_dvd_iff_le_factorization hn').mp hd)))
    rw [excess, ite_eq_right (mt Nat.dvd_iff_mod_eq_zero.mpr hnd)]

private theorem telescope (p a z d : ℕ) :
    ∑ j ∈ Finset.range a, netIncrement p j z d =
      100000000000000 * primeGain p a + 10000000 *
        (∑ j ∈ Finset.range a, (excess p j d : ℝ)) -
        (z : ℝ) * 10000000 * (a * Real.log p) := by
  simp only [netIncrement, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub, show primeGain p 0 = 0 by simp [primeGain]]
  ring

/-- For `z d : ℕ` satisfying `HighPrice z d` and every natural number `n > 5040`,
the total charges plus the scaled price of `log n` dominate the scaled log
divisor ratio with one extra charge. -/
public theorem priced_logSigma {z d n : ℕ} (hz : HighPrice z d) (hn : 5040 < n) :
    100000000000000 * logSigma n + 10000000 * d ≤
      (chargeSum z d : ℝ) + (z : ℝ) * 10000000 * Real.log n := by
  have hn' : n ≠ 0 := by omega
  have h := sum_increments_le hz n
  simp only [telescope, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [logSigma_eq hn' (s := n.primeFactors) (by rfl),
    MathlibExt.NumberTheory.EvenPseudoprimeSum.log_expand (t := n.primeFactors) (by rfl)]
  linarith [extra_charge hn d]

end MetaMathlibExt.Robin
