/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.BlockAverage
public import MathlibExt.NumberTheory.ShiftedZetaMoments.BlockBound
public import MathlibExt.NumberTheory.ShiftedZetaMoments.Truncation

/-!
# Two polynomial estimates for a prime block

For nonnegative weights, `l, u > 0` and primes up to `exp u`, use the exponential series
truncated before degree `M` to control moderate values. For large values, divide the block by a
positive threshold before raising it to a power. The logarithmic length bounds depend on `u`
and the degrees, independently of the coefficient parameter `l`.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset Complex
open scoped BigOperators

variable {P S : Finset ℕ} {m : ℕ} {β : Fin m → ℝ} {l L K A u : ℝ} {r : ℕ}

private lemma block_length (P : Finset ℕ) (c : ℕ → ℂ) (hu : 0 < u)
    (hs : S ⊆ Nat.primesLE ⌊Real.exp u⌋₊) :
    Majorizes (2 * u) (block c S) (rootBlock (P := P) c S) := by
  refine majorizes_block P c hu.le fun p hp => ?_
  have h := (Nat.prime_of_mem_primesLE (hs hp)).pos
  exact ⟨h, (Real.log_le_iff_le_exp (by positivity)).mpr
    ((Nat.le_floor_iff (Real.exp_pos _).le).mp (Nat.le_of_mem_primesLE (hs hp)))⟩

/-- For nonnegative weights, `0 < l ≤ L`, `u > 0` and a set of primes up to `exp u`,
the exponential truncated before degree `M` has logarithmic length bound `2 M u`
and logarithmic mean-square bound the sum of `primeCost` over the block. -/
theorem bound_trunc_block (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l) (hL : l ≤ L)
    (hu : 0 < u) (hs : S ⊆ Nat.primesLE ⌊Real.exp u⌋₊) (M : ℕ) :
    BlockBound S (M * (2 * u)) (∑ p ∈ S, primeCost β α L p)
      (fun t => truncExp M (block (cutCoeff β α l) S t)) := by
  intro P hp
  have ha (p) (h : p ∈ S) := Nat.prime_of_mem_primesLE (hs h)
  have h := block_length P (cutCoeff β α l) hu hs
  refine ⟨_, h.trunc (by positivity) M, ?_, (h.expect_series_le (range M)).trans
    (expect_exp_sharp hβ α hl hL ha hp)⟩
  exact fun _ _ hxy => congrArg (truncExp M) (rootBlock_depends _ ha hp hxy)

private lemma normalized_power {D C : ℝ} {F : ℝ → ℂ} {G : (P → Fin 4) → ℂ}
    (h : Majorizes D F G) (hg : ∀ z : ℝ,
      (𝔼 w, Real.exp (2 * z * (G w).re)) ≤ Real.exp (C * z ^ 2))
    (hr : 0 < r) (hA : 1 ≤ A) (hK : 0 < K) (hc : C * Real.exp (2 * A) * r ≤ K ^ 2) :
    (𝔼 w, ‖(((K⁻¹ : ℝ) : ℂ) * G w) ^ r‖ ^ 2) ≤ Real.exp (-A * r) := by
  let z := (r : ℝ) * Real.exp A
  have hz : 0 < z := by unfold z; positivity
  have hf : (r.factorial : ℝ) / z ^ r ≤ Real.exp (-A * r) := by
    rw [div_le_iff₀ (by positivity), mul_comm (-A), Real.exp_nat_mul, ← mul_pow]
    have he : Real.exp (-A) * z = r := by
      unfold z
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [he]
    exact_mod_cast Nat.factorial_le_pow r
  have he : C * (z / K) ^ 2 ≤ r := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    unfold z
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r)]
  have hp := (h.scale (inv_nonneg.mpr hK.le)).expect_pow_le r hz
  simp only [norm_pow, ← pow_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    ← mul_assoc, ← div_eq_mul_inv, mul_div_assoc, Nat.mul_comm r 2] at hp ⊢
  refine hp.trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hf 2)
    ((hg (z / K)).trans (Real.exp_le_exp.mpr he)) (expect_nonneg fun _ _ => (Real.exp_pos _).le)
    (by positivity)).trans ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

/-- For nonnegative weights, positive `l, u, K`, primes in `S` up to `exp u`, positive
integer `r` and `A ≥ 1`, the `r`th power of the normalized block `P/K` has logarithmic length
bound `2 r u` and logarithmic mean-square bound `-A r` if `K²` is at least
`4 (∑ β)² exp(2A) r` times the sum of the reciprocal primes in the block. -/
theorem bound_power_block (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l) (hu : 0 < u)
    (hs : S ⊆ Nat.primesLE ⌊Real.exp u⌋₊) (hr : 0 < r) (hA : 1 ≤ A) (hK : 0 < K)
    (hc : 4 * (∑ k, β k) ^ 2 * (∑ p ∈ S, (p : ℝ)⁻¹) * Real.exp (2 * A) * r ≤ K ^ 2) :
    BlockBound S (r * (2 * u)) (-A * r)
      (fun t => (((K⁻¹ : ℝ) : ℂ) * block (cutCoeff β α l) S t) ^ r) := by
  intro P hp
  have ha (p) (h : p ∈ S) := Nat.prime_of_mem_primesLE (hs h)
  have h := block_length P (cutCoeff β α l) hu hs
  refine ⟨_, (h.scale (inv_nonneg.mpr hK.le)).pow r, ?_,
    normalized_power h (fun z => ?_) hr hA hK hc⟩
  · exact fun _ _ hxy => congrArg (fun x : ℂ => (((K⁻¹ : ℝ) : ℂ) * x) ^ r)
      (rootBlock_depends _ ha hp hxy)
  · exact (expect_exp_scaled hβ α hl ha hp z).trans_eq (by rw [mul_right_comm])

end MathlibExt.NumberTheory.ShiftedZetaMoments
