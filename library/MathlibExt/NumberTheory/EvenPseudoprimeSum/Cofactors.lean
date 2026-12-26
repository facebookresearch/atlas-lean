/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.SmallFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dividing the cofactor at the order threshold

After removing a largest prime from the half of an even
pseudoprime, all remaining prime factors are still allowed and
bounded by that prime. From a large enough cofactor we can take
a divisor between the threshold and its product with that prime.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open MetaMathlibExt

variable {u p m : ℕ}

/-- If `u ≥ L > 1` and the prime divisors of `u` are at most `p`,
then `u` has a divisor in `[L, p * L]`. -/
theorem splitSmooth {L : ℕ} (hu : L ≤ u) (hL : 1 < L)
    (hs : ∀ q ∈ u.primeFactors, q ≤ p) :
    ∃ a b : ℕ, u = a * b ∧ L ≤ b ∧ b ≤ p * L := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
    obtain ⟨w, rfl⟩ := hqu
    have h : 0 < q * w := by omega
    have hw : 0 < w := Nat.pos_of_mul_pos_left h
    have hp := hs q (hq.mem_primeFactors (dvd_mul_right _ _) h.ne')
    by_cases h' : L ≤ w
    · obtain ⟨a, b, e, l, r⟩ := ih w (by nlinarith [hq.two_le]) h'
        (fun t ht => hs t (Nat.primeFactors_mono (dvd_mul_left _ _) h.ne' ht))
      exact ⟨q * a, b, by rw [e, mul_assoc], l, r⟩
    · exact ⟨1, q * w, (one_mul _).symm, hu, Nat.mul_le_mul hp (by omega)⟩

/-- A positive integer all of whose prime factors are allowed
is one or minus one modulo eight. -/
theorem residue (hu : 0 < u) (hs : ∀ q ∈ u.primeFactors, Allowed q) :
    u % 8 = 1 ∨ u % 8 = 7 := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases h : u = 1
    · simp [h]
    obtain ⟨q, hq, w, rfl⟩ := Nat.exists_prime_and_dvd h
    have hw : 0 < w := Nat.pos_of_mul_pos_left hu
    have hq' := hs q (hq.mem_primeFactors (dvd_mul_right _ _) hu.ne')
    have hw' := ih w (by nlinarith [hq.two_le]) hw
      (fun t ht => hs t (Nat.primeFactors_mono (dvd_mul_left _ _) hu.ne' ht))
    rw [Nat.mul_mod]
    rcases hq'.residue with h | h <;> rcases hw' with e | e <;> simp [h, e]

/-- For an even pseudoprime `2m` with largest prime factor `p` of
`m`, write `m = p * u`. Then `u` is positive with allowed prime
factors at most `p`, and `2u` is one modulo the order of two at `p`. -/
theorem cofactor (h : IsEvenPseudoprime (2 * m)) (hp : p ∈ m.primeFactors)
    (hle : ∀ q ∈ m.primeFactors, q ≤ p) :
    m = p * (m / p) ∧ 0 < m / p ∧
      (∀ q ∈ (m / p).primeFactors, Allowed q ∧ q ≤ p) ∧
      2 * (m / p) ≡ 1 [MOD orderOf (2 : ZMod p)] := by
  have hm : 1 < m := by have := h.two_lt; omega
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have hu : 0 < m / p := Nat.pos_of_mul_pos_left (he.symm ▸ (show 0 < m by omega))
  refine ⟨he.symm, hu, ?_, ?_⟩
  · intro q hq
    have ht := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
      (show m ≠ 0 by omega) hq
    exact ⟨(factor_info h ht).1, hle q ht⟩
  obtain ⟨ha, hd⟩ := factor_info h hp
  have h₁ := (Nat.modEq_iff_dvd' ha.prime.one_lt.le).mpr ha.dvd
  have h₂ := (Nat.modEq_iff_dvd' (show 1 ≤ 2 * m by omega)).mpr hd
  have h₃ := h₁.mul_right (2 * (m / p))
  rw [one_mul, mul_left_comm p, he] at h₃
  exact h₃.trans h₂.symm

end MathlibExt.NumberTheory.EvenPseudoprimeSum
