/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.WeightedSpan
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-!
# A recurrence for weighted sums of powers

Newton's identities give integral multipliers from the first `p` power
sums divided by `p`. Each division in Newton's recursion contributes
`p/k`, including the last step where this factor is one. Vieta's formula
then propagates membership of weighted sums in the span.
-/

open UpperHalfPlane Finset

namespace MathlibExt.PartitionCongruences

variable {p : ℕ} [Fact p.Prime] {F : ℕ → ℍ → ℂ}

private noncomputable def elementary (u : Fin p → ℍ → ℂ) (k : ℕ) : ℍ → ℂ :=
  MvPolynomial.eval (-u) (MvPolynomial.esymm (Fin p) (ℍ → ℂ) k)

private theorem newton {u : Fin p → ℍ → ℂ}
    (hu : ∀ j, 0 < j → j ≤ p →
      ∃ g ∈ multipliers p F, ∑ i, u i ^ j = (p : ℂ) • g)
    (k : ℕ) (hk : k ≤ p) : elementary u k ∈ multipliers p F := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · simp [hk0, elementary]
    have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
    have h := congrArg (MvPolynomial.eval (-u))
      (MvPolynomial.mul_esymm_eq_sum (Fin p) (ℍ → ℂ) k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
      MvPolynomial.eval_X, Pi.neg_apply] at h
    have he : (k : ℂ)⁻¹ • ((k : ℍ → ℂ) * elementary u k) = elementary u k := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
        inv_mul_cancel_left₀ hn]
    rw [← he, elementary, h, ← mul_smul_comm]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
    rw [smul_sum]
    apply sum_mem
    intro a ha
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    have ht := mem_antidiagonal.mp h₁
    obtain ⟨g, hg, he'⟩ := hu a.2 (by omega) (by omega)
    have hs : (∑ i, (-u i) ^ a.2) = (-1 : ℍ → ℂ) ^ a.2 * ∑ i, u i ^ a.2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [neg_pow]
    rw [hs, he', mul_smul_comm, mul_smul_comm, smul_smul, mul_comm (k : ℂ)⁻¹,
      ← div_eq_mul_inv]
    exact scale_multiplier (level_div_mem (Nat.pos_of_ne_zero hk0) hk)
      (mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih a.1 h₂ (by omega)))
        (mul_mem (pow_mem (neg_mem (one_mem _)) _) hg))

omit [Fact p.Prime] in
private theorem root (u : Fin p → ℍ → ℂ) (i : Fin p) :
    ∑ k ∈ range (p + 1), elementary u k * u i ^ (p - k) = 0 := by
  have h := MvPolynomial.prod_C_add_X_eq_sum_esymm (ℍ → ℂ) (Fin p)
  have he := congrArg (Polynomial.evalRingHom (-MvPolynomial.X i)) h
  simp only [map_prod, map_sum, map_add, map_mul, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, Polynomial.eval_C, Fintype.card_fin] at he
  have e := congrArg (MvPolynomial.eval (-u)) he
  simp only [map_prod, map_sum, map_add, map_mul, map_pow, MvPolynomial.eval_X,
    Pi.neg_apply, map_neg, neg_neg] at e
  unfold elementary
  rw [← e]
  exact prod_eq_zero (mem_univ i) (by simp)

omit [Fact p.Prime] in
private theorem recurrence (u v : Fin p → ℍ → ℂ) (n : ℕ) (hn : p ≤ n) :
    ∑ k ∈ range (p + 1), elementary u k * (∑ i, v i * u i ^ (n - k)) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← mul_zero (v i * u i ^ (n - p)), ← root u i, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have he : n - k = n - p + (p - k) := by have := mem_range.mp hk; omega
  rw [he, pow_add]
  ring

/-- For a prime `p`, suppose each of the first `p` positive power
sums of `u` is `p` times a multiplier of the weighted span. If the sums
weighted by `v` are in the span at exponents zero through `p-1`, they
are in it for all exponents. The recurrence uses
`MvPolynomial.mul_esymm_eq_sum` and `MvPolynomial.prod_C_add_X_eq_sum_esymm`. -/
public theorem power_recurrence {u v : Fin p → ℍ → ℂ}
    (hu : ∀ j, 0 < j → j ≤ p →
      ∃ g ∈ multipliers p F, ∑ i, u i ^ j = (p : ℂ) • g)
    (hv : ∀ n, n < p → Weighted p F (∑ i, v i * u i ^ n)) (n : ℕ) :
    Weighted p F (∑ i, v i * u i ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n p with hn | hn
    · exact hv _ hn
    have he := recurrence u v n hn
    rw [← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos p)), Nat.sub_zero,
      show elementary u 0 = 1 by simp [elementary], one_mul] at he
    rw [eq_neg_of_add_eq_zero_left he, ← neg_one_smul ℂ]
    refine Weighted.scale _ (neg_mem (one_mem _)) (Weighted.sum fun k hk ↦ ?_)
    obtain ⟨hk0, hk⟩ := mem_erase.mp hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    exact newton hu k hk' _ (ih (n - k) (by omega))

end MathlibExt.PartitionCongruences
