/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedEulerianGamma
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Unimodality of the generalized Eulerian polynomials

For natural cycle and fixed-point weights, the coefficients increase up to the middle
and decrease thereafter. The gamma expansion writes each polynomial as a nonnegative
combination of shifted binomial polynomials with a common center.
-/

namespace MetaMathlibExt
namespace generalizedEulerianP_unimodal

private def PeaksAtMiddle (d : ℕ) (p : Polynomial ℚ) : Prop :=
  (∀ i < d / 2, p.coeff i ≤ p.coeff (i + 1)) ∧
    ∀ i, d / 2 ≤ i → p.coeff (i + 1) ≤ p.coeff i

private lemma basis_peaks (b k : ℕ) :
    PeaksAtMiddle (b + 2 * k) (Polynomial.X ^ k * (Polynomial.X + 1) ^ b) := by
  simp only [PeaksAtMiddle, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_add_one_pow]
  constructor
  · intro i hi
    split_ifs with h₁ h₂ h₂
    · rw [show i + 1 - k = (i - k) + 1 by omega]
      exact_mod_cast Nat.choose_le_succ_of_lt_half_left (show i - k < b / 2 by omega)
    · omega
    · positivity
    · rfl
  · intro i hi
    have hk : k ≤ i := by omega
    rw [ite_eq_left (by omega), ite_eq_left hk, show i + 1 - k = (i - k) + 1 by omega]
    exact_mod_cast (show b.choose (i - k + 1) ≤ b.choose (i - k) by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (i - k))
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega))

end generalizedEulerianP_unimodal

open generalizedEulerianP_unimodal

/-- **Unimodality of the generalized Eulerian polynomials.** Let $P_n(q, t; x, y)$ be the
generalized Eulerian polynomial. For all natural numbers $q$, $t$ and $n$ there are a polynomial
$p$ with rational coefficients $p_0, p_1, p_2, \dots$ and an index $m$ such that
$p(x) = P_n(q, t; x, 1)$ for every rational $x \ne 1$, $p_i \le p_{i+1}$ for every $i < m$, and
$p_{i+1} \le p_i$ for every $i \ge m$. That is, $P_n(q, t; x, 1)$ is a unimodal polynomial in $x$.

Only unimodality is asserted, not symmetry of the coefficients.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Corollary 5
(`jis-2024-24.1.5-cor-5`). -/
public theorem generalizedEulerianP_unimodal (q t n : ℕ) :
    ∃ p : Polynomial ℚ, (∀ x : ℚ, x ≠ 1 → p.eval x = generalizedEulerianP q t x 1 n) ∧
      ∃ m : ℕ, (∀ i < m, p.coeff i ≤ p.coeff (i + 1)) ∧
        ∀ i, m ≤ i → p.coeff (i + 1) ≤ p.coeff i := by
  obtain ⟨c, hc⟩ := generalizedEulerianP_gamma_nonneg n
  let g (k : ℕ) : ℚ := ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (c k i j : ℚ) * q ^ i * t ^ j
  have hg (k : ℕ) : 0 ≤ g k :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hb (k : ℕ) (hk : k ∈ Finset.range (n / 2 + 1)) :
      PeaksAtMiddle n (Polynomial.X ^ k * (Polynomial.X + 1) ^ (n - 2 * k)) := by
    have hk := Finset.mem_range.mp hk
    simpa [show n - 2 * k + 2 * k = n by omega] using basis_peaks (n - 2 * k) k
  refine ⟨∑ k ∈ Finset.range (n / 2 + 1),
    Polynomial.C (g k) * (Polynomial.X ^ k * (Polynomial.X + 1) ^ (n - 2 * k)),
    fun x hx => ?_, n / 2, fun i hi => ?_, fun i hi => ?_⟩
  · simp [hc q t x 1 hx, Polynomial.eval_finsetSum, g, mul_assoc]
  all_goals
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hg k)
  · exact (hb k hk).1 i hi
  · exact (hb k hk).2 i hi

end MetaMathlibExt
