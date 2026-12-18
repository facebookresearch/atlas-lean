/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reciprocal sums of powers of the divisor function

Submultiplicativity bounds a divisor moment of order $r+1$ by a multiplicative
convolution of two moments of order $r$. It suffices to start with the ordinary
harmonic sum. We use this for the quadratic energy of Dirichlet polynomials.
-/

namespace MetaMathlibExt.DirichletPolynomial

open Finset

/-- **Submultiplicativity of the divisor count.** For natural numbers $m,n$,
$\tau(mn)\le\tau(m)\tau(n)$, with $\tau(0)=0$. -/
public theorem card_divisors_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  have h : (m * n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hd
    obtain ⟨x, y, hx, hy, he⟩ := Nat.dvd_mul.mp hdvd
    exact mem_image.mpr ⟨(x, y), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx, left_ne_zero_of_mul hne⟩,
        Nat.mem_divisors.mpr ⟨hy, right_ne_zero_of_mul hne⟩⟩, he⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (card_product _ _).le)

private noncomputable def term (r n : ℕ) : ℝ := (n.divisors.card : ℝ) ^ r / n

private theorem term_nonneg (r n : ℕ) : 0 ≤ term r n := by unfold term; positivity

private theorem term_step (r n : ℕ) (hn : 0 < n) :
    term (r + 1) n ≤ ∑ d ∈ n.divisors, term r d * term r (n / d) := by
  calc
    _ = ∑ _d ∈ n.divisors, term r n := by
      simp [term, pow_succ, mul_div_assoc, mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hprod : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have hcard := card_divisors_mul_le d (n / d)
      rw [hprod] at hcard
      have hcast : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (n / d).divisors.card := by
        exact_mod_cast hcard
      unfold term
      have hcast' : (d : ℝ) * ↑(n / d : ℕ) = n := by exact_mod_cast hprod
      rw [div_mul_div_comm, ← mul_pow, hcast']
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcast r) (by positivity)

private theorem term_sum_step (r N : ℕ) :
    (∑ n ∈ Icc 1 N, term (r + 1) n) ≤ (∑ n ∈ Icc 1 N, term r n) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, term r d * term r (n / d) :=
      sum_le_sum fun n hn => term_step r n (mem_Icc.mp hn).1
    _ ≤ _ := by
      rw [sq, sum_mul_sum, ← sum_product', sum_sigma']
      apply Finset.sum_le_sum_of_injOn (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2))
      · rintro ⟨n, d⟩ h ⟨m, e⟩ h' he
        obtain ⟨rfl, heq⟩ : d = e ∧ n / d = m / e := by simpa using he
        have hn : d ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
        have hm : d ∣ m := (Nat.mem_divisors.mp (mem_sigma.mp h').2).1
        have : n = m := by
          rw [← Nat.div_mul_cancel hn, heq, Nat.div_mul_cancel hm]
        subst m
        rfl
      · intro x hx
        obtain ⟨⟨n, d⟩, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨hn, hd⟩ := mem_sigma.mp hp
        have hd₀ := Nat.pos_of_mem_divisors hd
        have hdn := Nat.divisor_le hd
        have hnN := (mem_Icc.mp hn).2
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd₀, hdn.trans hnN⟩,
          mem_Icc.mpr ⟨Nat.div_pos hdn hd₀, (Nat.div_le_self n d).trans hnN⟩⟩
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => mul_nonneg (term_nonneg _ _) (term_nonneg _ _)

/-- **Harmonic divisor moment.** For natural numbers $r,N$, the reciprocal sum
$\sum_{n=1}^N \tau(n)^r/n$ is at most $(1+\log N)^{2^r}$, where $\tau(n)$ is
the number of positive divisors of $n$. At $N=0$ the sum is empty and $\log 0=0$. -/
public theorem sum_divisor_pow_div_le (r N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ r / n) ≤ (1 + Real.log N) ^ (2 ^ r : ℕ) := by
  change (∑ n ∈ Icc 1 N, term r n) ≤ _
  induction r with
  | zero =>
      simpa [term, harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
  | succ r ih =>
      apply (term_sum_step r N).trans
      rw [pow_succ (2 : ℕ) r, pow_mul]
      exact pow_le_pow_left₀ (sum_nonneg fun n _ => term_nonneg r n) ih 2

end MetaMathlibExt.DirichletPolynomial
