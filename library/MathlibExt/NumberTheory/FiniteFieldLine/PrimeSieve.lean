/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldLine.LineEstimate
public import MathlibExt.NumberTheory.FiniteFieldLine.PrimitiveIndicators

/-!
# Primitive elements on affine lines over finite fields

Apply the character bound for a generating translate to the prime sieve.
-/

namespace MetaMathlibExt

open FiniteFieldLine

private lemma sieve_inequality {q n m : ℕ} (hq : 0 < q) (s : ℕ) (δ : ℚ)
    (h : ((n : ℚ) - 1) ^ 2 * 2 ^ (2 * m) * (((s : ℚ) - 1) / δ + 2) ^ 2 < q) :
    2 ^ m * (((s : ℝ) - 1) / (δ : ℝ) + 2) *
      (((n : ℝ) - 1) * Real.sqrt q) < q := by
  have hh : ((n : ℝ) - 1) ^ 2 * 2 ^ (2 * m) *
      (((s : ℝ) - 1) / (δ : ℝ) + 2) ^ 2 < q := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
  have hq' : 0 < (q : ℝ) := by positivity
  have hsq : (2 ^ m * (((s : ℝ) - 1) / (δ : ℝ) + 2) * ((n : ℝ) - 1)) ^ 2 <
      Real.sqrt q ^ 2 := by
    rw [Real.sq_sqrt hq'.le]
    rw [mul_comm 2 m, pow_mul] at hh
    convert hh using 1
    ring
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right (lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq)
    (Real.sqrt_pos.mpr hq')).trans_eq (Real.mul_self_sqrt hq'.le)

private lemma primitive_of_zero {K L : Type} [Field K] [Field L] [Fintype L]
    [Algebra K L] {b c : L} (hb : b ≠ 0) (hθ : IntermediateField.adjoin K {c / b} = ⊤)
    (a : K) (ha : algebraMap K L a * b + c = 0) :
    ∃ a : K, IsPrimitiveRoot (algebraMap K L a * b + c) (Fintype.card L - 1) := by
  classical
  have hc : c / b = algebraMap K L (-a) := by
    rw [map_neg, div_eq_iff hb, neg_mul, eq_neg_iff_add_eq_zero, add_comm]
    exact ha
  have hbot : (⊤ : IntermediateField K L) = ⊥ := by
    rw [← hθ, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    exact ⟨_, hc.symm⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have hx : ((u : L) - c) / b ∈ (⊥ : IntermediateField K L) := by rw [← hbot]; trivial
  obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp hx
  refine ⟨d, ?_⟩
  rw [hd, div_mul_cancel₀ _ hb, sub_add_cancel, IsPrimitiveRoot.iff_orderOf, orderOf_units,
    hu, Nat.card_eq_fintype_card, Fintype.card_units]

/-- **Cohen's prime sieve for the line problem.** Let $q$ and $n$ be natural numbers, let $\omega$
be the number of distinct prime factors of $q^n - 1$, and let $S$ be a set of $s$ prime factors of
$q^n - 1$ with $\delta = 1 - \sum_{\rho \in S} 1/\rho > 0$. Suppose that
$q > (n - 1)^2 \, 2^{2(\omega - s)} \left(\frac{s - 1}{\delta} + 2\right)^2$. Then for all finite
fields $K$ and $L$ with $L$ an extension of $K$, $|K| = q$ and $[L : K] = n$, and all nonzero
$\gamma_1, \gamma_2 \in L$ with $K(\gamma_1/\gamma_2) = L$, there is $a \in K$ such that
$a\gamma_2 + \gamma_1$ generates the multiplicative group $L^\times$.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Proposition 5 (`integers-2026-A95-prop-5`), quoting S. D. Cohen,
Proposition 4.3. -/
public theorem mem_lineProblem_of_prime_sieve {q n : ℕ} (S : Finset ℕ)
    (hS : S ⊆ (q ^ n - 1).primeFactors)
    (hδ : 0 < 1 - ∑ ρ ∈ S, (1 : ℚ) / ρ)
    (hbound : ((n : ℚ) - 1) ^ 2 * 2 ^ (2 * ((q ^ n - 1).primeFactors.card - S.card)) *
        (((S.card : ℚ) - 1) / (1 - ∑ ρ ∈ S, (1 : ℚ) / ρ) + 2) ^ 2 < q)
    (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (hK : Fintype.card K = q) (hL : Module.finrank K L = n) (γ₁ γ₂ : L) (h₁ : γ₁ ≠ 0)
    (h₂ : γ₂ ≠ 0) (hgen : IntermediateField.adjoin K {γ₁ / γ₂} = ⊤) :
    ∃ a : K, IsPrimitiveRoot (algebraMap K L a * γ₂ + γ₁) (Fintype.card L - 1) := by
  subst q n
  by_cases hz : ∃ a : K, a ≠ 0 ∧ algebraMap K L a * γ₂ + γ₁ = 0
  · obtain ⟨a, _, ha⟩ := hz
    exact primitive_of_zero h₂ hgen a ha
  have hv (a : K) : algebraMap K L a * γ₂ + γ₁ ≠ 0 := by
    by_cases ha : a = 0
    · simpa [ha] using h₁
    · exact fun h => hz ⟨a, ha, h⟩
  have hn : (1 : ℝ) ≤ Module.finrank K L := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L))
  refine exists_primitive (fun a : K => algebraMap K L a * γ₂ + γ₁) hv
    (mul_nonneg (sub_nonneg.mpr hn) (Real.sqrt_nonneg _)) (line_bound h₂ hgen) S ?_ ?_ ?_
  · rwa [Module.card_eq_pow_finrank (K := K) (V := L)]
  · simpa only [Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_pos (K := ℝ)).mpr hδ
  · rw [Module.card_eq_pow_finrank (K := K) (V := L)]
    simpa only [Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      sieve_inequality Fintype.card_pos S.card _ hbound

end MetaMathlibExt
