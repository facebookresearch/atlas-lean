/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionBump
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorCountRpowBound

/-!
# Counting divisors of integers near a real number

For $\varepsilon > 0$ there is $C$ such that, for every real $\xi$ and $R \ge 0$, every finite set
of integers $m$, each of which divides some non-zero integer $s$ with $|\xi - s| \le R$, has at most
$(2R + 1) \cdot 2C (|\xi| + R)^{\varepsilon}$ elements. This is the divisor-bound step of the proof
of Lemma 9.2 of [Guth and Maynard, *New large value estimates for Dirichlet
polynomials*][guth2024largevalues]: the number of factorizations $s = m_1 \ell$ of the integers $s$
near $\xi$ is small.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

-- Integer divisors of an integer `t`, of both signs.
private def intDivisors (t : ℤ) : Finset ℤ :=
  t.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪ t.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))

private theorem card_intDivisors_le (t : ℤ) :
    ((intDivisors t).card : ℝ) ≤ 2 * t.natAbs.divisors.card := by
  unfold intDivisors
  have := Finset.card_union_le (t.natAbs.divisors.image (fun d : ℕ => (d : ℤ)))
    (t.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)))
  have h1 := Finset.card_image_le (s := t.natAbs.divisors) (f := fun d : ℕ => (d : ℤ))
  have h2 := Finset.card_image_le (s := t.natAbs.divisors) (f := fun d : ℕ => -(d : ℤ))
  have : (t.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
      t.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))).card ≤ 2 * t.natAbs.divisors.card := by
    omega
  exact_mod_cast this

private theorem mem_intDivisors {m t : ℤ} (ht : t ≠ 0) (hmt : m ∣ t) : m ∈ intDivisors t := by
  unfold intDivisors
  have hd : m.natAbs ∈ t.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hmt, Int.natAbs_ne_zero.mpr ht⟩
  rcases Int.natAbs_eq m with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m.natAbs, hd, h.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m.natAbs, hd, h.symm⟩)

/-- **Divisors of integers near a real number.** For every $\varepsilon > 0$ there is $C > 0$
such that for all reals $\xi$ and $R \ge 0$ and every finite set $s$ of integers $m$ for each
of which there is an integer $\ell \ne 0$ with $|\xi - m\ell| \le R$ and $m \ell \ne 0$,
$|s| \le (2R + 1) \cdot 2C (|\xi| + R)^{\varepsilon}$. -/
public theorem exists_card_le_of_near {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ R : ℝ) (s : Finset ℤ), 0 ≤ R →
      (∀ m ∈ s, ∃ ℓ : ℤ, m * ℓ ≠ 0 ∧ |ξ - m * ℓ| ≤ R) →
      (s.card : ℝ) ≤ (2 * R + 1) * (2 * C * (|ξ| + R) ^ ε) := by
  obtain ⟨C, hC⟩ := MathlibExt.NumberTheory.ArithmeticFunction.card_divisors_le_rpow hε
  have hC0 : 0 < C := by
    have h := hC 1
    rw [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h
    linarith
  refine ⟨C, hC0, fun ξ R s hR hs => ?_⟩
  classical
  set S := (Finset.Icc ⌈ξ - R⌉ ⌊ξ + R⌋).filter (fun t : ℤ => t ≠ 0) with hS
  have hsub : s ⊆ S.biUnion intDivisors := by
    intro m hm
    obtain ⟨ℓ, hℓ, hd⟩ := hs m hm
    refine Finset.mem_biUnion.mpr ⟨m * ℓ, ?_, mem_intDivisors hℓ (dvd_mul_right m ℓ)⟩
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hℓ⟩
    · rw [Int.ceil_le]
      push_cast
      linarith [(abs_le.mp hd).2]
    · rw [Int.le_floor]
      push_cast
      linarith [(abs_le.mp hd).1]
  have hcardS : (S.card : ℝ) ≤ 2 * R + 1 := by
    have h1 : S.card ≤ (Finset.Icc ⌈ξ - R⌉ ⌊ξ + R⌋).card := Finset.card_filter_le _ _
    rw [Int.card_Icc] at h1
    have h2 : ((⌊ξ + R⌋ + 1 - ⌈ξ - R⌉).toNat : ℝ) ≤ 2 * R + 1 := by
      rcases le_or_gt 0 (⌊ξ + R⌋ + 1 - ⌈ξ - R⌉) with h | h
      · have e : (((⌊ξ + R⌋ + 1 - ⌈ξ - R⌉).toNat : ℤ) : ℝ) = ((⌊ξ + R⌋ + 1 - ⌈ξ - R⌉ : ℤ) : ℝ) := by
          rw [Int.toNat_of_nonneg h]
        have e2 : (((⌊ξ + R⌋ + 1 - ⌈ξ - R⌉).toNat : ℤ) : ℝ) =
            (((⌊ξ + R⌋ + 1 - ⌈ξ - R⌉).toNat : ℕ) : ℝ) := by norm_cast
        rw [← e2, e]
        push_cast
        linarith [Int.floor_le (ξ + R), Int.le_ceil (ξ - R)]
      · rw [Int.toNat_of_nonpos h.le]
        push_cast
        linarith
    calc (S.card : ℝ) ≤ ((⌊ξ + R⌋ + 1 - ⌈ξ - R⌉).toNat : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * R + 1 := h2
  have hfib : ∀ t ∈ S, ((intDivisors t).card : ℝ) ≤ 2 * C * (|ξ| + R) ^ ε := by
    intro t ht
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at ht
    have h1 := hC t.natAbs
    have habs : ((t.natAbs : ℕ) : ℝ) ≤ |ξ| + R := by
      have e : ((t.natAbs : ℕ) : ℝ) = |(t : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [e]
      have ha := Int.ceil_le.mp ht.1.1
      have hb := Int.le_floor.mp ht.1.2
      rw [abs_le]
      constructor
      · linarith [neg_abs_le ξ]
      · linarith [le_abs_self ξ]
    have h2 : ((t.natAbs : ℕ) : ℝ) ^ ε ≤ (|ξ| + R) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) habs hε.le
    calc ((intDivisors t).card : ℝ) ≤ 2 * t.natAbs.divisors.card := card_intDivisors_le t
      _ ≤ 2 * (C * ((t.natAbs : ℕ) : ℝ) ^ ε) := by linarith
      _ ≤ 2 * C * (|ξ| + R) ^ ε := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc (s.card : ℝ) ≤ ((S.biUnion intDivisors).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ t ∈ S, ((intDivisors t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ t ∈ S, 2 * C * (|ξ| + R) ^ ε := Finset.sum_le_sum hfib
    _ = S.card * (2 * C * (|ξ| + R) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * R + 1) * (2 * C * (|ξ| + R) ^ ε) :=
        mul_le_mul_of_nonneg_right hcardS (by positivity)

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
