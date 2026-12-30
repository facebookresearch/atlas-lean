/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.DeepPowerSumCongruences.ElemSymmOfPowerSum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Deep power-sum congruences from elementary symmetric congruences

Let $I$ be a divided-power ideal in a torsion-free $\mathbb{Z}_{(p)}$-algebra and let $N \ge 1$.
If the first $N$ elementary symmetric functions of two monic polynomials agree modulo $I$,
then their $N$th power sums agree modulo $N I$.
-/

namespace MetaMathlibExt

section

open PowerSeries

variable {A : Type*} [CommRing A]

private noncomputable def negLogDeriv (F : A⟦X⟧) : A⟦X⟧ :=
  invOfUnit F 1 * (-derivative F)

private lemma mul_negLogDeriv {F : A⟦X⟧} (hF : constantCoeff F = 1) :
    F * negLogDeriv F = -derivative F := by
  rw [negLogDeriv, ← mul_assoc, mul_invOfUnit _ _ hF, one_mul]

private lemma negLogDeriv_mul {F G : A⟦X⟧} (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) : negLogDeriv (F * G) = negLogDeriv F + negLogDeriv G := by
  have heq : F * G * (negLogDeriv F + negLogDeriv G) = -derivative (F * G) := by
    rw [mul_add, mul_right_comm F, mul_negLogDeriv hF, mul_assoc, mul_negLogDeriv hG,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [negLogDeriv, ← heq, ← mul_assoc, invOfUnit_mul _ _ (by simp [hF, hG]), one_mul]

-- Newton's recurrence only needs the coefficients through degree n + 1.
private lemma coeff_negLogDeriv_eq_powerSum {P : Polynomial A} (hP : P.Monic)
    {F : A⟦X⟧} (n : ℕ) (h : ∀ i ≤ n + 1, coeff i F = (-1) ^ i * polyElemSymm P i) :
    coeff n (negLogDeriv F) = polyPowerSum P (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hF : constantCoeff F = 1 := by
      simpa [polyElemSymm_zero hP] using h 0 (by omega)
    have he := congrArg (coeff n) (mul_negLogDeriv hF)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      ← Fin.sum_univ_eq_sum_range, coeff_zero_eq_constantCoeff, hF, one_mul, Nat.sub_zero,
      map_neg, coeff_derivative, h _ le_rfl, pow_succ] at he
    rw [polyPowerSum_succ, eq_sub_iff_add_eq.mpr (add_comm _ _ |>.trans he), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · rw [Nat.cast_succ]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [h _ (by omega), pow_succ, ih (n - (i + 1)) (by omega) (fun j hj => h j (by omega)),
        show n - (i.val + 1) + 1 = n - i.val by omega]
      ring

private lemma coeff_mul_factor (F : A⟦X⟧) (a : A) (k n : ℕ) :
    coeff n (F * (1 - C a * X ^ k)) =
      coeff n F - if k ≤ n then coeff (n - k) F * a else 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow', coeff_mul_C]

-- The only possible nonzero terms for a single factor occur at degrees k*m - 1.
private lemma coeff_negLogDeriv_factor (a : A) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    coeff n (negLogDeriv (1 - C a * X ^ k)) = 0 ∨
      ∃ m : ℕ, n + 1 = k * m ∧ coeff n (negLogDeriv (1 - C a * X ^ k)) = k * a ^ m := by
  let F : A⟦X⟧ := 1 - C a * X ^ k
  have hF : constantCoeff F = 1 := by simp [F, hk.ne']
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := congrArg (coeff n) (mul_negLogDeriv hF)
    rw [mul_comm, show F = 1 - C a * X ^ k from rfl, coeff_mul_factor, map_sub,
      derivative_one, zero_sub, neg_neg, derivative_C_mul_X_pow, coeff_C_mul_X_pow] at he
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, ite_eq_right (by omega), sub_eq_zero] at he
      rcases ih (n - k) (by omega) with hz | ⟨m, hm, hm'⟩
      · left; rw [he, hz, zero_mul]
      · right
        exact ⟨m + 1, by rw [Nat.mul_succ]; omega, by rw [he, hm', pow_succ, mul_assoc]⟩
    · rw [ite_eq_right hkn, sub_zero] at he
      by_cases hnk : n = k - 1
      · right
        exact ⟨1, by omega, by rw [he, ite_eq_left hnk, pow_one, mul_comm]⟩
      · left; rw [he, ite_eq_right hnk]

-- Correct one coefficient at a time, tracking the total change in degree n of -F'/F.
private lemma exists_series_matching {I : Ideal A}
    (hpow : ∀ a ∈ I, ∀ m : ℕ, 0 < m → ∃ c ∈ I, a ^ m = (m : A) * c)
    {G : A⟦X⟧} (hG : constantCoeff G = 1) {f : ℕ → A} (hf : f 0 = 1) (n : ℕ)
    (h : ∀ i ≤ n + 1, coeff i G - f i ∈ I) (k : ℕ) (hk : k ≤ n + 1) :
    ∃ F : A⟦X⟧, (∀ i ≤ k, coeff i F = f i) ∧ (∀ i ≤ n + 1, coeff i F - f i ∈ I) ∧
      ∃ c ∈ I, coeff n (negLogDeriv F) - coeff n (negLogDeriv G) = ((n + 1 : ℕ) : A) * c := by
  induction k with
  | zero => exact ⟨G, by simp [hG, hf], h, 0, I.zero_mem, by simp⟩
  | succ k ih =>
    obtain ⟨F, hmatch, hcongr, c, hc, he⟩ := ih (by omega)
    have hF : constantCoeff F = 1 := by simpa [hf] using hmatch 0 (by omega)
    let a := coeff (k + 1) F - f (k + 1)
    have ha : a ∈ I := hcongr _ hk
    refine ⟨F * (1 - C a * X ^ (k + 1)), ?_, ?_, ?_⟩
    · intro i hi
      rw [coeff_mul_factor]
      rcases hi.eq_or_lt with rfl | hi
      · simp [hF, a]
      · rw [ite_eq_right hi.not_ge, sub_zero, hmatch i (by omega)]
    · intro i hi
      rw [coeff_mul_factor, sub_right_comm]
      refine I.sub_mem (hcongr i hi) ?_
      split
      · exact I.mul_mem_left _ ha
      · exact I.zero_mem
    · rw [negLogDeriv_mul hF (by simp), map_add, add_sub_right_comm, he]
      rcases coeff_negLogDeriv_factor a (Nat.succ_pos k) n with hz | ⟨m, hm, hm'⟩
      · exact ⟨c, hc, by rw [hz, add_zero]⟩
      · have hpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
        obtain ⟨d, hd, hd'⟩ := hpow a ha m hpos
        exact ⟨c + d, I.add_mem hc hd, by rw [hm', hd', hm, Nat.cast_mul, mul_add, ← mul_assoc]⟩

end

open scoped Polynomial
open PowerSeries

/-- **Congruent elementary symmetric functions give deep power-sum congruences.** Let $p$ be a
prime and let $A$ be a commutative ring without additive torsion in which every natural number
not divisible by $p$ is a unit (a torsion-free $\mathbb{Z}_{(p)}$-algebra). Let
$\mathfrak{a}$ be a divided-power ideal of $A$, let $P, Q \in A[X]$ be monic and let $N \ge 1$;
write $e_n$ and $p_n$ for the elementary symmetric functions and power sums of a polynomial.
If $e_n(P) - e_n(Q) \in \mathfrak{a}$ for every $n$ with $1 \le n \le N$, then there is
$c \in \mathfrak{a}$ with $p_N(P) - p_N(Q) = N c$, that is,
$p_N(P) \equiv p_N(Q) \pmod{N \mathfrak{a}}$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 12 (`integers-2024-A46-prop-12`). -/
public theorem polyPowerSum_sub_mem_of_polyElemSymm_sub_mem {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [IsAddTorsionFree A] (hA : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : A))
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I) :
    ∃ c ∈ I, polyPowerSum P N - polyPowerSum Q N = (N : A) * c := by
  suffices ∃! c, c ∈ I ∧ polyPowerSum P N - polyPowerSum Q N = (N : A) * c from this.exists
  obtain _ | n := N
  · omega
  have hpow (a : A) (ha : a ∈ I) (m : ℕ) (hm : 0 < m) : ∃ c ∈ I, a ^ m = (m : A) * c := by
    simpa [zero_pow hm.ne'] using
      hI.exists_pow_sub_pow_eq_mul (show a - 0 ∈ I by simpa using ha) m
  let f (i : ℕ) := (-1) ^ i * polyElemSymm P i
  let G : A⟦X⟧ := mk fun i => (-1) ^ i * polyElemSymm Q i
  have hf : f 0 = 1 := by simp [f, polyElemSymm_zero hP]
  have hG : constantCoeff G = 1 := by simp [G, polyElemSymm_zero hQ]
  have hcongr (i : ℕ) (hi : i ≤ n + 1) : coeff i G - f i ∈ I := by
    by_cases hi0 : i = 0
    · simp [hi0, hf, hG]
    · simp only [G, coeff_mk, f, ← mul_sub]
      exact I.mul_mem_left _ (by simpa only [neg_sub] using I.neg_mem (h i (by omega) hi))
  obtain ⟨F, hmatch, _, c, hc, he⟩ := exists_series_matching hpow hG hf n hcongr (n + 1) le_rfl
  rw [coeff_negLogDeriv_eq_powerSum hP n hmatch,
    coeff_negLogDeriv_eq_powerSum hQ n (fun i _ => coeff_mk _ _)] at he
  refine ⟨c, ⟨hc, he⟩, fun d hd => ?_⟩
  have hmul := hd.2.symm.trans he
  by_cases hcop : Nat.Coprime p (n + 1)
  · have hp : p.Prime := Fact.out
    exact (hA _ (hp.coprime_iff_not_dvd.mp hcop)).mul_left_cancel hmul
  · apply ((show AddCommute d c from add_comm d c).nsmul_right_inj (Nat.succ_ne_zero n)).mp
    simpa only [nsmul_eq_mul] using hmul

end MetaMathlibExt
