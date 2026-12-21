/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Prescribing the spaced coefficients of an `n`-th power

Let `K` be a field of characteristic `p` and `n ≥ 1`, where either `p = 0` or `n = p ^ s * n'` with
`n' < p`. For any `a₀, …, aₘ ∈ K` there is a finite extension `L / K` and a polynomial `f` over `L`
whose `n`-th power has coefficient `a_j` in degree `j * n` for every `j ≤ m`. Over an algebraically
closed field the coefficients are matched one degree at a time by Hensel-style perturbations
`f + c X ^ d` (using that `n'` is invertible), the `p ^ s` part is absorbed by Frobenius, and the
finitely many coefficients of the resulting polynomial generate a finite extension of `K`.
-/

@[expose] public section

open Polynomial

universe u

namespace Polynomial

private lemma power_add_remainder {R : Type*} [CommRing R] (x y : R) (q : ℕ) :
    ∃ r : R, (x + y) ^ (q + 1) =
      x ^ (q + 1) + ((q + 1 : ℕ) : R) * x ^ q * y + y ^ 2 * r := by
  induction q with
  | zero =>
      refine ⟨0, ?_⟩
      simp
  | succ q ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨x * r + ((q + 1 : ℕ) : R) * x ^ q + y * r, ?_⟩
      calc
        (x + y) ^ (q + 1 + 1) = (x + y) ^ (q + 1) * (x + y) := pow_succ _ _
        _ = x ^ (q + 1 + 1) + ((q + 1 + 1 : ℕ) : R) * x ^ (q + 1) * y +
            y ^ 2 * (x * r + ((q + 1 : ℕ) : R) * x ^ q + y * r) := by
          rw [hr]
          simp only [pow_succ, Nat.cast_add, Nat.cast_one]
          ring

private lemma polynomial_pow_perturb_low {R : Type*} [CommRing R]
    (f : R[X]) (c : R) (d n j : ℕ) (hj : j < d) :
    ((f + C c * X ^ d) ^ n).coeff j = (f ^ n).coeff j := by
  have h₁ : (X : R[X]) ^ d ∣ (f + C c * X ^ d) - f := by
    refine ⟨C c, ?_⟩
    rw [add_sub_cancel_left, mul_comm]
  have h₂ := h₁.trans (sub_dvd_pow_sub_pow (f + C c * X ^ d) f n)
  have h₃ := Polynomial.X_pow_dvd_iff.mp h₂ j hj
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using h₃)

private lemma polynomial_pow_perturb_at {R : Type*} [CommRing R]
    (f : R[X]) (c : R) (d q : ℕ) (hd : 0 < d) :
    ((f + C c * X ^ d) ^ (q + 1)).coeff d =
      (f ^ (q + 1)).coeff d + ((q + 1 : ℕ) : R) * f.coeff 0 ^ q * c := by
  obtain ⟨r, hr⟩ := power_add_remainder f (C c * X ^ d) q
  rw [hr, coeff_add, coeff_add]
  have hlin : ((((q + 1 : ℕ) : R[X]) * f ^ q) * (C c * X ^ d)).coeff d =
      ((q + 1 : ℕ) : R) * f.coeff 0 ^ q * c := by
    rw [← mul_assoc]
    have hshift := coeff_mul_X_pow (((q + 1 : ℕ) : R[X]) * f ^ q * C c) d 0
    rw [zero_add] at hshift
    rw [hshift]
    have hpow : (f ^ q).coeff 0 = f.coeff 0 ^ q :=
      (Polynomial.constantCoeff (R := R)).map_pow f q
    simp only [mul_coeff_zero, hpow, coeff_C_zero, natCast_coeff_zero]
  have hrem : ((C c * X ^ d) ^ 2 * r).coeff d = 0 := by
    have hdiv : (X : R[X]) ^ (d * 2) ∣ (C c * X ^ d) ^ 2 * r := by
      refine ⟨C c ^ 2 * r, ?_⟩
      rw [mul_pow, ← pow_mul]
      ring
    exact Polynomial.X_pow_dvd_iff.mp hdiv d (by omega)
  rw [hlin, hrem, add_zero]

private lemma exists_truncated_power_root {E : Type*} [Field E] [IsAlgClosed E]
    (q : ℕ) (hq : ((q + 1 : ℕ) : E) ≠ 0) (a : ℕ → E) (ha : a 0 ≠ 0)
    (m : ℕ) : ∃ f : E[X], ∀ j ≤ m, (f ^ (q + 1)).coeff j = a j := by
  induction m with
  | zero =>
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a 0) (Nat.succ_pos q)
      refine ⟨C c, ?_⟩
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      have hpow : (C c ^ (q + 1)).coeff 0 = (C c).coeff 0 ^ (q + 1) :=
        (Polynomial.constantCoeff (R := E)).map_pow (C c) (q + 1)
      simpa only [hpow, coeff_C_zero] using hc
  | succ m ih =>
      obtain ⟨f, hf⟩ := ih
      have hf0 : f.coeff 0 ≠ 0 := by
        intro hzero
        have h := hf 0 (Nat.zero_le m)
        have hpow : (f ^ (q + 1)).coeff 0 = f.coeff 0 ^ (q + 1) :=
          (Polynomial.constantCoeff (R := E)).map_pow f (q + 1)
        rw [hpow, hzero, zero_pow (Nat.succ_ne_zero q)] at h
        exact ha h.symm
      have hden : ((q + 1 : ℕ) : E) * f.coeff 0 ^ q ≠ 0 :=
        mul_ne_zero hq (pow_ne_zero _ hf0)
      let c : E := (a (m + 1) - (f ^ (q + 1)).coeff (m + 1)) /
        (((q + 1 : ℕ) : E) * f.coeff 0 ^ q)
      refine ⟨f + C c * X ^ (m + 1), ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
      · rw [polynomial_pow_perturb_at f c (m + 1) q (Nat.succ_pos m)]
        rw [show ((q + 1 : ℕ) : E) * f.coeff 0 ^ q * c =
            a (m + 1) - (f ^ (q + 1)).coeff (m + 1) from
          mul_div_cancel₀ _ hden]
        exact add_sub_cancel _ _
      · rw [polynomial_pow_perturb_low f c (m + 1) (q + 1) j hjlt]
        exact hf j (Nat.le_of_lt_succ hjlt)

private lemma exists_multiple_coeffs_of_cast_ne_zero {E : Type*} [Field E] [IsAlgClosed E]
    (n : ℕ) (hn : 0 < n) (hnE : (n : E) ≠ 0) (m : ℕ) (a : ℕ → E) :
    ∃ f : E[X], ∀ j ≤ m, (f ^ n).coeff (j * n) = a j := by
  induction m generalizing a with
  | zero =>
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a 0) hn
      refine ⟨C c, ?_⟩
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      have hpow : (C c ^ n).coeff 0 = (C c).coeff 0 ^ n :=
        (Polynomial.constantCoeff (R := E)).map_pow (C c) n
      simpa only [zero_mul, hpow, coeff_C_zero] using hc
  | succ m ih =>
      by_cases ha : a 0 = 0
      · obtain ⟨g, hg⟩ := ih (fun j => a (j + 1))
        refine ⟨X * g, ?_⟩
        intro j hj
        have hpow : ((X * g) ^ n).coeff 0 = (X * g).coeff 0 ^ n :=
          (Polynomial.constantCoeff (R := E)).map_pow (X * g) n
        cases j with
        | zero => simp [hpow, ha, hn.ne']
        | succ j =>
            rw [mul_pow, Nat.succ_mul, coeff_X_pow_mul]
            exact hg j (Nat.le_of_succ_le_succ hj)
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        obtain ⟨g, hg⟩ := exists_truncated_power_root q hnE a ha (m + 1)
        refine ⟨Polynomial.expand E (q + 1) g, ?_⟩
        intro j hj
        rw [← map_pow, coeff_expand_mul (Nat.succ_pos q)]
        exact hg j hj

private lemma exists_multiple_coeffs_over_closed_field
    {E : Type*} [Field E] [IsAlgClosed E] (m n p : ℕ) [CharP E p]
    (hn : 0 < n)
    (hchar : p = 0 ∨ ∃ s n' : ℕ, n = p ^ s * n' ∧ n' < p)
    (a : ℕ → E) :
    ∃ f : E[X], ∀ j ≤ m, (f ^ n).coeff (j * n) = a j := by
  classical
  rcases hchar with rfl | ⟨s, t, hnt, htp⟩
  · have hnE : (n : E) ≠ 0 := by
      intro hzero
      have hn0 := (CharP.cast_eq_zero_iff E 0 n).mp hzero
      exact hn.ne' (zero_dvd_iff.mp hn0)
    exact exists_multiple_coeffs_of_cast_ne_zero n hn hnE m a
  · have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le t) htp
    have ht : 0 < t := by
      by_contra ht
      have ht0 : t = 0 := Nat.eq_zero_of_not_pos ht
      rw [ht0, mul_zero] at hnt
      exact hn.ne' hnt
    have htE : (t : E) ≠ 0 := by
      intro hzero
      have hdvd := (CharP.cast_eq_zero_iff E p t).mp hzero
      exact htp.not_ge (Nat.le_of_dvd ht hdvd)
    have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero E hp.ne'⟩
    have hb : ∀ j : ℕ, ∃ b : E, b ^ (p ^ s) = a j :=
      fun j => IsAlgClosed.exists_pow_nat_eq (a j) (pow_pos hp s)
    choose b hb using hb
    obtain ⟨f, hf⟩ := exists_multiple_coeffs_of_cast_ne_zero t ht htE m b
    refine ⟨f, ?_⟩
    intro j hj
    have hexp : n = t * p ^ s := hnt.trans (Nat.mul_comm _ _)
    rw [hexp, pow_mul, ← Nat.mul_assoc]
    rw [← Polynomial.map_iterateFrobenius_expand p (f ^ t) s,
      coeff_map, coeff_expand_mul (pow_pos hp s), iterateFrobenius_def, hf j hj, hb j]

private lemma polynomial_descends_to_finite_extension
    (K : Type u) [Field K] (E : Type u) [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (f : E[X]) :
    ∃ L : IntermediateField K E, FiniteDimensional K L ∧
      ∃ g : L[X], g.map (algebraMap L E) = f := by
  classical
  let L : IntermediateField K E := IntermediateField.adjoin K (Set.range f.coeff)
  have : Finite (Set.range f.coeff) := by
    have hsub : Set.range f.coeff ⊆ insert 0 (f.coeff '' f.support) := by
      rintro y ⟨n, rfl⟩
      by_cases hn : n ∈ f.support
      · exact Or.inr ⟨n, hn, rfl⟩
      · exact Or.inl (Polynomial.notMem_support_iff.mp hn)
    exact Set.Finite.to_subtype (((f.support.finite_toSet.image f.coeff).insert 0).subset hsub)
  have hfinite : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  refine ⟨L, hfinite, (Polynomial.mem_lifts f).mp ?_⟩
  apply (Polynomial.lifts_iff_coeff_lifts f).mpr
  intro j
  refine ⟨⟨f.coeff j, ?_⟩, rfl⟩
  exact IntermediateField.subset_adjoin K (Set.range f.coeff) ⟨j, rfl⟩

/-- Let `K` have characteristic `p` and let `n ≥ 1` with `p = 0` or `n = p ^ s * n'`, `n' < p`.
For any prescribed values `a j`, `j ≤ m`, some polynomial over a finite algebraic extension of `K`
has `n`-th power with coefficient `a j` in degree `j * n`. -/
theorem exists_finiteDimensional_coeff_pow_mul_eq
    (K : Type u) [Field K] (m n p : ℕ) [CharP K p]
    (hn : 1 ≤ n)
    (hchar : p = 0 ∨ ∃ s n' : ℕ, n = p ^ s * n' ∧ n' < p)
    (a : Fin (m + 1) → K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      FiniteDimensional K L ∧ Algebra.IsAlgebraic K L ∧ ∃ f : L[X],
        ∀ j : Fin (m + 1), (f ^ n).coeff (j.val * n) = algebraMap K L (a j) := by
  classical
  let E := AlgebraicClosure K
  let b : ℕ → E := fun j =>
    if hj : j < m + 1 then algebraMap K E (a ⟨j, hj⟩) else 0
  obtain ⟨f, hf⟩ := exists_multiple_coeffs_over_closed_field m n p
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hchar b
  obtain ⟨L, hL, g, hg⟩ := polynomial_descends_to_finite_extension K E f
  have : FiniteDimensional K L := hL
  refine ⟨L, inferInstance, inferInstance, hL, Algebra.IsAlgebraic.of_finite K L, g, ?_⟩
  intro j
  apply (algebraMap L E).injective
  calc
    algebraMap L E ((g ^ n).coeff (j.val * n)) =
        (f ^ n).coeff (j.val * n) := by
      rw [← coeff_map, Polynomial.map_pow, hg]
    _ = b j.val := hf j.val (Nat.le_of_lt_succ j.isLt)
    _ = algebraMap L E (algebraMap K L (a j)) := by
      simp only [b, j.isLt, ↓reduceDIte, IsScalarTower.algebraMap_apply K L E]

end Polynomial
