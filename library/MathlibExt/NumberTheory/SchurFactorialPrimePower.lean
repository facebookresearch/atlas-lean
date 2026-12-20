/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.Polynomial.DumasIrreducibilityCriterion
import Mathlib.Tactic

/-!
# A prime - power - degree case of Schur's factorial polynomial theorem

## References

* M. Filaseta, [*The Theory of Irreducible Polynomials*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FDescription.pdf),
  MATH 788F, Fall 2009 course description, item 4.
-/

open Finset

namespace Polynomial

private theorem factorial_endpoint {p e n : ℕ} (hp : p.Prime) (hn : n = p ^ e) :
    (p - 1) * multiplicity p n.factorial + 1 = n := by
  have h := hp.sub_one_mul_multiplicity_factorial (n := n)
  have hd : p.digits n = List.replicate e 0 ++ [1] := by
    simpa [Nat.digits_of_lt p 1 (by decide) hp.one_lt, hn] using
      Nat.digits_base_pow_mul (b := p) (k := e) hp.one_lt (show 0 < 1 by decide)
  rw [hd, List.sum_append, List.sum_replicate] at h
  have hnpos : 0 < n := hn ▸ pow_pos hp.pos e
  simp only [nsmul_zero, List.sum_cons, List.sum_nil, add_zero, zero_add] at h
  omega

-- Legendre's strict interior inequality puts every coefficient on or above the endpoint edge.
private theorem slope {p n i : ℕ} [Fact p.Prime] (hi : i ≤ n) (hn :
    (p - 1) * multiplicity p n.factorial + 1 = n) :
    n * multiplicity p i.factorial ≤ i * multiplicity p n.factorial := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  have hw := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hpos.ne'
  have hp := (Fact.out : p.Prime).one_lt
  have h : (p - 1) * (n * multiplicity p i.factorial) ≤
      (p - 1) * (i * multiplicity p n.factorial) := by
    have H := Nat.mul_le_mul_left n (show (p - 1) * multiplicity p i.factorial + 1 ≤ i by omega)
    nlinarith only [H, congrArg (fun t : ℕ ↦ i * t) hn, hi]
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- **Schur factorial polynomials in prime-power degree.** Let $n=p^e$ with $p$ prime and
$e\ge1$. For any integral coefficients with $a_n=1$ and $a_0=\pm1$, the rational polynomial
$\sum_{i=0}^n (a_i/i!)X^i$ is irreducible. In particular this includes the truncated exponential
when all coefficients $a_i$ equal $1$.

Source: M. Filaseta, [*The Theory of Irreducible
Polynomials*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FDescription.pdf),
Fall 2009 course description, item 4. The source states the family without proof for arbitrary
positive degree; the prime-power-degree case is proved here. -/
public theorem schur_factorial_irreducible_prime_power {p e n : ℕ} (hp : p.Prime) (he : 0 < e)
    (hn : n = p ^ e) (a : ℕ → ℤ) (ha₀ : a 0 = 1 ∨ a 0 = -1) (haₙ : a n = 1) :
    Irreducible (∑ i ∈ range (n + 1), monomial i ((a i : ℚ) / i.factorial)) := by
  let : Fact p.Prime := ⟨hp⟩
  let b (i : ℕ) : ℤ := a i * ((n.factorial / i.factorial : ℕ) : ℤ)
  let g : ℤ[X] := ∑ i ∈ range (n + 1), monomial i (b i)
  have hc (i : ℕ) : g.coeff i = if i ≤ n then b i else 0 := by
    simp only [g, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  have hcoeff (i : ℕ) (hi : i ≤ n) : g.coeff i = b i := by simp [hc, hi]
  have hl : g.coeff n = 1 := by
    rw [hcoeff n le_rfl]; dsimp only [b]; rw [haₙ, Nat.div_self n.factorial_pos]; simp
  have hdeg : g.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by simp [hc, hi.not_ge]) (by rw [hl]; decide)
  have hc₀ : g.coeff 0 = a 0 * (n.factorial : ℤ) := by simp [hcoeff, b]
  have hstart : g.coeff 0 ≠ 0 := by
    rw [hc₀]; rcases ha₀ with h | h <;> simp [h, Nat.factorial_ne_zero]
  let V := multiplicity p n.factorial
  have hV : (p - 1) * V + 1 = n := factorial_endpoint hp hn
  have v₀ : padicValRat p ((g.coeff 0 : ℤ) : ℚ) = V := by
    rcases ha₀ with h|h <;> simp [hc₀, h, V, padicValRat.of_nat]
  have vₙ : padicValRat p ((g.coeff g.natDegree : ℤ) : ℚ) = 0 := by simp [hdeg, hl]
  have hnp : 0 < n := hn ▸ zero_lt_one.trans (one_lt_pow₀ hp.one_lt he.ne')
  have hscale (i : ℕ) (hi : i ≤ n) :
      ((g.coeff i : ℤ) : ℚ) = (a i : ℚ) * (n.factorial : ℚ) / (i.factorial:ℚ) := by
    rw [hcoeff i hi]; dsimp only [b]; rw [Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hi) (by positivity)]; ring
  have irr : Irreducible (g.map (Int.castRingHom ℚ)) := by
    apply MetaMathlibExt.irreducible_of_dumas_padic_criterion p hp g (hdeg ▸ hnp) hstart
      (hdeg ▸ (hl ▸ one_ne_zero))
    · intro k hk hkdiv H; rw [v₀, vₙ, sub_zero] at H
      have H' : k ∣ V := Int.natCast_dvd_natCast.mp H
      rw [hdeg] at hkdiv
      have hdvd : k ∣ (p - 1) * V := H'.trans (dvd_mul_left _ _)
      have H₁ : k ∣ 1 := (Nat.dvd_add_right hdvd).mp (hV ▸ hkdiv)
      exact (not_le_of_gt hk) (Nat.le_of_dvd (by decide) H₁)
    · intro i hi hne; rw [hdeg] at hi
      rw [v₀, vₙ, hdeg, mul_zero, add_zero, Nat.cast_sub hi]
      have hgq : ((g.coeff i : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hne
      have ha : (a i : ℚ) ≠ 0 := by intro hz; rw [hscale i hi, hz] at hgq; simp at hgq
      have hnq : (n.factorial : ℚ) ≠ 0 := by positivity
      have hiq : (i.factorial : ℚ) ≠ 0 := by positivity
      rw [hscale i hi, padicValRat.div (mul_ne_zero ha hnq) hiq, padicValRat.mul ha hnq,
        padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_int]
      have hw : (n : ℤ) * multiplicity p i.factorial ≤ (i : ℤ) * V := by exact_mod_cast slope hi hV
      nlinarith only [hw, mul_nonneg (Int.natCast_nonneg n)
        (Int.natCast_nonneg (padicValInt p (a i)))]
  have ident : (∑ i ∈ range (n + 1), monomial i ((a i : ℚ) / i.factorial)) =
      C ((n.factorial : ℚ)⁻¹) * g.map (Int.castRingHom ℚ) := by
    ext i; rw [finsetSum_coeff, coeff_C_mul, coeff_map]
    simp only [coeff_monomial_apply, sum_ite_eq',
      mem_range, Nat.lt_succ_iff, Int.coe_castRingHom]
    split_ifs with hi
    · rw [hscale i hi]; field_simp
    · simp [hc, hi]
  rw [ident]
  exact irreducible_mul_iff.mpr (Or.inr ⟨irr, (isUnit_iff_ne_zero.mpr (by positivity)).map C⟩)

end Polynomial
