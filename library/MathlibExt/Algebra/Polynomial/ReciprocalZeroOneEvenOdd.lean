/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.ReciprocalEvenOddDecomposition
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Even–odd decomposition of reciprocal `0,1`-polynomials

The congruence modulo four excludes a polynomial with only even exponents. The general
reciprocal decomposition then supplies the witnesses; their coefficients give both the
`0,1` property and uniqueness of the triple.
-/

set_option autoImplicit false

@[expose] public section

open Polynomial Finset

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

/-- A reducible square composition of an irreducible `0,1`-polynomial with constant term `1`
requires a nonzero odd coefficient.

The fixed-substitution step is adapted from `exists_comp_neg_X_factor` in
`MathlibExt/Algebra/Polynomial/ZeroOneSquareComposition.lean`. The coefficient comparison
specializes the arguments of `coeff_rel`, `sum_antidiagonal_eq`, and `odd_of_first` in
`MathlibExt/Algebra/Polynomial/ReciprocalZeroOneFirstOddExponent.lean`. -/
private theorem not_exists_comp_sq {f : ℤ[X]} (h01 : IsZeroOnePoly f)
    (hirr : Irreducible f) (hf0 : f.coeff 0 = 1) (hpos : 0 < f.natDegree)
    (hred : ¬ Irreducible (f.comp (X ^ 2))) :
    ¬ ∃ g : ℤ[X], f = g.comp (X ^ 2) := by
  rintro ⟨g, hg⟩
  have hex : ∃ i : ℕ, 0 < i ∧ f.coeff i ≠ 0 := by
    refine ⟨f.natDegree, hpos, ?_⟩
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  let n := Nat.find hex
  have hn0 : 0 < n := (Nat.find_spec hex).1
  have hn : f.coeff n ≠ 0 := (Nat.find_spec hex).2
  have hn1 : f.coeff n = 1 := (h01 n).resolve_left hn
  have hmin (i : ℕ) (hi : 0 < i) (hin : i < n) : f.coeff i = 0 := by
    by_contra hne
    exact (not_le.mpr hin) (Nat.find_min' hex ⟨hi, hne⟩)
  have hdvd : 2 ∣ n := by
    by_contra hndvd
    apply hn
    rw [hg, ← expand_eq_comp_X_pow, coeff_expand two_pos, ite_eq_right hndvd]
  obtain ⟨t, ht⟩ := hdvd
  have hct : f.coeff t = 0 := hmin t (by omega) (by omega)
  have hfixed : f.comp (-X) = f := by
    rw [hg, comp_assoc, pow_comp, X_comp, neg_sq]
  -- Only the two endpoints of the antidiagonal contribute to the square.
  have hmul : (f * f).coeff n = 1 + 1 := by
    have hsub : ({(0, n), (n, 0)} : Finset (ℕ × ℕ)) ⊆ antidiagonal n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_antidiagonal.mpr (zero_add n)
      · exact mem_antidiagonal.mpr (add_zero n)
    rw [coeff_mul, ← Finset.sum_subset hsub]
    · have hne : (0, n) ≠ (n, 0) := fun h => hn0.ne (congrArg Prod.fst h)
      rw [Finset.sum_pair hne]
      change f.coeff 0 * f.coeff n + f.coeff n * f.coeff 0 = 1 + 1
      simp only [hf0, hn1, one_mul]
    · rintro ⟨i, j⟩ hij hout
      have hij' : i + j = n := mem_antidiagonal.mp hij
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hout
      change f.coeff i * f.coeff j = 0
      rw [hmin i (by omega) (by omega), zero_mul]
  have hleft : (f.comp (X ^ 2)).coeff n = 0 := by
    rw [ht, ← expand_eq_comp_X_pow, coeff_expand_mul' two_pos, hct]
  have hmod := map_comp_sq_eq_mul f h01 hirr hf0 hred
  rw [hfixed] at hmod
  have hcoeff := congrArg (fun p : (ZMod 4)[X] => p.coeff n) hmod
  have hbad : (0 : ZMod 4) = 1 + 1 := by
    simpa only [coeff_map, hleft, hmul, map_zero, map_add, map_one] using hcoeff
  exact (by decide : (0 : ZMod 4) ≠ 1 + 1) hbad

/-- **Even–odd decomposition of a reciprocal 0,1-polynomial.** Let $f \in \mathbb{Z}[x]$ be
an irreducible reciprocal $0,1$-polynomial of degree $2m$ such that $f(x^2)$ is not
irreducible. Then there is exactly one $f_e \in \mathbb{Z}[x]$ for which there is exactly
one $f_o \in \mathbb{Z}[x]$ for which there is exactly one natural number $\ell$ such that
$f_e$ and $f_o$ are reciprocal $0,1$-polynomials, $\ell$ is odd and positive,
$\deg f_e = m$, $\deg f_o = \max(m - \ell, 0)$, $f(x) = f_e(x^2) + x^\ell f_o(x^2)$ and
$f_e(0)\,f_o(0) \ne 0$. The even coefficients determine $f_e$; the least odd exponent with
nonzero coefficient determines $\ell$, and the coefficients at $\ell + 2i$ determine $f_o$.

Source: Pradipto Banerjee and Amit Kundu, "On an Irreducibility Question Concerning
Palindromic Non-cyclotomic 0,1-Polynomials", *INTEGERS* 24 (2024), Article A71,
[Lemma 2, PDF p. 7](https://math.colgate.edu/~integers/y71/y71.pdf#page=7).
The paper excludes $f \in \mathbb{Z}[x^2]$ by Theorem 4; here the congruence
`map_comp_sq_eq_mul` is used instead, before applying `existsUnique_evenOdd_reciprocal`
(the formalization of Lemma 1). The coefficient uniqueness and its packaging into nested
unique existence adapt `existsUnique_evenOdd_reciprocal_aux` in
`MathlibExt/Algebra/Polynomial/ReciprocalEvenOddDecomposition.lean`. -/
theorem existsUnique_evenOdd_zeroOne (f : ℤ[X]) (m : ℕ)
    (h01 : IsZeroOnePoly f) (hirr : Irreducible f)
    (hrec : IsReciprocalPoly f) (hdeg : f.natDegree = 2 * m)
    (hred : ¬ Irreducible (f.comp (X ^ 2))) :
    ∃! fe : ℤ[X], ∃! fo : ℤ[X], ∃! l : ℕ,
      IsZeroOnePoly fe ∧ IsZeroOnePoly fo ∧
        IsReciprocalPoly fe ∧ IsReciprocalPoly fo ∧
        Odd l ∧ 0 < l ∧
        fe.natDegree = m ∧ fo.natDegree = m - l ∧
        f = fe.comp (X ^ 2) + X ^ l * fo.comp (X ^ 2) ∧
        fe.eval 0 * fo.eval 0 ≠ 0 := by
  have hmonic : f.Monic :=
    (h01 f.natDegree).resolve_left (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  have hf0 : f.coeff 0 = 1 := by
    rw [← (isReciprocalPoly_iff f).mp hrec, coeff_zero_reverse]
    exact hmonic.leadingCoeff
  have hnsq := not_exists_comp_sq h01 hirr hf0
    (hmonic.natDegree_pos_of_not_isUnit hirr.not_isUnit) hred
  -- Both parts have 0,1 coefficients in every decomposition, so nested uniqueness transfers.
  refine Iff.mp ?_ (existsUnique_evenOdd_reciprocal f m hrec hdeg hnsq)
  refine existsUnique_congr fun a => existsUnique_congr fun b => existsUnique_congr fun j => ?_
  refine ⟨?_, fun hp => hp.2.2⟩
  intro hp
  have ⟨_, _, hj, _, _, _, heq, _⟩ := hp
  refine ⟨?_, ?_, hp⟩
  · intro i
    simpa only [heq, coeff_evenOdd_sum_even a b hj] using h01 (2 * i)
  · intro i
    simpa only [heq, coeff_evenOdd_sum_odd a b hj] using h01 (j + 2 * i)

end MathlibExt.Algebra.PalindromicZeroOneWanted
