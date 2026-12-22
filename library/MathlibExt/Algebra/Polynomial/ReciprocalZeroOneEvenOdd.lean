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

/-- The three coefficient ranges of a square-substitution decomposition with an odd shift.
Adapted from `coeff_evenOdd_sum`, `coeff_evenOdd_sum_even`, `coeff_evenOdd_sum_below`, and
`coeff_evenOdd_sum_odd` in `MathlibExt/Algebra/Polynomial/ReciprocalEvenOddDecomposition.lean`. -/
private theorem evenOdd_coefficients {f a b : ℤ[X]} {l : ℕ} (hl : Odd l)
    (heq : f = a.comp (X ^ 2) + X ^ l * b.comp (X ^ 2)) :
    (∀ i : ℕ, f.coeff (2 * i) = a.coeff i) ∧
      (∀ n : ℕ, Odd n → n < l → f.coeff n = 0) ∧
      (∀ i : ℕ, f.coeff (l + 2 * i) = b.coeff i) := by
  have hc (n : ℕ) : f.coeff n = (if 2 ∣ n then a.coeff (n / 2) else 0) +
      (if l ≤ n then (if 2 ∣ n - l then b.coeff ((n - l) / 2) else 0) else 0) := by
    rw [heq, coeff_add, coeff_X_pow_mul', ← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow,
      coeff_expand two_pos, coeff_expand two_pos]
  obtain ⟨t, ht⟩ := hl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hc, ite_eq_left (dvd_mul_right 2 i), Nat.mul_div_cancel_left _ two_pos]
    by_cases hi : l ≤ 2 * i
    · rw [ite_eq_left hi, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hi, add_zero]
  · rintro n ⟨j, hj⟩ hnl
    rw [hc, ite_eq_right (by omega), ite_eq_right (not_le.mpr hnl), add_zero]
  · intro i
    rw [hc, ite_eq_right (by omega), ite_eq_left (by omega),
      show l + 2 * i - l = 2 * i by omega, ite_eq_left (dvd_mul_right 2 i),
      Nat.mul_div_cancel_left _ two_pos, zero_add]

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
  have hrat : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mp hirr
  have hnsq := not_exists_comp_sq h01 hirr hf0
    (hmonic.natDegree_pos_of_not_isUnit hirr.not_isUnit) hred
  obtain ⟨fe, ⟨fo, ⟨l, hp, -⟩, -⟩, -⟩ :=
    existsUnique_evenOdd_reciprocal f m hrat hrec hdeg hnsq
  obtain ⟨herec, horec, hl, hlpos, hedeg, hodeg, hdecomp, hconst⟩ := hp
  obtain ⟨hfe, hbelow, hfo⟩ := evenOdd_coefficients hl hdecomp
  let P (a b : ℤ[X]) (j : ℕ) : Prop :=
    IsZeroOnePoly a ∧ IsZeroOnePoly b ∧
      IsReciprocalPoly a ∧ IsReciprocalPoly b ∧ Odd j ∧ 0 < j ∧
      a.natDegree = m ∧ b.natDegree = m - j ∧
      f = a.comp (X ^ 2) + X ^ j * b.comp (X ^ 2) ∧ a.eval 0 * b.eval 0 ≠ 0
  have hP : P fe fo l := by
    refine ⟨?_, ?_, herec, horec, hl, hlpos, hedeg, hodeg, hdecomp, hconst⟩
    · intro i
      simpa only [hfe i] using h01 (2 * i)
    · intro i
      simpa only [hfo i] using h01 (l + 2 * i)
  have hshift {a b : ℤ[X]} {j : ℕ} (hc : ∀ i : ℕ, f.coeff (j + 2 * i) = b.coeff i)
      (hnz : a.eval 0 * b.eval 0 ≠ 0) : f.coeff j ≠ 0 := by
    have h := hc 0
    rw [mul_zero, add_zero, coeff_zero_eq_eval_zero] at h
    intro hz
    exact hnz (by rw [← h, hz, mul_zero])
  -- Every valid triple must use the same least supported odd exponent.
  have hunique (a b : ℤ[X]) (j : ℕ) (hp : P a b j) : a = fe ∧ b = fo ∧ j = l := by
    obtain ⟨-, -, -, -, hj, -, -, -, heq, hjconst⟩ := hp
    obtain ⟨ha, hjbelow, hb⟩ := evenOdd_coefficients hj heq
    have hjl : j = l := le_antisymm
      (le_of_not_gt fun hlt => hshift hfo hconst (hjbelow l hl hlt))
      (le_of_not_gt fun hlt => hshift hb hjconst (hbelow j hj hlt))
    refine ⟨?_, ?_, hjl⟩
    · ext i
      exact (ha i).symm.trans (hfe i)
    · subst j
      ext i
      exact (hb i).symm.trans (hfo i)
  change ∃! a, ∃! b, ∃! j, P a b j
  refine ⟨fe, ⟨fo, ⟨l, hP, fun j hj => (hunique fe fo j hj).2.2⟩, ?_⟩, ?_⟩
  · rintro b ⟨j, hj, -⟩
    exact (hunique fe b j hj).2.1
  · rintro a ⟨b, ⟨j, hj, -⟩, -⟩
    exact (hunique a b j hj).1

end MathlibExt.Algebra.PalindromicZeroOneWanted
