/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Aaronson-Ambainis conjecture

This module follows Turturean's proof.

This module proves `Cslib.AaronsonAmbainisWanted.aaronson_ambainis_influence_conjecture`: for
`n ≥ 1` and `d ≥ 1`, every function `p : {±1}ⁿ → [0, 1]` of Fourier degree at most `d` has a
coordinate `i` with `Infᵢ(p) ≥ (Var[p] / d)⁸ / (144 · 32⁴)`.

Its steps are private helpers of this module:
* a permutation construction yielding the coordinate and counting bounds for a Boolean function,
  read off from a lowest monomial of the agreement-matrix determinant over `ℤ[s₁, …, sₙ]`, and
  the determinant inequality;
* the antipodal inequality for fractional certificates (rows) and, by restriction to subcubes, the
  all-pairs inequality, from which the weights are removed by the Cauchy–Schwarz inequality;
* the integral of the all-pairs inequality of the level functions `1_{f > t}` over the level `t`,
  the third-moment inequality at a median, and the bound `Var(f)³ ≤ 36 K⁴ Lⱼ(f)²` for some `j`,
  where every point carries a row of cost at most `K` and `Lⱼ(f) = 𝔼ₓ|f(x) - f(x^{⊕j})|`;
* rows of cost at most `32 d²` for functions with values in `[-1, 1]` and degree at most `d`, from
  Markov's inequality at an endpoint, a composition with Chebyshev polynomials and linear
  programming duality;
* the inequality `Lⱼ(f)² ≤ 4 Infⱼ(f)`.

Lemma, proposition and theorem numbers in the docstrings below refer to Turturean's paper.

## Main results

* `Cslib.AaronsonAmbainisWanted.aaronson_ambainis_influence_conjecture`: the conjecture, with
  `c = 1 / (144 · 32⁴)` and `C = 8`.

## References

The first proof of the Aaronson–Ambainis conjecture, and a Lean formalisation of it released under
the Apache License 2.0 (physical-superintelligence/aaronson-ambainis), are due to David Turturean
(arXiv:2611.09773, 2026). This module follows Turturean's proof. Parts of this file closely match
that formalisation. This file makes no claim of independence or priority.

* Scott Aaronson, Andris Ambainis, "The need for structure in quantum speedups", Theory of
  Computing 10 (2014); arXiv:0911.0996.
* David Turturean, "A proof of the Aaronson-Ambainis conjecture", arXiv:2611.09773 (2026).
* Guy Blanc, William Docter, Caleb Strassle, and Li-Yang Tan, exposition of the proof,
  arXiv:2611.11626 (2026).
-/

@[expose] public section

namespace Cslib.AaronsonAmbainisWanted

open BooleanCube
open scoped BigOperators

section Helpers

variable {n : ℕ}

/-- `x^S`: flip the coordinates in `S`. -/
private def flipSet (x : BoolCube n) (S : Finset (Fin n)) : BoolCube n :=
  fun i => if i ∈ S then !x i else x i

/-- The antipode `-x`. -/
private def antipode (x : BoolCube n) : BoolCube n := fun i => !x i

/-- `Δ(x, y)`: the coordinates where `x` and `y` differ. -/
private def diffSet (x y : BoolCube n) : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i

/-- `ag(x, y)`: the coordinates where `x` and `y` agree. -/
private def agreeSet (x y : BoolCube n) : Finset (Fin n) := Finset.univ.filter fun i => x i = y i

/-- A row (fractional certificate) of the Boolean function `1_O` at `x`. -/
private def IsBoolRow (O : Finset (BoolCube n)) (x : BoolCube n) (lam : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∀ S : Finset (Fin n), (flipSet x S ∈ O ↔ x ∉ O) → 1 ≤ ∑ i ∈ S, lam i

/-- `b_j(1_O)`: the number of `x ∈ O` with `x^j ∉ O`. -/
private def bCount (O : Finset (BoolCube n)) (j : Fin n) : ℕ :=
  (O.filter fun x => flipCoord x j ∉ O).card

/-- A row of a real function `f` at `x`. -/
private def IsRow (f : BoolCube n → ℝ) (x : BoolCube n) (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ S : Finset (Fin n), |f x - f (flipSet x S)| ≤ ∑ i ∈ S, a i

/-- The mean absolute increment `L_j(f) = 𝔼 |f x - f x^j|`. -/
private noncomputable def meanAbsInc (f : BoolCube n → ℝ) (j : Fin n) : ℝ :=
  (∑ x, |f x - f (flipCoord x j)|) / 2 ^ n

/-- The agreement matrix of `O` over `ℤ[s_1, …, s_n]`. -/
private noncomputable def agreeMat (O : Finset (BoolCube n)) :
    Matrix O O (MvPolynomial (Fin n) ℤ) :=
  fun x z => ∏ i ∈ agreeSet x.1 z.1, MvPolynomial.X i

/-- `s^m` is a lowest monomial of `q`. -/
private def IsLowest (q : MvPolynomial (Fin n) ℤ) (m : Fin n →₀ ℕ) : Prop :=
  q.coeff m ≠ 0 ∧ ∀ m', q.coeff m' ≠ 0 → m.degree ≤ m'.degree

/-! Basic facts. -/

@[simp] private theorem flipSet_apply (x : BoolCube n) (S : Finset (Fin n)) (i : Fin n) :
    flipSet x S i = if i ∈ S then !x i else x i := rfl

@[simp] private theorem flipSet_empty (x : BoolCube n) : flipSet x ∅ = x := by
  funext i; simp

private theorem flipSet_flipSet (x : BoolCube n) (S T : Finset (Fin n)) :
    flipSet (flipSet x S) T = flipSet x (symmDiff S T) := by
  funext i
  simp only [flipSet_apply, Finset.mem_symmDiff]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

@[simp] private theorem flipSet_flipSet_self (x : BoolCube n) (S : Finset (Fin n)) :
    flipSet (flipSet x S) S = x := by
  rw [flipSet_flipSet]; simp

private theorem flipSet_singleton (x : BoolCube n) (j : Fin n) : flipSet x {j} = flipCoord x j := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem flipSet_univ (x : BoolCube n) : flipSet x Finset.univ = antipode x := by
  funext i; simp [antipode]

private theorem flipSet_diffSet (x y : BoolCube n) : flipSet x (diffSet x y) = y := by
  funext i
  by_cases h : x i = y i
  · simp [diffSet, h]
  · simp only [flipSet_apply, diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx : x i <;> cases hy : y i <;> simp_all

private theorem diffSet_flipSet (x : BoolCube n) (S : Finset (Fin n)) :
    diffSet x (flipSet x S) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [diffSet, h]

/-- Flipping a fixed set of coordinates is an involution of the cube. -/
private def flipSetEquiv (S : Finset (Fin n)) : BoolCube n ≃ BoolCube n where
  toFun x := flipSet x S
  invFun x := flipSet x S
  left_inv x := flipSet_flipSet_self x S
  right_inv x := flipSet_flipSet_self x S

private theorem sum_flipSet {M : Type*} [AddCommMonoid M] (S : Finset (Fin n))
    (g : BoolCube n → M) : ∑ x, g (flipSet x S) = ∑ x, g x :=
  Fintype.sum_equiv (flipSetEquiv S) _ _ (fun _ => rfl)

/-! ### Lemma 3.3: a factor with constant coefficient `1` keeps the lowest monomials -/

private theorem lm_coeff_mul_eq (u q : MvPolynomial (Fin n) ℤ) (hu : u.coeff 0 = 1)
    (m : Fin n →₀ ℕ) (h : ∀ m', q.coeff m' ≠ 0 → m.degree ≤ m'.degree) :
    (u * q).coeff m = q.coeff m := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, m)]
  · simp [hu]
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = m := Finset.mem_antidiagonal.mp hab
    have ha : a ≠ 0 := by
      rintro rfl
      apply hne
      simp only [zero_add] at hab
      rw [hab]
    have hdeg : b.degree < m.degree := by
      rw [← hab, map_add]
      have : 0 < a.degree := by
        rcases Nat.eq_zero_or_pos a.degree with h0 | h0
        · exact absurd ((Finsupp.degree_eq_zero_iff a).mp h0) ha
        · exact h0
      omega
    have hb : q.coeff b = 0 := by
      by_contra hb
      exact absurd (h b hb) (not_le.mpr hdeg)
    simp [hb]
  · intro h0
    exact absurd (by simp) h0

private theorem lm_exists_isLowest (q : MvPolynomial (Fin n) ℤ) (hq : q ≠ 0) :
    ∃ m, IsLowest q m := by
  have hne : q.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image q.support Finsupp.degree hne
  refine ⟨m, MvPolynomial.mem_support_iff.mp hm, fun m' hm' => hmin m' ?_⟩
  exact MvPolynomial.mem_support_iff.mpr hm'

private theorem isLowest_mul_iff (u q : MvPolynomial (Fin n) ℤ) (hu : u.coeff 0 = 1)
    (m : Fin n →₀ ℕ) : IsLowest (u * q) m ↔ IsLowest q m := by
  constructor
  · rintro ⟨hm, hmin⟩
    have hq : q ≠ 0 := by
      rintro rfl
      simp at hm
    obtain ⟨m0, hm0, hmin0⟩ := lm_exists_isLowest q hq
    have h0 : (u * q).coeff m0 = q.coeff m0 := lm_coeff_mul_eq u q hu m0 hmin0
    have hle : m.degree ≤ m0.degree := hmin m0 (by rw [h0]; exact hm0)
    have hmin' : ∀ m', q.coeff m' ≠ 0 → m.degree ≤ m'.degree :=
      fun m' hm' => hle.trans (hmin0 m' hm')
    refine ⟨?_, hmin'⟩
    rwa [← lm_coeff_mul_eq u q hu m hmin']
  · rintro ⟨hm, hmin⟩
    refine ⟨by rwa [lm_coeff_mul_eq u q hu m hmin], fun m' hm' => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hmin' : ∀ m'', q.coeff m'' ≠ 0 → m'.degree ≤ m''.degree :=
      fun m'' hm'' => hlt.le.trans (hmin m'' hm'')
    rw [lm_coeff_mul_eq u q hu m' hmin'] at hm'
    exact absurd (hmin m' hm') (not_le.mpr hlt)

/-! ### Lemma 3.4: the agreement determinant is not zero -/

private theorem lm_card_agreeSet_lt (x z : BoolCube n) (h : x ≠ z) : (agreeSet x z).card < n := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  have hsub : agreeSet x z ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun he => ?_⟩
    have : i ∈ agreeSet x z := he ▸ Finset.mem_univ i
    simp [agreeSet, hi] at this
  simpa using Finset.card_lt_card hsub

private theorem lm_agreeSet_self (x : BoolCube n) : agreeSet x x = Finset.univ := by
  ext i; simp [agreeSet]

private theorem det_agreeMat_ne_zero (O : Finset (BoolCube n)) : (agreeMat O).det ≠ 0 := by
  classical
  set c : ℝ := 2 ^ n with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  let φ : MvPolynomial (Fin n) ℤ →+* ℝ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun _ => c)
  intro h0
  have hmap := φ.map_det (agreeMat O)
  rw [h0, map_zero] at hmap
  have hentry : ∀ x z : O, φ.mapMatrix (agreeMat O) x z = c ^ (agreeSet x.1 z.1).card := by
    intro x z
    simp [agreeMat, φ, Finset.prod_const]
  refine det_ne_zero_of_sum_row_lt_diag (A := φ.mapMatrix (agreeMat O)) ?_ hmap.symm
  intro x
  simp only [hentry, lm_agreeSet_self, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs,
    abs_pow, abs_of_pos hc0]
  have hterm : ∀ z ∈ (Finset.univ : Finset O).erase x,
      c * c ^ (agreeSet x.1 z.1).card ≤ c ^ n := by
    intro z hz
    have hne : x.1 ≠ z.1 := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h).symm
    rw [← pow_succ']
    exact pow_le_pow_right₀ hc1 (lm_card_agreeSet_lt _ _ hne)
  have hsum : c * ∑ z ∈ (Finset.univ : Finset O).erase x, c ^ (agreeSet x.1 z.1).card ≤
      ((Finset.univ : Finset O).erase x).card * c ^ n := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _z ∈ (Finset.univ : Finset O).erase x, c ^ n := Finset.sum_le_sum hterm
      _ = _ := by simp
  have hcard : (((Finset.univ : Finset O).erase x).card : ℝ) < c := by
    have h1 : ((Finset.univ : Finset O).erase x).card < (Finset.univ : Finset O).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_univ x)
    have h2 : (Finset.univ : Finset O).card ≤ 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_coe, ← card_boolCube n]
      exact Finset.card_le_univ O
    rw [hc]
    exact_mod_cast h1.trans_le h2
  have hpos : 0 < c ^ n := by positivity
  by_contra hlt
  rw [not_lt] at hlt
  nlinarith

/-! ### Lemmas 3.5 and 3.6: the factor `(1 - s_j^2)^{e_j}` and the exponent of `s_j` -/

/-- The matrix `E` of Lemma 3.5: `E[x, y] = 1` iff `x_j = 1` and `y = x^j`. -/
private noncomputable def lm_E (O : Finset (BoolCube n)) (j : Fin n) :
    Matrix O O (MvPolynomial (Fin n) ℤ) :=
  fun x y => if x.1 j = true ∧ y.1 = flipCoord x.1 j then 1 else 0

/-- The matrix `M̃` of Lemma 3.5. -/
private noncomputable def lm_Mt (O : Finset (BoolCube n)) (j : Fin n) :
    Matrix O O (MvPolynomial (Fin n) ℤ) :=
  fun x z => if (x.1 j = true ∧ flipCoord x.1 j ∈ O) ∧ z.1 j = x.1 j then 0 else agreeMat O x z

/-- The diagonal matrix `Λ` of Lemma 3.5. -/
private noncomputable def lm_Lam (O : Finset (BoolCube n)) (j : Fin n) :
    Matrix O O (MvPolynomial (Fin n) ℤ) :=
  Matrix.diagonal fun x =>
    if x.1 j = true ∧ flipCoord x.1 j ∈ O then 1 - MvPolynomial.X j ^ 2 else 1

private theorem lm_E_mul_E (O : Finset (BoolCube n)) (j : Fin n) : lm_E O j * lm_E O j = 0 := by
  ext x z : 1
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro y _
  simp only [lm_E]
  by_cases h1 : x.1 j = true ∧ y.1 = flipCoord x.1 j <;> simp [h1]

private theorem lm_inv (O : Finset (BoolCube n)) (j : Fin n) :
    (1 + (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) • lm_E O j) *
      (1 - (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) • lm_E O j) = 1 := by
  simp [add_mul, mul_sub, lm_E_mul_E]

private theorem lm_agreeSet_flip_eq (x z : BoolCube n) (j : Fin n) (h : x j = z j) :
    agreeSet x z = insert j (agreeSet (flipCoord x j) z) ∧ j ∉ agreeSet (flipCoord x j) z := by
  constructor
  · ext i
    by_cases hij : i = j
    · subst hij; simp [agreeSet, h]
    · simp [agreeSet, hij]
  · simp [agreeSet, h]

private theorem lm_agreeSet_flip_ne (x z : BoolCube n) (j : Fin n) (h : x j ≠ z j) :
    agreeSet (flipCoord x j) z = insert j (agreeSet x z) ∧ j ∉ agreeSet x z := by
  constructor
  · ext i
    by_cases hij : i = j
    · subst hij
      simp only [agreeSet, flipCoord_apply_self, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, true_or, iff_true]
      cases hx : x i <;> cases hz : z i <;> simp_all
    · simp [agreeSet, hij]
  · simp [agreeSet, h]

private theorem lm_E_mul_apply (O : Finset (BoolCube n)) (j : Fin n) (x z : O) :
    (lm_E O j * agreeMat O) x z =
      if x.1 j = true ∧ flipCoord x.1 j ∈ O then
        ∏ i ∈ agreeSet (flipCoord x.1 j) z.1, MvPolynomial.X i else 0 := by
  rw [Matrix.mul_apply]
  by_cases hc : x.1 j = true ∧ flipCoord x.1 j ∈ O
  · rw [ite_eq_left hc, Finset.sum_eq_single ⟨flipCoord x.1 j, hc.2⟩]
    · simp [lm_E, hc.1, agreeMat]
    · intro y _ hy
      have : ¬ (x.1 j = true ∧ y.1 = flipCoord x.1 j) := by
        rintro ⟨-, h⟩
        exact hy (Subtype.ext h)
      simp [lm_E, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun y _ => ?_
    have : ¬ (x.1 j = true ∧ y.1 = flipCoord x.1 j) := by
      rintro ⟨h1, h2⟩
      exact hc ⟨h1, h2 ▸ y.2⟩
    simp [lm_E, this]

private theorem lm_row_op (O : Finset (BoolCube n)) (j : Fin n) :
    (1 - (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) • lm_E O j) * agreeMat O =
      lm_Lam O j * lm_Mt O j := by
  ext x z : 1
  rw [sub_mul, one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, lm_E_mul_apply,
    lm_Lam, Matrix.diagonal_mul, lm_Mt]
  by_cases hc : x.1 j = true ∧ flipCoord x.1 j ∈ O
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hz : z.1 j = x.1 j
    · rw [ite_eq_left ⟨hc, hz⟩]
      obtain ⟨h1, h2⟩ := lm_agreeSet_flip_eq x.1 z.1 j hz.symm
      simp only [agreeMat, h1, Finset.prod_insert h2, smul_eq_mul, mul_zero]
      ring
    · rw [ite_eq_right (fun h => hz h.2)]
      obtain ⟨h1, h2⟩ := lm_agreeSet_flip_ne x.1 z.1 j (Ne.symm hz)
      simp only [agreeMat, h1, Finset.prod_insert h2, smul_eq_mul]
      ring
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right (fun h => hc h.1)]
    simp

private theorem lm_det_factor (O : Finset (BoolCube n)) (j : Fin n) :
    ∃ R, (agreeMat O).det = (1 - MvPolynomial.X j ^ 2) ^
      (O.filter fun x => x j = true ∧ flipCoord x j ∈ O).card * R := by
  refine ⟨(1 + (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) • lm_E O j).det * (lm_Mt O j).det, ?_⟩
  have h1 := congrArg Matrix.det (lm_inv O j)
  rw [Matrix.det_mul, Matrix.det_one] at h1
  have h2 := congrArg Matrix.det (lm_row_op O j)
  rw [Matrix.det_mul, Matrix.det_mul, lm_Lam, Matrix.det_diagonal] at h2
  have hprod : (∏ x : O, if x.1 j = true ∧ flipCoord x.1 j ∈ O then
      (1 - MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℤ) else 1) =
      (1 - MvPolynomial.X j ^ 2) ^ (O.filter fun x => x j = true ∧ flipCoord x j ∈ O).card := by
    rw [Finset.prod_coe_sort O (fun x => if x j = true ∧ flipCoord x j ∈ O then
      (1 - MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℤ) else 1), Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod] at h2
  calc (agreeMat O).det = (1 + (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) • lm_E O j).det *
        ((1 - (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) • lm_E O j).det * (agreeMat O).det) := by
          rw [← mul_assoc, h1, one_mul]
    _ = _ := by rw [h2]; ring

private theorem lm_card_eq (O : Finset (BoolCube n)) (j : Fin n) :
    O.card = 2 * (O.filter fun x => x j = true ∧ flipCoord x j ∈ O).card + bCount O j := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := O) (fun x => flipCoord x j ∈ O)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := O.filter fun x => flipCoord x j ∈ O) (fun x => x j = true)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hup : (O.filter fun x => flipCoord x j ∈ O ∧ x j = true) =
      O.filter fun x => x j = true ∧ flipCoord x j ∈ O :=
    Finset.filter_congr fun _ _ => and_comm
  have hdown : (O.filter fun x => flipCoord x j ∈ O ∧ ¬ x j = true).card =
      (O.filter fun x => x j = true ∧ flipCoord x j ∈ O).card := by
    refine Finset.card_nbij' (fun x => flipCoord x j) (fun x => flipCoord x j) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hxO, hf, hxj⟩ := hx
      refine ⟨hf, ?_, by simpa using hxO⟩
      simpa using hxj
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hxO, hxj, hf⟩ := hx
      refine ⟨hf, by simpa using hxO, ?_⟩
      simp [hxj]
    · intro x _; simp
    · intro x _; simp
  rw [hup] at hsplit2
  rw [bCount]
  omega

private theorem lm_degreeOf_entry_le (O : Finset (BoolCube n)) (j : Fin n) (x z : O) :
    (agreeMat O x z).degreeOf j ≤ 1 := by
  classical
  refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  simp only [MvPolynomial.degreeOf_X, Finset.sum_ite_eq]
  split_ifs <;> simp

private theorem lm_degreeOf_det_le (O : Finset (BoolCube n)) (j : Fin n) :
    (agreeMat O).det.degreeOf j ≤ O.card := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hε : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) =
      MvPolynomial.C (Equiv.Perm.sign σ : ℤ) := by simp
  rw [hε]
  refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  calc ∑ i : O, (agreeMat O (σ i) i).degreeOf j ≤ ∑ _i : O, 1 :=
        Finset.sum_le_sum fun i _ => lm_degreeOf_entry_le O j _ _
    _ = O.card := by simp

private theorem lm_coeff_one_sub_sq (j : Fin n) :
    (1 - MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℤ).coeff (Finsupp.single j 2) = -1 := by
  classical
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_X_pow]
  have : (0 : Fin n →₀ ℕ) ≠ Finsupp.single j 2 := by
    intro h
    have := congrArg (fun f => f j) h
    simp at this
  simp [this]

private theorem isLowest_det_agreeMat_le (O : Finset (BoolCube n)) (m : Fin n →₀ ℕ)
    (hm : IsLowest (agreeMat O).det m) (j : Fin n) : m j ≤ bCount O j := by
  obtain ⟨R, hR⟩ := lm_det_factor O j
  set e := (O.filter fun x => x j = true ∧ flipCoord x j ∈ O).card with he
  set b : MvPolynomial (Fin n) ℤ := 1 - MvPolynomial.X j ^ 2 with hb
  have hb0 : b ≠ 0 := by
    intro h
    have := lm_coeff_one_sub_sq (n := n) j
    rw [← hb, h] at this
    simp at this
  have hu0 : (b ^ e).coeff 0 = 1 := by
    rw [← MvPolynomial.constantCoeff_eq, map_pow, hb]
    simp
  have hdet := det_agreeMat_ne_zero O
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hR
    exact hdet hR
  have hlow : IsLowest R m := (isLowest_mul_iff (b ^ e) R hu0 m).mp (hR ▸ hm)
  have hmj : m j ≤ R.degreeOf j :=
    MvPolynomial.monomial_le_degreeOf j (MvPolynomial.mem_support_iff.mpr hlow.1)
  have hdeg_det := lm_degreeOf_det_le O j
  have hbdeg : 2 ≤ b.degreeOf j := by
    have h := MvPolynomial.monomial_le_degreeOf j (f := b) (m := Finsupp.single j 2)
      (MvPolynomial.mem_support_iff.mpr (by rw [hb, lm_coeff_one_sub_sq]; decide))
    simpa using h
  have hdeg_u : (b ^ e).degreeOf j = e * b.degreeOf j :=
    MvPolynomial.degreeOf_pow_eq j b e hb0
  have hmul := MvPolynomial.degreeOf_mul_eq (n := j) (pow_ne_zero e hb0) hR0
  rw [← hR, hdeg_u] at hmul
  have hcard := lm_card_eq O j
  rw [← he] at hcard
  have : 2 * e ≤ e * b.degreeOf j := by nlinarith
  omega

section Bijection

open MvPolynomial

/-- The wing identity (paper Lemma 3.7). -/
private theorem bij_wing_identity (x z : BoolCube n) (A : Finset (Fin n)) :
    ∑ S ∈ A.powerset, (∏ i ∈ S, (-X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i ∈ agreeSet (flipSet x S) z, (X i : MvPolynomial (Fin n) ℤ) =
      if Disjoint (agreeSet x z) A then
        (∏ i ∈ A, (1 - X i ^ 2 : MvPolynomial (Fin n) ℤ)) * ∏ i ∈ agreeSet x z, X i
      else 0 := by
  classical
  set φ : Fin n → MvPolynomial (Fin n) ℤ := fun i => if x i = z i then X i else 1 with hφ
  set γ : Fin n → MvPolynomial (Fin n) ℤ := fun i => if x i = z i then 1 else X i with hγ
  have hterm : ∀ S ∈ A.powerset, (∏ i ∈ S, (-X i : MvPolynomial (Fin n) ℤ)) *
      ∏ i ∈ agreeSet (flipSet x S) z, (X i : MvPolynomial (Fin n) ℤ) =
      ((∏ i ∈ S, (-X i * γ i)) * ∏ i ∈ A \ S, φ i) * ∏ i ∈ Aᶜ, φ i := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    set h : Fin n → MvPolynomial (Fin n) ℤ :=
      fun i => if flipSet x S i = z i then X i else 1 with hh
    have hprod : ∏ i ∈ agreeSet (flipSet x S) z, (X i : MvPolynomial (Fin n) ℤ) =
        ∏ i, h i := by
      rw [agreeSet, Finset.prod_filter]
    have hS' : ∀ i ∈ S, h i = γ i := by
      intro i hi
      simp only [hh, hγ, flipSet_apply, hi, ite_true]
      cases x i <;> cases z i <;> simp
    have hnS : ∀ i, i ∉ S → h i = φ i := by
      intro i hi
      simp [hh, hφ, flipSet_apply, hi]
    rw [hprod, ← Finset.prod_mul_prod_compl A, ← Finset.prod_sdiff hS,
      Finset.prod_congr rfl hS',
      Finset.prod_congr rfl (fun i hi => hnS i (Finset.mem_sdiff.1 hi).2),
      Finset.prod_congr rfl (fun i hi => hnS i (fun hiS => (Finset.mem_compl.1 hi) (hS hiS))),
      Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  rw [← Finset.prod_add (fun i => -X i * γ i) φ A]
  split_ifs with hdis
  · have h1 : ∀ i ∈ A, -X i * γ i + φ i = (1 - X i ^ 2 : MvPolynomial (Fin n) ℤ) := by
      intro i hi
      have hne : x i ≠ z i := by
        intro he
        have : i ∈ agreeSet x z := by simp [agreeSet, he]
        exact (Finset.disjoint_left.1 hdis this) hi
      simp only [hγ, hφ, hne, ite_false]
      ring
    have h2 : ∏ i ∈ Aᶜ, φ i = ∏ i ∈ agreeSet x z, (X i : MvPolynomial (Fin n) ℤ) := by
      have hA1 : ∏ i ∈ A, φ i = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : x i ≠ z i := by
          intro he
          have : i ∈ agreeSet x z := by simp [agreeSet, he]
          exact (Finset.disjoint_left.1 hdis this) hi
        simp [hφ, hne]
      rw [agreeSet, Finset.prod_filter, ← Finset.prod_mul_prod_compl A, hA1, one_mul]
    rw [Finset.prod_congr rfl h1, h2]
  · obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.1 hdis
    have he : x i = z i := by simpa [agreeSet] using hi1
    have h0 : -X i * γ i + φ i = 0 := by
      simp only [hγ, hφ, he, ite_true]
      ring
    rw [Finset.prod_eq_zero hi2 h0, zero_mul]

variable (O : Finset (BoolCube n)) (A : BoolCube n → Finset (Fin n))

/-- The matrix `P` combining the rows along the wings. -/
private noncomputable def bij_P : Matrix O O (MvPolynomial (Fin n) ℤ) := fun x w =>
  if diffSet x.1 w.1 ⊆ A x.1 then ∏ i ∈ diffSet x.1 w.1, (-X i) else 0

/-- The diagonal matrix `U`. -/
private noncomputable def bij_U : Matrix O O (MvPolynomial (Fin n) ℤ) :=
  Matrix.diagonal fun x => ∏ i ∈ A x.1, (1 - X i ^ 2)

/-- The matrix `Q` with the entries forbidden by the wings set to zero. -/
private noncomputable def bij_Q : Matrix O O (MvPolynomial (Fin n) ℤ) := fun x z =>
  if Disjoint (agreeSet x.1 z.1) (A x.1) then ∏ i ∈ agreeSet x.1 z.1, X i else 0

/-- `P M = U Q` (paper Lemma 3.8 (i)), assuming that for every `x ∈ O`, flipping any subset of
`A x` stays in `O`. -/
private theorem bij_PM_eq_UQ (hA : ∀ x ∈ O, ∀ S ⊆ A x, flipSet x S ∈ O) :
    bij_P O A * agreeMat O = bij_U O A * bij_Q O A := by
  classical
  refine Matrix.ext fun x z => ?_
  rw [Matrix.mul_apply, bij_U, Matrix.diagonal_mul]
  have hw := bij_wing_identity x.1 z.1 (A x.1)
  have hLHS : ∑ w, bij_P O A x w * agreeMat O w z =
      ∑ w ∈ Finset.univ.filter (fun w : O => diffSet x.1 w.1 ⊆ A x.1),
        (∏ i ∈ diffSet x.1 w.1, (-X i : MvPolynomial (Fin n) ℤ)) * agreeMat O w z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [bij_P]
    split_ifs <;> simp
  rw [hLHS]
  have hbij : ∑ w ∈ Finset.univ.filter (fun w : O => diffSet x.1 w.1 ⊆ A x.1),
        (∏ i ∈ diffSet x.1 w.1, (-X i : MvPolynomial (Fin n) ℤ)) * agreeMat O w z =
      ∑ S ∈ (A x.1).powerset, (∏ i ∈ S, (-X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i ∈ agreeSet (flipSet x.1 S) z.1, (X i : MvPolynomial (Fin n) ℤ) := by
    refine Finset.sum_bij' (fun w _ => diffSet x.1 w.1)
      (fun S hS => ⟨flipSet x.1 S, hA x.1 x.2 S (Finset.mem_powerset.1 hS)⟩) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_powerset.2 (Finset.mem_filter.1 hw).2
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, diffSet_flipSet]
      exact Finset.mem_powerset.1 hS
    · intro w _
      exact Subtype.ext (flipSet_diffSet x.1 w.1)
    · intro S _
      exact diffSet_flipSet x.1 S
    · intro w _
      rw [flipSet_diffSet]
      rfl
  rw [hbij, hw]
  simp only [bij_Q]
  split_ifs <;> simp

/-- The constant coefficient of `det P` is `1` (paper Lemma 3.8 (ii)). -/
private theorem bij_coeff_zero_det_P : (bij_P O A).det.coeff 0 = 1 := by
  classical
  rw [← constantCoeff_eq, RingHom.map_det]
  have hone : (constantCoeff : MvPolynomial (Fin n) ℤ →+* ℤ).mapMatrix (bij_P O A) = 1 := by
    ext x w
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, bij_P]
    by_cases hxw : x = w
    · subst hxw
      simp [diffSet]
    · rw [Matrix.one_apply_ne hxw]
      split_ifs with h
      · rw [map_prod]
        have hne : x.1 ≠ w.1 := fun he => hxw (Subtype.ext he)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
        refine Finset.prod_eq_zero (i := i) (by simp [diffSet, hi]) ?_
        simp
      · simp
  rw [hone, Matrix.det_one]

/-- The constant coefficient of `det U` is `1` (paper Lemma 3.8 (ii)). -/
private theorem bij_coeff_zero_det_U : (bij_U O A).det.coeff 0 = 1 := by
  rw [← constantCoeff_eq, bij_U, Matrix.det_diagonal, map_prod]
  refine Finset.prod_eq_one fun x _ => ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

/-- A product of variables over a finite set is a monomial. -/
private theorem bij_prod_X_eq_monomial (T : Finset (Fin n)) :
    ∏ i ∈ T, (X i : MvPolynomial (Fin n) ℤ) = monomial (∑ i ∈ T, Finsupp.single i 1) 1 := by
  rw [monomial_sum_one]
  rfl

/-- A permutation read off from a monomial of `det Q` (paper proof of Theorem 3.1). -/
private theorem bij_exists_perm (m : Fin n →₀ ℕ) (hm : (bij_Q O A).det.coeff m ≠ 0) :
    ∃ ρ : Equiv.Perm O, (∀ x : O, Disjoint (agreeSet x.1 (ρ x).1) (A x.1)) ∧
      ∀ j, m j = (Finset.univ.filter fun x : O => (ρ x).1 j = x.1 j).card := by
  classical
  rw [Matrix.det_apply, coeff_sum] at hm
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hprod : (∏ i, bij_Q O A (σ i) i).coeff m ≠ 0 := by
    intro h0
    apply hσ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, h0]
    · rw [h, Units.neg_smul, one_smul, coeff_neg, h0, neg_zero]
  have hre : ∏ i, bij_Q O A (σ i) i = ∏ x, bij_Q O A x (σ.symm x) := by
    rw [← Equiv.prod_comp σ (fun x => bij_Q O A x (σ.symm x))]
    simp
  rw [hre] at hprod
  have hdis : ∀ x : O, Disjoint (agreeSet x.1 (σ.symm x).1) (A x.1) := by
    intro x
    by_contra hx
    apply hprod
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [bij_Q, hx])]
    simp
  refine ⟨σ.symm, hdis, fun j => ?_⟩
  have hmon : ∏ x, bij_Q O A x (σ.symm x) =
      monomial (∑ x, ∑ i ∈ agreeSet x.1 (σ.symm x).1, Finsupp.single i 1) 1 := by
    rw [monomial_sum_one]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← bij_prod_X_eq_monomial]
    simp [bij_Q, hdis x]
  rw [hmon, coeff_monomial] at hprod
  have hm' : m = ∑ x, ∑ i ∈ agreeSet x.1 (σ.symm x).1, Finsupp.single i 1 := by
    by_contra hne
    exact hprod (ite_eq_right_iff.2 fun h => absurd h.symm hne)
  rw [hm', Finset.sum_apply', Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp [agreeSet, eq_comm]

/-- **The bijection theorem** (paper Theorem 3.1, without the bijectivity). -/
private theorem bijection_theorem (O : Finset (BoolCube n)) (A : BoolCube n → Finset (Fin n))
    (hA : ∀ x ∈ O, ∀ S ⊆ A x, flipSet x S ∈ O) :
    ∃ τ : BoolCube n → BoolCube n, (∀ x ∈ O, τ x ∈ O) ∧ (∀ x ∈ O, ∀ i ∈ A x, τ x i ≠ x i) ∧
      ∀ j, (O.filter fun x => τ x j = x j).card ≤ bCount O j := by
  classical
  have hdet : (bij_P O A).det * (agreeMat O).det = (bij_U O A).det * (bij_Q O A).det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, bij_PM_eq_UQ O A hA]
  have hP0 : (bij_P O A).det ≠ 0 := by
    intro h
    have h1 := bij_coeff_zero_det_P O A
    rw [h] at h1
    simp at h1
  have hQ0 : (bij_Q O A).det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdet
    exact mul_ne_zero hP0 (det_agreeMat_ne_zero O) hdet
  obtain ⟨m, hm⟩ := lm_exists_isLowest _ hQ0
  have hmM : IsLowest (agreeMat O).det m := by
    have h1 := (isLowest_mul_iff _ _ (bij_coeff_zero_det_U O A) m).2 hm
    rw [← hdet] at h1
    exact (isLowest_mul_iff _ _ (bij_coeff_zero_det_P O A) m).1 h1
  obtain ⟨ρ, hρdis, hρcnt⟩ := bij_exists_perm O A m hm.1
  let τ : BoolCube n → BoolCube n := fun x => if hx : x ∈ O then (ρ ⟨x, hx⟩).1 else x
  have hτ : ∀ x (hx : x ∈ O), τ x = (ρ ⟨x, hx⟩).1 := fun x hx => dite_eq_left hx
  refine ⟨τ, fun x hx => ?_, fun x hx i hi he => ?_, fun j => ?_⟩
  · rw [hτ x hx]
    exact (ρ ⟨x, hx⟩).2
  · rw [hτ x hx] at he
    have hmem : i ∈ agreeSet x (ρ ⟨x, hx⟩).1 := by simp [agreeSet, he]
    exact Finset.disjoint_left.1 (hρdis ⟨x, hx⟩) hmem hi
  · have hcard : (O.filter fun x => τ x j = x j).card =
        (Finset.univ.filter fun x : O => (ρ x).1 j = x.1 j).card := by
      symm
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_filter]
        exact ⟨x.2, by rw [hτ x.1 x.2]; exact hx⟩
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro y hy
        simp only [Finset.mem_filter] at hy
        refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hτ y hy.1]
        exact hy.2
    rw [hcard, ← hρcnt j]
    exact isLowest_det_agreeMat_le O m hmM j

end Bijection

/-! ### Lemma 4.1 (overlap) -/

private theorem ap_flipSet_diff_sub (p q : BoolCube n) (S : Finset (Fin n)) (hS : S ⊆ diffSet p q) :
    flipSet q (diffSet p q \ S) = flipSet p S := by
  funext i
  have hd : i ∈ diffSet p q ↔ p i ≠ q i := by simp [diffSet]
  by_cases hi : i ∈ S
  · have hpq : p i ≠ q i := hd.1 (hS hi)
    simp only [flipSet_apply, Finset.mem_sdiff, hi, not_true_eq_false, and_false, ite_false,
      ite_true]
    cases hp : p i <;> cases hq : q i <;> simp_all
  · by_cases hdi : i ∈ diffSet p q
    · have hpq : p i ≠ q i := hd.1 hdi
      simp only [flipSet_apply, Finset.mem_sdiff, hdi, hi, not_false_eq_true, and_self, ite_true,
        ite_false]
      cases hp : p i <;> cases hq : q i <;> simp_all
    · have hpq : p i = q i := by
        by_contra h
        exact hdi (hd.2 h)
      simp only [flipSet_apply, Finset.mem_sdiff, hdi, hi, false_and, ite_false]
      exact hpq.symm

private theorem overlap_pos (O : Finset (BoolCube n)) (p q : BoolCube n) (hpq : p ∈ O ↔ q ∉ O)
    (lam mu : Fin n → ℝ) (hl : IsBoolRow O p lam) (hm : IsBoolRow O q mu) (w : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) : 0 < ∑ j ∈ diffSet p q, w j * lam j * mu j := by
  have hnn : ∀ j ∈ diffSet p q, 0 ≤ w j * lam j * mu j := fun j _ =>
    mul_nonneg (mul_nonneg (hw j).le (hl.1 j)) (hm.1 j)
  by_contra hcon
  have hzero : ∀ j ∈ diffSet p q, w j * lam j * mu j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg hnn))
  set D := diffSet p q with hD
  set S := D.filter fun j => lam j = 0 with hSdef
  have hS : S ⊆ D := Finset.filter_subset _ _
  have hlamS : ∑ i ∈ S, lam i = 0 :=
    Finset.sum_eq_zero fun i hi => (Finset.mem_filter.1 hi).2
  have hmuS : ∑ i ∈ D \ S, mu i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_sdiff] at hi
    have h1 : lam i ≠ 0 := fun h => hi.2 (Finset.mem_filter.2 ⟨hi.1, h⟩)
    rcases mul_eq_zero.1 (hzero i hi.1) with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (hw i).ne'
      · exact absurd h h1
    · exact h
  have key := ap_flipSet_diff_sub p q S hS
  by_cases hsens : flipSet p S ∈ O ↔ p ∉ O
  · have := hl.2 S hsens
    linarith
  · have hsq : flipSet q (D \ S) ∈ O ↔ q ∉ O := by
      rw [key]
      tauto
    have := hm.2 _ hsq
    linarith

/-! ### Corollary 3.2 (determinant inequality) -/

private theorem ap_flipSet_antipode_agreeSet (y z : BoolCube n) :
    flipSet (antipode y) (agreeSet y z) = z := by
  funext i
  by_cases h : y i = z i
  · simp [agreeSet, antipode, h]
  · simp only [flipSet_apply, agreeSet, Finset.mem_filter, Finset.mem_univ, true_and, h,
      ite_false, antipode]
    cases hy : y i <;> cases hz : z i <;> simp_all

private theorem ap_sum_agreeSet (O : Finset (BoolCube n)) (τ : BoolCube n → BoolCube n)
    (ℓ : Fin n → ℝ) :
    ∑ y ∈ O, ∑ j ∈ agreeSet y (τ y), ℓ j =
      ∑ j, ℓ j * ((O.filter fun x => τ x j = x j).card : ℝ) := by
  simp only [agreeSet, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x j = τ x j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem ap_det_ineq (O : Finset (BoolCube n)) (ℓ : Fin n → ℝ) (hℓ : ∀ j, 0 ≤ ℓ j)
    (A : BoolCube n → Finset (Fin n)) (hA : ∀ x ∈ O, ∀ S ⊆ A x, flipSet x S ∈ O)
    (Z : Finset (BoolCube n)) (hZ : Z ⊆ O) (ω : BoolCube n → ℝ)
    (hω : ∀ u ∈ Z, ∀ G : Finset (Fin n), Disjoint G (A u) → flipSet (antipode u) G ∈ O →
      ω u ≤ ∑ j ∈ G, ℓ j) :
    ∑ u ∈ Z, ω u ≤ ∑ j, ℓ j * (bCount O j : ℝ) := by
  obtain ⟨τ, hτO, hτa, hτb⟩ := bijection_theorem O A hA
  calc ∑ u ∈ Z, ω u ≤ ∑ u ∈ Z, ∑ j ∈ agreeSet u (τ u), ℓ j := by
        refine Finset.sum_le_sum fun u hu => hω u hu _ ?_ ?_
        · rw [Finset.disjoint_left]
          intro i hi hiA
          simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hτa u (hZ hu) i hiA hi.symm
        · rw [ap_flipSet_antipode_agreeSet]
          exact hτO u (hZ hu)
    _ ≤ ∑ u ∈ O, ∑ j ∈ agreeSet u (τ u), ℓ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hZ fun u _ _ =>
          Finset.sum_nonneg fun j _ => hℓ j
    _ = ∑ j, ℓ j * ((O.filter fun x => τ x j = x j).card : ℝ) := ap_sum_agreeSet O τ ℓ
    _ ≤ ∑ j, ℓ j * (bCount O j : ℝ) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hℓ j)
        exact_mod_cast hτb j

/-! ### Lemma 4.2 and Theorem 4.3 (antipodal inequality) -/

private theorem ap_diffSet_antipode (u : BoolCube n) : diffSet u (antipode u) = Finset.univ := by
  ext i
  cases h : u i <;> simp [diffSet, antipode]

private theorem ap_antipodal (O : Finset (BoolCube n)) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (lam : BoolCube n → Fin n → ℝ) (hrow : ∀ x, IsBoolRow O x (lam x)) :
    ∑ u ∈ O.filter (fun u => antipode u ∉ O), (∑ j, w j * lam u j * lam (antipode u) j)⁻¹ ≤
      ∑ j, (bCount O j : ℝ) / w j := by
  set Z := O.filter (fun u => antipode u ∉ O) with hZdef
  have hpos : ∀ u ∈ Z, 0 < ∑ j, w j * lam u j * lam (antipode u) j := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have := overlap_pos O u (antipode u) ⟨fun _ => hu.2, fun _ => hu.1⟩ (lam u)
      (lam (antipode u)) (hrow u) (hrow _) w hw
    rwa [ap_diffSet_antipode] at this
  set ω : BoolCube n → ℝ := fun u => (∑ j, w j * lam u j * lam (antipode u) j)⁻¹ with hωdef
  set A : BoolCube n → Finset (Fin n) := fun u =>
    if u ∈ Z then Finset.univ.filter (fun j => 1 < ω u * w j * lam (antipode u) j) else ∅
    with hAdef
  have hAZ : ∀ u ∈ Z,
      A u = Finset.univ.filter (fun j => 1 < ω u * w j * lam (antipode u) j) := by
    intro u hu
    simp only [hAdef, hu, ite_true]
  have hA : ∀ x ∈ O, ∀ S ⊆ A x, flipSet x S ∈ O := by
    intro x hx S hS
    by_cases hxZ : x ∈ Z
    · have hs := hpos x hxZ
      have hωs : ω x * ∑ j, w j * lam x j * lam (antipode x) j = 1 := inv_mul_cancel₀ hs.ne'
      have hle : ∀ i ∈ A x, lam x i ≤ lam x i * (ω x * w i * lam (antipode x) i) := by
        intro i hi
        rw [hAZ x hxZ, Finset.mem_filter] at hi
        nlinarith [(hrow x).1 i]
      have hωnn : 0 ≤ ω x := (inv_pos.2 hs).le
      have hsum2 : ∑ i ∈ A x, lam x i * (ω x * w i * lam (antipode x) i) ≤ 1 := by
        calc ∑ i ∈ A x, lam x i * (ω x * w i * lam (antipode x) i)
            ≤ ∑ i, lam x i * (ω x * w i * lam (antipode x) i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
                mul_nonneg ((hrow x).1 i)
                  (mul_nonneg (mul_nonneg hωnn (hw i).le) ((hrow _).1 i))
          _ = ω x * ∑ j, w j * lam x j * lam (antipode x) j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 1 := hωs
      have hlamA : ∑ i ∈ A x, lam x i < 1 := by
        by_cases hex : ∃ i ∈ A x, 0 < lam x i
        · obtain ⟨i, hi, hpos'⟩ := hex
          have hi' := hi
          rw [hAZ x hxZ, Finset.mem_filter] at hi'
          have hlt : ∑ i ∈ A x, lam x i < ∑ i ∈ A x, lam x i * (ω x * w i * lam (antipode x) i) :=
            Finset.sum_lt_sum hle ⟨i, hi, lt_mul_of_one_lt_right hpos' hi'.2⟩
          linarith
        · simp only [not_exists, not_and, not_lt] at hex
          have : ∑ i ∈ A x, lam x i = 0 :=
            Finset.sum_eq_zero fun i hi => le_antisymm (hex i hi) ((hrow x).1 i)
          linarith
      by_contra hnot
      have hsens : flipSet x S ∈ O ↔ x ∉ O := ⟨fun h => absurd h hnot, fun h => absurd hx h⟩
      have h1 := (hrow x).2 S hsens
      have h2 : ∑ i ∈ S, lam x i ≤ ∑ i ∈ A x, lam x i :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => (hrow x).1 i
      linarith
    · have hA0 : A x = ∅ := by simp only [hAdef, hxZ, ite_false]
      rw [hA0, Finset.subset_empty] at hS
      rw [hS, flipSet_empty]
      exact hx
  have hmain := ap_det_ineq O (fun j => (w j)⁻¹) (fun j => (inv_pos.2 (hw j)).le) A hA Z
    (Finset.filter_subset _ _) ω (by
      intro u hu G hGA hGO
      have hs := hpos u hu
      have hωpos : 0 < ω u := inv_pos.2 hs
      have hmuG : 1 ≤ ∑ j ∈ G, lam (antipode u) j := by
        apply (hrow (antipode u)).2 G
        have : antipode u ∉ O := (Finset.mem_filter.1 hu).2
        exact ⟨fun _ => this, fun _ => hGO⟩
      have hterm : ∀ j ∈ G, ω u * lam (antipode u) j ≤ (w j)⁻¹ := by
        intro j hj
        have hjA : j ∉ A u := Finset.disjoint_left.1 hGA hj
        rw [hAZ u hu, Finset.mem_filter] at hjA
        simp only [Finset.mem_univ, true_and, not_lt] at hjA
        rw [← one_div, le_div_iff₀ (hw j)]
        calc ω u * lam (antipode u) j * w j = ω u * w j * lam (antipode u) j := by ring
          _ ≤ 1 := hjA
      calc ω u = ω u * 1 := (mul_one _).symm
        _ ≤ ω u * ∑ j ∈ G, lam (antipode u) j := mul_le_mul_of_nonneg_left hmuG hωpos.le
        _ = ∑ j ∈ G, ω u * lam (antipode u) j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ G, (w j)⁻¹ := Finset.sum_le_sum hterm)
  calc ∑ u ∈ Z, (∑ j, w j * lam u j * lam (antipode u) j)⁻¹ = ∑ u ∈ Z, ω u := rfl
    _ ≤ ∑ j, (w j)⁻¹ * (bCount O j : ℝ) := hmain
    _ = ∑ j, (bCount O j : ℝ) / w j :=
        Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_comm]

/-! ### Lemma 5.1 (gluing) -/

/-- `γ_F(z, u)`: the coordinates in `F` from `u`, the others from `z`. -/
private def ap_glue (F : Finset (Fin n)) (z u : BoolCube n) : BoolCube n :=
  fun i => if i ∈ F then u i else z i

private theorem ap_glue_flipSet (F : Finset (Fin n)) (z u : BoolCube n) (S : Finset (Fin n)) :
    ap_glue F z (flipSet u S) = flipSet (ap_glue F z u) (S ∩ F) := by
  funext i
  by_cases hF : i ∈ F <;> by_cases hS : i ∈ S <;> simp [ap_glue, hF, hS]

private theorem ap_glue_antipode (F : Finset (Fin n)) (z u : BoolCube n) :
    ap_glue F z (antipode u) = flipSet (ap_glue F z u) F := by
  rw [← flipSet_univ, ap_glue_flipSet, Finset.univ_inter]

private theorem ap_glue_flipCoord_mem (F : Finset (Fin n)) (z u : BoolCube n) {j : Fin n}
    (hj : j ∈ F) : ap_glue F z (flipCoord u j) = flipCoord (ap_glue F z u) j := by
  rw [← flipSet_singleton, ap_glue_flipSet, Finset.singleton_inter_of_mem hj, flipSet_singleton]

private theorem ap_glue_flipCoord_notMem (F : Finset (Fin n)) (z u : BoolCube n) {j : Fin n}
    (hj : j ∉ F) : ap_glue F z (flipCoord u j) = ap_glue F z u := by
  rw [← flipSet_singleton, ap_glue_flipSet, Finset.singleton_inter_of_notMem hj, flipSet_empty]

private theorem ap_sum_glue (F : Finset (Fin n)) (φ : BoolCube n → ℝ) :
    ∑ z, ∑ u, φ (ap_glue F z u) = 2 ^ n * ∑ x, φ x := by
  have hinv : Function.Involutive
      (fun p : BoolCube n × BoolCube n => (ap_glue F p.1 p.2, ap_glue F p.2 p.1)) := by
    intro p
    ext i <;> by_cases h : i ∈ F <;> simp [ap_glue, h]
  rw [← Fintype.sum_prod_type' (fun z u => φ (ap_glue F z u))]
  rw [Fintype.sum_equiv (hinv.toPerm _) (fun p => φ (ap_glue F p.1 p.2)) (fun p => φ p.1)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ _y : BoolCube n, φ x = _
  rw [Finset.sum_const, Finset.card_univ, card_boolCube, nsmul_eq_mul]
  push_cast
  ring

/-! ### Proposition 5.2 (all-pairs inequality) -/

private theorem ap_sum_eq_ite {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, f x = ∑ x, if x ∈ s then f x else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private theorem ap_row_restrict (O : Finset (BoolCube n)) (lam : BoolCube n → Fin n → ℝ)
    (hrow : ∀ x, IsBoolRow O x (lam x)) (F : Finset (Fin n)) (z u : BoolCube n) :
    IsBoolRow (Finset.univ.filter fun v => ap_glue F z v ∈ O) u
      (fun j => if j ∈ F then lam (ap_glue F z u) j else 0) := by
  refine ⟨fun i => ?_, fun S hS => ?_⟩
  · by_cases h : i ∈ F
    · simp only [h, ite_true]
      exact (hrow _).1 i
    · simp only [h, ite_false, le_refl]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ap_glue_flipSet] at hS
    have := (hrow (ap_glue F z u)).2 (S ∩ F) hS
    rw [Finset.sum_ite_mem]
    exact this

private theorem ap_bCount_eq_sum (O : Finset (BoolCube n)) (j : Fin n) :
    (bCount O j : ℝ) = ∑ x, (if x ∈ O ∧ flipCoord x j ∉ O then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole, bCount]
  congr 2
  ext x
  simp

/-- The term `T_F(x)` of the proof of Proposition 5.2. -/
private noncomputable def ap_T (O : Finset (BoolCube n)) (w : Fin n → ℝ)
    (lam : BoolCube n → Fin n → ℝ) (F : Finset (Fin n)) (x : BoolCube n) : ℝ :=
  if x ∈ O ∧ flipSet x F ∉ O then (∑ j ∈ F, w j * lam x j * lam (flipSet x F) j)⁻¹ else 0

private theorem ap_step1 (O : Finset (BoolCube n)) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (lam : BoolCube n → Fin n → ℝ) (hrow : ∀ x, IsBoolRow O x (lam x)) (F : Finset (Fin n)) :
    ∑ x, ap_T O w lam F x ≤ ∑ j ∈ F, (bCount O j : ℝ) / w j := by
  set β : Fin n → BoolCube n → ℝ := fun j x =>
    if x ∈ O ∧ flipCoord x j ∉ O then (1 : ℝ) else 0 with hβ
  have hz : ∀ z, ∑ u, ap_T O w lam F (ap_glue F z u) ≤
      ∑ j ∈ F, (∑ u, β j (ap_glue F z u)) / w j := by
    intro z
    set Oz := Finset.univ.filter fun v => ap_glue F z v ∈ O with hOz
    set mu : BoolCube n → Fin n → ℝ := fun u j =>
      if j ∈ F then lam (ap_glue F z u) j else 0 with hmu
    have hant := ap_antipodal Oz w hw mu (fun u => ap_row_restrict O lam hrow F z u)
    have hsum_eq : ∀ u, ∑ j, w j * mu u j * mu (antipode u) j =
        ∑ j ∈ F, w j * lam (ap_glue F z u) j * lam (flipSet (ap_glue F z u) F) j := by
      intro u
      calc ∑ j, w j * mu u j * mu (antipode u) j =
            ∑ j, if j ∈ F then
              w j * lam (ap_glue F z u) j * lam (flipSet (ap_glue F z u) F) j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : j ∈ F <;> simp [hmu, h, ap_glue_antipode]
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hL : ∑ u ∈ Oz.filter (fun u => antipode u ∉ Oz),
        (∑ j, w j * mu u j * mu (antipode u) j)⁻¹ = ∑ u, ap_T O w lam F (ap_glue F z u) := by
      rw [hOz, Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hsum_eq u]
      simp only [ap_T, Finset.mem_filter, Finset.mem_univ, true_and, ap_glue_antipode]
    have hR : ∑ j, (bCount Oz j : ℝ) / w j = ∑ j ∈ F, (∑ u, β j (ap_glue F z u)) / w j := by
      rw [ap_sum_eq_ite F]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ap_bCount_eq_sum]
      by_cases hj : j ∈ F
      · simp only [hj, ite_true, hOz, Finset.mem_filter, Finset.mem_univ, true_and,
          ap_glue_flipCoord_mem F z _ hj]
        rfl
      · simp only [hj, ite_false, hOz, Finset.mem_filter, Finset.mem_univ, true_and,
          ap_glue_flipCoord_notMem F z _ hj, and_not_self, ite_false,
          Finset.sum_const_zero, zero_div]
    rw [← hL, ← hR]
    exact hant
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : 2 ^ n * ∑ x, ap_T O w lam F x ≤ 2 ^ n * ∑ j ∈ F, (bCount O j : ℝ) / w j := by
    calc 2 ^ n * ∑ x, ap_T O w lam F x = ∑ z, ∑ u, ap_T O w lam F (ap_glue F z u) :=
          (ap_sum_glue F _).symm
      _ ≤ ∑ z, ∑ j ∈ F, (∑ u, β j (ap_glue F z u)) / w j := Finset.sum_le_sum fun z _ => hz z
      _ = ∑ j ∈ F, (∑ z, ∑ u, β j (ap_glue F z u)) / w j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_div _ _ _).symm
      _ = ∑ j ∈ F, 2 ^ n * ((bCount O j : ℝ) / w j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ap_sum_glue, ap_bCount_eq_sum, mul_div_assoc]
      _ = 2 ^ n * ∑ j ∈ F, (bCount O j : ℝ) / w j := (Finset.mul_sum _ _ _).symm
  exact le_of_mul_le_mul_left key h2n

private theorem ap_sum_T_over_F (O : Finset (BoolCube n)) (w : Fin n → ℝ)
    (lam : BoolCube n → Fin n → ℝ) (x : BoolCube n) :
    ∑ F, ap_T O w lam F x = ∑ y, if x ∈ O ∧ y ∉ O then
      (∑ j ∈ diffSet x y, w j * lam x j * lam y j)⁻¹ else 0 := by
  let e : Finset (Fin n) ≃ BoolCube n :=
    { toFun := flipSet x, invFun := diffSet x, left_inv := diffSet_flipSet x,
      right_inv := flipSet_diffSet x }
  refine Fintype.sum_equiv e _ _ fun F => ?_
  simp only [ap_T, e, Equiv.coe_fn_mk, diffSet_flipSet]

private theorem ap_card_mem (j : Fin n) :
    ((Finset.univ.filter fun F : Finset (Fin n) => j ∈ F).card : ℝ) = 2 ^ (n - 1) := by
  have h1 : (Finset.univ.filter fun F : Finset (Fin n) => j ∈ F).card =
      (Finset.univ.filter fun F : Finset (Fin n) => j ∉ F).card := by
    refine Finset.card_nbij' (fun F => F.erase j) (fun F => insert j F) ?_ ?_ ?_ ?_
    · intro F _
      simp
    · intro F _
      simp
    · intro F hF
      have hF' : j ∈ F := by simpa using hF
      simp [Finset.insert_erase hF']
    · intro F hF
      have hF' : j ∉ F := by simpa using hF
      simp [Finset.erase_insert hF']
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
    (fun F : Finset (Fin n) => j ∈ F)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, ← h1] at h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := j.pos; omega⟩
  rw [pow_succ] at h2
  simp only [Nat.add_sub_cancel]
  have hc : (Finset.univ.filter fun F : Finset (Fin (k + 1)) => j ∈ F).card = 2 ^ k := by
    generalize (Finset.univ.filter fun F : Finset (Fin (k + 1)) => j ∈ F).card = c at h2 ⊢
    generalize 2 ^ k = m at h2 ⊢
    omega
  rw [hc, Nat.cast_pow, Nat.cast_ofNat]

private theorem all_pairs (O : Finset (BoolCube n)) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (lam : BoolCube n → Fin n → ℝ) (hrow : ∀ x, IsBoolRow O x (lam x)) :
    ∑ x ∈ O, ∑ y ∈ Oᶜ, (∑ j ∈ diffSet x y, w j * lam x j * lam y j)⁻¹ ≤
      (2 : ℝ) ^ (n - 1) * ∑ j, (bCount O j : ℝ) / w j := by
  calc ∑ x ∈ O, ∑ y ∈ Oᶜ, (∑ j ∈ diffSet x y, w j * lam x j * lam y j)⁻¹
      = ∑ x, ∑ y, (if x ∈ O ∧ y ∉ O then
          (∑ j ∈ diffSet x y, w j * lam x j * lam y j)⁻¹ else 0) := by
        rw [ap_sum_eq_ite O]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ O
        · rw [ap_sum_eq_ite Oᶜ]
          simp [hx]
        · simp [hx]
    _ = ∑ x, ∑ F, ap_T O w lam F x :=
        Finset.sum_congr rfl fun x _ => (ap_sum_T_over_F O w lam x).symm
    _ = ∑ F, ∑ x, ap_T O w lam F x := Finset.sum_comm
    _ ≤ ∑ F : Finset (Fin n), ∑ j ∈ F, (bCount O j : ℝ) / w j :=
        Finset.sum_le_sum fun F _ => ap_step1 O w hw lam hrow F
    _ = ∑ j, ((Finset.univ.filter fun F : Finset (Fin n) => j ∈ F).card : ℝ) *
          ((bCount O j : ℝ) / w j) := by
        calc ∑ F : Finset (Fin n), ∑ j ∈ F, (bCount O j : ℝ) / w j
            = ∑ F : Finset (Fin n), ∑ j, (if j ∈ F then (bCount O j : ℝ) / w j else 0) := by
              refine Finset.sum_congr rfl fun F _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ j, ∑ F : Finset (Fin n), (if j ∈ F then (bCount O j : ℝ) / w j else 0) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (n - 1) * ∑ j, (bCount O j : ℝ) / w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [ap_card_mem]

/-- The level set `{x | t < f x}`. -/
private noncomputable def lev_lev (f : BoolCube n → ℝ) (t : ℝ) : Finset (BoolCube n) :=
  Finset.univ.filter fun x => t < f x

/-- Candidate coefficients at level `t`, taking rows of `f` to rows of its level function
`lev_lev f t` (see `lev_isBoolRow`). -/
private noncomputable def lev_lam (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ) (t : ℝ)
    (x : BoolCube n) : Fin n → ℝ :=
  if f x = t then fun _ => 1 else fun i => a x i / |f x - t|

private theorem lev_mem_lev (f : BoolCube n → ℝ) (t : ℝ) (x : BoolCube n) :
    x ∈ lev_lev f t ↔ t < f x := by
  simp [lev_lev]

private theorem lev_isBoolRow (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ)
    (ha : ∀ x, IsRow f x (a x)) (t : ℝ) (x : BoolCube n) :
    IsBoolRow (lev_lev f t) x (lev_lam f a t x) := by
  by_cases hx : f x = t
  · simp only [lev_lam, hx, ite_true]
    refine ⟨fun _ => zero_le_one, fun S hS => ?_⟩
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [flipSet_empty] at hS
      exact (iff_not_self hS).elim
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)
  · simp only [lev_lam, hx, ite_false]
    have hpos : 0 < |f x - t| := abs_pos.mpr (sub_ne_zero.mpr hx)
    refine ⟨fun i => div_nonneg ((ha x).1 i) hpos.le, fun S hS => ?_⟩
    rw [lev_mem_lev, lev_mem_lev] at hS
    have hle : |f x - t| ≤ |f x - f (flipSet x S)| := by
      rcases lt_or_ge t (f x) with h | h
      · have h' : f (flipSet x S) ≤ t := not_lt.mp fun h'' => hS.mp h'' h
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        linarith
      · have h1 : f x < t := lt_of_le_of_ne h hx
        have h' : t < f (flipSet x S) := hS.mpr (not_lt.mpr h)
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
    rw [← Finset.sum_div, le_div_iff₀ hpos, one_mul]
    exact hle.trans ((ha x).2 S)

private theorem lev_sum_lam (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ) (w : Fin n → ℝ)
    (t : ℝ) (x y : BoolCube n) (hx : t < f x) (hy : f y < t) (D : Finset (Fin n)) :
    ∑ j ∈ D, w j * lev_lam f a t x j * lev_lam f a t y j =
      (∑ j ∈ D, w j * a x j * a y j) / ((f x - t) * (t - f y)) := by
  have hxt : f x ≠ t := ne_of_gt hx
  have hyt : f y ≠ t := ne_of_lt hy
  have h1 : |f x - t| = f x - t := abs_of_pos (by linarith)
  have h2 : |f y - t| = t - f y := by rw [abs_of_neg (by linarith)]; ring
  have h3 : f x - t ≠ 0 := by linarith
  have h4 : t - f y ≠ 0 := by linarith
  simp only [lev_lam, hxt, hyt, ite_false, h1, h2]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- Paper Lemma 7.1 (ii). -/
private theorem row_overlap_pos (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ)
    (ha : ∀ x, IsRow f x (a x)) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (x y : BoolCube n)
    (hxy : f y < f x) : 0 < ∑ j ∈ diffSet x y, w j * a x j * a y j := by
  set t := (f x + f y) / 2 with ht
  have hx : t < f x := by rw [ht]; linarith
  have hy : f y < t := by rw [ht]; linarith
  have hmem : x ∈ lev_lev f t ↔ y ∉ lev_lev f t := by
    rw [lev_mem_lev, lev_mem_lev]
    exact ⟨fun _ => not_lt.mpr hy.le, fun _ => hx⟩
  have h := overlap_pos (lev_lev f t) x y hmem (lev_lam f a t x) (lev_lam f a t y)
    (lev_isBoolRow f a ha t x) (lev_isBoolRow f a ha t y) w hw
  rw [lev_sum_lam f a w t x y hx hy] at h
  have hd : 0 < (f x - t) * (t - f y) := mul_pos (by linarith) (by linarith)
  exact (div_pos_iff_of_pos_right hd).mp h

/-- The integrand of the left-hand side of the level inequality. -/
private noncomputable def lev_T (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ) (w : Fin n → ℝ)
    (x y : BoolCube n) (t : ℝ) : ℝ :=
  if f y < f x then
    max (f x - t) 0 * max (t - f y) 0 / ∑ j ∈ diffSet x y, w j * a x j * a y j
  else 0

private theorem lev_T_eq_zero (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ) (w : Fin n → ℝ)
    (x y : BoolCube n) (t : ℝ) (h : f x ≤ t ∨ t ≤ f y) : lev_T f a w x y t = 0 := by
  unfold lev_T
  split_ifs
  · rcases h with h | h
    · rw [max_eq_right (by linarith : f x - t ≤ 0)]; simp
    · rw [max_eq_right (by linarith : t - f y ≤ 0)]; simp
  · rfl

/-- Paper Lemma 7.2: the all-pairs inequality at the level `t`. -/
private theorem lev_level (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ)
    (ha : ∀ x, IsRow f x (a x)) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (t : ℝ) :
    ∑ x, ∑ y, lev_T f a w x y t ≤
      (2 : ℝ) ^ (n - 1) * ∑ j, (bCount (lev_lev f t) j : ℝ) / w j := by
  set O := lev_lev f t with hO
  set lam := lev_lam f a t with hlam
  refine le_trans ?_ (all_pairs O w hw lam (lev_isBoolRow f a ha t))
  have hinv : ∀ x y, 0 ≤ (∑ j ∈ diffSet x y, w j * lam x j * lam y j)⁻¹ := fun x y =>
    inv_nonneg.mpr (Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (hw j).le ((lev_isBoolRow f a ha t x).1 j)) ((lev_isBoolRow f a ha t y).1 j))
  have hrow : ∀ x, ∑ y, lev_T f a w x y t ≤
      if x ∈ O then ∑ y ∈ Oᶜ, (∑ j ∈ diffSet x y, w j * lam x j * lam y j)⁻¹ else 0 := by
    intro x
    by_cases hx : x ∈ O
    · simp only [hx, ↓reduceIte]
      rw [ap_sum_eq_ite Oᶜ]
      have hx' : t < f x := (lev_mem_lev f t x).mp hx
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ Oᶜ
      · simp only [hy, ↓reduceIte]
        have hy' : f y ≤ t := by
          rw [Finset.mem_compl, lev_mem_lev, not_lt] at hy
          exact hy
        rcases lt_or_eq_of_le hy' with hyt | hyt
        · refine le_of_eq ?_
          rw [hlam, lev_sum_lam f a w t x y hx' hyt, inv_div]
          unfold lev_T
          have hlt : f y < f x := hyt.trans hx'
          simp only [hlt, ↓reduceIte]
          rw [max_eq_left (by linarith : (0 : ℝ) ≤ f x - t),
            max_eq_left (by linarith : (0 : ℝ) ≤ t - f y)]
        · rw [lev_T_eq_zero f a w x y t (Or.inr hyt.symm.le)]
          exact hinv x y
      · simp only [hy, ↓reduceIte]
        have hy' : t < f y := by
          rw [Finset.mem_compl, not_not, lev_mem_lev] at hy
          exact hy
        exact (lev_T_eq_zero f a w x y t (Or.inr hy'.le)).le
    · simp only [hx, ↓reduceIte]
      have hx' : f x ≤ t := by
        rw [lev_mem_lev, not_lt] at hx
        exact hx
      exact (Finset.sum_eq_zero fun y _ => lev_T_eq_zero f a w x y t (Or.inl hx')).le
  refine (Finset.sum_le_sum fun x _ => hrow x).trans (le_of_eq ?_)
  rw [ap_sum_eq_ite O]

/-! ### Integration over the level (paper Lemma 7.3) -/

private theorem lev_hasDerivAt (u v s t : ℝ) :
    HasDerivAt (fun t : ℝ => (-(t ^ 3) / 3 + (u + v) * t ^ 2 / 2 - u * v * t) / s)
      ((u - t) * (t - v) / s) t := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 3) / 3) (-(↑3 * t ^ 2) / 3) t :=
    HasDerivAt.div_const (HasDerivAt.neg (hasDerivAt_pow 3 t)) 3
  have h2 : HasDerivAt (fun x : ℝ => (u + v) * x ^ 2 / 2) ((u + v) * (↑2 * t ^ 1) / 2) t :=
    HasDerivAt.div_const (HasDerivAt.const_mul (u + v) (hasDerivAt_pow 2 t)) 2
  have h3 : HasDerivAt (fun x : ℝ => u * v * x) (u * v * 1) t :=
    HasDerivAt.const_mul (u * v) (hasDerivAt_id t)
  have h := HasDerivAt.div_const (HasDerivAt.sub (HasDerivAt.add h1 h2) h3) s
  convert h using 1
  ring

/-- Paper Lemma 7.3 (i), as a lower bound for the integral over a larger interval. -/
private theorem lev_pair_integral (u v s lo hi : ℝ) (huv : v < u) (hs : 0 < s) (hlo : lo ≤ v)
    (hhi : u ≤ hi) :
    (u - v) ^ 3 / (6 * s) ≤ ∫ t in lo..hi, max (u - t) 0 * max (t - v) 0 / s := by
  have hcont : Continuous (fun t : ℝ => max (u - t) 0 * max (t - v) 0 / s) := by fun_prop
  have heq : ∫ t in v..u, max (u - t) 0 * max (t - v) 0 / s = (u - v) ^ 3 / (6 * s) := by
    rw [intervalIntegral.integral_congr (g := fun t => (u - t) * (t - v) / s)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => lev_hasDerivAt u v s t)
        ((by fun_prop : Continuous (fun t : ℝ => (u - t) * (t - v) / s)).intervalIntegrable _ _)]
      field_simp
      ring
    · intro t ht
      rw [Set.uIcc_of_le huv.le] at ht
      simp only
      rw [max_eq_left (by linarith [ht.2]), max_eq_left (by linarith [ht.1])]
  rw [← heq]
  refine intervalIntegral.integral_mono_interval hlo huv.le hhi
    (Filter.Eventually.of_forall fun t => ?_) (hcont.intervalIntegrable _ _)
  simp only [Pi.zero_apply]
  exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hs.le

private theorem lev_indicator_integrable (p q lo hi : ℝ) (hlohi : lo ≤ hi) :
    IntervalIntegrable ((Set.Ico p q).indicator (1 : ℝ → ℝ)) MeasureTheory.volume lo hi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlohi]
  exact (MeasureTheory.integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).indicator
    measurableSet_Ico

/-- Paper Lemma 7.3 (ii). -/
private theorem lev_indicator_integral (p q lo hi : ℝ) (hlohi : lo ≤ hi) (hp : lo < p)
    (hq : q ≤ hi) :
    ∫ t in lo..hi, (Set.Ico p q).indicator (1 : ℝ → ℝ) t = max (q - p) 0 := by
  rw [intervalIntegral.integral_of_le hlohi,
    MeasureTheory.integral_indicator_one measurableSet_Ico,
    MeasureTheory.measureReal_restrict_apply measurableSet_Ico]
  have hsub : Set.Ico p q ∩ Set.Ioc lo hi = Set.Ico p q := by
    refine Set.inter_eq_left.mpr fun t ht => ⟨hp.trans_le ht.1, ht.2.le.trans hq⟩
  rw [hsub, Real.volume_real_Ico]

/-- Paper Lemma 7.3 (iii). -/
private theorem lev_sum_pos_part (f : BoolCube n → ℝ) (j : Fin n) :
    ∑ x, max (f x - f (flipCoord x j)) 0 = (∑ x, |f x - f (flipCoord x j)|) / 2 := by
  have hsym : ∑ x, max (f (flipCoord x j) - f x) 0 = ∑ x, max (f x - f (flipCoord x j)) 0 := by
    have h := sum_flipSet {j} (fun x => max (f x - f (flipCoord x j)) 0)
    simp only [flipSet_singleton, flipCoord_flipCoord] at h
    exact h
  have h2 : ∑ x, |f x - f (flipCoord x j)| =
      ∑ x, max (f x - f (flipCoord x j)) 0 + ∑ x, max (f (flipCoord x j) - f x) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub]
  rw [h2, hsym]
  ring

private theorem lev_bCount (f : BoolCube n → ℝ) (t : ℝ) (j : Fin n) :
    (bCount (lev_lev f t) j : ℝ) =
      ∑ x, (Set.Ico (f (flipCoord x j)) (f x)).indicator (1 : ℝ → ℝ) t := by
  rw [bCount, Finset.natCast_card_filter, lev_lev, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : t < f x <;> by_cases h2 : f (flipCoord x j) ≤ t <;>
    simp [h1, h2, not_lt.mpr]

private theorem lev_ii_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (lo hi : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume lo hi) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) MeasureTheory.volume lo hi := by
  have h' := IntervalIntegrable.sum s h
  convert h' using 1
  ext t
  simp [Finset.sum_apply]

/-- Paper Proposition 7.4: the integrated all-pairs inequality. -/
private theorem integrated_all_pairs (f : BoolCube n → ℝ) (a : BoolCube n → Fin n → ℝ)
    (ha : ∀ x, IsRow f x (a x)) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
    ∑ x, ∑ y, (if f y < f x then
        (f x - f y) ^ 3 / (6 * ∑ j ∈ diffSet x y, w j * a x j * a y j) else 0) ≤
      (4 : ℝ) ^ (n - 1) * ∑ j, meanAbsInc f j / w j := by
  set B : ℝ := ∑ x, |f x| + 1 with hB
  have hfB : ∀ x, -B < f x ∧ f x < B := by
    intro x
    have h := Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ x)
    constructor <;> linarith [neg_abs_le (f x), le_abs_self (f x)]
  have hB0 : 0 < B := by
    rw [hB]; linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => abs_nonneg (f x)]
  have hlohi : -B ≤ B := by linarith
  have hTc : ∀ x y, Continuous (lev_T f a w x y) := by
    intro x y
    unfold lev_T
    by_cases h : f y < f x
    · simp only [h, ↓reduceIte]
      fun_prop
    · simp only [h, ↓reduceIte]
      exact continuous_const
  have h1 : ∀ x y, (if f y < f x then
      (f x - f y) ^ 3 / (6 * ∑ j ∈ diffSet x y, w j * a x j * a y j) else 0) ≤
      ∫ t in (-B)..B, lev_T f a w x y t := by
    intro x y
    by_cases h : f y < f x
    · simp only [lev_T, h, ↓reduceIte]
      exact lev_pair_integral (f x) (f y) _ (-B) B h (row_overlap_pos f a ha w hw x y h)
        (hfB y).1.le (hfB x).2.le
    · simp [lev_T, h]
  set R : ℝ → ℝ := fun t => ∑ j, ∑ x,
    (2 : ℝ) ^ (n - 1) / w j * (Set.Ico (f (flipCoord x j)) (f x)).indicator (1 : ℝ → ℝ) t
    with hRdef
  have hR : ∀ t, (2 : ℝ) ^ (n - 1) * ∑ j, (bCount (lev_lev f t) j : ℝ) / w j = R t := by
    intro t
    simp only [hRdef, lev_bCount, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have hRi : ∀ j x, IntervalIntegrable (fun t => (2 : ℝ) ^ (n - 1) / w j *
      (Set.Ico (f (flipCoord x j)) (f x)).indicator (1 : ℝ → ℝ) t) MeasureTheory.volume (-B) B :=
    fun j x => (lev_indicator_integrable _ _ _ _ hlohi).const_mul _
  have hRi' : ∀ j, IntervalIntegrable (fun t => ∑ x, (2 : ℝ) ^ (n - 1) / w j *
      (Set.Ico (f (flipCoord x j)) (f x)).indicator (1 : ℝ → ℝ) t) MeasureTheory.volume (-B) B :=
    fun j => lev_ii_sum _ _ _ _ fun x _ => hRi j x
  have hRint : IntervalIntegrable R MeasureTheory.volume (-B) B :=
    lev_ii_sum _ _ _ _ fun j _ => hRi' j
  have hRval : ∫ t in (-B)..B, R t = ∑ j, ∑ x,
      (2 : ℝ) ^ (n - 1) / w j * max (f x - f (flipCoord x j)) 0 := by
    rw [hRdef, intervalIntegral.integral_finsetSum fun j _ => hRi' j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum fun x _ => hRi j x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,
      lev_indicator_integral _ _ _ _ hlohi (hfB _).1 (hfB x).2.le]
  have hLi : ∀ x, IntervalIntegrable (fun t => ∑ y, lev_T f a w x y t)
      MeasureTheory.volume (-B) B :=
    fun x => lev_ii_sum _ _ _ _ fun y _ => (hTc x y).intervalIntegrable _ _
  have hLint : ∫ t in (-B)..B, ∑ x, ∑ y, lev_T f a w x y t =
      ∑ x, ∑ y, ∫ t in (-B)..B, lev_T f a w x y t := by
    rw [intervalIntegral.integral_finsetSum fun x _ => hLi x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum fun y _ => (hTc x y).intervalIntegrable _ _]
  have hmain : ∫ t in (-B)..B, ∑ x, ∑ y, lev_T f a w x y t ≤ ∫ t in (-B)..B, R t :=
    intervalIntegral.integral_mono_on hlohi (lev_ii_sum _ _ _ _ fun x _ => hLi x) hRint
      fun t _ => (lev_level f a ha w hw t).trans_eq (hR t)
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y).trans ?_
  rw [← hLint]
  refine hmain.trans (le_of_eq ?_)
  rw [hRval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, lev_sum_pos_part, meanAbsInc]
  have hn : 1 ≤ n := j.pos
  have h4 : (4 : ℝ) ^ (n - 1) = 2 ^ (n - 1) * 2 ^ (n - 1) := by
    rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [h4, h2]
  have hw0 : w j ≠ 0 := (hw j).ne'
  field_simp

/-! ### Lemma 5.3 -/

/-- Cauchy–Schwarz over the pairs, without square roots. -/
private theorem wt_cs_pairs {α β : Type*} (A : Finset α) (B : Finset β) (v : α → ℝ) (u : β → ℝ)
    (s : α → β → ℝ) (hs : ∀ x ∈ A, ∀ y ∈ B, 0 < s x y) :
    (∑ x ∈ A, ∑ y ∈ B, v x * u y) ^ 2 ≤
      (∑ x ∈ A, ∑ y ∈ B, v x ^ 2 * u y ^ 2 * s x y) * ∑ x ∈ A, ∑ y ∈ B, (s x y)⁻¹ := by
  simp only [← Finset.sum_product']
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_)
  · have := hs p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    positivity
  · have := hs p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    positivity
  · have := hs p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    apply le_of_eq
    field_simp

/-- Exchanging the order of summation in the first factor of Lemma 5.3. -/
private theorem wt_regroup {α β : Type*} (A : Finset α) (B : Finset β) (v : α → ℝ) (u : β → ℝ)
    (lam : α → Fin n → ℝ) (mu : β → Fin n → ℝ) (w : Fin n → ℝ) :
    ∑ x ∈ A, ∑ y ∈ B, v x ^ 2 * u y ^ 2 * ∑ j, w j * lam x j * mu y j =
      ∑ j, w j * (∑ x ∈ A, v x ^ 2 * lam x j) * ∑ y ∈ B, u y ^ 2 * mu y j := by
  have h1 : ∀ x y, v x ^ 2 * u y ^ 2 * ∑ j, w j * lam x j * mu y j =
      ∑ j, w j * (v x ^ 2 * lam x j) * (u y ^ 2 * mu y j) := by
    intro x y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ j, w j * (∑ x ∈ A, v x ^ 2 * lam x j) * ∑ y ∈ B, u y ^ 2 * mu y j =
      ∑ x ∈ A, ∑ y ∈ B, w j * (v x ^ 2 * lam x j) * (u y ^ 2 * mu y j) := by
    intro j
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1, h2]
  calc _ = ∑ x ∈ A, ∑ j, ∑ y ∈ B, w j * (v x ^ 2 * lam x j) * (u y ^ 2 * mu y j) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- If `a ≤ b + c ε` for every `ε > 0`, where `c ≥ 0`, then `a ≤ b`. -/
private theorem wt_le_of_forall_eps (a b c : ℝ) (hc : 0 ≤ c) (h : ∀ ε : ℝ, 0 < ε → a ≤ b + c * ε) :
    a ≤ b := by
  by_contra hcon
  rw [not_le] at hcon
  have hδ : 0 < a - b := sub_pos.mpr hcon
  have hε : 0 < (a - b) / (2 * (c + 1)) := by positivity
  have h1 := h _ hε
  have h2 : c * ((a - b) / (2 * (c + 1))) < a - b := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem remove_weights {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.Nonempty)
    (hB : B.Nonempty) (lam : α → Fin n → ℝ) (mu : β → Fin n → ℝ)
    (hlam : ∀ x ∈ A, ∀ j, 0 ≤ lam x j) (hmu : ∀ y ∈ B, ∀ j, 0 ≤ mu y j)
    (J : α → β → Finset (Fin n)) (C : ℝ)
    (h1 : ∀ w : Fin n → ℝ, (∀ j, 0 < w j) → ∀ x ∈ A, ∀ y ∈ B,
      0 < ∑ j ∈ J x y, w j * lam x j * mu y j)
    (h2 : ∀ w : Fin n → ℝ, (∀ j, 0 < w j) →
      ∑ x ∈ A, ∑ y ∈ B, (∑ j ∈ J x y, w j * lam x j * mu y j)⁻¹ ≤ C * ∑ j, (w j)⁻¹) :
    (∀ x ∈ A, 0 < ∑ j, lam x j) ∧ (∀ y ∈ B, 0 < ∑ j, mu y j) ∧
      (∑ x ∈ A, (∑ j, lam x j)⁻¹) * (∑ y ∈ B, (∑ j, mu y j)⁻¹) ≤ C := by
  have hone : ∀ j : Fin n, (0 : ℝ) < (fun _ => (1 : ℝ)) j := fun _ => one_pos
  have hlpos : ∀ x ∈ A, 0 < ∑ j, lam x j := by
    intro x hx
    obtain ⟨y, hy⟩ := hB
    by_contra hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hlam x hx j)).mp
      (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ => hlam x hx j))
    have := h1 _ hone x hx y hy
    simp [h0] at this
  have hmpos : ∀ y ∈ B, 0 < ∑ j, mu y j := by
    intro y hy
    obtain ⟨x, hx⟩ := hA
    by_contra hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hmu y hy j)).mp
      (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ => hmu y hy j))
    have := h1 _ hone x hx y hy
    simp [h0] at this
  refine ⟨hlpos, hmpos, ?_⟩
  -- notation
  set v : α → ℝ := fun x => (∑ j, lam x j)⁻¹ with hv
  set u : β → ℝ := fun y => (∑ j, mu y j)⁻¹ with hu
  set X : Fin n → ℝ := fun j => ∑ x ∈ A, v x ^ 2 * lam x j with hX
  set Y : Fin n → ℝ := fun j => ∑ y ∈ B, u y ^ 2 * mu y j with hY
  have hvpos : ∀ x ∈ A, 0 < v x := fun x hx => inv_pos.mpr (hlpos x hx)
  have hupos : ∀ y ∈ B, 0 < u y := fun y hy => inv_pos.mpr (hmpos y hy)
  have hVA : 0 < ∑ x ∈ A, v x := Finset.sum_pos hvpos hA
  have hVB : 0 < ∑ y ∈ B, u y := Finset.sum_pos hupos hB
  have hX0 : ∀ j, 0 ≤ X j := fun j =>
    Finset.sum_nonneg fun x hx => mul_nonneg (sq_nonneg _) (hlam x hx j)
  have hY0 : ∀ j, 0 ≤ Y j := fun j =>
    Finset.sum_nonneg fun y hy => mul_nonneg (sq_nonneg _) (hmu y hy j)
  have hsumX : ∑ j, X j = ∑ x ∈ A, v x := by
    simp only [hX]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.mul_sum, hv]
    have := (hlpos x hx).ne'
    field_simp
  have hsumY : ∑ j, Y j = ∑ y ∈ B, u y := by
    simp only [hY]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.mul_sum, hu]
    have := (hmpos y hy).ne'
    field_simp
  set V := (∑ x ∈ A, v x) * ∑ y ∈ B, u y with hV
  have hVpos : 0 < V := mul_pos hVA hVB
  -- Step 1
  have step1 : ∀ w : Fin n → ℝ, (∀ j, 0 < w j) →
      V ^ 2 ≤ C * (∑ j, w j * X j * Y j) * ∑ j, (w j)⁻¹ := by
    intro w hw
    have hs := h1 w hw
    have hcs := wt_cs_pairs A B v u (fun x y => ∑ j ∈ J x y, w j * lam x j * mu y j) hs
    rw [← Finset.sum_mul_sum] at hcs
    have hfirst : ∑ x ∈ A, ∑ y ∈ B, v x ^ 2 * u y ^ 2 * ∑ j ∈ J x y, w j * lam x j * mu y j ≤
        ∑ j, w j * X j * Y j := by
      rw [show (∑ j, w j * X j * Y j) =
          ∑ x ∈ A, ∑ y ∈ B, v x ^ 2 * u y ^ 2 * ∑ j, w j * lam x j * mu y j from
          (wt_regroup A B v u lam mu w).symm]
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => mul_nonneg (mul_nonneg (hw j).le (hlam x hx j)) (hmu y hy j)
    have hsec := h2 w hw
    have hsec0 : 0 ≤ ∑ x ∈ A, ∑ y ∈ B, (∑ j ∈ J x y, w j * lam x j * mu y j)⁻¹ :=
      Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => (inv_pos.mpr (hs x hx y hy)).le
    have hfirst0 : 0 ≤ ∑ x ∈ A, ∑ y ∈ B, v x ^ 2 * u y ^ 2 *
        ∑ j ∈ J x y, w j * lam x j * mu y j :=
      Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
        mul_nonneg (by positivity) (hs x hx y hy).le
    have hXY0 : 0 ≤ ∑ j, w j * X j * Y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw j).le (hX0 j)) (hY0 j)
    calc V ^ 2 ≤ _ := hcs
      _ ≤ (∑ j, w j * X j * Y j) * (C * ∑ j, (w j)⁻¹) :=
          mul_le_mul hfirst hsec hsec0 hXY0
      _ = C * (∑ j, w j * X j * Y j) * ∑ j, (w j)⁻¹ := by ring
  -- C is positive
  have hC : 0 < C := by
    obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy⟩ := hB
    have hs := h1 _ hone x hx y hy
    have hsec := h2 _ hone
    have hpos : 0 < ∑ x ∈ A, ∑ y ∈ B, (∑ j ∈ J x y, (fun _ => (1 : ℝ)) j * lam x j * mu y j)⁻¹ :=
      Finset.sum_pos (fun x hx => Finset.sum_pos (fun y hy => inv_pos.mpr (h1 _ hone x hx y hy))
        ⟨y, hy⟩) ⟨x, hx⟩
    simp only [inv_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsec hpos
    by_contra hC
    have : C * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hC) (Nat.cast_nonneg n)
    linarith
  -- Step 2
  set r : Fin n → ℝ := fun j => Real.sqrt (X j * Y j) with hr
  set R := ∑ j, r j with hR
  have hr0 : ∀ j, 0 ≤ r j := fun j => Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => hr0 j
  have step2 : V ^ 2 ≤ C * R ^ 2 := by
    refine wt_le_of_forall_eps _ _ (C * R * n) (by positivity) fun ε hε => ?_
    have hw : ∀ j, 0 < (fun j => (r j + ε)⁻¹) j := fun j => inv_pos.mpr (by linarith [hr0 j])
    have h := step1 _ hw
    have hA1 : ∑ j, (r j + ε)⁻¹ * X j * Y j ≤ R := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hrj : r j ^ 2 = X j * Y j := Real.sq_sqrt (mul_nonneg (hX0 j) (hY0 j))
      rw [mul_assoc, ← hrj, inv_mul_le_iff₀ (by linarith [hr0 j])]
      nlinarith [hr0 j]
    have hA2 : ∑ j, (r j + ε)⁻¹⁻¹ = R + n * ε := by
      simp only [inv_inv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hR]
    rw [hA2] at h
    calc V ^ 2 ≤ C * (∑ j, (r j + ε)⁻¹ * X j * Y j) * (R + n * ε) := h
      _ ≤ C * R * (R + n * ε) := by gcongr
      _ = C * R ^ 2 + C * R * n * ε := by ring
  -- Step 3
  have step3 : R ^ 2 ≤ V := by
    rw [hV, ← hsumX, ← hsumY]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hX0 j) (fun j _ => hY0 j)
      fun j _ => (Real.sq_sqrt (mul_nonneg (hX0 j) (hY0 j))).le
  have : V * V ≤ C * V := by nlinarith
  exact le_of_mul_le_mul_right this hVpos

/-! ### Section 7: the third-moment inequality and the mean absolute increments -/

/-- A row of `f` is a row of `-f`. -/
private theorem mom_isRow_neg (f : BoolCube n → ℝ) (x : BoolCube n) (a : Fin n → ℝ)
    (ha : IsRow f x a) : IsRow (fun y => -f y) x a := by
  refine ⟨ha.1, fun S => ?_⟩
  have h := ha.2 S
  dsimp only
  rwa [show -f x - -f (flipSet x S) = -(f x - f (flipSet x S)) by ring, abs_neg]

private theorem mom_meanAbsInc_neg (f : BoolCube n → ℝ) (j : Fin n) :
    meanAbsInc (fun y => -f y) j = meanAbsInc f j := by
  unfold meanAbsInc
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show -f x - -f (flipCoord x j) = -(f x - f (flipCoord x j)) by ring, abs_neg]

/-- The third-moment inequality (paper (7.7)), multiplied by `4 ^ n`. -/
private theorem mom_third_moment (f : BoolCube n → ℝ) (K M : ℝ) (a : BoolCube n → Fin n → ℝ)
    (ha : ∀ x, IsRow f x (a x)) (hK : ∀ x, ∑ i, a x i ≤ K) (hM0 : 0 ≤ M)
    (hM : ∀ k, meanAbsInc f k ≤ M) (r : ℝ) :
    (∑ x, max (f x - r) 0 ^ 3) * ((Finset.univ.filter fun x => f x ≤ r).card : ℝ) ≤
      6 * (4 : ℝ) ^ (n - 1) * M * K ^ 2 := by
  set A := Finset.univ.filter fun x => r < f x with hAdef
  set B := Finset.univ.filter fun x => f x ≤ r with hBdef
  have hsum : ∑ x, max (f x - r) 0 ^ 3 = ∑ x ∈ A, (f x - r) ^ 3 := by
    rw [hAdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : r < f x
    · rw [ite_eq_left_iff.mpr (fun h' => absurd h h'), max_eq_left (by linarith)]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), max_eq_right (by linarith)]
      norm_num
  have hRHS0 : 0 ≤ 6 * (4 : ℝ) ^ (n - 1) * M * K ^ 2 := by positivity
  rw [hsum]
  by_cases hA : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simpa using hRHS0
  by_cases hB : B.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simpa using hRHS0
  have hA' : ∀ x ∈ A, r < f x := fun x hx => (Finset.mem_filter.mp hx).2
  have hB' : ∀ y ∈ B, f y ≤ r := fun y hy => (Finset.mem_filter.mp hy).2
  have hcube : ∀ x ∈ A, 0 < (f x - r) ^ 3 := fun x hx => pow_pos (sub_pos.mpr (hA' x hx)) 3
  set C := 6 * (4 : ℝ) ^ (n - 1) * M with hCdef
  have hterm : ∀ (w : Fin n → ℝ), ∀ x y,
      ∑ j ∈ diffSet x y, w j * (a x j / (f x - r) ^ 3) * a y j =
        (∑ j ∈ diffSet x y, w j * a x j * a y j) / (f x - r) ^ 3 := by
    intro w x y
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ w : Fin n → ℝ, (∀ j, 0 < w j) → ∀ x ∈ A, ∀ y ∈ B,
      0 < ∑ j ∈ diffSet x y, w j * (a x j / (f x - r) ^ 3) * a y j := by
    intro w hw x hx y hy
    rw [hterm]
    exact div_pos (row_overlap_pos f a ha w hw x y
      (lt_of_le_of_lt (hB' y hy) (hA' x hx))) (hcube x hx)
  have h2 : ∀ w : Fin n → ℝ, (∀ j, 0 < w j) →
      ∑ x ∈ A, ∑ y ∈ B, (∑ j ∈ diffSet x y, w j * (a x j / (f x - r) ^ 3) * a y j)⁻¹ ≤
        C * ∑ j, (w j)⁻¹ := by
    intro w hw
    set T : BoolCube n → BoolCube n → ℝ := fun x y => if f y < f x then
      (f x - f y) ^ 3 / (6 * ∑ j ∈ diffSet x y, w j * a x j * a y j) else 0 with hT
    have hT0 : ∀ x y, 0 ≤ T x y := by
      intro x y
      by_cases h : f y < f x
      · have hs := row_overlap_pos f a ha w hw x y h
        rw [hT]
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]
        have : 0 < f x - f y := sub_pos.mpr h
        positivity
      · rw [hT]
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    have hint := integrated_all_pairs f a ha w hw
    calc ∑ x ∈ A, ∑ y ∈ B, (∑ j ∈ diffSet x y, w j * (a x j / (f x - r) ^ 3) * a y j)⁻¹
        ≤ ∑ x ∈ A, ∑ y ∈ B, 6 * T x y := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
          have hxy : f y < f x := lt_of_le_of_lt (hB' y hy) (hA' x hx)
          have hs := row_overlap_pos f a ha w hw x y hxy
          rw [hterm, inv_div, hT]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h' => absurd hxy h')]
          rw [show 6 * ((f x - f y) ^ 3 / (6 * ∑ j ∈ diffSet x y, w j * a x j * a y j)) =
              (f x - f y) ^ 3 / ∑ j ∈ diffSet x y, w j * a x j * a y j by
            field_simp]
          gcongr
          · linarith [hA' x hx]
          · linarith [hB' y hy]
      _ = 6 * ∑ x ∈ A, ∑ y ∈ B, T x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ ≤ 6 * ∑ x, ∑ y, T x y := by
          gcongr
          refine (Finset.sum_le_sum fun x _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              fun x _ _ => Finset.sum_nonneg fun y _ => hT0 x y)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
            fun y _ _ => hT0 x y
      _ ≤ 6 * ((4 : ℝ) ^ (n - 1) * ∑ j, meanAbsInc f j / w j) := by
          gcongr
      _ ≤ 6 * ((4 : ℝ) ^ (n - 1) * ∑ j, M * (w j)⁻¹) := by
          gcongr with j
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hM j) (inv_pos.mpr (hw j)).le
      _ = C * ∑ j, (w j)⁻¹ := by
          rw [hCdef, ← Finset.mul_sum]
          ring
  have hlam0 : ∀ x ∈ A, ∀ j, 0 ≤ a x j / (f x - r) ^ 3 :=
    fun x hx j => div_nonneg ((ha x).1 j) (hcube x hx).le
  have hmu0 : ∀ y ∈ B, ∀ j, 0 ≤ a y j := fun y _ j => (ha y).1 j
  obtain ⟨-, hBpos, hprod⟩ := remove_weights A B hA hB (fun x j => a x j / (f x - r) ^ 3) a
    hlam0 hmu0 diffSet C h1 h2
  obtain ⟨y0, hy0⟩ := hB
  have hKpos : 0 < K := lt_of_lt_of_le (hBpos y0 hy0) (hK y0)
  have hApos : ∀ x ∈ A, 0 < ∑ j, a x j := by
    intro x hx
    obtain ⟨y, hy⟩ : B.Nonempty := ⟨y0, hy0⟩
    have := h1 (fun _ => 1) (fun _ => one_pos) x hx y hy
    rw [hterm] at this
    have h' := (div_pos_iff_of_pos_right (hcube x hx)).mp this
    by_contra hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (ha x).1 j)).mp
      (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ => (ha x).1 j))
    have : ∑ j ∈ diffSet x y, (fun _ => (1 : ℝ)) j * a x j * a y j = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [h0 j (Finset.mem_univ j)]
    linarith
  have hfirst : (∑ x ∈ A, (f x - r) ^ 3) / K ≤
      ∑ x ∈ A, (∑ j, a x j / (f x - r) ^ 3)⁻¹ := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_div, inv_div]
    exact div_le_div_of_nonneg_left (hcube x hx).le (hApos x hx) (hK x)
  have hsecond : (B.card : ℝ) / K ≤ ∑ y ∈ B, (∑ j, a y j)⁻¹ := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    exact inv_anti₀ (hBpos y hy) (hK y)
  have hS0 : 0 ≤ ∑ x ∈ A, (f x - r) ^ 3 := Finset.sum_nonneg fun x hx => (hcube x hx).le
  have hmul : (∑ x ∈ A, (f x - r) ^ 3) / K * ((B.card : ℝ) / K) ≤ C :=
    (mul_le_mul hfirst hsecond (by positivity)
      (Finset.sum_nonneg fun x hx => (inv_pos.mpr (by
        rw [← Finset.sum_div]; exact div_pos (hApos x hx) (hcube x hx))).le)).trans hprod
  have : (∑ x ∈ A, (f x - r) ^ 3) * (B.card : ℝ) =
      (∑ x ∈ A, (f x - r) ^ 3) / K * ((B.card : ℝ) / K) * K ^ 2 := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hmul (sq_nonneg K)

/-- Paper Lemma 7.9 in sum form: `(∑ z²)³ ≤ #s (∑ |z|³)²`. -/
private theorem mom_moments {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    (∑ i ∈ s, z i ^ 2) ^ 3 ≤ s.card * (∑ i ∈ s, |z i| ^ 3) ^ 2 := by
  have h1 : (∑ i ∈ s, z i ^ 2) ^ 2 ≤ (∑ i ∈ s, |z i|) * ∑ i ∈ s, |z i| ^ 3 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => abs_nonneg _)
      (fun i _ => by positivity) fun i _ => by
        rw [← sq_abs (z i)]
        apply le_of_eq
        ring
  have h2 : (∑ i ∈ s, |z i|) ^ 2 ≤ s.card * ∑ i ∈ s, z i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |z i|)
    simpa only [sq_abs] using this
  set P := ∑ i ∈ s, z i ^ 2
  set Q := ∑ i ∈ s, |z i| ^ 3
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : P ^ 4 ≤ s.card * P * Q ^ 2 := by
    calc P ^ 4 = (P ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i ∈ s, |z i|) * Q) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = (∑ i ∈ s, |z i|) ^ 2 * Q ^ 2 := by ring
      _ ≤ (s.card * P) * Q ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rcases hP0.eq_or_lt with hP | hP
  · rw [← hP]
    norm_num
    positivity
  · have : P ^ 3 * P ≤ (s.card * Q ^ 2) * P := by nlinarith
    exact le_of_mul_le_mul_right this hP

/-- The variance is at most the mean square deviation from any number (paper (2.3)). -/
private theorem mom_var_le (f : BoolCube n → ℝ) (m : ℝ) :
    boolVariance f ≤ (∑ x, (f x - m) ^ 2) / 2 ^ n := by
  rw [boolVariance, expect_eq_sum_div_two_pow, expect_eq_sum_div_two_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  set μ := (∑ y, f y) / 2 ^ n with hμ
  have h0 : ∑ x, (f x - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_boolCube, nsmul_eq_mul,
      hμ]
    field_simp
    push_cast
    ring
  have hexp : ∀ x, (f x - m) ^ 2 = (f x - μ) ^ 2 + (2 * (μ - m) * (f x - μ) + (μ - m) ^ 2) := by
    intro x
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
  have : 0 ≤ ∑ _x : BoolCube n, (μ - m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- A median (paper Lemma 7.8). -/
private theorem mom_median (f : BoolCube n → ℝ) : ∃ m : ℝ,
    (2 : ℝ) ^ n ≤ 2 * ((Finset.univ.filter fun x => f x ≤ m).card : ℝ) ∧
    (2 : ℝ) ^ n ≤ 2 * ((Finset.univ.filter fun x => m ≤ f x).card : ℝ) := by
  classical
  have hcard : (Finset.univ : Finset (BoolCube n)).card = 2 ^ n := by
    rw [Finset.card_univ, card_boolCube]
  set T := Finset.univ.filter fun z =>
    2 ^ n ≤ 2 * (Finset.univ.filter fun x => f x ≤ f z).card with hTdef
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hT : T.Nonempty := by
    refine ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun x _ => hx0 x (Finset.mem_univ x), hcard]
    omega
  obtain ⟨xm, hxmT, hxm⟩ := Finset.exists_min_image T f hT
  refine ⟨f xm, ?_, ?_⟩
  · have := (Finset.mem_filter.mp hxmT).2
    exact_mod_cast this
  · by_contra hcon
    rw [not_le] at hcon
    have hlt : 2 * (Finset.univ.filter fun x => f xm ≤ f x).card < 2 ^ n := by
      exact_mod_cast hcon
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BoolCube n))) (fun x => f xm ≤ f x)
    rw [hcard] at hsplit
    set L := Finset.univ.filter fun x => f x < f xm with hLdef
    have hL : (Finset.univ.filter fun x => ¬ f xm ≤ f x) = L := by
      ext x
      simp [hLdef, not_le]
    rw [hL] at hsplit
    have hLne : L.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨x1, hx1L, hx1⟩ := Finset.exists_max_image L f hLne
    have hx1lt : f x1 < f xm := (Finset.mem_filter.mp hx1L).2
    have heq : (Finset.univ.filter fun x => f x ≤ f x1) = L := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLdef]
      constructor
      · intro h
        exact lt_of_le_of_lt h hx1lt
      · intro h
        exact hx1 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hx1T : x1 ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [heq]
      omega
    have := hxm x1 hx1T
    linarith

/-- `|ξ|³ = (ξ⁺)³ + ((-ξ)⁺)³` (paper (7.2)). -/
private theorem mom_abs_cube (ξ : ℝ) : |ξ| ^ 3 = max ξ 0 ^ 3 + max (-ξ) 0 ^ 3 := by
  rcases le_total 0 ξ with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]
    ring

private theorem mean_abs_increment (f : BoolCube n → ℝ) (K : ℝ) (a : BoolCube n → Fin n → ℝ)
    (ha : ∀ x, IsRow f x (a x)) (hK : ∀ x, ∑ i, a x i ≤ K) (hn : 0 < n) :
    ∃ j : Fin n, boolVariance f ^ 3 ≤ 36 * K ^ 4 * meanAbsInc f j ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (meanAbsInc f) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  set M := meanAbsInc f j with hMdef
  have hM0 : 0 ≤ M := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hM : ∀ k, meanAbsInc f k ≤ M := fun k => hj k (Finset.mem_univ k)
  obtain ⟨m, hm1, hm2⟩ := mom_median f
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : (4 : ℝ) ^ (n - 1) * 4 = 2 ^ n * 2 ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn, ← mul_pow]
    norm_num
  -- the positive part
  have hpos := mom_third_moment f K M a ha hK hM0 hM m
  have hneg := mom_third_moment (fun y => -f y) K M a (fun x => mom_isRow_neg f x (a x) (ha x))
    hK hM0 (fun k => by rw [mom_meanAbsInc_neg]; exact hM k) (-m)
  have hfilt : (Finset.univ.filter fun x => -f x ≤ -m) =
      Finset.univ.filter fun x => m ≤ f x := by
    ext x
    simp
  rw [hfilt] at hneg
  have hP0 : 0 ≤ ∑ x, max (f x - m) 0 ^ 3 :=
    Finset.sum_nonneg fun x _ => pow_nonneg (le_max_right _ _) 3
  have hQ0 : 0 ≤ ∑ x, max (-f x - -m) 0 ^ 3 :=
    Finset.sum_nonneg fun x _ => pow_nonneg (le_max_right _ _) 3
  have hP : ∑ x, max (f x - m) 0 ^ 3 ≤ 3 * 2 ^ n * M * K ^ 2 := by
    have : (∑ x, max (f x - m) 0 ^ 3) * 2 ^ n ≤ (3 * 2 ^ n * M * K ^ 2) * 2 ^ n := by
      calc (∑ x, max (f x - m) 0 ^ 3) * 2 ^ n
          ≤ (∑ x, max (f x - m) 0 ^ 3) * (2 * ((Finset.univ.filter fun x => f x ≤ m).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hm1 hP0
        _ ≤ 2 * (6 * (4 : ℝ) ^ (n - 1) * M * K ^ 2) := by linarith
        _ = 3 * ((4 : ℝ) ^ (n - 1) * 4) * M * K ^ 2 := by ring
        _ = (3 * 2 ^ n * M * K ^ 2) * 2 ^ n := by rw [h4]; ring
    exact le_of_mul_le_mul_right this hN
  have hQ : ∑ x, max (-f x - -m) 0 ^ 3 ≤ 3 * 2 ^ n * M * K ^ 2 := by
    have : (∑ x, max (-f x - -m) 0 ^ 3) * 2 ^ n ≤ (3 * 2 ^ n * M * K ^ 2) * 2 ^ n := by
      calc (∑ x, max (-f x - -m) 0 ^ 3) * 2 ^ n
          ≤ (∑ x, max (-f x - -m) 0 ^ 3) *
              (2 * ((Finset.univ.filter fun x => m ≤ f x).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hm2 hQ0
        _ ≤ 2 * (6 * (4 : ℝ) ^ (n - 1) * M * K ^ 2) := by linarith
        _ = 3 * ((4 : ℝ) ^ (n - 1) * 4) * M * K ^ 2 := by ring
        _ = (3 * 2 ^ n * M * K ^ 2) * 2 ^ n := by rw [h4]; ring
    exact le_of_mul_le_mul_right this hN
  set S3 := ∑ x, |f x - m| ^ 3 with hS3def
  have hS3 : S3 ≤ 6 * 2 ^ n * M * K ^ 2 := by
    have : S3 = ∑ x, max (f x - m) 0 ^ 3 + ∑ x, max (-f x - -m) 0 ^ 3 := by
      rw [hS3def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mom_abs_cube, show -f x - -m = -(f x - m) by ring]
    linarith
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun x _ => pow_nonneg (abs_nonneg _) 3
  set S2 := ∑ x, (f x - m) ^ 2 with hS2def
  have hvar : boolVariance f ≤ S2 / 2 ^ n := mom_var_le f m
  have hmom : S2 ^ 3 ≤ 2 ^ n * S3 ^ 2 := by
    have := mom_moments (Finset.univ : Finset (BoolCube n)) (fun x => f x - m)
    rwa [Finset.card_univ, card_boolCube, Nat.cast_pow, Nat.cast_ofNat] at this
  have hV0 := boolVariance_nonneg f
  have hdiv : S3 / 2 ^ n ≤ 6 * M * K ^ 2 := by
    rw [div_le_iff₀ hN]
    linarith
  calc boolVariance f ^ 3 ≤ (S2 / 2 ^ n) ^ 3 := pow_le_pow_left₀ hV0 hvar 3
    _ = S2 ^ 3 / (2 ^ n) ^ 3 := by rw [div_pow]
    _ ≤ 2 ^ n * S3 ^ 2 / (2 ^ n) ^ 3 := by gcongr
    _ = (S3 / 2 ^ n) ^ 2 := by field_simp
    _ ≤ (6 * M * K ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
    _ = 36 * K ^ 4 * M ^ 2 := by ring

/-- The product weight `W_u(z) = ∏ᵢ (1 + zᵢ uᵢ) / 2`. -/
private noncomputable def mkv_weight (u : Fin n → ℝ) (z : BoolCube n) : ℝ :=
  ∏ i, (1 + cubeVal (z i) * u i) / 2

private theorem mkv_weight_nonneg (u : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 1) (z : BoolCube n) :
    0 ≤ mkv_weight u z := by
  unfold mkv_weight
  refine Finset.prod_nonneg fun i _ => ?_
  have := abs_le.mp (hu i)
  cases z i <;> simp <;> linarith

private theorem mkv_sum_weight_mul_cubeChi (u : Fin n → ℝ) (V : Finset (Fin n)) :
    ∑ z, mkv_weight u z * cubeChi n V z = ∏ i ∈ V, u i := by
  set g : Fin n → Bool → ℝ :=
    fun i b => (1 + cubeVal b * u i) / 2 * (if i ∈ V then cubeVal b else 1) with hg
  have h : ∀ z : BoolCube n, mkv_weight u z * cubeChi n V z = ∏ i, g i (z i) := by
    intro z
    rw [mkv_weight, cubeChi, ← Fintype.prod_ite_mem V (fun i => cubeVal (z i)),
      ← Finset.prod_mul_distrib]
  calc ∑ z, mkv_weight u z * cubeChi n V z
      = ∑ z : BoolCube n, ∏ i, g i (z i) := Finset.sum_congr rfl fun z _ => h z
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, (if i ∈ V then u i else 1) := Finset.prod_congr rfl fun i _ => by
        by_cases hi : i ∈ V <;> simp [hg, hi] <;> ring
    _ = ∏ i ∈ V, u i := Fintype.prod_ite_mem V u

/-- **Lemma 6.2.** The multilinear extension of a function bounded by `1` on the cube is bounded
by `1` on the solid cube. -/
private theorem ext_bound (h : BoolCube n → ℝ) (hh : ∀ z, |h z| ≤ 1) (u : Fin n → ℝ)
    (hu : ∀ i, |u i| ≤ 1) :
    |∑ V : Finset (Fin n), boolFourierCoeff n h V * ∏ i ∈ V, u i| ≤ 1 := by
  have key : ∑ V : Finset (Fin n), boolFourierCoeff n h V * ∏ i ∈ V, u i =
      ∑ z, mkv_weight u z * h z := by
    calc ∑ V : Finset (Fin n), boolFourierCoeff n h V * ∏ i ∈ V, u i
        = ∑ V : Finset (Fin n), ∑ z, boolFourierCoeff n h V * (mkv_weight u z * cubeChi n V z) :=
          Finset.sum_congr rfl fun V _ => by rw [← Finset.mul_sum, mkv_sum_weight_mul_cubeChi]
      _ = ∑ z, ∑ V : Finset (Fin n), boolFourierCoeff n h V * (mkv_weight u z * cubeChi n V z) :=
          Finset.sum_comm
      _ = ∑ z, mkv_weight u z * h z := Finset.sum_congr rfl fun z _ => by
          rw [← sum_boolFourierCoeff_mul_cubeChi h z, Finset.mul_sum]
          exact Finset.sum_congr rfl fun V _ => by ring
  have hsum : ∑ z, mkv_weight u z = 1 := by
    simpa [cubeChi] using mkv_sum_weight_mul_cubeChi u ∅
  rw [key]
  calc |∑ z, mkv_weight u z * h z| ≤ ∑ z, |mkv_weight u z * h z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, mkv_weight u z := Finset.sum_le_sum fun z _ => by
        rw [abs_mul, abs_of_nonneg (mkv_weight_nonneg u hu z)]
        exact mul_le_of_le_one_right (mkv_weight_nonneg u hu z) (hh z)
    _ = 1 := hsum

/-- Markov's inequality at the endpoint `1`, in absolute value. -/
private theorem mkv_markov (P : Polynomial ℝ) (D : ℕ) (hdeg : P.natDegree ≤ D)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ 1) :
    |(Polynomial.derivative P).eval 1| ≤ (D : ℝ) ^ 2 := by
  have h1 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
    (x := 1) le_rfl (Polynomial.degree_le_of_natDegree_le hdeg) hb
  have h2 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
    (x := 1) (P := -P) le_rfl
    (by rw [Polynomial.degree_neg]; exact Polynomial.degree_le_of_natDegree_le hdeg)
    (fun t ht => by rw [Polynomial.eval_neg, abs_neg]; exact hb t ht)
  simp only [Function.iterate_one, Polynomial.derivative_neg, Polynomial.eval_neg,
    Polynomial.Chebyshev.derivative_T_eval_one] at h1 h2
  push_cast at h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem mkv_cubeChi_one {k : ℕ} (U : Finset (Fin k)) : cubeChi k U (fun _ => true) = 1 := by
  simp [cubeChi]

private theorem mkv_diff_eq {k : ℕ} (G : BoolCube k → ℝ) (b : Fin k) :
    G (fun _ => true) - G (flipCoord (fun _ => true) b) =
      ∑ U, boolFourierCoeff k G U * (if b ∈ U then 2 else 0) := by
  conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi G (fun _ => true),
    ← sum_boolFourierCoeff_mul_cubeChi G (flipCoord (fun _ => true) b)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [cubeChi_flipCoord, mkv_cubeChi_one]
  split_ifs <;> ring

private theorem mkv_sum_diff {k : ℕ} (G : BoolCube k → ℝ) (R : Finset (Fin k)) :
    ∑ b ∈ R, (G (fun _ => true) - G (flipCoord (fun _ => true) b)) =
      2 * ∑ U, boolFourierCoeff k G U * ((U ∩ R).card : ℝ) := by
  simp_rw [mkv_diff_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, Finset.inter_comm]
  ring

/-- The polynomial `t ↦ Σ_U Ĝ(U) t^{|U ∩ R|}`, the multilinear extension of `G` on the line
through the all-true point in the directions of `R`. -/
private noncomputable def mkv_poly {k : ℕ} (G : BoolCube k → ℝ) (R : Finset (Fin k)) :
    Polynomial ℝ :=
  ∑ U, Polynomial.C (boolFourierCoeff k G U) * Polynomial.X ^ (U ∩ R).card

private theorem mkv_poly_eval {k : ℕ} (G : BoolCube k → ℝ) (R : Finset (Fin k)) (t : ℝ) :
    (mkv_poly G R).eval t =
      ∑ U, boolFourierCoeff k G U * ∏ i ∈ U, (if i ∈ R then t else 1) := by
  simp only [mkv_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_ite_mem, Finset.prod_const]

private theorem mkv_poly_deriv {k : ℕ} (G : BoolCube k → ℝ) (R : Finset (Fin k)) :
    (Polynomial.derivative (mkv_poly G R)).eval 1 =
      ∑ U, boolFourierCoeff k G U * ((U ∩ R).card : ℝ) := by
  simp only [mkv_poly, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
  simp

private theorem mkv_poly_natDegree {k : ℕ} (G : BoolCube k → ℝ) (D : ℕ)
    (hdeg : MultilinearDegreeLE k G D) (R : Finset (Fin k)) :
    (mkv_poly G R).natDegree ≤ D := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun U _ => ?_
  by_cases hU : boolFourierCoeff k G U = 0
  · simp [hU]
  · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hle : U.card ≤ D := by
      by_contra hc
      exact hU (hdeg U (Nat.lt_of_not_le hc))
    exact (Finset.card_le_card Finset.inter_subset_left).trans hle

/-- **Lemma 6.3.** The sum of the increments at the all-true point of a function bounded by `1`
of degree at most `D` is at most `4 D²`. -/
private theorem sensitivity_at_one {k : ℕ} (G : BoolCube k → ℝ) (D : ℕ) (hG : ∀ z, |G z| ≤ 1)
    (hdeg : MultilinearDegreeLE k G D) :
    ∑ b : Fin k, |G (fun _ => true) - G (flipCoord (fun _ => true) b)| ≤ 4 * (D : ℝ) ^ 2 := by
  set a : Fin k → ℝ := fun b => G (fun _ => true) - G (flipCoord (fun _ => true) b) with ha
  have hR : ∀ R : Finset (Fin k), |∑ b ∈ R, a b| ≤ 2 * (D : ℝ) ^ 2 := by
    intro R
    rw [ha, mkv_sum_diff, abs_mul, abs_two]
    have hm := mkv_markov (mkv_poly G R) D (mkv_poly_natDegree G D hdeg R) fun t ht => by
      rw [mkv_poly_eval]
      refine ext_bound G hG _ fun i => ?_
      by_cases hi : i ∈ R
      · simpa [hi, abs_le] using ht
      · simp [hi]
    rw [mkv_poly_deriv] at hm
    linarith
  have hsplit : ∑ b, |a b| = ∑ b ∈ Finset.univ.filter (fun b => 0 ≤ a b), a b -
      ∑ b ∈ Finset.univ.filter (fun b => ¬ 0 ≤ a b), a b := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => 0 ≤ a b) (fun b => |a b|),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun b hb => abs_of_nonneg (Finset.mem_filter.mp hb).2
    · exact Finset.sum_congr rfl fun b hb =>
        abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hb).2)
  rw [hsplit]
  have h1 := abs_le.mp (hR (Finset.univ.filter (fun b => 0 ≤ a b)))
  have h2 := abs_le.mp (hR (Finset.univ.filter (fun b => ¬ 0 ≤ a b)))
  linarith [h1.2, h2.1]

/-! ### Fourier degree toolkit -/

private theorem blk_deg_congr {k D : ℕ} {f g : BoolCube k → ℝ} (hfg : ∀ w, f w = g w)
    (hg : MultilinearDegreeLE k g D) : MultilinearDegreeLE k f D := by
  have : f = g := funext hfg
  rwa [this]

private theorem blk_coeff_sum {k : ℕ} {ι : Type*} (s : Finset ι) (g : ι → BoolCube k → ℝ)
    (S : Finset (Fin k)) :
    boolFourierCoeff k (fun w => ∑ i ∈ s, g i w) S = ∑ i ∈ s, boolFourierCoeff k (g i) S := by
  simp only [boolFourierCoeff, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem blk_deg_sum {k D : ℕ} {ι : Type*} (s : Finset ι) (g : ι → BoolCube k → ℝ)
    (h : ∀ i ∈ s, MultilinearDegreeLE k (g i) D) :
    MultilinearDegreeLE k (fun w => ∑ i ∈ s, g i w) D := by
  intro S hS
  rw [blk_coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi S hS

private theorem blk_deg_const_mul {k D : ℕ} (c : ℝ) {g : BoolCube k → ℝ}
    (h : MultilinearDegreeLE k g D) : MultilinearDegreeLE k (fun w => c * g w) D := by
  intro S hS
  rw [boolFourierCoeff_const_mul, h S hS, mul_zero]

private theorem blk_deg_sub {k D : ℕ} {f g : BoolCube k → ℝ} (hf : MultilinearDegreeLE k f D)
    (hg : MultilinearDegreeLE k g D) : MultilinearDegreeLE k (fun w => f w - g w) D := by
  intro S hS
  rw [boolFourierCoeff_sub, hf S hS, hg S hS, sub_zero]

private theorem blk_deg_const {k : ℕ} (c : ℝ) : MultilinearDegreeLE k (fun _ => c) 0 := by
  intro S hS
  have hne : S ≠ ∅ := by
    rintro rfl
    simp at hS
  rw [boolFourierCoeff_const]
  exact ite_eq_right_iff.mpr fun h => absurd h hne

private theorem blk_deg_cubeChi {k : ℕ} (T : Finset (Fin k)) :
    MultilinearDegreeLE k (cubeChi k T) T.card := by
  intro S hS
  have hne : T ≠ S := by
    rintro rfl
    exact lt_irrefl _ hS
  rw [boolFourierCoeff_cubeChi]
  exact ite_eq_right_iff.mpr fun h => absurd h hne

private theorem blk_cubeChi_mul {k : ℕ} (T U : Finset (Fin k)) (w : BoolCube k) :
    cubeChi k T w * cubeChi k U w = cubeChi k (symmDiff T U) w := by
  rw [cubeChi, cubeChi, cubeChi, ← Fintype.prod_ite_mem T, ← Fintype.prod_ite_mem U,
    ← Fintype.prod_ite_mem (symmDiff T U), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [hT, hU, Finset.mem_symmDiff]

private theorem blk_deg_mul {k d e : ℕ} {f g : BoolCube k → ℝ} (hf : MultilinearDegreeLE k f d)
    (hg : MultilinearDegreeLE k g e) :
    MultilinearDegreeLE k (fun w => f w * g w) (d + e) := by
  refine blk_deg_congr (g := fun w => ∑ T, ∑ U,
    (boolFourierCoeff k f T * boolFourierCoeff k g U) * cubeChi k (symmDiff T U) w)
    (fun w => ?_) ?_
  · conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi f w,
      ← sum_boolFourierCoeff_mul_cubeChi g w]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
    rw [← blk_cubeChi_mul]
    ring
  refine blk_deg_sum _ _ fun T _ => blk_deg_sum _ _ fun U _ => ?_
  by_cases hc : boolFourierCoeff k f T * boolFourierCoeff k g U = 0
  · intro S _
    rw [boolFourierCoeff_const_mul, hc, zero_mul]
  · have hT : T.card ≤ d := by
      by_contra h
      exact hc (by rw [hf T (by omega), zero_mul])
    have hU : U.card ≤ e := by
      by_contra h
      exact hc (by rw [hg U (by omega), mul_zero])
    refine blk_deg_const_mul _ ((blk_deg_cubeChi _).mono ?_)
    calc (symmDiff T U).card ≤ (T ∪ U).card := Finset.card_le_card symmDiff_le_sup
      _ ≤ T.card + U.card := Finset.card_union_le _ _
      _ ≤ d + e := add_le_add hT hU

private theorem blk_deg_prod {k : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → BoolCube k → ℝ) (D : ℕ) (h : ∀ i ∈ s, MultilinearDegreeLE k (g i) D) :
    MultilinearDegreeLE k (fun w => ∏ i ∈ s, g i w) (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_mul]
    exact blk_deg_congr (fun w => by simp) (blk_deg_const (k := k) 1)
  | insert a s ha ih =>
    have hm := blk_deg_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem ha, show (s.card + 1) * D = D + s.card * D by ring]
    exact blk_deg_congr (fun w => by rw [Finset.prod_insert ha]) hm

private theorem blk_deg_pow {k D : ℕ} {g : BoolCube k → ℝ} (h : MultilinearDegreeLE k g D) (i : ℕ) :
    MultilinearDegreeLE k (fun w => g w ^ i) (i * D) := by
  induction i with
  | zero =>
    rw [zero_mul]
    exact blk_deg_congr (fun w => by simp) (blk_deg_const (k := k) 1)
  | succ i ih =>
    rw [show (i + 1) * D = i * D + D by ring]
    exact blk_deg_congr (fun w => pow_succ (g w) i) (blk_deg_mul ih h)

private theorem blk_deg_eval {k : ℕ} (P : Polynomial ℝ) {g : BoolCube k → ℝ}
    (h : MultilinearDegreeLE k g 1) :
    MultilinearDegreeLE k (fun w => P.eval (g w)) P.natDegree := by
  refine blk_deg_congr (fun w => Polynomial.eval_eq_sum_range (g w))
    (blk_deg_sum _ _ fun i hi => blk_deg_const_mul _ ((blk_deg_pow h i).mono ?_))
  simp only [Finset.mem_range] at hi
  omega

/-! ### The composed function -/

/-- `cnt_i(w)`: the number of blocks through `i` whose new variable is `-1`. -/
private noncomputable def blk_cnt {k : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin n)
    (w : BoolCube k) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => i ∈ S b), (1 - cubeVal (w b)) / 2

/-- `θ_i(w) = T_m(1 - c cnt_i(w))`. -/
private noncomputable def blk_theta {k : ℕ} (S : Fin k → Finset (Fin n)) (m : ℕ) (c : ℝ) (i : Fin n)
    (w : BoolCube k) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (1 - c * blk_cnt S i w)

/-- The composed function `G(w) = f̃(x_1 θ_1(w), …, x_n θ_n(w))`. -/
private noncomputable def blk_G (f : BoolCube n → ℝ) (x : BoolCube n) {k : ℕ}
    (S : Fin k → Finset (Fin n)) (m : ℕ) (c : ℝ) (w : BoolCube k) : ℝ :=
  ∑ V : Finset (Fin n), boolFourierCoeff n f V * ∏ i ∈ V, (cubeVal (x i) * blk_theta S m c i w)

private theorem blk_deg_cnt {k : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin n) (c : ℝ) :
    MultilinearDegreeLE k (fun w => 1 - c * blk_cnt S i w) 1 := by
  refine blk_deg_sub ((blk_deg_const 1).mono (Nat.zero_le 1)) (blk_deg_const_mul c ?_)
  refine blk_deg_sum _ _ fun b _ => ?_
  refine blk_deg_congr (g := fun w => (1 / 2 : ℝ) * ((fun _ => (1 : ℝ)) w - cubeChi k {b} w))
    (fun w => by simp only [cubeChi_singleton]; ring) (blk_deg_const_mul _ ?_)
  refine blk_deg_sub ((blk_deg_const 1).mono (Nat.zero_le 1)) ?_
  simpa using blk_deg_cubeChi (k := k) {b}

private theorem blk_deg_G (f : BoolCube n → ℝ) (d : ℕ) (hdeg : MultilinearDegreeLE n f d)
    (x : BoolCube n) {k : ℕ} (S : Fin k → Finset (Fin n)) (m : ℕ) (c : ℝ) :
    MultilinearDegreeLE k (blk_G f x S m c) (d * m) := by
  have htheta : ∀ i, MultilinearDegreeLE k (blk_theta S m c i) m := by
    intro i
    have h := blk_deg_eval (Polynomial.Chebyshev.T ℝ (m : ℤ)) (blk_deg_cnt S i c)
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast] at h
    exact h
  refine blk_deg_sum _ _ fun V _ => ?_
  by_cases hV : boolFourierCoeff n f V = 0
  · intro T _
    rw [boolFourierCoeff_const_mul, hV, zero_mul]
  · have hcard : V.card ≤ d := by
      by_contra h
      exact hV (hdeg V (by omega))
    refine blk_deg_const_mul _ ((blk_deg_prod V _ m fun i _ =>
      blk_deg_const_mul (cubeVal (x i)) (htheta i)).mono ?_)
    exact Nat.mul_le_mul_right m hcard

private theorem blk_cnt_nonneg {k : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin n) (w : BoolCube k) :
    0 ≤ blk_cnt S i w := by
  refine Finset.sum_nonneg fun b _ => ?_
  cases w b <;> norm_num

private theorem blk_cnt_le {k : ℕ} (S : Fin k → Finset (Fin n)) (N : ℕ)
    (hN : ∀ i, (Finset.univ.filter fun b => i ∈ S b).card ≤ N) (i : Fin n) (w : BoolCube k) :
    blk_cnt S i w ≤ N := by
  calc blk_cnt S i w ≤ ∑ _b ∈ Finset.univ.filter (fun b => i ∈ S b), (1 : ℝ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        cases w b <;> norm_num
    _ = ((Finset.univ.filter fun b => i ∈ S b).card : ℝ) := by simp
    _ ≤ N := by exact_mod_cast hN i

private theorem blk_cnt_one {k : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin n) :
    blk_cnt S i (fun _ => true) = 0 := by
  simp [blk_cnt]

private theorem blk_cnt_flip {k : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin n) (b : Fin k) :
    blk_cnt S i (flipCoord (fun _ => true) b) = if i ∈ S b then 1 else 0 := by
  have hterm : ∀ b', (1 - cubeVal (flipCoord (fun _ => true) b b')) / 2 =
      if b = b' then (1 : ℝ) else 0 := by
    intro b'
    by_cases h : b' = b
    · subst h
      simp
    · rw [flipCoord_apply_of_ne _ h, ite_eq_right (Ne.symm h)]
      simp
  rw [blk_cnt, Finset.sum_congr rfl fun b' _ => hterm b', Finset.sum_ite_eq]
  simp

private theorem blk_G_one (f : BoolCube n → ℝ) (x : BoolCube n) {k : ℕ} (S : Fin k → Finset (Fin n))
    (m : ℕ) (c : ℝ) : blk_G f x S m c (fun _ => true) = f x := by
  rw [← sum_boolFourierCoeff_mul_cubeChi f x, blk_G]
  refine Finset.sum_congr rfl fun V _ => ?_
  congr 1
  rw [cubeChi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [blk_theta, blk_cnt_one, mul_zero, sub_zero, Polynomial.Chebyshev.T_eval_one, mul_one]

private theorem blk_G_flip (f : BoolCube n → ℝ) (x : BoolCube n) {k : ℕ}
    (S : Fin k → Finset (Fin n)) (m : ℕ) (hm : 1 ≤ m) (b : Fin k) :
    blk_G f x S m (1 - Real.cos (Real.pi / m)) (flipCoord (fun _ => true) b) =
      f (flipSet x (S b)) := by
  rw [← sum_boolFourierCoeff_mul_cubeChi f (flipSet x (S b)), blk_G]
  refine Finset.sum_congr rfl fun V _ => ?_
  congr 1
  rw [cubeChi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [blk_theta, blk_cnt_flip, flipSet_apply]
  by_cases hi : i ∈ S b
  · have hm' : (m : ℝ) ≠ 0 := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      exact this.ne'
    rw [ite_eq_left hi, ite_eq_left hi, mul_one, sub_sub_cancel,
      Polynomial.Chebyshev.T_real_cos]
    rw [show ((m : ℤ) : ℝ) * (Real.pi / m) = Real.pi by push_cast; field_simp, Real.cos_pi,
      cubeVal_not]
    ring
  · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, sub_zero,
      Polynomial.Chebyshev.T_eval_one, mul_one]

private theorem blk_G_bound (f : BoolCube n → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : BoolCube n) {k : ℕ}
    (S : Fin k → Finset (Fin n)) (N m : ℕ)
    (hN : ∀ i, (Finset.univ.filter fun b => i ∈ S b).card ≤ N)
    (hc : (N : ℝ) * (1 - Real.cos (Real.pi / m)) ≤ 2) (w : BoolCube k) :
    |blk_G f x S m (1 - Real.cos (Real.pi / m)) w| ≤ 1 := by
  refine ext_bound f hf _ fun i => ?_
  have hc0 : 0 ≤ 1 - Real.cos (Real.pi / m) := by linarith [Real.cos_le_one (Real.pi / m)]
  have h0 := blk_cnt_nonneg S i w
  have hN' := blk_cnt_le S N hN i w
  have hprod : (1 - Real.cos (Real.pi / m)) * blk_cnt S i w ≤ 2 := by
    calc (1 - Real.cos (Real.pi / m)) * blk_cnt S i w
        ≤ (1 - Real.cos (Real.pi / m)) * N := mul_le_mul_of_nonneg_left hN' hc0
      _ ≤ 2 := by linarith
  have harg : |1 - (1 - Real.cos (Real.pi / m)) * blk_cnt S i w| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith
    · nlinarith
  rw [abs_mul, abs_cubeVal, one_mul]
  exact Polynomial.Chebyshev.abs_eval_T_real_le_one _ harg

private theorem block_ineq (f : BoolCube n → ℝ) (d : ℕ) (hf : ∀ x, |f x| ≤ 1)
    (hdeg : MultilinearDegreeLE n f d) (x : BoolCube n) {k : ℕ} (S : Fin k → Finset (Fin n))
    (N m : ℕ) (hm : 1 ≤ m) (hN : ∀ i, (Finset.univ.filter fun b => i ∈ S b).card ≤ N)
    (hc : (N : ℝ) * (1 - Real.cos (Real.pi / m)) ≤ 2) :
    ∑ b, |f x - f (flipSet x (S b))| ≤ 4 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
  have h := sensitivity_at_one (blk_G f x S m (1 - Real.cos (Real.pi / m))) (d * m)
    (blk_G_bound f hf x S N m hN hc) (blk_deg_G f d hdeg x S m _)
  simp only [blk_G_one, blk_G_flip f x S m hm] at h
  calc ∑ b, |f x - f (flipSet x (S b))| ≤ 4 * ((d * m : ℕ) : ℝ) ^ 2 := h
    _ = 4 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 := by push_cast; ring

/-- A fractional packing of blocks on `Fin n`. -/
private def pak_IsPacking (κ : Finset (Fin n) → ℝ) : Prop :=
  (∀ S, 0 ≤ κ S) ∧ ∀ i, ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), κ S ≤ 1

private theorem pak_sum_kappa_mul (κ : Finset (Fin n) → ℝ) (a : Fin n → ℝ) :
    ∑ S, κ S * ∑ i ∈ S, a i =
      ∑ i, a i * ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), κ S := by
  have h1 : ∀ S : Finset (Fin n), ∑ i ∈ S, a i = ∑ i, if i ∈ S then a i else 0 := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- Linear programming duality between fractional packings and rows (paper Proposition 6.7). -/
private theorem pak_duality (t : Finset (Fin n) → ℝ) (K : ℝ)
    (h : ∀ κ : Finset (Fin n) → ℝ, pak_IsPacking κ → ∑ S, κ S * t S ≤ K) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ K ∧ ∀ S, t S ≤ ∑ i ∈ S, a i := by
  have hK : 0 ≤ K := by simpa using h 0 ⟨fun _ => le_rfl, fun _ => by simp⟩
  set P : Set (Fin n → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ K} with hP
  let φ : (Fin n → ℝ) → (Finset (Fin n) → ℝ) := fun a S => ∑ i ∈ S, a i - t S
  set Q : Set (Finset (Fin n) → ℝ) := {v | ∀ S, 0 ≤ v S} with hQ
  by_contra hne
  have hdisj : Disjoint (φ '' P) Q := by
    rw [Set.disjoint_left]
    rintro v ⟨a, ⟨ha0, haK⟩, rfl⟩ hv
    exact hne ⟨a, ha0, haK, fun S => by have := hv S; simp only [φ] at this; linarith⟩
  have hPconv : Convex ℝ P := by
    intro a ha b hb α β hα hβ hαβ
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := ha.1 i; have := hb.1 i; positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have := ha.2; have := hb.2
      nlinarith
  have hCconv : Convex ℝ (φ '' P) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ α β hα hβ hαβ
    refine ⟨α • a + β • b, hPconv ha hb hα hβ hαβ, ?_⟩
    funext S
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (t S) * hαβ
  have hPclosed : IsClosed P := by
    have : P = (⋂ i, {a : Fin n → ℝ | 0 ≤ a i}) ∩ {a | ∑ i, a i ≤ K} := by
      ext a; simp [hP]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hPcpt : IsCompact P := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => K)).of_isClosed_subset
      hPclosed ?_
    intro a ha
    refine ⟨fun i => ha.1 i, fun i => ?_⟩
    calc a i = ∑ j ∈ {i}, a j := by simp
      _ ≤ ∑ j, a j := Finset.sum_le_sum_of_subset_of_nonneg (by simp)
          (fun j _ _ => ha.1 j)
      _ ≤ K := ha.2
  have hφc : Continuous φ := by
    refine continuous_pi fun S => ?_
    fun_prop
  have hQconv : Convex ℝ Q := by
    intro a ha b hb α β hα hβ _ S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := ha S; have := hb S; positivity
  have hQclosed : IsClosed Q := by
    have : Q = ⋂ S, {v : Finset (Fin n) → ℝ | 0 ≤ v S} := by ext v; simp [hQ]
    rw [this]
    exact isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)
  obtain ⟨F, u, v, hFC, huv, hFQ⟩ :=
    geometric_hahn_banach_compact_closed hCconv (hPcpt.image hφc) hQconv hQclosed hdisj
  let κ : Finset (Fin n) → ℝ := fun S => F fun T => if S = T then 1 else 0
  have hFeq : ∀ w, F w = ∑ S, κ S * w S := by
    intro w
    have := LinearMap.pi_apply_eq_sum_univ F.toLinearMap w
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun S _ => mul_comm _ _
  have hv0 : v < 0 := by simpa using hFQ 0 (by simp [hQ])
  have hκ0 : ∀ S, 0 ≤ κ S := by
    intro S
    by_contra hneg
    push Not at hneg
    have hmem : (v / κ S) • (fun T => if S = T then (1 : ℝ) else 0) ∈ Q := by
      intro T
      have : 0 ≤ v / κ S := div_nonneg_of_nonpos hv0.le hneg.le
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [this]
    have := hFQ _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  set ϑ := ∑ S, κ S * t S with hϑdef
  set σ : Fin n → ℝ := fun i => ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), κ S with hσ
  have h66 : ∀ a ∈ P, ∑ i, a i * σ i < ϑ := by
    intro a ha
    have h1 := hFC (φ a) ⟨a, ha, rfl⟩
    rw [hFeq] at h1
    have h2 : ∑ S, κ S * φ a S = ∑ S, κ S * ∑ i ∈ S, a i - ϑ := by
      simp only [φ, mul_sub, Finset.sum_sub_distrib, hϑdef]
    rw [h2, pak_sum_kappa_mul] at h1
    linarith
  have hϑ : 0 < ϑ := by
    have := h66 0 ⟨fun _ => le_rfl, by simpa using hK⟩
    simpa using this
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => Finset.sum_nonneg fun S _ => hκ0 S
  by_cases hA : ∀ i, σ i = 0
  · -- Case A
    have hpack : pak_IsPacking (fun S => (K + 1) / ϑ * κ S) := by
      refine ⟨fun S => mul_nonneg (by positivity) (hκ0 S), fun i => ?_⟩
      rw [← Finset.mul_sum]
      have := hA i
      simp only [hσ] at this
      rw [this, mul_zero]
      exact zero_le_one
    have := h _ hpack
    simp_rw [mul_assoc] at this
    rw [← Finset.mul_sum, ← hϑdef, div_mul_cancel₀ _ hϑ.ne'] at this
    linarith
  · -- Case B
    push Not at hA
    obtain ⟨i₀, hi₀⟩ := hA
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ σ ⟨i₀, Finset.mem_univ _⟩
    have hσj : 0 < σ j := lt_of_lt_of_le (lt_of_le_of_ne (hσ0 i₀) (Ne.symm hi₀))
      (hj i₀ (Finset.mem_univ _))
    have hpack : pak_IsPacking (fun S => κ S / σ j) := by
      refine ⟨fun S => div_nonneg (hκ0 S) hσj.le, fun i => ?_⟩
      rw [← Finset.sum_div, div_le_one hσj]
      exact hj i (Finset.mem_univ _)
    have h1 := h _ hpack
    simp_rw [div_mul_eq_mul_div] at h1
    rw [← Finset.sum_div, ← hϑdef, div_le_iff₀ hσj] at h1
    have h2 := h66 (fun i => if i = j then K else 0)
      ⟨fun i => by by_cases hij : i = j <;> simp [hij, hK], by simp⟩
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    linarith

/-- For degree `0` every block change vanishes (block inequality with one block). -/
private theorem pak_t_zero (f : BoolCube n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hdeg : MultilinearDegreeLE n f 0) (x : BoolCube n) (S : Finset (Fin n)) :
    |f x - f (flipSet x S)| = 0 := by
  have hN : ∀ i, (Finset.univ.filter fun _ : Fin 1 => i ∈ S).card ≤ 1 :=
    fun i => (Finset.card_filter_le _ _).trans (by simp)
  have hc : ((1 : ℕ) : ℝ) * (1 - Real.cos (Real.pi / ((1 : ℕ) : ℝ))) ≤ 2 := by
    simp only [Nat.cast_one, div_one, Real.cos_pi, one_mul]
    norm_num
  have := block_ineq f 0 hf hdeg x (k := 1) (fun _ => S) 1 1 le_rfl hN hc
  simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at this
  exact le_antisymm this (abs_nonneg _)

/-- The packing bound (paper Lemma 6.5, with the constant `32` in place of `π²`). -/
private theorem pak_packing_bound (f : BoolCube n → ℝ) (d : ℕ) (hf : ∀ x, |f x| ≤ 1)
    (hdeg : MultilinearDegreeLE n f d) (x : BoolCube n) (κ : Finset (Fin n) → ℝ)
    (hκ : pak_IsPacking κ) :
    ∑ S, κ S * |f x - f (flipSet x S)| ≤ 32 * (d : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [pak_t_zero f hf hdeg x]
  set M : ℕ := 2 ^ n with hM
  have hMpos : (0 : ℝ) < M := by positivity
  set k : Finset (Fin n) → ℕ := fun S => ⌊(M : ℝ) ^ 2 * κ S⌋₊ with hk
  let e := Fintype.equivFin (Σ S : Finset (Fin n), Fin (k S))
  let B : Fin (Fintype.card (Σ S : Finset (Fin n), Fin (k S))) → Finset (Fin n) :=
    fun b => (e.symm b).1
  have hN : ∀ i, (Finset.univ.filter fun b => i ∈ B b).card ≤ M ^ 2 := by
    intro i
    rw [Finset.card_filter]
    rw [Fintype.sum_equiv e.symm _ (fun p : Σ S : Finset (Fin n), Fin (k S) =>
      if i ∈ p.1 then 1 else 0) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    have hin : ∀ S : Finset (Fin n),
        (∑ _c : Fin (k S), if i ∈ S then 1 else 0) = if i ∈ S then k S else 0 := by
      intro S
      split_ifs <;> simp
    simp_rw [hin]
    have hle : ((∑ S, if i ∈ S then k S else 0 : ℕ) : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc (∑ S : Finset (Fin n), if i ∈ S then (k S : ℝ) else 0)
          ≤ ∑ S : Finset (Fin n), if i ∈ S then (M : ℝ) ^ 2 * κ S else 0 := by
            refine Finset.sum_le_sum fun S _ => ?_
            split_ifs
            · exact Nat.floor_le (mul_nonneg (by positivity) (hκ.1 S))
            · exact le_rfl
        _ = (M : ℝ) ^ 2 * ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), κ S := by
            rw [Finset.mul_sum, Finset.sum_filter]
        _ ≤ (M : ℝ) ^ 2 * 1 := by gcongr; exact hκ.2 i
        _ = (M : ℝ) ^ 2 := mul_one _
    exact_mod_cast hle
  have hc : ((M ^ 2 : ℕ) : ℝ) * (1 - Real.cos (Real.pi / ((2 * M : ℕ) : ℝ))) ≤ 2 := by
    have hθ := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (2 * M))
    have hpi := Real.pi_le_four
    have hpi0 := Real.pi_pos
    push_cast
    have h1 : (M : ℝ) ^ 2 * ((Real.pi / (2 * M)) ^ 2 / 2) = Real.pi ^ 2 / 8 := by
      field_simp
      ring
    have h2 : (M : ℝ) ^ 2 * (1 - Real.cos (Real.pi / (2 * M))) ≤
        (M : ℝ) ^ 2 * ((Real.pi / (2 * M)) ^ 2 / 2) := by
      gcongr
      linarith
    nlinarith
  have hblk := block_ineq f d hf hdeg x B (M ^ 2) (2 * M)
    (by have := Nat.one_le_two_pow (n := n); omega) hN hc
  have hsum : ∑ b, |f x - f (flipSet x (B b))| =
      ∑ S, (k S : ℝ) * |f x - f (flipSet x S)| := by
    rw [Fintype.sum_equiv e.symm _ (fun p : Σ S : Finset (Fin n), Fin (k S) =>
      |f x - f (flipSet x p.1)|) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    simp
  rw [hsum] at hblk
  push_cast at hblk
  have ht2 : ∀ S, |f x - f (flipSet x S)| ≤ 2 := fun S =>
    (abs_sub _ _).trans (by linarith [hf x, hf (flipSet x S)])
  have hsumt : ∑ S : Finset (Fin n), |f x - f (flipSet x S)| ≤ 2 * 2 ^ n := by
    calc ∑ S : Finset (Fin n), |f x - f (flipSet x S)|
        ≤ ∑ _S : Finset (Fin n), (2 : ℝ) := Finset.sum_le_sum fun S _ => ht2 S
      _ = 2 * 2 ^ n := by simp [mul_comm]
  have hstep : (M : ℝ) ^ 2 * ∑ S, κ S * |f x - f (flipSet x S)| ≤
      ∑ S, (k S : ℝ) * |f x - f (flipSet x S)| + ∑ S : Finset (Fin n), |f x - f (flipSet x S)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hlt := Nat.lt_floor_add_one ((M : ℝ) ^ 2 * κ S)
    have h0 := abs_nonneg (f x - f (flipSet x S))
    rw [← mul_assoc]
    nlinarith
  have hMsq : (2 : ℝ) ^ n ≤ (M : ℝ) ^ 2 := by
    rw [hM]
    push_cast
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdM : (M : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
    nlinarith [sq_nonneg (M : ℝ)]
  have hfinal : (M : ℝ) ^ 2 * ∑ S, κ S * |f x - f (flipSet x S)| ≤
      (M : ℝ) ^ 2 * (32 * (d : ℝ) ^ 2) := by
    calc (M : ℝ) ^ 2 * ∑ S, κ S * |f x - f (flipSet x S)|
        ≤ 4 * (d : ℝ) ^ 2 * (2 * M) ^ 2 + 2 * 2 ^ n := by linarith
      _ ≤ 16 * ((d : ℝ) ^ 2 * (M : ℝ) ^ 2) + 2 * (M : ℝ) ^ 2 := by nlinarith
      _ ≤ (M : ℝ) ^ 2 * (32 * (d : ℝ) ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left hfinal (by positivity)

/-- The row bound (paper Theorem 6.8, with the constant `32` in place of `π²`). -/
private theorem row_bound (f : BoolCube n → ℝ) (d : ℕ) (hf : ∀ x, |f x| ≤ 1)
    (hdeg : MultilinearDegreeLE n f d) (x : BoolCube n) :
    ∃ a : Fin n → ℝ, IsRow f x a ∧ ∑ i, a i ≤ 32 * (d : ℝ) ^ 2 := by
  obtain ⟨a, ha0, haK, hat⟩ := pak_duality (fun S => |f x - f (flipSet x S)|)
    (32 * (d : ℝ) ^ 2) (fun κ hκ => pak_packing_bound f d hf hdeg x κ hκ)
  exact ⟨a, ⟨ha0, hat⟩, haK⟩

/-- `L_j(f)^2 ≤ 4 Inf_j(f)` (paper (2.4)). -/
private theorem meanAbsInc_sq_le (f : BoolCube n → ℝ) (j : Fin n) :
    meanAbsInc f j ^ 2 ≤ 4 * boolInfluence f j := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BoolCube n)))
    (f := fun x => |f x - f (flipCoord x j)|)
  simp only [Finset.card_univ, card_boolCube, sq_abs] at hcs
  rw [boolInfluence, expect_eq_sum_div_two_pow, meanAbsInc, div_pow]
  have : ∑ x, ((f x - f (flipCoord x j)) / 2) ^ 2 = (∑ x, (f x - f (flipCoord x j)) ^ 2) / 4 := by
    rw [Finset.sum_div]; congr 1; ext x; ring
  rw [this, div_le_iff₀ (by positivity)]
  have : (4 : ℝ) * ((∑ x, (f x - f (flipCoord x j)) ^ 2) / 4 / 2 ^ n) * (2 ^ n) ^ 2 =
      (2 ^ n : ℝ) * ∑ x, (f x - f (flipCoord x j)) ^ 2 := by
    field_simp
  rw [this]
  push_cast at hcs
  linarith

/-- The variance of a `[0, 1]`-valued function is at most `1`. -/
private theorem boolVariance_le_one (p : BoolCube n → ℝ) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    boolVariance p ≤ 1 := by
  rw [boolVariance, expect_eq_sum_div_two_pow, div_le_one (by positivity)]
  have hm : 𝔼 y, p y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [expect_eq_sum_div_two_pow]
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun x _ => (hp x).1) (by positivity)
    · rw [div_le_one (by positivity)]
      calc ∑ x, p x ≤ ∑ _x : BoolCube n, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hp x).2
        _ = 2 ^ n := by simp
  calc ∑ x, (p x - 𝔼 y, p y) ^ 2 ≤ ∑ _x : BoolCube n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 := hp x
        have h2 := hm
        simp only [Set.mem_Icc] at h1 h2
        nlinarith
    _ = 2 ^ n := by simp

end Helpers

/-- **The Aaronson-Ambainis conjecture.** There are universal constants `c, C > 0`
such that for every `d ≥ 1` and every `n ≥ 1`, every multilinear polynomial
`p : {±1}ⁿ → [0, 1]` of degree at most `d` has a variable `i` with influence
`Infᵢ(p) = 𝔼ₓ[(p(x) - p(x^{⊕i}))²] / 4 ≥ c (Var[p] / d)^C`, where `x^{⊕i}` is `x`
with its `i`-th coordinate flipped, and the expectation and variance are uniform
over the cube.

Source: Scott Aaronson, Andris Ambainis, "The need for structure in quantum
speedups", Theory of Computing 10 (2014); arXiv:0911.0996. -/
public theorem aaronson_ambainis_influence_conjecture :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (n : ℕ), 0 < n →
          ∀ (p : BoolCube n → ℝ),
            (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) →
            MultilinearDegreeLE n p d →
            ∃ i : Fin n, c * Real.rpow (boolVariance p / (d : ℝ)) C ≤ boolInfluence p i := by
  refine ⟨1 / (144 * 32 ^ 4), 8, by positivity, by norm_num, ?_⟩
  intro d hd n hn p hp hdeg
  have hf : ∀ x, |p x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [(hp x).1], (hp x).2⟩
  choose a ha hK using fun x => row_bound p d hf hdeg x
  obtain ⟨j, hj⟩ := mean_abs_increment p (32 * (d : ℝ) ^ 2) a ha hK hn
  refine ⟨j, ?_⟩
  have hV0 := boolVariance_nonneg p
  have hV1 := boolVariance_le_one p hp
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hInf := meanAbsInc_sq_le p j
  change 1 / (144 * 32 ^ 4 : ℝ) * (boolVariance p / (d : ℝ)) ^ ((8 : ℕ) : ℝ) ≤ _
  rw [Real.rpow_natCast, div_pow]
  have h8 : boolVariance p ^ 8 ≤ boolVariance p ^ 3 :=
    pow_le_pow_of_le_one hV0 hV1 (by norm_num)
  have hd8 : (0 : ℝ) < (d : ℝ) ^ 8 := by positivity
  rw [show 1 / (144 * 32 ^ 4 : ℝ) * (boolVariance p ^ 8 / (d : ℝ) ^ 8) =
      boolVariance p ^ 8 / (144 * 32 ^ 4 * (d : ℝ) ^ 8) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  have : (32 * (d : ℝ) ^ 2) ^ 4 = 32 ^ 4 * (d : ℝ) ^ 8 := by ring
  rw [this] at hj
  nlinarith [boolInfluence_nonneg p j]

end Cslib.AaronsonAmbainisWanted
