/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.LPolynomial
import MathlibExt.AlgebraicGeometry.Curve.EffectiveDivisorsFiniteField
import MathlibExt.AlgebraicGeometry.Curve.RiemannRoch

/-!
# The class number of a curve over a finite field

Let `F` be the function field of a curve over a finite field `K` with `q` elements, essentially of
finite type over `K` and with field of constants `K`. Let `g` be the genus of `F`, let `h` be its
class number, the order of the group `Pic0 K F` of divisor classes of degree zero, and let `Aₙ` be
the number of effective divisors of degree `n`. This file proves that
`(q - 1) Aₙ = h (q ^ (n + 1 - g) - 1)` when `n ≥ 2 g - 1` is the degree of some divisor. It also
proves that, if `(1 - T) (1 - q T) ∑ Aₙ Tⁿ` is a polynomial, then its value at `1` is `h`, and that
it is a polynomial, the `L`-polynomial of `F`, when some divisor has degree one.

## Main statements

* `AlgebraicCurve.card_sub_one_mul_card_effective`
* `AlgebraicCurve.eval_one_eq_card_pic0`
* `AlgebraicCurve.exists_LPolynomial_of_finite`
-/

public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

/-! ### Places and effective divisors of bounded degree -/

private theorem degree_eq_of_isPrincipal_sub {D E : Divisor K F}
    (h : Divisor.IsPrincipal (D - E)) : Divisor.degree D = Divisor.degree E := by
  obtain ⟨f, hf, hD⟩ := h
  obtain ⟨P, hP, hP0⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  rw [← sub_eq_zero, ← map_sub, ← hP0]
  exact congrArg _ (Finsupp.ext fun v => (hD v).trans (hP v).symm)

private theorem finite_linSys [Finite K] [Algebra.EssFiniteType K F] (C : Divisor K F) :
    Finite (LinSys C) :=
  ((Divisor.finite_setOf_effective_degree_le K F (Divisor.degree C)).subset
    (t := {D : Divisor K F | 0 ≤ D ∧ Divisor.IsPrincipal (D - C)})
    fun _ hD => ⟨hD.1, (degree_eq_of_isPrincipal_sub hD.2).le⟩).to_subtype

/-! ### Divisor classes of degree zero -/

-- A divisor of degree zero in the class `c`.
private noncomputable def rep (c : Pic0 K F) : Divisor K F :=
  (Function.surjInv Pic0.mk_surjective c : Divisor.degZero (K := K) (F := F))

omit [IsCurveOver K F] in
private theorem degree_rep (c : Pic0 K F) : Divisor.degree (rep c) = 0 :=
  (Function.surjInv Pic0.mk_surjective c).2

omit [IsCurveOver K F] in
private theorem pic0_mk_eq_iff (P : Divisor.degZero (K := K) (F := F)) (c : Pic0 K F) :
    Pic0.mk P = c ↔ Divisor.IsPrincipal ((P : Divisor K F) - rep c) := by
  conv_lhs => rw [← Function.surjInv_eq Pic0.mk_surjective c]
  rw [Pic0.mk, Pic0.mk, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
  exact Iff.rfl

-- The effective divisors `D` of the degree of `B`, sorted by the class of `D - B`.
private theorem nonempty_effective_equiv (B : Divisor K F) :
    Nonempty ({D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = Divisor.degree B} ≃
      Σ c : Pic0 K F, LinSys (B + rep c)) := by
  let P (D : {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = Divisor.degree B}) :
      Divisor.degZero (K := K) (F := F) :=
    ⟨D - B, by rw [Divisor.mem_degZero, map_sub, D.2.2, sub_self]⟩
  have hdeg {c : Pic0 K F} (D : LinSys (B + rep c)) :
      Divisor.degree (D : Divisor K F) = Divisor.degree B := by
    rw [degree_eq_of_isPrincipal_sub D.2.2, map_add, degree_rep, add_zero]
  exact ⟨{
    toFun := fun D => ⟨Pic0.mk (P D), D, D.2.1, by
      rw [← sub_sub]
      exact (pic0_mk_eq_iff (P D) _).mp rfl⟩
    invFun := fun x => ⟨x.2, x.2.2.1, hdeg x.2⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨c, D⟩
      have hc : Pic0.mk (P ⟨D, D.2.1, hdeg D⟩) = c :=
        (pic0_mk_eq_iff _ c).mpr (by simpa only [P, sub_sub] using D.2.2)
      exact Sigma.subtype_ext hc rfl }⟩

variable [Finite K] [Algebra.EssFiniteType K F]

/-! ### Counting effective divisors -/

/-- **Number of effective divisors of large degree.** Let $F$ be the function field of a curve over
a finite field $K$ with $q$ elements (`IsCurveOver K F`), essentially of finite type over $K$ and
with field of constants $K$ (`ConstantsAreBase K F`). Let $g$ be the genus of $F$ (`genusFF K F`)
and $h$ its class number, the order of the group `Pic0 K F` of divisor classes of degree zero. Let
$n$ be a natural number with $n \ge 2g - 1$ that is the degree of some divisor of $F$. Then the
number $A_n$ of effective divisors of degree $n$ satisfies

$$(q - 1)\, A_n = h\, (q^{n + 1 - g} - 1).$$

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009, Lemma 5.1.4. -/
theorem card_sub_one_mul_card_effective (hC : ConstantsAreBase K F) {n : ℕ}
    (hB : ∃ B : Divisor K F, Divisor.degree B = n) (hn : 2 * genusFF K F ≤ n + 1) :
    (Nat.card K - 1) * Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} =
      Nat.card (Pic0 K F) * (Nat.card K ^ (n + 1 - genusFF K F) - 1) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨e⟩ := nonempty_effective_equiv B
  rw [hB] at e
  have (c : Pic0 K F) : Finite (LinSys (B + rep c)) := finite_linSys _
  have := finite_pic0 K F
  let := Fintype.ofFinite (Pic0 K F)
  have hcard (c : Pic0 K F) : (Nat.card K - 1) * Nat.card (LinSys (B + rep c)) =
      Nat.card K ^ (n + 1 - genusFF K F) - 1 := by
    have hdeg : Divisor.degree (B + rep c) = n := by rw [map_add, hB, degree_rep, add_zero]
    have h := ell_eq_degree_add_one_sub_genusFF_of_riemannRoch (riemannRoch hC)
      (D := B + rep c) (by omega)
    rw [show n + 1 - genusFF K F = ell (B + rep c) by omega, ← card_linSys hC, Nat.add_sub_cancel]
  rw [Nat.card_congr e, Nat.card_sigma, Finset.mul_sum, Finset.sum_congr rfl fun c _ => hcard c,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := Pic0 K F)]

/-! ### The `L`-polynomial -/

private theorem sum_coeff_one_sub_X_mul (H : PowerSeries ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i ((1 - PowerSeries.X) * H) =
      PowerSeries.coeff n H := by
  induction n with
  | zero => simp [sub_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      add_sub_cancel]

private theorem eval_one_eq_sub {q : ℤ} {a : ℕ → ℤ} {L : Polynomial ℤ}
    (hL : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.mk a =
      (L : PowerSeries ℤ)) {n : ℕ} (hn : L.natDegree ≤ n + 1) :
    L.eval 1 = a (n + 1) - q * a n := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  simp only [one_pow, mul_one, ← Polynomial.coeff_coe, ← hL, mul_assoc, sum_coeff_one_sub_X_mul]
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- **The value of the $L$-polynomial at $1$ is the class number.** Let $F$ be the function field of
a curve over a finite field $K$ with $q$ elements (`IsCurveOver K F`), essentially of finite type
over $K$ and with field of constants $K$ (`ConstantsAreBase K F`), and let $A_n$ be the number of
effective divisors of $F$ of degree $n$. If a polynomial $L \in \mathbb{Z}[T]$ satisfies the
identity of power series

$$(1 - T)(1 - qT) \sum_{n \ge 0} A_n T^n = L(T),$$

then $L(1)$ is the class number of $F$, the order of the group `Pic0 K F` of divisor classes of
degree zero.

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009, Theorem 5.1.15. -/
theorem eval_one_eq_card_pic0 (hC : ConstantsAreBase K F) {L : Polynomial ℤ}
    (hL : (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card K : ℤ) * PowerSeries.X) *
      PowerSeries.mk (fun n : ℕ =>
        (Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} : ℤ)) =
      (L : PowerSeries ℤ)) :
    L.eval 1 = Nat.card (Pic0 K F) := by
  obtain ⟨⟨v⟩, -⟩ := stichtenothGenusExists_of_isCurveOver hC
  let q : ℤ := Nat.card K
  let a (n : ℕ) : ℤ := Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hrec (n j : ℕ) (hn : L.natDegree ≤ n + 1) :
      (q - 1) * a (n + j) = q ^ j * ((q - 1) * a n) + (q ^ j - 1) * L.eval 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : L.eval 1 = a (n + j + 1) - q * a (n + j) := eval_one_eq_sub hL (by omega)
      rw [← add_assoc, pow_succ]
      linear_combination q * ih - (q - 1) * h
  have hcount (n : ℕ) (hB : ∃ B : Divisor K F, Divisor.degree B = n)
      (hn : 2 * genusFF K F ≤ n + 1) :
      (q - 1) * a n = Nat.card (Pic0 K F) * (q ^ (n + 1 - genusFF K F) - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (card_sub_one_mul_card_effective hC hB hn)
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_sub (Nat.one_le_pow _ _ hq.le),
      Nat.cast_one, Nat.cast_pow] at h
  -- Compare the counts in the degrees `N = m deg v` and `N + deg v`, for a large `m`.
  let m := L.natDegree + 2 * genusFF K F
  have hN : m ≤ m * v.deg := Nat.le_mul_of_pos_right m (IsCurveOver.one_le_deg v)
  have h1 := hcount (m * v.deg) ⟨Finsupp.single v (m : ℤ), by simp⟩ (by omega)
  have h2 := hcount (m * v.deg + v.deg)
    ⟨Finsupp.single v (m + 1 : ℤ), by rw [Divisor.degree_single]; push_cast; ring⟩ (by omega)
  have h3 := hrec (m * v.deg) v.deg (by omega)
  rw [show m * v.deg + v.deg + 1 - genusFF K F =
    m * v.deg + 1 - genusFF K F + v.deg by omega, pow_add] at h2
  have hqv : q ^ v.deg - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (Nat.one_lt_cast.mpr hq)
      (Nat.one_le_iff_ne_zero.mp (IsCurveOver.one_le_deg v))).ne'
  refine mul_left_cancel₀ hqv ?_
  linear_combination h2 - h3 - q ^ v.deg * h1

/-- **The $L$-polynomial of a curve over a finite field.** Let $F$ be the function field of a curve
over a finite field $K$ with $q$ elements (`IsCurveOver K F`), essentially of finite type over $K$
and with field of constants $K$ (`ConstantsAreBase K F`), and assume that some divisor of $F$ has
degree one. Let $g$ be the genus of $F$ (`genusFF K F`), $h$ its class number, the order of the
group `Pic0 K F` of divisor classes of degree zero, and $A_n$ the number of effective divisors of
degree $n$. Then there is a polynomial $L = \sum_i a_i T^i \in \mathbb{Z}[T]$ of degree at most $2g$
with

$$(1 - T)(1 - qT) \sum_{n \ge 0} A_n T^n = L(T),$$

with $a_0 = 1$ and $L(1) = h$, and with $a_{2g - i}\, q^i = q^g a_i$ for $0 \le i \le 2g$.

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009, Theorem 5.1.15. -/
theorem exists_LPolynomial_of_finite (hC : ConstantsAreBase K F)
    (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1) :
    ∃ L : Polynomial ℤ,
      L.natDegree ≤ 2 * genusFF K F ∧
      L.coeff 0 = 1 ∧
      L.eval 1 = Nat.card (Pic0 K F) ∧
      (∀ i ≤ 2 * genusFF K F,
        L.coeff (2 * genusFF K F - i) * (Nat.card K : ℤ) ^ i =
          (Nat.card K : ℤ) ^ genusFF K F * L.coeff i) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card K : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} : ℤ)) =
        (L : PowerSeries ℤ) := by
  obtain ⟨L, hdeg, h0, hsymm, hL⟩ := exists_LPolynomial_of_finite_of_riemannRoch K F hC
    (riemannRoch hC) (finite_pic0 K F) hD₁
  exact ⟨L, hdeg, h0, eval_one_eq_card_pic0 hC hL, hsymm, hL⟩

end AlgebraicCurve
