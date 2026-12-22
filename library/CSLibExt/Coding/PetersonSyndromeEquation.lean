/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Peterson's key equation for power-sum syndromes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1(2)–(5), p. 262, asks for four algebraic
properties of the syndromes of a received codeword. Here these are proved for abstract field
families; no error-correction algorithm or complexity bound is claimed.
-/

namespace Cslib.CodingTheory.Peterson

open Polynomial Finset

variable {F ι : Type*} [Field F] [Fintype ι]

/-- **Error-locator polynomial.** For field elements $b_i$ indexed by a finite type, form
$E=\prod_i(1-b_iX)$. The empty family gives $E=1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1, p. 262, defines a product over erroneous
positions with locators $\alpha^i$. Here arbitrary finite field elements, including an empty
family, may be used. -/
@[expose] public noncomputable def locator (b : ι → F) : F[X] := ∏ i, (1 - C (b i) * X)

/-- **Error-descriptor polynomial.** Over a field, let $b_i$ and $c_i$ be locator values and
error magnitudes on a finite index type with decidable equality. Define
$Γ=\sum_i c_i b_i\prod_{j≠i}(1-b_j X)$; an empty product is one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1, p. 262, defines the descriptor from actual
error magnitudes at $\alpha^i$. Here the same polynomial is defined for arbitrary finite
locator and magnitude families. -/
@[expose] public noncomputable def descriptor [DecidableEq ι] (b c : ι → F) : F[X] :=
  ∑ i, C (c i * b i) * ∏ j ∈ univ.erase i, (1 - C (b j) * X)

/-- **Truncated power-sum syndrome.** For finite families $b_i,c_i$ over a field and a
natural length $ℓ$, let $S=\sum_{u<ℓ}(\sum_i c_i b_i^{u+1})X^u$. Its constant coefficient
when $ℓ>0$ is the first power sum rather than the zeroth.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1, p. 262, starts the syndrome at $Z(\alpha)$,
with degree-$u$ coefficient $Z(\alpha^{u+1})$. Here these coefficients are defined directly as
power sums of arbitrary paired field elements. -/
@[expose] public noncomputable def syndrome (b c : ι → F) (ℓ : ℕ) : F[X] :=
  ∑ u ∈ range ℓ, C (∑ i, c i * b i ^ (u + 1)) * X ^ u

private lemma syndrome_eq (b c : ι → F) (ℓ : ℕ) :
    syndrome b c ℓ = ∑ i, C (c i * b i) * ∑ u ∈ range ℓ, (C (b i) * X) ^ u := by
  unfold syndrome
  simp only [map_sum, sum_mul, mul_sum, mul_pow, map_mul, pow_succ']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro u _
  simp only [map_pow]; ring

variable [DecidableEq ι]

/-- **Peterson's truncated key equation.** For arbitrary finite families of locators $b_i$
and magnitudes $c_i$ over a field, with decidable equality on indices, and every natural $ℓ$,
the locator $E$, descriptor $Γ$ and length-$ℓ$ syndrome $S$ satisfy $X^ℓ\mid ES-Γ$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1(2), p. 262, asks for the key congruence for
error syndromes. It is proved here for arbitrary finite locator and magnitude families and
every truncation length. -/
public theorem key_equation (b c : ι → F) (ℓ : ℕ) :
    X ^ ℓ ∣ locator b * syndrome b c ℓ - descriptor b c := by
  let z (i : ι) := C (b i) * X
  let P (i : ι) := ∏ j ∈ univ.erase i, (1 - z j)
  have hE (i : ι) : P i * (1 - z i) = locator b := prod_erase_mul _ _ (mem_univ i)
  rw [syndrome_eq, mul_sum, descriptor, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  let A := C (c i * b i)
  let G := ∑ u ∈ range ℓ, (z i) ^ u
  change X ^ ℓ ∣ locator b * (A * G) - A * P i
  refine ⟨-(A * P i) * C (b i) ^ ℓ, ?_⟩
  have hg : (z i - 1) * G = z i ^ ℓ - 1 := mul_geom_sum _ _
  rw [← hE i]
  have hh : z i ^ ℓ = C (b i) ^ ℓ * X ^ ℓ := mul_pow ..
  linear_combination -(P i * A) * hg - (P i * A) * hh

/-- **Coprime locator and descriptor.** For two families $b_i,c_i$ over a field on the same
finite index type with decidable equality, suppose the $b_i$ are distinct and nonzero and
every $c_i$ is nonzero. Then the Peterson locator $E$ and descriptor $Γ$ are coprime.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1(3), p. 262, asks for coprimality using the
order of $\alpha$. Here the proof assumes just the resulting distinct nonzero locators and
nonzero magnitudes. -/
public theorem isCoprime_locator_descriptor (b c : ι → F) (hb : ∀ i, b i ≠ 0)
    (hinj : Function.Injective b) (hc : ∀ i, c i ≠ 0) : IsCoprime (locator b) (descriptor b c) := by
  apply IsCoprime.prod_left
  intro i _
  have hdeg : (1 - C (b i) * X).degree = 1 := by
    rw [degree_sub_eq_right_of_degree_lt, degree_C_mul_X (hb i)]
    rw [degree_one, degree_C_mul_X (hb i)]; decide
  apply (irreducible_of_degree_eq_one hdeg).coprime_iff_not_dvd.mpr
  intro hd
  have hroot : (1 - C (b i) * X).IsRoot (b i)⁻¹ := by simp [IsRoot.def, hb]
  have he := (hroot.dvd hd).eq_zero
  rw [descriptor, eval_finsetSum, sum_eq_single i] at he
  · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X] at he
    apply (mul_ne_zero (mul_ne_zero (hc i) (hb i)) (prod_ne_zero_iff.mpr ?_)) he
    intro j hj
    exact sub_ne_zero.mpr fun h ↦ (mem_erase.mp hj).1 (hinj ((mul_inv_eq_one₀ (hb i)).mp h.symm))
  · intro j _ hji
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X]
    rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩) (by simp [hb]), mul_zero]
  · simp

omit [DecidableEq ι] in
/-- **Inverse of the locator modulo a power of the variable.** For any finite family of
field elements $b_i$ and any natural $ℓ$, there is a polynomial $u$ such that $Eu-1$ is
divisible by $X^ℓ$, where $E=\prod_i(1-b_i X)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1(4), p. 262, asks for invertibility of the
code’s locator modulo $X^\ell$. Here it follows for every product of the indicated factors,
without a code or distinctness requirement. -/
public theorem exists_locator_inverse (b : ι → F) (ℓ : ℕ) :
    ∃ u : F[X], X ^ ℓ ∣ locator b * u - 1 := by
  have h : IsCoprime (locator b) X :=
    IsCoprime.prod_left fun i _ ↦ ⟨1, C (b i), by ring⟩
  obtain ⟨u, v, huv⟩ := h.pow_right (n := ℓ)
  exact ⟨u, -v, by linear_combination huv⟩

/-- **Every admissible candidate contains the true locator.** Over a field, fix distinct
nonzero locators $b_i$ and nonzero magnitudes $c_i$ on a finite index type with decidable
equality. Let $E,Γ,S$ be their locator, descriptor and syndrome of natural length $ℓ$.
Suppose polynomials $E_1,Γ_1$ satisfy $X^ℓ\mid E_1S-Γ_1$. If the degrees of $E_1$ and $Γ$
sum to less than $ℓ$, and so do the degrees of $E$ and $Γ_1$, then $E\mid E_1$. Zero
polynomials are allowed, with degree $-\infty$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.1(5), p. 262, asks for locator divisibility
under strict cross-degree bounds in the error-syndrome setting. Here those same strict
inequalities suffice for abstract distinct nonzero locators and nonzero magnitudes. -/
public theorem locator_dvd_candidate (b c : ι → F) (hb : ∀ i, b i ≠ 0)
    (hinj : Function.Injective b) (hc : ∀ i, c i ≠ 0) (ℓ : ℕ) (E₁ Γ₁ : F[X])
    (hkey : X ^ ℓ ∣ E₁ * syndrome b c ℓ - Γ₁)
    (hdeg : max (E₁.degree + (descriptor b c).degree) ((locator b).degree + Γ₁.degree) < ℓ) :
    locator b ∣ E₁ := by
  let E := locator b
  let Γ := descriptor b c
  have hd : X ^ ℓ ∣ E * Γ₁ - E₁ * Γ := by
    convert dvd_sub (dvd_mul_of_dvd_right (key_equation b c ℓ) E₁) (dvd_mul_of_dvd_right hkey E)
      using 1
    dsimp [E, Γ]
    ring
  have he : E * Γ₁ - E₁ * Γ = 0 := by
    by_contra hn
    have hle := degree_le_of_dvd hd hn
    rw [degree_X_pow] at hle
    apply (not_lt_of_ge hle)
    exact (degree_sub_le ..).trans_lt (max_lt
      ((degree_mul_le ..).trans_lt (max_lt_iff.mp hdeg).2)
      ((degree_mul_le ..).trans_lt (max_lt_iff.mp hdeg).1))
  exact (isCoprime_locator_descriptor b c hb hinj hc).dvd_of_dvd_mul_right
    (show E ∣ E₁ * Γ from ⟨Γ₁, (sub_eq_zero.mp he).symm⟩)

end Cslib.CodingTheory.Peterson
