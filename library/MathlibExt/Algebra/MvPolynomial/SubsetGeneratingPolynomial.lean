/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Powerset

/-!
# Generating polynomial of masses on subsets

For a finite set $\sigma$ of variables and masses $c_S$ for the subsets $S \subseteq \sigma$, the
generating polynomial is $g_c = \sum_{S \subseteq \sigma} c_S \prod_{j \in S} X_j$. The coefficient
of $\prod_{j \in S} X_j$ in $g_c$ is $c_S$, the polynomial $g_c$ is of degree at most one in every
variable, and every polynomial of degree at most one in every variable is the generating polynomial
of the masses given by its coefficients of the products $\prod_{j \in S} X_j$.

## Main definitions

* `MvPolynomial.subsetGeneratingPolynomial`: the generating polynomial of masses on subsets.

## Main results

* `MvPolynomial.coeff_subsetGeneratingPolynomial`: the coefficient of $\prod_{j \in S} X_j$ in the
  generating polynomial is the mass at $S$.
* `MvPolynomial.degreeOf_subsetGeneratingPolynomial_le_one`: the generating polynomial is of degree
  at most one in every variable.
* `MvPolynomial.eq_subsetGeneratingPolynomial_of_degreeOf_le_one`: a polynomial of degree at most
  one in every variable is the generating polynomial of its coefficients of the products
  $\prod_{j \in S} X_j$.

## Implementation notes

The page takes the variables indexed by $[n] = \{1, \ldots, n\}$, here `Fin n`, and complex masses;
the definitions are stated for every finite type of variables and masses in every commutative
semiring. The product $\prod_{j \in S} X_j$ is the monomial with exponent
`∑ j ∈ S, Finsupp.single j 1`, which is the exponent used for its coefficient.

## References

* [J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of polynomials*
  (§2.1, formula (1), p. 5; Remark 2.1, p. 6)][borcea2008negativev2].
-/

public section

namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R] [Fintype σ]

/-- **Generating polynomial of masses on subsets.** For a finite type $\sigma$ of variables and
masses $c_S$ in a commutative semiring $R$ for the subsets $S \subseteq \sigma$, the polynomial
$$g_c = \sum_{S \subseteq \sigma} c_S \prod_{j \in S} X_j,$$
where the empty product is $1$. The page takes the variables indexed by $[n] = \{1, \ldots, n\}$
and complex masses, which need not be nonnegative or sum to one.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of
polynomials* (§2.1, formula (1), p. 5, for probability measures; Remark 2.1, p. 6, for complex
measures)][borcea2008negativev2]; the empty product is as on the ATLAS roadmap page *Generating
polynomial of complex masses on subsets*. -/
noncomputable def subsetGeneratingPolynomial (c : Finset σ → R) : MvPolynomial σ R :=
  ∑ S : Finset σ, C (c S) * ∏ j ∈ S, X j

/-- **Unfolding the generating polynomial.** Let $\sigma$ be a finite type of variables and $c_S$ a
mass in a commutative semiring $R$ for each subset $S \subseteq \sigma$. Then the generating
polynomial of these masses is $g_c = \sum_{S \subseteq \sigma} c_S \prod_{j \in S} X_j$.

Source: derived here. -/
theorem subsetGeneratingPolynomial_eq (c : Finset σ → R) :
    subsetGeneratingPolynomial c = ∑ S : Finset σ, C (c S) * ∏ j ∈ S, X j := by
  rw [subsetGeneratingPolynomial]

/-- **The generating polynomial as a sum of monomials.** Let $\sigma$ be a finite type of variables
and $c_S$ a mass in a commutative semiring $R$ for each subset $S \subseteq \sigma$. Then the
generating polynomial of these masses is $g_c = \sum_{S \subseteq \sigma} c_S X^{e_S}$, where
$X^{e_S} = \prod_{j \in S} X_j$ is the monomial whose exponent is $1$ at the members of $S$ and $0$
elsewhere.

Source: derived here. -/
theorem subsetGeneratingPolynomial_eq_sum_monomial (c : Finset σ → R) :
    subsetGeneratingPolynomial c =
      ∑ S : Finset σ, monomial (∑ j ∈ S, Finsupp.single j 1) (c S) := by
  rw [subsetGeneratingPolynomial_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (∏ j ∈ S, X j : MvPolynomial σ R) = monomial (∑ j ∈ S, Finsupp.single j 1) 1 := by
    rw [monomial_sum_one]
    simp only [← X_pow_eq_monomial, pow_one]
  rw [h, C_mul_monomial, mul_one]

-- The exponent of the product of the variables indexed by `S` is `1` at the members of `S` and
-- `0` elsewhere.
omit [Fintype σ] in
private theorem sum_single_one_apply [DecidableEq σ] (S : Finset σ) (i : σ) :
    (∑ j ∈ S, Finsupp.single j 1 : σ →₀ ℕ) i = if i ∈ S then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

-- Distinct subsets give distinct exponents.
omit [Fintype σ] in
private theorem sum_single_one_inj {S T : Finset σ} :
    (∑ j ∈ S, Finsupp.single j 1 : σ →₀ ℕ) = ∑ j ∈ T, Finsupp.single j 1 ↔ S = T := by
  classical
  constructor
  · intro h
    ext i
    have hi := DFunLike.congr_fun h i
    rw [sum_single_one_apply, sum_single_one_apply] at hi
    split_ifs at hi with hS hT hT <;> simp_all
  · rintro rfl
    rfl

/-- **Masses are coefficients.** Let $\sigma$ be a finite type of variables and $c_T$ a mass in a
commutative semiring $R$ for each subset $T \subseteq \sigma$, with generating polynomial $g_c$. For
each subset $S \subseteq \sigma$, the coefficient in $g_c$ of the product $\prod_{j \in S} X_j$, the
monomial whose exponent is $1$ on $S$ and $0$ elsewhere, is $c_S$.

Source: as on the ATLAS roadmap page *Generating polynomial of complex masses on subsets*, from
[J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of polynomials*
(§2.1, p. 5)][borcea2008negativev2], where a polynomial $\sum_S a_S z^S$ gives the mass $a_S$ to
$S$. -/
theorem coeff_subsetGeneratingPolynomial (c : Finset σ → R) (S : Finset σ) :
    (subsetGeneratingPolynomial c).coeff (∑ j ∈ S, Finsupp.single j 1) = c S := by
  classical
  rw [subsetGeneratingPolynomial_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial, sum_single_one_inj]
  simp

/-- **Degree at most one in every variable.** The generating polynomial of masses on subsets is of
degree at most one in every variable.

Source: [J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of
polynomials* (§2.1, p. 5)][borcea2008negativev2], where generating polynomials of measures are
multi-affine. -/
theorem degreeOf_subsetGeneratingPolynomial_le_one (c : Finset σ → R) (i : σ) :
    (subsetGeneratingPolynomial c).degreeOf i ≤ 1 := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [subsetGeneratingPolynomial_eq_sum_monomial] at hm
  obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.mp (support_sum hm)
  rw [Finset.mem_singleton.mp (support_monomial_subset hS), sum_single_one_apply]
  split_ifs <;> simp

/-- **Polynomials of degree at most one in every variable.** Let $\sigma$ be a finite type of
variables, $R$ a commutative semiring and $p$ a polynomial over $R$ in the variables $X_j$,
$j \in \sigma$, of degree at most one in every variable. For each subset $S \subseteq \sigma$ let
$c_S$ be the coefficient in $p$ of the product $\prod_{j \in S} X_j$, the monomial whose exponent is
$1$ on $S$ and $0$ elsewhere. Then $p$ is the generating polynomial $g_c$ of these masses.

Source: as on the ATLAS roadmap page *Generating polynomial of complex masses on subsets*, from
[J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of polynomials*
(§2.1, formula (1), p. 5)][borcea2008negativev2], where a multi-affine polynomial is written as
$\sum_S a_S z^S$. -/
theorem eq_subsetGeneratingPolynomial_of_degreeOf_le_one {p : MvPolynomial σ R}
    (hp : ∀ i, p.degreeOf i ≤ 1) :
    p = subsetGeneratingPolynomial fun S => p.coeff (∑ j ∈ S, Finsupp.single j 1) := by
  classical
  ext m
  rw [subsetGeneratingPolynomial_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ S : Finset σ, (∑ j ∈ S, Finsupp.single j 1 : σ →₀ ℕ) = m
  · obtain ⟨T, rfl⟩ := hm
    simp only [sum_single_one_inj]
    simp
  · simp only [not_exists] at hm
    rw [Finset.sum_eq_zero fun S _ => by simp [hm S]]
    by_contra hne
    apply hm m.support
    ext i
    rw [sum_single_one_apply]
    have hle : m i ≤ 1 := degreeOf_le_iff.mp (hp i) m (mem_support_iff.mpr hne)
    split_ifs with hi
    · rw [Finsupp.mem_support_iff] at hi
      omega
    · rw [Finsupp.mem_support_iff, not_not] at hi
      omega

end MvPolynomial
