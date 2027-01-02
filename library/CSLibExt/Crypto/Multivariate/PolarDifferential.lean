/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.MultivariateQuadratic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Quotient.Bilinear
import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# The polar differential matrix of a quadratic map

Let $F$ be a field and $\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, a
family of $m$ polynomials in $n$ variables of total degree at most two
(`MultivariateQuadratic.QuadraticMap`). Each component is
$p_k(x) = x^T A_k x + b_k^T x + c_k$ for an upper-triangular matrix $A_k$. The polar form of $p_k$,
$$p_k'(x, y) = p_k(x + y) - p_k(x) - p_k(y) + p_k(0),$$
is a symmetric bilinear form, and its Gram matrix is the polar differential matrix
$M_k = A_k + A_k^T$. In multivariate cryptography $F$ is a finite field $\mathbb{F}_q$.

## Main definitions

* `coeffMatrix P k`: the upper-triangular coefficient matrix $A_k$.
* `polarForm P k`: the polar form $p_k'$, as a bilinear form on $F^n$.
* `polarMatrix P k`: the polar differential matrix $M_k = A_k + A_k^T$.
* `compMatrix P T`: the quadratic map $\mathcal{P} \circ T$, for a matrix $T$ with $n$ rows.

## Main results

* `evaluate_apply_eq`: $p_k(x) = x^T A_k x + b_k^T x + c_k$.
* `polarForm_apply_eq_dotProduct`, `toMatrix'_polarForm`: $p_k'(x, y) = x^T M_k y$, so $M_k$ is the
  Gram matrix of $p_k'$. `polarForm_eq_polarBilin` identifies $p_k'$ with Mathlib's polar form of
  $x \mapsto x^T A_k x$.
* `polarMatrix_eq_add_transpose`: $M_k = A + A^T$ for every matrix $A$, upper-triangular or not,
  with $p_k(x) = x^T A x + b^T x + c$ on $F^n$.
* `dotProduct_coeffMatrix_mulVec`, `polarMatrix_eq_iff_homogeneousComponent_two_eq`: in
  characteristic other than two, $x^T A_k x = \frac{1}{2} x^T M_k x$, and $M_k$ determines the
  quadratic part of $p_k$.
* `polarMatrix_isSymm_and_apply_self_eq_zero`, `even_rank_polarMatrix`,
  `polarForm_apply_eq_sum_Ioi`, `polarMatrix_eq_iff_of_charTwo`: in characteristic two, $M_k$ is
  symmetric with zero diagonal, has even rank, and records exactly the coefficients of the products
  $x_i x_j$ with $i < j$.
* `polarMatrix_compMatrix`: the polar differential matrix of $p_k \circ T$ is $T^T M_k T$.

## Implementation notes

The definitions apply over every field $F$, finite or not, and for all natural numbers $n$ and $m$.
The coordinates are numbered from $0$, as `Fin n`. A component is a polynomial, not a function: over
a finite field two different polynomials of degree at most two can have the same values, such as
$x^2$ and $x$ over $\mathbb{F}_2$. The polar form and its matrix depend only on the values.

## References

* A. Kipnis and A. Shamir, *Cryptanalysis of the Oil and Vinegar Signature Scheme*, CRYPTO 1998,
  LNCS 1462, Springer, 1998, Section 2,
  [DOI 10.1007/BFb0055733](https://doi.org/10.1007/BFb0055733) (not read; unverified).
* W. Beullens, *Improved Cryptanalysis of UOV and Rainbow*, EUROCRYPT 2021, LNCS 12696, Springer,
  2021, Section 2,
  [DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)
  (not read; unverified).
-/

@[expose] public section

namespace MultivariateQuadratic.QuadraticMap

open Matrix MvPolynomial

variable {F : Type*} [Field F] {n m : ℕ}

/-! ### Upper-triangular coefficient matrices -/

/-- **Upper-triangular coefficient matrix.** Let $F$ be a field, $\mathcal{P} = (p_1, \dots, p_m)$ a
quadratic map from $F^n$ to $F^m$, given by polynomials of total degree at most two, and $p_k$ one
of its components. The coefficient matrix $A_k \in F^{n \times n}$ of $p_k$ has entry $(i, j)$ equal
to the coefficient of $x_i x_j$ in $p_k$ if $i \le j$, so that the diagonal holds the coefficients
of the squares $x_i^2$, and equal to $0$ if $i > j$.

Source: introduced here, for the upper-triangular matrix of a quadratic polynomial. -/
noncomputable def coeffMatrix (P : QuadraticMap F n m) (k : Fin m) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if i ≤ j then (P.val k).coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0

-- The entries of the coefficient matrix on and above the diagonal.
theorem coeffMatrix_apply_of_le (P : QuadraticMap F n m) (k : Fin m) {i j : Fin n} (h : i ≤ j) :
    P.coeffMatrix k i j = (P.val k).coeff (Finsupp.single i 1 + Finsupp.single j 1) :=
  ite_eq_left h

-- The coefficient matrix is upper triangular.
theorem isUpperTriangular_coeffMatrix (P : QuadraticMap F n m) (k : Fin m) :
    (P.coeffMatrix k).IsUpperTriangular :=
  fun _ _ h => ite_eq_right (not_le.mpr h)

-- A monomial of degree two is `x_i x_j` for some `i ≤ j`.
private theorem exists_le_single_add_single {d : Fin n →₀ ℕ} (hd : d.degree = 2) :
    ∃ i j, i ≤ j ∧ Finsupp.single i 1 + Finsupp.single j 1 = d := by
  obtain ⟨g, hg, hg1⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
  obtain ⟨e, rfl⟩ := le_iff_exists_add.mp hg
  have he : e.degree = 1 := by
    rw [map_add] at hd
    omega
  have key (f : Fin n →₀ ℕ) (hf : f.degree = 1) : ∃ i, Finsupp.single i 1 = f := by
    have : f ∈ Set.range fun a => Finsupp.single a 1 := Finsupp.range_single_one ▸ hf
    exact this
  obtain ⟨i, rfl⟩ := key g hg1
  obtain ⟨j, rfl⟩ := key e he
  rcases le_total i j with h | h
  · exact ⟨i, j, h, rfl⟩
  · exact ⟨j, i, h, add_comm _ _⟩

private theorem homogeneousComponent_two_eq (p : MvPolynomial (Fin n) F) :
    homogeneousComponent 2 p = ∑ i, ∑ j,
      C (if i ≤ j then p.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0) *
        (X i * X j) := by
  ext d
  simp only [coeff_homogeneousComponent, coeff_sum, coeff_C_mul, X, monomial_mul_monomial,
    mul_one, coeff_monomial]
  split_ifs with hd
  · obtain ⟨a, b, hab, rfl⟩ := exists_le_single_add_single hd
    have key (i j : Fin n) (hij : i ≤ j)
        (h : Finsupp.single i 1 + Finsupp.single j 1 =
          (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ)) : i = a ∧ j = b := by
      rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero] at h
      omega
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [hab]
    · intro j _ hj
      split_ifs with h₁ h₂
      · exact absurd (key a j h₁ h₂).2 hj
      all_goals simp
    · simp
    · refine fun i _ hi => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h₁ h₂
      · exact absurd (key i j h₁ h₂).1 hi
      all_goals simp
    · simp
  · refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [ite_eq_right (c := Finsupp.single i 1 + Finsupp.single j 1 = d), mul_zero]
    rintro rfl
    exact hd (by simp)

private theorem homogeneousComponent_one_eq (p : MvPolynomial (Fin n) F) :
    homogeneousComponent 1 p = ∑ i, C (p.coeff (Finsupp.single i 1)) * X i := by
  ext d
  simp only [coeff_homogeneousComponent, coeff_sum, coeff_C_mul, coeff_X]
  split_ifs with hd
  · obtain ⟨a, rfl⟩ : d ∈ Set.range fun a => Finsupp.single a 1 :=
      Finsupp.range_single_one ▸ hd
    simp [Finsupp.single_left_inj one_ne_zero]
  · refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact hd (by simp)

private theorem eval_eq_of_totalDegree_le {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ 2)
    (x : Fin n → F) :
    eval x p = ∑ i, ∑ j, (if i ≤ j then p.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0) *
      (x i * x j) + ∑ i, p.coeff (Finsupp.single i 1) * x i + p.coeff 0 := by
  have h : p = ∑ i ∈ Finset.range 3, homogeneousComponent i p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    exact homogeneousComponent_eq_zero _ _ (by simpa using hi)
  conv_lhs => rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    homogeneousComponent_zero, homogeneousComponent_one_eq, homogeneousComponent_two_eq]
  simp only [map_add, map_sum, map_mul, eval_C, eval_X]
  ring

-- The quadratic part of `p_k` is `∑ i, ∑ j, (A_k)_ij x_i x_j`, as a polynomial.
theorem homogeneousComponent_two_val (P : QuadraticMap F n m) (k : Fin m) :
    homogeneousComponent 2 (P.val k) = ∑ i, ∑ j, C (P.coeffMatrix k i j) * (X i * X j) :=
  homogeneousComponent_two_eq (P.val k)

/-- **Matrix form of a quadratic map.** Let $F$ be a field and $\mathcal{P} = (p_1, \dots, p_m)$ a
quadratic map from $F^n$ to $F^m$, given by polynomials of total degree at most two. For every
component $p_k$ and every $x \in F^n$,
$$p_k(x) = x^T A_k x + b_k^T x + c_k,$$
where $A_k$ is the upper-triangular coefficient matrix of $p_k$, the entries of $b_k \in F^n$ are
the coefficients of $x_1, \dots, x_n$ in $p_k$, and $c_k$ is its constant coefficient.

Source: derived here. -/
theorem evaluate_apply_eq (P : QuadraticMap F n m) (k : Fin m) (x : Fin n → F) :
    evaluate P x k = x ⬝ᵥ (P.coeffMatrix k *ᵥ x) +
      (fun i => (P.val k).coeff (Finsupp.single i 1)) ⬝ᵥ x + (P.val k).coeff 0 := by
  refine (eval_eq_of_totalDegree_le (P.property k) x).trans ?_
  simp only [dotProduct, mulVec, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..

/-! ### The polar form and its matrix -/

-- The second difference at the origin of `x ↦ xᵀ A x + bᵀ x + c` is `(x, y) ↦ xᵀ (A + Aᵀ) y`.
private theorem second_difference_eq {A : Matrix (Fin n) (Fin n) F} {b : Fin n → F} {c : F}
    {f : (Fin n → F) → F} (hf : ∀ x, f x = x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x + c) (x y : Fin n → F) :
    f (x + y) - f x - f y + f 0 = x ⬝ᵥ ((A + Aᵀ) *ᵥ y) := by
  simp only [hf, mulVec_add, add_dotProduct, dotProduct_add, add_mulVec, mulVec_zero,
    dotProduct_zero, dotProduct_transpose_mulVec]
  ring

/-- **Polar differential matrix of a quadratic map.** Let $F$ be a field,
$\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, given by polynomials of total
degree at most two, and $p_k$ one of its components, with upper-triangular coefficient matrix $A_k$:
$p_k(x) = x^T A_k x + b_k^T x + c_k$. The polar differential matrix of $p_k$ is
$M_k = A_k + A_k^T \in F^{n \times n}$. It is the Gram matrix, in the standard basis, of the polar
form $p_k'(x, y) = p_k(x + y) - p_k(x) - p_k(y) + p_k(0)$ of $p_k$, a symmetric bilinear form on
$F^n$, so that $p_k'(x, y) = x^T M_k y$ for all $x, y \in F^n$.

Sources: A. Kipnis and A. Shamir, *Cryptanalysis of the Oil and Vinegar Signature Scheme*, CRYPTO
1998, LNCS 1462, Springer, 1998, Section 2,
[DOI 10.1007/BFb0055733](https://doi.org/10.1007/BFb0055733) (not read; unverified); W. Beullens,
*Improved Cryptanalysis of UOV and Rainbow*, EUROCRYPT 2021, LNCS 12696, Springer, 2021, Section 2,
[DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)
(not read; unverified). That $M_k$ is the Gram matrix of the polar form is proved here
(`toMatrix'_polarForm`). -/
noncomputable def polarMatrix (P : QuadraticMap F n m) (k : Fin m) : Matrix (Fin n) (Fin n) F :=
  P.coeffMatrix k + (P.coeffMatrix k)ᵀ

private theorem second_difference_evaluate (P : QuadraticMap F n m) (k : Fin m)
    (x y : Fin n → F) :
    evaluate P (x + y) k - evaluate P x k - evaluate P y k + evaluate P 0 k =
      x ⬝ᵥ (P.polarMatrix k *ᵥ y) :=
  second_difference_eq (P.evaluate_apply_eq k) x y

/-- **Polar form of a quadratic map.** Let $F$ be a field, $\mathcal{P} = (p_1, \dots, p_m)$ a
quadratic map from $F^n$ to $F^m$, given by polynomials of total degree at most two, and $p_k$ one
of its components. The polar form of $p_k$, also called its discrete differential, is the bilinear
form
$$p_k'(x, y) = p_k(x + y) - p_k(x) - p_k(y) + p_k(0)$$
on $F^n$. It is symmetric (`isSymm_polarForm`).

Sources: A. Kipnis and A. Shamir, *Cryptanalysis of the Oil and Vinegar Signature Scheme*, CRYPTO
1998, LNCS 1462, Springer, 1998, Section 2,
[DOI 10.1007/BFb0055733](https://doi.org/10.1007/BFb0055733) (not read; unverified); W. Beullens,
*Improved Cryptanalysis of UOV and Rainbow*, EUROCRYPT 2021, LNCS 12696, Springer, 2021, Section 2,
[DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)
(not read; unverified). Bilinearity is proved here. -/
def polarForm (P : QuadraticMap F n m) (k : Fin m) : LinearMap.BilinForm F (Fin n → F) :=
  LinearMap.mk₂ F
    (fun x y => evaluate P (x + y) k - evaluate P x k - evaluate P y k + evaluate P 0 k)
    (fun _ _ _ => by simp only [second_difference_evaluate, add_dotProduct])
    (fun _ _ _ => by simp only [second_difference_evaluate, smul_dotProduct])
    (fun _ _ _ => by simp only [second_difference_evaluate, mulVec_add, dotProduct_add])
    (fun _ _ _ => by simp only [second_difference_evaluate, mulVec_smul, dotProduct_smul])

-- The polar form at two vectors, by definition.
theorem polarForm_apply (P : QuadraticMap F n m) (k : Fin m) (x y : Fin n → F) :
    P.polarForm k x y =
      evaluate P (x + y) k - evaluate P x k - evaluate P y k + evaluate P 0 k :=
  rfl

/-- **Matrix formula for the polar form.** Let $F$ be a field, $\mathcal{P} = (p_1, \dots, p_m)$ a
quadratic map from $F^n$ to $F^m$, given by polynomials of total degree at most two, and $p_k$ one
of its components, with upper-triangular coefficient matrix $A_k$ and polar differential matrix
$M_k = A_k + A_k^T$. For all $x, y \in F^n$, the polar form
$p_k'(x, y) = p_k(x + y) - p_k(x) - p_k(y) + p_k(0)$ equals $x^T M_k y$.

Source: derived here. -/
theorem polarForm_apply_eq_dotProduct (P : QuadraticMap F n m) (k : Fin m) (x y : Fin n → F) :
    P.polarForm k x y = x ⬝ᵥ (P.polarMatrix k *ᵥ y) :=
  P.second_difference_evaluate k x y

/-- **Gram matrix of the polar form.** Let $F$ be a field, $\mathcal{P} = (p_1, \dots, p_m)$ a
quadratic map from $F^n$ to $F^m$, given by polynomials of total degree at most two, and $p_k$ one
of its components, with upper-triangular coefficient matrix $A_k$. The matrix of the bilinear form
$p_k'(x, y) = p_k(x + y) - p_k(x) - p_k(y) + p_k(0)$ in the standard basis of $F^n$ is the polar
differential matrix $M_k = A_k + A_k^T$.

Source: derived here. -/
theorem toMatrix'_polarForm (P : QuadraticMap F n m) (k : Fin m) :
    LinearMap.BilinForm.toMatrix' (P.polarForm k) = P.polarMatrix k := by
  have h : P.polarForm k = (P.polarMatrix k).toBilin' :=
    LinearMap.ext₂ fun x y => by
      rw [toBilin'_apply', polarForm_apply_eq_dotProduct]
  rw [h, LinearMap.BilinForm.toMatrix'_toBilin']

-- The polar differential matrix is symmetric.
theorem isSymm_polarMatrix (P : QuadraticMap F n m) (k : Fin m) : (P.polarMatrix k).IsSymm :=
  isSymm_add_transpose_self _

-- The polar form is symmetric.
theorem isSymm_polarForm (P : QuadraticMap F n m) (k : Fin m) : (P.polarForm k).IsSymm :=
  ⟨fun x y => by simp only [polarForm_apply, add_comm x y]; ring⟩

-- The polar form of `p_k` is Mathlib's polar form of the quadratic form `x ↦ xᵀ A_k x`.
theorem polarForm_eq_polarBilin (P : QuadraticMap F n m) (k : Fin m) :
    P.polarForm k = (P.coeffMatrix k).toQuadraticForm'.polarBilin := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [toQuadraticForm', LinearMap.BilinMap.polarBilin_toQuadraticMap, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.flip_apply, toLinearMap₂'_apply', toLinearMap₂'_apply',
    polarForm_apply_eq_dotProduct, polarMatrix, add_mulVec, dotProduct_add,
    dotProduct_transpose_mulVec]

/-- **The polar differential matrix from any matrix of the polynomial.** Let $F$ be a field,
$\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, given by polynomials of total
degree at most two, and $p_k$ one of its components. If $A \in F^{n \times n}$, $b \in F^n$ and
$c \in F$ satisfy $p_k(x) = x^T A x + b^T x + c$ for every $x \in F^n$, then the polar differential
matrix of $p_k$ is $M_k = A + A^T$. The matrix $A$ need not be upper triangular.

Source: derived here. -/
theorem polarMatrix_eq_add_transpose (P : QuadraticMap F n m) (k : Fin m)
    {A : Matrix (Fin n) (Fin n) F} {b : Fin n → F} {c : F}
    (h : ∀ x, evaluate P x k = x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x + c) :
    P.polarMatrix k = A + Aᵀ := by
  refine Matrix.toBilin'.injective (LinearMap.ext₂ fun x y => ?_)
  rw [toBilin'_apply', toBilin'_apply', ← second_difference_evaluate, second_difference_eq h]

-- Above the diagonal, `M_k` has the coefficients of the products `x_i x_j`, `i < j`.
theorem polarMatrix_apply_of_lt (P : QuadraticMap F n m) (k : Fin m) {i j : Fin n} (h : i < j) :
    P.polarMatrix k i j = P.coeffMatrix k i j := by
  simp [polarMatrix, isUpperTriangular_coeffMatrix P k h]

-- On the diagonal, `M_k` has twice the coefficients of the squares `x_i ^ 2`.
theorem polarMatrix_apply_self (P : QuadraticMap F n m) (k : Fin m) (i : Fin n) :
    P.polarMatrix k i i = 2 * P.coeffMatrix k i i := by
  simp [polarMatrix, two_mul]

/-! ### Characteristic other than two -/

/-- **The quadratic part from the polar differential matrix.** Let $F$ be a field whose
characteristic is not $2$, $\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$,
given by polynomials of total degree at most two, and $p_k$ one of its components, with
upper-triangular coefficient matrix $A_k$ and polar differential matrix $M_k = A_k + A_k^T$. For
every $x \in F^n$, $x^T A_k x = \frac{1}{2} x^T M_k x$.

Source: derived here. -/
theorem dotProduct_coeffMatrix_mulVec (hF : ringChar F ≠ 2) (P : QuadraticMap F n m) (k : Fin m)
    (x : Fin n → F) :
    x ⬝ᵥ (P.coeffMatrix k *ᵥ x) = 2⁻¹ * (x ⬝ᵥ (P.polarMatrix k *ᵥ x)) := by
  rw [eq_inv_mul_iff_mul_eq₀ (Ring.two_ne_zero hF), polarMatrix, add_mulVec, dotProduct_add,
    dotProduct_transpose_mulVec, two_mul]

-- The quadratic part of a component determines its coefficient matrix, and conversely.
theorem homogeneousComponent_two_eq_iff {l : ℕ} (P : QuadraticMap F n m) (k : Fin m)
    (Q : QuadraticMap F n l) (r : Fin l) :
    homogeneousComponent 2 (P.val k) = homogeneousComponent 2 (Q.val r) ↔
      P.coeffMatrix k = Q.coeffMatrix r := by
  refine ⟨fun h => ?_, fun h => by simp only [homogeneousComponent_two_val, h]⟩
  ext i j
  rcases le_or_gt i j with hij | hij
  · have := congrArg (·.coeff (Finsupp.single i 1 + Finsupp.single j 1)) h
    simpa [coeff_homogeneousComponent, coeffMatrix_apply_of_le, hij] using this
  · rw [isUpperTriangular_coeffMatrix P k hij, isUpperTriangular_coeffMatrix Q r hij]

private theorem coeffMatrix_eq_iff {l : ℕ} (P : QuadraticMap F n m) (k : Fin m)
    (Q : QuadraticMap F n l) (r : Fin l) :
    P.coeffMatrix k = Q.coeffMatrix r ↔ (∀ i, P.coeffMatrix k i i = Q.coeffMatrix r i i) ∧
      ∀ i j, i < j → P.coeffMatrix k i j = Q.coeffMatrix r i j := by
  refine ⟨fun h => by simp [h], fun ⟨h₁, h₂⟩ => Matrix.ext fun i j => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h₂ i j hij
  · exact h₁ i
  · rw [isUpperTriangular_coeffMatrix P k hij, isUpperTriangular_coeffMatrix Q r hij]

private theorem polarMatrix_eq_iff {l : ℕ} (P : QuadraticMap F n m) (k : Fin m)
    (Q : QuadraticMap F n l) (r : Fin l) :
    P.polarMatrix k = Q.polarMatrix r ↔
      (∀ i, 2 * P.coeffMatrix k i i = 2 * Q.coeffMatrix r i i) ∧
      ∀ i j, i < j → P.coeffMatrix k i j = Q.coeffMatrix r i j := by
  constructor
  · refine fun h => ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa only [polarMatrix_apply_self] using congrFun₂ h i i
    · simpa only [polarMatrix_apply_of_lt _ _ hij] using congrFun₂ h i j
  · refine fun ⟨h₁, h₂⟩ => Matrix.ext fun i j => ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simpa only [polarMatrix_apply_of_lt _ _ hij] using h₂ i j hij
    · simpa only [polarMatrix_apply_self] using h₁ i
    · rw [← (P.isSymm_polarMatrix k).apply, ← (Q.isSymm_polarMatrix r).apply]
      simpa only [polarMatrix_apply_of_lt _ _ hij] using h₂ j i hij

/-- **The polar differential matrix determines the quadratic part.** Let $F$ be a field whose
characteristic is not $2$. Let $\mathcal{P} = (p_1, \dots, p_m)$ be a quadratic map from $F^n$ to
$F^m$ and $\mathcal{Q} = (q_1, \dots, q_l)$ one from $F^n$ to $F^l$, both given by polynomials of
total degree at most two. A component $p_k$ of $\mathcal{P}$ and a component $q_r$ of $\mathcal{Q}$
have the same polar differential matrix if and only if their homogeneous parts of degree two are the
same polynomial.

Source: derived here. -/
theorem polarMatrix_eq_iff_homogeneousComponent_two_eq (hF : ringChar F ≠ 2) {l : ℕ}
    (P : QuadraticMap F n m) (k : Fin m) (Q : QuadraticMap F n l) (r : Fin l) :
    P.polarMatrix k = Q.polarMatrix r ↔
      homogeneousComponent 2 (P.val k) = homogeneousComponent 2 (Q.val r) := by
  simp only [homogeneousComponent_two_eq_iff, coeffMatrix_eq_iff, polarMatrix_eq_iff,
    mul_right_inj' (Ring.two_ne_zero hF)]

/-! ### Characteristic two -/

-- An alternating matrix over a field has even rank: its bilinear form is nondegenerate on the
-- quotient by the radical. The quotient argument is adapted from the private lemma
-- `even_finrank_quot_ker` of `MathlibExt.LinearAlgebra.InvariantSymplecticForm`. Over a finite
-- field, `Matrix.natCard_alternating_rank_two_mul_add_one` also excludes odd ranks.
private theorem even_rank_of_isAlt {M : Matrix (Fin n) (Fin n) F} (hM : M.toBilin'.IsAlt) :
    Even M.rank := by
  set B := M.toBilin'
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker B := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, LinearMap.ext_iff,
      ← dotProduct_eq_zero_iff]
    refine forall_congr' fun y => ?_
    rw [LinearMap.zero_apply, ← hM.neg_eq, neg_eq_zero, toBilin'_apply', dotProduct_comm]
  let Q : LinearMap.BilinForm F ((Fin n → F) ⧸ LinearMap.ker B) :=
    hM.isRefl.liftQ₂ B (LinearMap.ker B) le_rfl
  have hQ : Q.IsAlt := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact hM x
  have hN : Q.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hQ.isRefl).mpr fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      exact fun hx => (Submodule.Quotient.mk_eq_zero _).mpr
        (LinearMap.ext fun y => hx (Submodule.Quotient.mk y))
  have h := hQ.even_finrank hN
  rwa [← hker, LinearEquiv.finrank_eq M.mulVecLin.quotKerEquivRange] at h

section CharTwo

variable [CharP F 2]

-- In characteristic two the diagonal of the polar differential matrix is zero.
theorem polarMatrix_apply_self_eq_zero (P : QuadraticMap F n m) (k : Fin m) (i : Fin n) :
    P.polarMatrix k i i = 0 := by
  rw [polarMatrix_apply_self, CharTwo.two_eq_zero, zero_mul]

/-- **Alternating in characteristic two.** Let $F$ be a field of characteristic $2$,
$\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, given by polynomials of total
degree at most two, and $p_k$ one of its components. The polar differential matrix $M_k$ of $p_k$ is
alternating: it is symmetric, and every diagonal entry is $0$.

Source: derived here. -/
theorem polarMatrix_isSymm_and_apply_self_eq_zero (P : QuadraticMap F n m) (k : Fin m) :
    (P.polarMatrix k).IsSymm ∧ ∀ i, P.polarMatrix k i i = 0 :=
  ⟨P.isSymm_polarMatrix k, P.polarMatrix_apply_self_eq_zero k⟩

-- In characteristic two the polar form is alternating.
theorem isAlt_polarForm (P : QuadraticMap F n m) (k : Fin m) : (P.polarForm k).IsAlt := by
  intro x
  rw [polarForm_apply_eq_dotProduct, polarMatrix, add_mulVec, dotProduct_add,
    dotProduct_transpose_mulVec, CharTwo.add_self_eq_zero]

/-- **Even rank in characteristic two.** Let $F$ be a field of characteristic $2$,
$\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, given by polynomials of total
degree at most two, and $p_k$ one of its components. The rank of the polar differential matrix $M_k$
of $p_k$ is even.

Source: derived here. -/
theorem even_rank_polarMatrix (P : QuadraticMap F n m) (k : Fin m) :
    Even (P.polarMatrix k).rank := by
  refine even_rank_of_isAlt ?_
  rw [← toMatrix'_polarForm, toBilin'_toMatrix']
  exact P.isAlt_polarForm k

/-- **The polar form in characteristic two.** Let $F$ be a field of characteristic $2$,
$\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, given by polynomials of total
degree at most two, and $p_k$ one of its components. Write $a_{ij}$, for $i \le j$, for the
coefficient of $x_i x_j$ in $p_k$. For all $x, y \in F^n$, the polar form
$p_k'(x, y) = p_k(x + y) - p_k(x) - p_k(y) + p_k(0)$ is
$$p_k'(x, y) = \sum_{i < j} a_{ij} (x_i y_j + x_j y_i).$$
The coefficients $a_{ii}$ of the squares do not occur in the sum.

Source: derived here. -/
theorem polarForm_apply_eq_sum_Ioi (P : QuadraticMap F n m) (k : Fin m) (x y : Fin n → F) :
    P.polarForm k x y =
      ∑ i, ∑ j ∈ Finset.Ioi i, P.coeffMatrix k i j * (x i * y j + x j * y i) := by
  have h : P.polarForm k x y = ∑ i, ∑ j, P.coeffMatrix k i j * (x i * y j + x j * y i) := by
    rw [polarForm_apply_eq_dotProduct, polarMatrix, add_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  refine Finset.sum_congr rfl fun i _ =>
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  rcases (not_lt.mp (mt Finset.mem_Ioi.mpr hj)).lt_or_eq with hij | rfl
  · rw [isUpperTriangular_coeffMatrix P k hij, zero_mul]
  · rw [CharTwo.add_self_eq_zero, mul_zero]

/-- **What the polar differential matrix records in characteristic two.** Let $F$ be a field of
characteristic $2$. Let $\mathcal{P} = (p_1, \dots, p_m)$ be a quadratic map from $F^n$ to $F^m$ and
$\mathcal{Q} = (q_1, \dots, q_l)$ one from $F^n$ to $F^l$, both given by polynomials of total degree
at most two. A component $p_k$ of $\mathcal{P}$ and a component $q_r$ of $\mathcal{Q}$ have the same
polar differential matrix if and only if, for all $i < j$, they have the same coefficient of
$x_i x_j$. The coefficients of the squares $x_i^2$ may differ.

Source: derived here. -/
theorem polarMatrix_eq_iff_of_charTwo {l : ℕ} (P : QuadraticMap F n m) (k : Fin m)
    (Q : QuadraticMap F n l) (r : Fin l) :
    P.polarMatrix k = Q.polarMatrix r ↔
      ∀ i j, i < j → P.coeffMatrix k i j = Q.coeffMatrix r i j := by
  simp [polarMatrix_eq_iff, CharTwo.two_eq_zero]

end CharTwo

/-! ### Linear changes of coordinates -/

private theorem totalDegree_aeval_toMvPolynomial_le {l d : ℕ} (T : Matrix (Fin n) (Fin l) F)
    {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ d) :
    (aeval T.toMvPolynomial p).totalDegree ≤ d := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine ((homogeneousComponent_isHomogeneous i p).aeval _
    T.toMvPolynomial_isHomogeneous).totalDegree_le.trans ?_
  rw [Finset.mem_range] at hi
  omega

/-- **Linear change of coordinates in a quadratic map.** Let $F$ be a field,
$\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, given by polynomials of total
degree at most two, and $T \in F^{n \times l}$ a matrix, not necessarily square or invertible. The
quadratic map $\mathcal{P} \circ T$ from $F^l$ to $F^m$ has as its components the polynomials
obtained from $p_1, \dots, p_m$ by substituting $\sum_{j} T_{ij} u_j$ for each variable $x_i$. Its
value at $u \in F^l$ is $\mathcal{P}(T u)$ (`evaluate_compMatrix`).

Source: introduced here, for the change of coordinates $x = T u$. -/
noncomputable def compMatrix {l : ℕ} (P : QuadraticMap F n m) (T : Matrix (Fin n) (Fin l) F) :
    QuadraticMap F l m :=
  ⟨fun k => aeval T.toMvPolynomial (P.val k),
    fun k => by exact totalDegree_aeval_toMvPolynomial_le T (P.property k)⟩

-- The map `P ∘ T` takes the value `P(T u)` at `u`.
theorem evaluate_compMatrix {l : ℕ} (P : QuadraticMap F n m) (T : Matrix (Fin n) (Fin l) F)
    (u : Fin l → F) : evaluate (P.compMatrix T) u = evaluate P (T *ᵥ u) := by
  have h (p : MvPolynomial (Fin n) F) :
      eval u (aeval T.toMvPolynomial p) = eval (T *ᵥ u) p := by
    simpa [aeval_eq_eval, toMvPolynomial_eval_eq_apply] using
      comp_aeval_apply (R := F) T.toMvPolynomial (aeval u) p
  exact funext fun k => h (P.val k)

/-- **Congruence of polar differential matrices.** Let $F$ be a field,
$\mathcal{P} = (p_1, \dots, p_m)$ a quadratic map from $F^n$ to $F^m$, given by polynomials of total
degree at most two, and $p_k$ one of its components, with polar differential matrix $M_k$. For every
matrix $T \in F^{n \times l}$, the polar differential matrix of the component $p_k \circ T$ of
$\mathcal{P} \circ T$ is $T^T M_k T$. In particular, an invertible linear change of coordinates
$x = T u$, $T \in \mathrm{GL}_n(F)$, replaces $M_k$ by the congruent matrix $T^T M_k T$.

Source: derived here. -/
theorem polarMatrix_compMatrix {l : ℕ} (P : QuadraticMap F n m) (T : Matrix (Fin n) (Fin l) F)
    (k : Fin m) : (P.compMatrix T).polarMatrix k = Tᵀ * P.polarMatrix k * T := by
  refine Matrix.toBilin'.injective (LinearMap.ext₂ fun x y => ?_)
  rw [toBilin'_apply', toBilin'_apply', ← polarForm_apply_eq_dotProduct, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm,
    ← polarForm_apply_eq_dotProduct]
  simp only [polarForm_apply, evaluate_compMatrix, mulVec_add, mulVec_zero]

end MultivariateQuadratic.QuadraticMap
