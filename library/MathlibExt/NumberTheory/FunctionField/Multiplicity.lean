/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Prime multiplicities in monic polynomials

Degree slices, the power-free condition, the moments and prime sums for fixed multiplicity, and the
function field Mertens constant.
-/

open Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

@[expose] public section

/--
**Monic polynomials of fixed degree.** For a finite field $F$ and a natural number $n$, $M_n$ is
the finite set of monic polynomials of degree $n$ over $F$: the polynomials
$X^n + c_{n-1} X^{n-1} + \dots + c_1 X + c_0$ with $c_0, \dots, c_{n-1} \in F$.
Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public noncomputable def fixedDegreeMonic (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    Finset (Polynomial F) :=
  Finset.univ.image fun c : Fin n → F =>
    X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/--
**Membership in $M_n$.** Let $F$ be a finite field and $n \in \mathbb{N}$. A polynomial $f$ over
$F$ lies in the set $M_n$ of monic polynomials of degree $n$ over $F$ if and only if there are
$c_0, \dots, c_{n-1} \in F$ with $f = X^n + \sum_{i=0}^{n-1} c_i X^i$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public theorem mem_fixedDegreeMonic_iff (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (f : Polynomial F) :
    f ∈ fixedDegreeMonic F n ↔
      ∃ c : Fin n → F, X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ) = f := by
  simp [fixedDegreeMonic]

/--
**The only monic polynomial of degree zero.** For every finite field $F$, the set $M_0$ of monic
polynomials of degree $0$ over $F$ is $\{1\}$.
Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public theorem fixedDegreeMonic_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    fixedDegreeMonic F 0 = {1} := by
  ext f
  simp [fixedDegreeMonic]

/--
**Monic irreducible polynomials.** For a field $F$, $\mathcal{P}$ is the set of polynomials over
$F$ that are monic and irreducible; these are the prime polynomials of the paper.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public def monicIrreducible (F : Type*) [Field F] : Set (Polynomial F) :=
  {P | P.Monic ∧ Irreducible P}

/--
**Membership in the set of monic irreducible polynomials.** Let $F$ be a field. A polynomial $P$
over $F$ lies in the set $\mathcal{P}$ of monic irreducible polynomials over $F$ if and only if
$P$ is monic and irreducible.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public theorem mem_monicIrreducible_iff (F : Type*) [Field F] (P : Polynomial F) :
    P ∈ monicIrreducible F ↔ P.Monic ∧ Irreducible P := by
  rfl

/--
**$h$-free polynomials.** Let $F$ be a field and $h$ a natural number. The set $S_h$ of
$h$-free polynomials over $F$ consists of the monic polynomials $f$ over $F$ such that no monic
irreducible polynomial $P$ over $F$ satisfies $P^h \mid f$.

The condition makes sense for every natural number $h$; the paper's asymptotic theorems
separately assume $h \ge 2$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public def hFree (F : Type*) [Field F] (h : ℕ) : Set (Polynomial F) :=
  {f | f.Monic ∧ ∀ P ∈ monicIrreducible F, ¬P ^ h ∣ f}

/--
**The polynomial $1$ is $h$-free.** For every field $F$ and every natural number $h \ge 1$,
the constant polynomial $1 \in F[X]$ is $h$-free: it is monic and no $h$-th power of a monic
irreducible polynomial divides it.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public theorem one_mem_hFree (F : Type*) [Field F] (h : ℕ) (hh : 0 < h) :
    (1 : Polynomial F) ∈ hFree F h := by
  refine ⟨monic_one, ?_⟩
  intro P hP hdiv
  have hpow : IsUnit (P ^ h) := isUnit_iff_dvd_one.mpr hdiv
  exact hP.2.not_isUnit ((isUnit_pow_iff hh.ne').mp hpow)

/--
**Number of prime factors of given multiplicity.** Let $F$ be a field and $k \in \mathbb{N}$. For a
nonzero polynomial $f$ over $F$, $\omega_k(f)$ is the number of distinct monic irreducible
polynomials $P$ dividing $f$ whose multiplicity in $f$ (the largest $m$ with $P^m \mid f$) is
exactly $k$. For the zero polynomial, $\omega_k(0) = 0$ by convention.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public noncomputable def omegaMult (F : Type*) [Field F] (k : ℕ) (f : Polynomial F) : ℕ := by
  classical
  exact if f = 0 then 0 else
    ((normalizedFactors f).toFinset.filter fun P => (normalizedFactors f).count P = k).card

/--
**$\omega_k$ vanishes at the zero polynomial.** For every field $F$ and every natural number $k$,
$\omega_k(0) = 0$. Here $\omega_k(f)$ is the number of distinct monic irreducible polynomials
dividing a nonzero polynomial $f$ over $F$ with multiplicity exactly $k$, and $\omega_k(0) = 0$
by convention, so this records that convention.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public theorem omegaMult_zero (F : Type*) [Field F] (k : ℕ) :
    omegaMult F k 0 = 0 := by
  simp [omegaMult]

/--
**$\omega_k$ vanishes at the polynomial $1$.** For every field $F$ and every natural number $k$,
$\omega_k(1) = 0$, where $\omega_k(f)$ is the number of distinct monic irreducible polynomials
dividing a nonzero polynomial $f$ over $F$ with multiplicity exactly $k$.

The polynomial $1$ is a unit, so it has no monic irreducible factors.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Definitions.
-/
public theorem omegaMult_one (F : Type*) [Field F] (k : ℕ) :
    omegaMult F k 1 = 0 := by
  simp [omegaMult, normalizedFactors_one]

/-- **The polynomial norm $q^{\deg f}$ over a finite field.** Let $F$ be a finite field with
$q$ elements. The norm of a polynomial $f \in F[X]$ is the real number $|f| = q^{\deg f}$ if
$f \neq 0$, and $|0| = 0$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Introduction. -/
public noncomputable def polyNorm (F : Type*) [Field F] [Fintype F] (f : Polynomial F) : ℝ :=
  if f = 0 then 0 else (Fintype.card F : ℝ) ^ f.natDegree

/-- **The zero polynomial has norm $0$.** For every finite field $F$, the norm of the zero
polynomial in $F[X]$ is $|0| = 0$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Introduction. -/
public theorem polyNorm_zero (F : Type*) [Field F] [Fintype F] : polyNorm F 0 = 0 := by
  simp [polyNorm]

/-- **A nonzero polynomial has norm $q^{\deg f}$.** Let $F$ be a finite field with $q$
elements. Every nonzero polynomial $f \in F[X]$ has norm $|f| = q^{\deg f}$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Introduction. -/
public theorem polyNorm_of_ne_zero (F : Type*) [Field F] [Fintype F] {f : Polynomial F}
    (hf : f ≠ 0) : polyNorm F f = (Fintype.card F : ℝ) ^ f.natDegree := by
  simp [polyNorm, hf]

/-- **Moments of $\omega_k$ over $h$-free polynomials.** Let $F$ be a finite field and let $h$,
$k$, $j$, $n$ be natural numbers. Let $S_h$ be the set of $h$-free monic polynomials over $F$
(those divisible by no $P^h$ with $P$ monic irreducible), $M_n$ the set of monic polynomials of
degree $n$ over $F$, and $\omega_k(f)$ the number of distinct monic irreducible factors of $f$
whose multiplicity is exactly $k$. The $j$-th moment of $\omega_k$ over the $h$-free monic
polynomials of degree $n$ is the real number
$$\frac{1}{|S_h \cap M_n|} \sum_{f \in S_h \cap M_n} \omega_k(f)^j,$$
which is $0$ when $S_h \cap M_n$ is empty.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorems 1 and 3. -/
public noncomputable def hFreeMoment (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h k j n : ℕ) : ℝ :=
  (∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F k f : ℝ) ^ j) /
    (((fixedDegreeMonic F n).filter (· ∈ hFree F h)).card : ℝ)

/-- **Explicit formula for the moments over h-free polynomials.** Let $F$ be a finite field and
let $h, k, j, n$ be natural numbers. Write $M_n$ for the monic polynomials of degree $n$ over
$F$, $S_h$ for the $h$-free monic polynomials (those divisible by the $h$-th power of no monic
irreducible polynomial) and $\omega_k(f)$ for the number of distinct monic irreducible factors of
$f$ of multiplicity exactly $k$. Then the $j$-th moment of $\omega_k$ over $S_h \cap M_n$ equals
$$\frac{1}{|S_h \cap M_n|} \sum_{f \in S_h \cap M_n} \omega_k(f)^j,$$
which is $0$ when $S_h \cap M_n$ is empty.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorems 1 and 3. -/
public theorem hFreeMoment_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h k j n : ℕ) : hFreeMoment F h k j n =
      (∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F k f : ℝ) ^ j) /
        (((fixedDegreeMonic F n).filter (· ∈ hFree F h)).card : ℝ) := rfl

/-- **The prime sum $S_{h,k}$ for multiplicity $k$ on $h$-free polynomials.** Let $F$ be a finite
field with $q$ elements and let $h$, $k$ be natural numbers. For a monic irreducible polynomial
$P$ over $F$ write $|P| = q^{\deg P}$ and $a_P = |P|^{\max(h-k-1,\,0)} (|P| - 1)/(|P|^h - 1)$,
read as $0$ when the denominator vanishes (only when $h = 0$). Then $S_{h,k}$ is the real number
$\sum_P a_P$, the sum over all monic irreducible $P$, taken to be $0$ when the series does not
converge absolutely.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3. -/
public noncomputable def hFreeOmegaMultSum (F : Type*) [Field F] [Fintype F] (h k : ℕ) : ℝ :=
  ∑' P : monicIrreducible F,
    polyNorm F P ^ (h - k - 1) * (polyNorm F P - 1) / (polyNorm F P ^ h - 1)

/-- **Series formula for the prime sum $S_{h,k}$.** Let $F$ be a finite field with $q$ elements
and let $h$, $k$ be natural numbers. For a monic irreducible polynomial $P$ over $F$ write
$|P| = q^{\deg P}$ and $a_P = |P|^{\max(h-k-1,\,0)} (|P| - 1)/(|P|^h - 1)$, read as $0$ when the
denominator vanishes (only when $h = 0$). Then the prime sum $S_{h,k}$ for multiplicity $k$ on
$h$-free polynomials equals $\sum_P a_P$, the sum over all monic irreducible $P$, taken to be $0$
when the series does not converge absolutely.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3. -/
public theorem hFreeOmegaMultSum_eq (F : Type*) [Field F] [Fintype F] (h k : ℕ) :
    hFreeOmegaMultSum F h k = ∑' P : monicIrreducible F,
      polyNorm F P ^ (h - k - 1) * (polyNorm F P - 1) / (polyNorm F P ^ h - 1) := rfl

/-- **Function field Mertens constant.** For a finite field $F$ with $q$ elements, the analogue
of the first Mertens constant is
$$B_1 = \gamma + \sum_P \left(\log\left(1 - \frac{1}{|P|}\right) + \frac{1}{|P|}\right),$$
where $\gamma$ is the Euler–Mascheroni constant, the sum runs over the monic irreducible
polynomials $P$ over $F$, and $|P| = q^{\deg P}$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Introduction. -/
public noncomputable def functionFieldMertensConstant (F : Type*) [Field F] [Fintype F] : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' P : monicIrreducible F, (Real.log (1 - 1 / polyNorm F P) + 1 / polyNorm F P)

/-- **Series for the function field Mertens constant.** For a finite field $F$ with $q$ elements,
the function field Mertens constant $B_1$ of $F$ equals
$$\gamma + \sum_P \left(\log\left(1 - \frac{1}{|P|}\right) + \frac{1}{|P|}\right),$$
where $\gamma$ is the Euler–Mascheroni constant, the sum runs over the monic irreducible
polynomials $P$ over $F$, and $|P| = q^{\deg P}$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Introduction. -/
public theorem functionFieldMertensConstant_eq (F : Type*) [Field F] [Fintype F] :
    functionFieldMertensConstant F = Real.eulerMascheroniConstant +
      ∑' P : monicIrreducible F, (Real.log (1 - 1 / polyNorm F P) + 1 / polyNorm F P) := rfl

/-- **The prime sum $T_h$.** Let $F$ be a finite field with $q$ elements, let $h$ be a natural
number, and write $|P| = q^{\deg P}$ for a monic irreducible polynomial $P$ over $F$. The prime
sum $T_h$ is the real number
$$T_h = \sum_P \frac{|P|^{h-1} - 1}{|P|\,(|P|^h - 1)},$$
the sum running over all monic irreducible polynomials $P$ over $F$, where, when $h = 0$, the
exponent $h - 1$ is read as $0$ and each summand, whose denominator then vanishes, is read as $0$;
the sum is taken to be $0$ if it does not converge absolutely.
For $h \ge 2$ it is the prime sum in the constant term of the mean number of monic irreducible
factors of multiplicity exactly one of a monic $h$-free polynomial of degree $n$ (Theorem 1).

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 1. -/
public noncomputable def hFreeOmegaOneSum (F : Type*) [Field F] [Fintype F] (h : ℕ) : ℝ :=
  ∑' P : monicIrreducible F,
    (polyNorm F P ^ (h - 1) - 1) / (polyNorm F P * (polyNorm F P ^ h - 1))

/-- **Unfolding the prime sum $T_h$.** Let $F$ be a finite field with $q$ elements, let $h$ be a
natural number, and write $|P| = q^{\deg P}$ for a monic irreducible polynomial $P$ over $F$. Then
the prime sum $T_h$ equals the real sum over all monic irreducible polynomials $P$ over $F$
$$\sum_P \frac{|P|^{h-1} - 1}{|P|\,(|P|^h - 1)},$$
where, when $h = 0$, the exponent $h - 1$ is read as $0$ and each summand, whose denominator then
vanishes, is read as $0$; the sum is taken to be $0$ if it does not converge absolutely.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 1. -/
public theorem hFreeOmegaOneSum_eq (F : Type*) [Field F] [Fintype F] (h : ℕ) :
    hFreeOmegaOneSum F h = ∑' P : monicIrreducible F,
      (polyNorm F P ^ (h - 1) - 1) / (polyNorm F P * (polyNorm F P ^ h - 1)) := rfl

/-- **The squared prime sum $U_h$ for multiplicity $1$ on $h$-free polynomials.** Let $F$ be a
finite field with $q$ elements, let $h$ be a natural number, and for a monic irreducible
polynomial $P$ over $F$ write $|P| = q^{\deg P}$. Then $U_h$ is the real number
$$U_h = \sum_P \left(\frac{|P|^{\max(h-2,\,0)} (|P| - 1)}{|P|^h - 1}\right)^2,$$
the sum over all monic irreducible $P$, where a quotient with zero denominator (only when
$h = 0$) is read as $0$ and the sum is $0$ when the series does not converge absolutely.

$U_h$ enters the constants in the second moment and the variance of the number of distinct monic
irreducible factors of multiplicity exactly $1$ over $h$-free polynomials.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 1. -/
public noncomputable def hFreeOmegaOneSqSum (F : Type*) [Field F] [Fintype F] (h : ℕ) : ℝ :=
  ∑' P : monicIrreducible F,
    (polyNorm F P ^ (h - 2) * (polyNorm F P - 1) / (polyNorm F P ^ h - 1)) ^ 2

/-- **Series formula for the squared prime sum $U_h$.** Let $F$ be a finite field with $q$
elements, let $h$ be a natural number, and for a monic irreducible polynomial $P$ over $F$ write
$|P| = q^{\deg P}$. Then the squared prime sum $U_h$ for multiplicity $1$ on $h$-free polynomials
equals
$$\sum_P \left(\frac{|P|^{\max(h-2,\,0)} (|P| - 1)}{|P|^h - 1}\right)^2,$$
the sum over all monic irreducible $P$, where a quotient with zero denominator (only when
$h = 0$) is read as $0$ and the sum is $0$ when the series does not converge absolutely.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 1. -/
public theorem hFreeOmegaOneSqSum_eq (F : Type*) [Field F] [Fintype F] (h : ℕ) :
    hFreeOmegaOneSqSum F h = ∑' P : monicIrreducible F,
      (polyNorm F P ^ (h - 2) * (polyNorm F P - 1) / (polyNorm F P ^ h - 1)) ^ 2 := rfl

end

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def lowerCoeffsEquiv (F : Type*) [Field F] (n : ℕ) :
    (Fin n → F) ≃ {f : F[X] // f.Monic ∧ f.natDegree = n} :=
  (degreeLTEquiv F n).toEquiv.symm.trans (monicEquivDegreeLT n).symm

private theorem fixedDegreeMonic_image (n : ℕ) :
    fixedDegreeMonic F n = Finset.univ.image (fun c => (lowerCoeffsEquiv F n c).val) := by
  simp only [fixedDegreeMonic, C_mul_X_pow_eq_monomial]
  rfl

/-- Membership in the degree slice is equivalent to monicity and the specified degree. -/
public theorem mem_fixedDegreeMonic {n : ℕ} {f : F[X]} :
    f ∈ fixedDegreeMonic F n ↔ f.Monic ∧ f.natDegree = n := by
  rw [fixedDegreeMonic_image, Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact (lowerCoeffsEquiv F n c).property
  · intro hf
    exact ⟨(lowerCoeffsEquiv F n).symm ⟨f, hf⟩, Finset.mem_univ _, by simp⟩

/-- There are `q ^ n` monic polynomials of degree `n` over a field of size `q`. -/
public theorem card_fixedDegreeMonic (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (fixedDegreeMonic F n).card = Fintype.card F ^ n := by
  rw [fixedDegreeMonic_image, Finset.card_image_of_injective _ (by
    exact Subtype.val_injective.comp (lowerCoeffsEquiv F n).injective)]
  simp

end MetaMathlibExt
