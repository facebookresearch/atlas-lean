/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.MultivariateQuadratic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The Hidden Field Equations (HFE) trapdoor

Let $K = \mathbb{F}_q$ be a finite field with $q$ elements, $L$ a field that is a $K$-algebra and
$\varphi : K^n \to L$ a $K$-linear isomorphism, so that $L$ is an extension of $K$ of degree $n$.
The HFE trapdoor takes a univariate polynomial $F \in L[X]$ whose monomials have the exponents
$q^i + q^j$ and $q^i$ ($0 \le i \le j < n$) and $0$, each at most a degree bound $D$, and two
invertible affine maps $S$ and $T$ of $K^n$. As $X \mapsto X^{q^i}$ is $K$-linear on $L$, the
central map $\varphi^{-1} \circ F \circ \varphi$ of $K^n$ is given by $n$ polynomials in $n$
variables of total degree at most two, and so is the public map
$\mathcal{P} = S \circ \varphi^{-1} \circ F \circ \varphi \circ T$. Knowing $F$, $S$ and $T$, one
inverts $\mathcal{P}$ at $y$ by solving the univariate equation $F(X) = \varphi(S^{-1}(y))$ in $L$.

## Main definitions

* `IsHFEPolynomial q n D F`: $F$ is an HFE polynomial for $q$, $n$ and the degree bound $D$.
* `centralMap φ F`: the central map $\varphi^{-1} \circ F \circ \varphi$.
* `SecretKey K L n D`: an HFE polynomial $F \in L[X]$ with two invertible affine maps $S$, $T$.
* `SecretKey.publicMap φ sk`: the public map $\mathcal{P} = S \circ \varphi^{-1} \circ F \circ
  \varphi \circ T$.
* `SecretKey.invert φ sk y`: the outputs $T^{-1}(\varphi^{-1}(X))$ of the trapdoor inversion at
  $y$, for the solutions $X \in L$ of $F(X) = \varphi(S^{-1}(y))$.

## Main results

* `IsHFEPolynomial.natDegree_le`: an HFE polynomial has degree at most $D$.
* `exists_quadraticMap_evaluate_eq_centralMap`,
  `SecretKey.exists_quadraticMap_evaluate_eq_publicMap`: the central map and the public map are
  the values of quadratic maps from $K^n$ to $K^n$, in the sense of the MQ problem
  (`MultivariateQuadratic.QuadraticMap`).
* `SecretKey.mem_invert_iff`: the trapdoor inversion at $y$ outputs exactly the preimages of $y$
  under the public map.
* `SecretKey.trapdoor_spec`: these results for HFE's parameters $n \ge 1$ and $D \ge 2$.

## Implementation notes

The definitions and results hold for all natural numbers $n$ and $D$; HFE takes $n \ge 1$ and
$D \ge 2$, and `SecretKey.trapdoor_spec` states the results under these two hypotheses. Running
time is not formalized: neither the requirement that $D$ be small enough for univariate root
finding to be efficient nor any time bound for the inversion is stated here, and no result here
concerns the efficiency of the inversion. `SecretKey.invert` is only the set of outputs of the
inversion, and it uses every solution of $F(X) = Y$ in $L$, also when $F$ is the constant
polynomial $Y$, when every point of $K^n$ is a preimage. No distribution for choosing $F$, $S$ and
$T$ is fixed. The coordinates of $K^n$ and the indices $i, j$ are numbered from $0$, as `Fin n`.

## References

* J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
  Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Springer, 1996, Sections 3–4,
  [DOI 10.1007/3-540-68339-9_4](https://doi.org/10.1007/3-540-68339-9_4) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.Multivariate.HFE

open Polynomial

/-! ### HFE polynomials -/

/-- **HFE central polynomial.** Let $R$ be a semiring and $q$, $n$ and $D$ natural numbers. A
polynomial $F \in R[X]$ is an HFE polynomial for $q$, $n$ and the degree bound $D$ if there are
coefficients $\alpha_{ij}, \beta_i, \gamma \in R$ with
$$F(X) = \sum_{\substack{0 \le i \le j < n \\ q^i + q^j \le D}} \alpha_{ij} X^{q^i + q^j}
  + \sum_{\substack{0 \le i < n \\ q^i \le D}} \beta_i X^{q^i} + \gamma.$$
In HFE, $R$ is the extension of degree $n$ of a finite field with $q$ elements, $n \ge 1$ and
$D \ge 2$; the definition allows any semiring and all natural numbers $q$, $n$ and $D$. Two
exponents may coincide, such as $q^i + q^i = q^{i+1}$ for $q = 2$.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
def IsHFEPolynomial {R : Type*} [Semiring R] (q n D : ℕ) (F : R[X]) : Prop :=
  ∃ (α : Fin n → Fin n → R) (β : Fin n → R) (γ : R),
    F = ∑ ij ∈ Finset.univ.filter
          (fun ij : Fin n × Fin n => ij.1 ≤ ij.2 ∧ q ^ (ij.1 : ℕ) + q ^ (ij.2 : ℕ) ≤ D),
          C (α ij.1 ij.2) * X ^ (q ^ (ij.1 : ℕ) + q ^ (ij.2 : ℕ)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => q ^ (i : ℕ) ≤ D), C (β i) * X ^ q ^ (i : ℕ) +
        C γ

/-- **HFE polynomials have degree at most the degree bound.** Let $R$ be a semiring and $q$, $n$
and $D$ natural numbers. Every HFE polynomial $F \in R[X]$ for $q$, $n$ and the degree bound $D$
has degree at most $D$.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
theorem IsHFEPolynomial.natDegree_le {R : Type*} [Semiring R] {q n D : ℕ} {F : R[X]}
    (hF : IsHFEPolynomial q n D F) : F.natDegree ≤ D := by
  obtain ⟨α, β, γ, rfl⟩ := hF
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) (by simp)
  · refine natDegree_sum_le_of_forall_le _ _ fun ij hij => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_filter.mp hij).2.2
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_filter.mp hi).2

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-! ### Polynomial functions of degree at most two -/

section Quadratic

open MvPolynomial

-- The functions on `K^n` that a polynomial of total degree at most two gives.
private def IsQuad (g : (Fin n → K) → K) : Prop :=
  ∃ p : MvPolynomial (Fin n) K, p.totalDegree ≤ 2 ∧ ∀ x, MvPolynomial.eval x p = g x

private theorem isQuad_const (c : K) : IsQuad (n := n) fun _ => c :=
  ⟨MvPolynomial.C c, by simp, fun x => by simp⟩

private theorem IsQuad.add {g h : (Fin n → K) → K} (hg : IsQuad g) (hh : IsQuad h) :
    IsQuad fun x => g x + h x := by
  obtain ⟨p, hp, hpe⟩ := hg
  obtain ⟨r, hr, hre⟩ := hh
  exact ⟨p + r, (totalDegree_add _ _).trans (max_le hp hr), fun x => by simp [hpe, hre]⟩

private theorem IsQuad.const_mul {g : (Fin n → K) → K} (c : K) (hg : IsQuad g) :
    IsQuad fun x => c * g x := by
  obtain ⟨p, hp, hpe⟩ := hg
  exact ⟨MvPolynomial.C c * p, (totalDegree_mul _ _).trans (by simpa using hp),
    fun x => by simp [hpe]⟩

private theorem IsQuad.sum {ι : Type*} (s : Finset ι) {g : ι → (Fin n → K) → K}
    (h : ∀ i ∈ s, IsQuad (g i)) : IsQuad fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuad_const (n := n) (0 : K)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem isQuad_coord (i : Fin n) : IsQuad fun x : Fin n → K => x i :=
  ⟨X i, by simp [totalDegree_X], fun x => by simp⟩

private theorem isQuad_coord_mul_coord (i j : Fin n) : IsQuad fun x : Fin n → K => x i * x j :=
  ⟨X i * X j, (totalDegree_mul _ _).trans (by simp [totalDegree_X]), fun x => by simp⟩

private theorem isQuad_linear (f : (Fin n → K) →ₗ[K] K) : IsQuad fun x => f x := by
  have h : (fun x => f x) = fun x => ∑ i, f (fun j => if i = j then 1 else 0) * x i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [h]
  exact IsQuad.sum _ fun i _ => (isQuad_coord i).const_mul _

-- The functions from `K^n` to `L` whose composite with every `K`-linear map `L → K` a polynomial
-- of total degree at most two gives.
private def IsQuadL (h : (Fin n → K) → L) : Prop :=
  ∀ ψ : L →ₗ[K] K, IsQuad fun x => ψ (h x)

private theorem isQuadL_const (c : L) : IsQuadL (K := K) (n := n) fun _ => c :=
  fun ψ => isQuad_const (ψ c)

private theorem IsQuadL.add {g h : (Fin n → K) → L} (hg : IsQuadL g) (hh : IsQuadL h) :
    IsQuadL fun x => g x + h x :=
  fun ψ => by simpa only [map_add] using (hg ψ).add (hh ψ)

private theorem IsQuadL.const_mul {h : (Fin n → K) → L} (c : L) (hh : IsQuadL h) :
    IsQuadL fun x => c * h x :=
  fun ψ => by simpa using hh (ψ ∘ₗ LinearMap.mulLeft K c)

private theorem IsQuadL.sum {ι : Type*} (s : Finset ι) {g : ι → (Fin n → K) → L}
    (h : ∀ i ∈ s, IsQuadL (g i)) : IsQuadL fun x => ∑ i ∈ s, g i x :=
  fun ψ => by simpa only [map_sum] using IsQuad.sum s fun i hi => h i hi ψ

private theorem isQuadL_linear (a : (Fin n → K) →ₗ[K] L) : IsQuadL fun x => a x :=
  fun ψ => isQuad_linear (ψ ∘ₗ a)

-- The product of two `K`-linear maps `K^n → L`: expand both in the standard basis.
private theorem isQuadL_linear_mul_linear (a b : (Fin n → K) →ₗ[K] L) :
    IsQuadL fun x => a x * b x := by
  intro ψ
  let e : Fin n → Fin n → K := fun i j => if i = j then 1 else 0
  have h : (fun x => ψ (a x * b x)) =
      fun x => ∑ i, ∑ j, ψ (a (e i) * b (e j)) * (x i * x j) := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ a x, LinearMap.pi_apply_eq_sum_univ b x,
      Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rw [h]
  exact IsQuad.sum _ fun i _ => IsQuad.sum _ fun j _ => (isQuad_coord_mul_coord i j).const_mul _

variable [Fintype K]

-- The `K`-linear map `x ↦ x ^ q ^ i` of `L`, for `q` the number of elements of `K`.
private noncomputable def frobPow (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (i : ℕ) : L →ₗ[K] L :=
  ((FiniteField.frobeniusAlgHom K L) ^ i).toLinearMap

private theorem frobPow_apply (i : ℕ) (x : L) : frobPow K L i x = x ^ Fintype.card K ^ i := by
  simp only [frobPow, AlgHom.toLinearMap_apply, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom,
    pow_iterate]

-- The `q ^ i`-th power of an affine map `K^n → L` is affine.
private theorem pow_affine (u : (Fin n → K) →ᵃ[K] L) (i : ℕ) (x : Fin n → K) :
    u x ^ Fintype.card K ^ i = (frobPow K L i ∘ₗ u.linear) x + u 0 ^ Fintype.card K ^ i := by
  rw [← frobPow_apply, ← frobPow_apply, LinearMap.comp_apply, ← map_add,
    congrFun (AffineMap.decomp u) x]
  rfl

private theorem isQuadL_pow_mul_pow (u : (Fin n → K) →ᵃ[K] L) (i j : ℕ) :
    IsQuadL fun x => u x ^ Fintype.card K ^ i * u x ^ Fintype.card K ^ j := by
  set a := frobPow K L i ∘ₗ u.linear
  set b := frobPow K L j ∘ₗ u.linear
  set c := u 0 ^ Fintype.card K ^ i
  set d := u 0 ^ Fintype.card K ^ j
  have h : (fun x => u x ^ Fintype.card K ^ i * u x ^ Fintype.card K ^ j) =
      fun x => a x * b x + d * a x + c * b x + c * d := by
    funext x
    rw [pow_affine u i x, pow_affine u j x]
    ring
  rw [h]
  exact (((isQuadL_linear_mul_linear a b).add ((isQuadL_linear a).const_mul d)).add
    ((isQuadL_linear b).const_mul c)).add (isQuadL_const _)

-- An HFE polynomial evaluated along an affine map `K^n → L`.
private theorem isQuadL_eval {m D : ℕ} {F : L[X]} (hF : IsHFEPolynomial (Fintype.card K) m D F)
    (u : (Fin n → K) →ᵃ[K] L) : IsQuadL fun x => F.eval (u x) := by
  obtain ⟨α, β, γ, rfl⟩ := hF
  simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_add]
  refine ((IsQuadL.sum _ fun ij _ => ?_).add (IsQuadL.sum _ fun i _ => ?_)).add (isQuadL_const _)
  · exact (isQuadL_pow_mul_pow u _ _).const_mul _
  · have h : (fun x => u x ^ Fintype.card K ^ (i : ℕ)) =
        fun x => (frobPow K L i ∘ₗ u.linear) x + u 0 ^ Fintype.card K ^ (i : ℕ) :=
      funext (pow_affine u i)
    refine IsQuadL.const_mul _ ?_
    rw [h]
    exact (isQuadL_linear _).add (isQuadL_const _)

end Quadratic

/-! ### The central map -/

/-- **HFE central map.** Let $K$ be a field, $L$ a field that is a $K$-algebra, $n$ a natural
number, $\varphi : K^n \to L$ a $K$-linear isomorphism and $F \in L[X]$ a polynomial. The central
map is $\varphi^{-1} \circ F \circ \varphi : K^n \to K^n$, which sends $x$ to
$\varphi^{-1}(F(\varphi(x)))$, where $F(\varphi(x))$ is the value of $F$ at $\varphi(x)$.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
def centralMap (φ : (Fin n → K) ≃ₗ[K] L) (F : L[X]) (x : Fin n → K) : Fin n → K :=
  φ.symm (F.eval (φ x))

variable [Fintype K]

-- The map `S ∘ (φ⁻¹ ∘ F ∘ φ) ∘ T` gives the values of a quadratic map.
private theorem exists_quadraticMap_evaluate_eq_comp (φ : (Fin n → K) ≃ₗ[K] L) {D : ℕ}
    {F : L[X]} (hF : IsHFEPolynomial (Fintype.card K) n D F)
    (S T : (Fin n → K) ≃ᵃ[K] (Fin n → K)) :
    ∃ P : MultivariateQuadratic.QuadraticMap K n n,
      MultivariateQuadratic.evaluate P = S ∘ centralMap φ F ∘ T := by
  have hk (k : Fin n) : IsQuad fun x => (S ∘ centralMap φ F ∘ T) x k := by
    let u : (Fin n → K) →ᵃ[K] L := φ.toLinearMap.toAffineMap.comp T.toAffineMap
    let ψ : L →ₗ[K] K := LinearMap.proj k ∘ₗ S.linear.toLinearMap ∘ₗ φ.symm.toLinearMap
    have h : (fun x => (S ∘ centralMap φ F ∘ T) x k) = fun x => ψ (F.eval (u x)) + S 0 k := by
      funext x
      have := congrFun (congrFun (AffineMap.decomp S.toAffineMap) (centralMap φ F (T x))) k
      simpa [centralMap, ψ, u] using this
    rw [h]
    exact (isQuadL_eval hF u ψ).add (isQuad_const _)
  choose p hp using hk
  exact ⟨⟨p, fun k => (hp k).1⟩, funext fun x => funext fun k => (hp k).2 x⟩

/-- **The HFE central map is quadratic.** Let $K$ be a finite field with $q$ elements, $L$ a field
that is a $K$-algebra, $n$ and $D$ natural numbers, $\varphi : K^n \to L$ a $K$-linear isomorphism
and $F \in L[X]$ an HFE polynomial for $q$, $n$ and the degree bound $D$. Then there is a quadratic
map from $K^n$ to $K^n$, a family of $n$ polynomials over $K$ in $n$ variables, each of total
degree at most two, whose value at every $x \in K^n$ is $\varphi^{-1}(F(\varphi(x)))$. The proof
uses that $x \mapsto x^{q^i}$ is $K$-linear on $L$.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
theorem exists_quadraticMap_evaluate_eq_centralMap (φ : (Fin n → K) ≃ₗ[K] L) {D : ℕ}
    {F : L[X]} (hF : IsHFEPolynomial (Fintype.card K) n D F) :
    ∃ P : MultivariateQuadratic.QuadraticMap K n n,
      MultivariateQuadratic.evaluate P = centralMap φ F :=
  exists_quadraticMap_evaluate_eq_comp φ hF (AffineEquiv.refl K _) (AffineEquiv.refl K _)

/-! ### Keys, the public map and the trapdoor inversion -/

/-- **HFE secret key.** Let $K$ be a finite field with $q$ elements, $L$ a field and $n$ and $D$
natural numbers. An HFE secret key consists of an HFE polynomial $F \in L[X]$ for $q$, $n$ and the
degree bound $D$, and two invertible affine maps $S$ and $T$ of $K^n$. No distribution for
choosing them is fixed.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
structure SecretKey (K L : Type*) [Field K] [Fintype K] [Field L] (n D : ℕ) where
  /-- The central polynomial $F$. -/
  F : L[X]
  /-- $F$ is an HFE polynomial for $q$, $n$ and the degree bound $D$. -/
  isHFEPolynomial_F : IsHFEPolynomial (Fintype.card K) n D F
  /-- The invertible affine map $S$, applied last. -/
  S : (Fin n → K) ≃ᵃ[K] (Fin n → K)
  /-- The invertible affine map $T$, applied first. -/
  T : (Fin n → K) ≃ᵃ[K] (Fin n → K)

namespace SecretKey

variable {D : ℕ}

/-- **HFE public map.** Let $K$ be a finite field, $L$ a field that is a $K$-algebra, $n$ and $D$
natural numbers, $\varphi : K^n \to L$ a $K$-linear isomorphism and $(F, S, T)$ an HFE secret key:
an HFE polynomial $F \in L[X]$ for $|K|$, $n$ and the degree bound $D$, and invertible affine maps
$S$ and $T$ of $K^n$. The public map is
$\mathcal{P} = S \circ \varphi^{-1} \circ F \circ \varphi \circ T : K^n \to K^n$, which sends $x$
to $S(\varphi^{-1}(F(\varphi(T(x)))))$.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
def publicMap (φ : (Fin n → K) ≃ₗ[K] L) (sk : SecretKey K L n D) : (Fin n → K) → Fin n → K :=
  sk.S ∘ centralMap φ sk.F ∘ sk.T

/-- **The HFE public map is quadratic.** Let $K$ be a finite field, $L$ a field that is a
$K$-algebra, $n$ and $D$ natural numbers, $\varphi : K^n \to L$ a $K$-linear isomorphism and
$(F, S, T)$ an HFE secret key for $n$ and the degree bound $D$. Then there is a quadratic map from
$K^n$ to $K^n$, a family of $n$ polynomials over $K$ in $n$ variables, each of total degree at most
two, whose value at every $x \in K^n$ is the value
$\mathcal{P}(x) = S(\varphi^{-1}(F(\varphi(T(x)))))$ of the public map.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
theorem exists_quadraticMap_evaluate_eq_publicMap (φ : (Fin n → K) ≃ₗ[K] L)
    (sk : SecretKey K L n D) :
    ∃ P : MultivariateQuadratic.QuadraticMap K n n,
      MultivariateQuadratic.evaluate P = sk.publicMap φ :=
  exists_quadraticMap_evaluate_eq_comp φ sk.isHFEPolynomial_F sk.S sk.T

/-- **HFE trapdoor inversion.** Let $K$ be a finite field with $q$ elements, $L$ a field that is a
$K$-algebra, $n$ and $D$ natural numbers, $\varphi : K^n \to L$ a $K$-linear isomorphism,
$(F, S, T)$ an HFE secret key for $n$ and the degree bound $D$, and $y \in K^n$. The trapdoor
inversion at $y$ computes $Y = \varphi(S^{-1}(y))$ and outputs $T^{-1}(\varphi^{-1}(X))$ for every
solution $X \in L$ of $F(X) = Y$; this is the set of these outputs. When $F$ is the constant
polynomial $Y$, every $X \in L$ is a solution. The running time of finding the solutions is not
formalized: this is only the set of outputs, and nothing here bounds the time to compute it.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
def invert (φ : (Fin n → K) ≃ₗ[K] L) (sk : SecretKey K L n D) (y : Fin n → K) :
    Set (Fin n → K) :=
  (fun X => sk.T.symm (φ.symm X)) '' {X : L | sk.F.eval X = φ (sk.S.symm y)}

/-- **Correctness of the HFE trapdoor inversion.** Let $K$ be a finite field, $L$ a field that is
a $K$-algebra, $n$ and $D$ natural numbers, $\varphi : K^n \to L$ a $K$-linear isomorphism and
$(F, S, T)$ an HFE secret key for $n$ and the degree bound $D$. For all $x, y \in K^n$, the
trapdoor inversion at $y$ outputs $x$ if and only if the public map sends $x$ to $y$:
$S(\varphi^{-1}(F(\varphi(T(x))))) = y$. So it outputs exactly the preimages of $y$.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
theorem mem_invert_iff (φ : (Fin n → K) ≃ₗ[K] L) (sk : SecretKey K L n D) (x y : Fin n → K) :
    x ∈ sk.invert φ y ↔ sk.publicMap φ x = y := by
  simp only [invert, publicMap, centralMap, Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨X, hX, rfl⟩
    simp [hX]
  · intro h
    refine ⟨φ (sk.T x), ?_, by simp⟩
    rw [← h]
    simp

/-- **The HFE trapdoor.** Let $K$ be a finite field with $q$ elements, $L$ a field that is a
$K$-algebra, $n$ and $D$ natural numbers with $n \ge 1$ and $D \ge 2$, $\varphi : K^n \to L$ a
$K$-linear isomorphism, and $(F, S, T)$ an HFE secret key: an HFE polynomial $F \in L[X]$ for $q$,
$n$ and the degree bound $D$, and invertible affine maps $S$ and $T$ of $K^n$. Then:

* $F$ has degree at most $D$;
* there is a quadratic map from $K^n$ to $K^n$, a family of $n$ polynomials over $K$ in $n$
  variables, each of total degree at most two, whose value at every $x \in K^n$ is the value
  $\varphi^{-1}(F(\varphi(x)))$ of the central map;
* there is one whose value at every $x \in K^n$ is the value
  $\mathcal{P}(x) = S(\varphi^{-1}(F(\varphi(T(x)))))$ of the public map;
* for all $x, y \in K^n$, the trapdoor inversion at $y$, which outputs $T^{-1}(\varphi^{-1}(X))$
  for every solution $X \in L$ of $F(X) = \varphi(S^{-1}(y))$, outputs $x$ if and only if
  $\mathcal{P}(x) = y$.

The hypotheses $n \ge 1$ and $D \ge 2$ are HFE's parameter ranges; the proof does not use them.
The running time of the inversion is not formalized: the last item concerns its outputs only.

Source: J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
Families of Asymmetric Algorithms*, EUROCRYPT 1996, LNCS 1070, Sections 3–4
(not read; unverified). -/
theorem trapdoor_spec (φ : (Fin n → K) ≃ₗ[K] L) (_hn : 1 ≤ n) (_hD : 2 ≤ D)
    (sk : SecretKey K L n D) :
    sk.F.natDegree ≤ D ∧
      (∃ P : MultivariateQuadratic.QuadraticMap K n n,
        MultivariateQuadratic.evaluate P = centralMap φ sk.F) ∧
      (∃ P : MultivariateQuadratic.QuadraticMap K n n,
        MultivariateQuadratic.evaluate P = sk.publicMap φ) ∧
      ∀ x y : Fin n → K, x ∈ sk.invert φ y ↔ sk.publicMap φ x = y :=
  ⟨sk.isHFEPolynomial_F.natDegree_le,
    exists_quadraticMap_evaluate_eq_centralMap φ sk.isHFEPolynomial_F,
    sk.exists_quadraticMap_evaluate_eq_publicMap φ, sk.mem_invert_iff φ⟩

end SecretKey

end Cslib.Crypto.Multivariate.HFE
