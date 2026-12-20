/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Linearized polynomials of finite subspaces

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(2)–(6), p. 266.
-/

namespace MathlibExt.Combinatorics.Coding

open Module Polynomial Finset Matrix
open scoped Matrix

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Finite E]

/-- **Subspace root polynomial.** For fields $K⊆E$ with $E$ finite and any $K$-subspace $V$
of $E$, multiply the monic linear factors $X-a$ over the distinct elements $a∈V$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(2)–(6), p. 266 (subspace polynomial). -/
@[expose] public noncomputable def subspaceRootPolynomial (V : Submodule K E) : E[X] :=
  let := Fintype.ofFinite V
  ∏ a : V, (X - C (a : E))

/-- **Exact roots of the subspace product.** Let $E$ be a finite field extension of a field
$K$, with $E$ finite as a set. For a $K$-subspace $V$ of $E$ and $x∈E$, its product of
linear factors vanishes at $x$ exactly when $x∈V$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9, p. 266 (roots of the defining product). -/
public theorem subspaceRootPolynomial_eval_zero (V : Submodule K E) (x : E) :
    (subspaceRootPolynomial V).eval x = 0 ↔ x ∈ V := by
  classical
  let := Fintype.ofFinite V
  simp only [subspaceRootPolynomial, eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff,
    sub_eq_zero, mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

variable [Fintype K]

private noncomputable def powerSumMap (K R : Type*) [Field K] [Fintype K] [CommRing R]
    [Algebra K R] {d : ℕ} (a : Fin d → R) : R →ₗ[K] R :=
  ∑ i, a i • ((FiniteField.frobeniusAlgHom K R) ^ i.val).toLinearMap

private lemma powerSumMap_apply (R : Type*) [CommRing R] [Algebra K R] {d : ℕ} (a : Fin d → R)
    (x : R) : powerSumMap K R a x = ∑ i, a i * x ^ (Fintype.card K ^ i.val) := by
  simp only [powerSumMap, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, smul_eq_mul]

/-- **Linearized form over a finite base field.** Let $K$ be a field of $q$ elements, $E$ a
finite field extending $K$, and $V⊆E$ a $K$-subspace of dimension $v$. Its product $Z_V$ of
linear factors is a sum $\sum_{i=0}^v a_i X^{q^i}$ with coefficients in $E$. It is monic
of degree $q^v$; no assumption that $q$ is prime is needed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(6), p. 266. -/
public theorem subspaceRootPolynomial_linearized (V : Submodule K E) :
    let q := Fintype.card K
    let v := finrank K V
    let Z := subspaceRootPolynomial V
    Z.Monic ∧ Z.natDegree = q ^ v ∧ ∃ a : Fin (v + 1) → E, Z = ∑ j, C (a j) * X ^ (q ^ j.val) := by
  classical
  intro q v Z
  let := Fintype.ofFinite V
  have hZ : Z.Monic := monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (i : E))
  have hdeg : Z.natDegree = q ^ v := by
    change (∏ a : V, (X - C (a : E))).natDegree = _
    rw [natDegree_prod_of_monic univ (fun a : V ↦ X - C (a : E)) (fun a _ ↦ monic_X_sub_C _)]
    simpa only [natDegree_X_sub_C, sum_const, card_univ, nsmul_one, Nat.cast_id] using
      (Module.card_eq_pow_finrank (K := K) (V := V))
  refine ⟨hZ, hdeg, ?_⟩
  let b := Module.finBasis K V
  let M : Matrix (Fin v) (Fin (v + 1)) E := Matrix.of fun i j ↦ (b i : E) ^ (q ^ j.val)
  obtain ⟨a, ha, hm⟩ : ∃ a : Fin (v + 1) → E, a ≠ 0 ∧ M.mulVecLin a = 0 := by
    by_contra! none
    have hi : Function.Injective M.mulVecLin :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun a h ↦ by_contra fun hn ↦ none a hn h)
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_fin_fun] at hh
    omega
  let P : E[X] := ∑ j, C (a j) * X ^ (q ^ j.val)
  have hP : P ≠ 0 := by
    intro hz
    apply ha
    funext i
    change a i = 0
    have hh := congrArg (fun p : E[X] ↦ p.coeff (q ^ i.val)) hz
    have hinj (j : Fin (v + 1)) : q ^ i.val = q ^ j.val ↔ j = i := by
      rw [(Nat.pow_right_injective (Fintype.one_lt_card (α := K))).eq_iff, Fin.val_inj, eq_comm]
    simpa only [P, finsetSum_coeff, coeff_C_mul_X_pow, hinj, sum_ite_eq', mem_univ,
      ite_true, coeff_zero] using hh
  have hle : P.natDegree ≤ q ^ v := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow ..).le.trans
      (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ i.isLt)))
  let L := powerSumMap K E a
  have hL : L.domRestrict V = 0 := by
    apply b.ext
    intro i
    have h := congrFun hm i
    change (∑ j, (b i : E) ^ (q ^ j.val) * a j) = 0 at h
    change L (b i : E) = 0
    simpa only [L, powerSumMap_apply, mul_comm] using h
  have hdvd : Z ∣ P := by
    apply prod_dvd_of_coprime (fun i _ j _ hh ↦ pairwise_coprime_X_sub_C (Subtype.val_injective) hh)
    intro i _
    apply dvd_iff_isRoot.mpr
    have h := LinearMap.congr_fun hL i
    change L (i : E) = 0 at h
    simpa only [L, powerSumMap_apply, IsRoot.def, P, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X, q] using h
  let s := P.leadingCoeff⁻¹
  have hnorm : P * C s = Z := eq_of_monic_of_dvd_of_natDegree_le hZ (monic_mul_leadingCoeff_inv hP)
    (dvd_mul_of_dvd_left hdvd _)
    ((natDegree_mul_leadingCoeff_inv _ hP).le.trans (hle.trans hdeg.ge))
  refine ⟨fun i ↦ a i * s, ?_⟩
  rw [← hnorm, show P = _ from rfl, sum_mul]
  exact sum_congr rfl (fun i _ ↦ by rw [map_mul]; ring)

/-- **Allowed exponents of the subspace polynomial.** For a $v$-dimensional subspace $V$ of
a finite field extension $E/K$ of finite fields, any nonzero coefficient of $Z_V$ occurs at
an exponent $q^i$ with $0≤i≤v$, where $q$ is the number of base-field elements.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(6), p. 266 (sparse support). -/
public theorem subspaceRootPolynomial_support (V : Submodule K E) {n : ℕ}
    (hn : n ∈ (subspaceRootPolynomial V).support) : ∃ i ≤ finrank K V, n = Fintype.card K ^ i := by
  classical
  obtain ⟨a, ha⟩ := (subspaceRootPolynomial_linearized V).2.2
  by_contra! h
  apply mem_support_iff.mp hn
  rw [ha, finsetSum_coeff]
  exact sum_eq_zero fun i _ ↦ by
    rw [coeff_C_mul_X_pow, ite_eq_right (h _ (Nat.le_of_lt_succ i.isLt))]

omit [Fintype K] in
/-- **Linearity of substitution in a test algebra.** Let $K⊆E$ be finite fields, $V$ a
$K$-subspace of $E$, and $R$ a commutative ring with algebra structures over $E$ and $K$.
Evaluating $Z_V$ via $E→R$ gives a $K$-linear map on $R$. In particular substitution of two
indeterminates in a polynomial algebra obeys the additive identity as a polynomial equality.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(3)–(5), p. 266 (formal linearity, here
expressed by substitution in a commutative algebra). -/
public theorem subspaceRootPolynomial_linear_aeval (V : Submodule K E) (R : Type*)
    [CommRing R] [Algebra E R] [Algebra K R] :
    ∃ L : R →ₗ[K] R, ∀ x, L x = aeval x (subspaceRootPolynomial V) := by
  have : Finite K := Finite.of_injective _ (algebraMap K E).injective
  let := Fintype.ofFinite K
  obtain ⟨a, ha⟩ := (subspaceRootPolynomial_linearized V).2.2
  refine ⟨powerSumMap K R (fun i ↦ algebraMap E R (a i)), fun x ↦ ?_⟩
  rw [powerSumMap_apply, ha]; simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]

omit [Fintype K] in
/-- **Formal additivity, homogeneity and translation.** For finite fields $K⊆E$, a
$K$-subspace $V$ of $E$ and its root polynomial $Z$, substitution into $Z$ is additive on
$E[X]$ and commutes with multiplication by every scalar in $K$. For $u∈V$, the formal
polynomial $Z(X+u)$ equals $Z(X)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(2)–(5), p. 266. -/
public theorem subspaceRootPolynomial_comp (V : Submodule K E) :
    let Z := subspaceRootPolynomial V
    (∀ f g : E[X], Z.comp (f + g) = Z.comp f + Z.comp g) ∧
      (∀ (c : K) (f : E[X]), Z.comp (c • f) = c • Z.comp f) ∧
      ∀ u ∈ V, Z.comp (X + C u) = Z := by
  intro Z
  obtain ⟨L, hL⟩ := subspaceRootPolynomial_linear_aeval V E[X]
  have h (p : E[X]) : Z.comp p = L p := (hL p).symm
  refine ⟨fun f g ↦ by rw [h, h, h, map_add], fun c f ↦ by rw [h, h, map_smul], ?_⟩
  intro u hu
  rw [h, map_add, ← h, ← h, comp_X, comp_C, (subspaceRootPolynomial_eval_zero V u).mpr hu,
    C_0, add_zero]

omit [Fintype K] in
/-- **Linear evaluation with prescribed kernel.** Let $E$ be a finite field extending $K$,
and let $V$ be any $K$-subspace of $E$. The function $x↦Z_V(x)$ is a $K$-linear map from
$E$ to $E$ with kernel exactly $V$. Its value does not change when an element of $V$ is added
to the argument.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(2)–(6), p. 266 asks for translation, linearity
and the linearized polynomial form. Here evaluation is packaged as a linear map whose kernel is
exactly the prescribed subspace, using the roots of the defining product. -/
public theorem subspaceRootPolynomial_kernel (V : Submodule K E) :
    ∃ L : E →ₗ[K] E, (∀ x : E, L x = (subspaceRootPolynomial V).eval x) ∧ L.ker = V ∧
      ∀ (u : E), u ∈ V → ∀ x : E, L (u + x) = L x := by
  obtain ⟨L, hL⟩ := subspaceRootPolynomial_linear_aeval V E
  have h (x : E) : L x = (subspaceRootPolynomial V).eval x := by simpa using hL x
  refine ⟨L, h, ?_, ?_⟩
  · ext x; rw [LinearMap.mem_ker, h, subspaceRootPolynomial_eval_zero]
  · intro u hu x
    rw [map_add, h u, (subspaceRootPolynomial_eval_zero V u).mpr hu, zero_add]

end MathlibExt.Combinatorics.Coding
