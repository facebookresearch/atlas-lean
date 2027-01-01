/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.QuadratureRule
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Div

/-! # Exactness of interpolatory and Gaussian quadrature -/

open MeasureTheory Polynomial Set

@[expose] public section

namespace MetaMathlibExt

variable {a b : ℝ}

/-- The existing weighted integral restricted to real polynomials is a linear functional.
No endpoint value of the weight is needed.

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §§6.4.1 and 6.6. -/
noncomputable def QuadratureWeight.polynomialIntegral (W : QuadratureWeight a b) :
    Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := W.weightedIntegral p.eval
  map_add' p q := by
    unfold QuadratureWeight.weightedIntegral
    simp only [eval_add, add_mul]
    exact integral_add (W.integrable_eval_mul_weight p) (W.integrable_eval_mul_weight q)
  map_smul' c p := by
    unfold QuadratureWeight.weightedIntegral
    simp only [eval_smul, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply]

/-- A polynomial is orthogonal through degree `n` if its product with every real
polynomial of degree at most `n` has weighted integral zero.

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §6.7.1, Theorem 6.7. -/
def QuadratureWeight.IsOrthogonalThrough (W : QuadratureWeight a b) (n : ℕ)
    (q : Polynomial ℝ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ n → W.polynomialIntegral (q * p) = 0

namespace QuadratureRule

variable {n : ℕ} (Q : QuadratureRule a b (n + 1)) (W : QuadratureWeight a b)

/-- The interpolatory coefficient is the weighted integral of the corresponding
Lagrange basis polynomial, whose factors are `(x - xⱼ)/(xᵢ - xⱼ)` for `j ≠ i`.

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §6.7.1, Eq. (6.32). -/
noncomputable def lagrangeWeight (i : Fin (n + 1)) : ℝ :=
  W.polynomialIntegral (Lagrange.basis Finset.univ Q.node i)

/-- Evaluating the Lagrange basis gives the product of normalized differences in Eq. (6.32).

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §§6.2 and 6.7.1, Eq. (6.32). -/
theorem lagrangeBasis_eval (i : Fin (n + 1)) (x : ℝ) :
    (Lagrange.basis Finset.univ Q.node i).eval x =
      ∏ j ∈ Finset.univ.erase i, (x - Q.node j) / (Q.node i - Q.node j) := by
  rw [Lagrange.basis, eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

/-- With `n+1` distinct nodes, exactness through degree `n` is equivalent to using
integrated Lagrange basis polynomials as the coefficients.

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §6.7.1, Eqs. (6.31)–(6.32). -/
theorem exactUpTo_iff_lagrangeWeight (hinj : Function.Injective Q.node) :
    Q.ExactUpTo W n ↔ ∀ i, Q.coeff i = Q.lagrangeWeight W i := by
  have hinj' : Set.InjOn Q.node (↑(Finset.univ : Finset (Fin (n + 1)))) := hinj.injOn
  constructor
  · intro h i
    let B := Lagrange.basis Finset.univ Q.node i
    have hB : B.natDegree ≤ n := by
      dsimp [B]
      rw [Lagrange.natDegree_basis hinj' (Finset.mem_univ i)]
      simp
    have hnode (j : Fin (n + 1)) : B.eval (Q.node j) = if j = i then 1 else 0 := by
      by_cases hj : j = i
      · subst j
        simpa only [ite_true] using Lagrange.eval_basis_self hinj' (Finset.mem_univ i)
      · simp only [ite_eq_right hj]
        exact Lagrange.eval_basis_of_ne (Ne.symm hj) (Finset.mem_univ j)
    have hh := h B hB
    change Q.eval B.eval = W.polynomialIntegral B at hh
    change Q.coeff i = W.polynomialIntegral B
    simpa only [eval, hnode, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using hh
  · intro h p hp
    have hdeg : p.degree < ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have hh : p.degree ≤ (↑p.natDegree : WithBot ℕ) := degree_le_natDegree
      exact hh.trans_lt (by exact_mod_cast (show p.natDegree < n + 1 by omega))
    have he := Lagrange.eq_interpolate hinj' hdeg
    change Q.eval p.eval = W.polynomialIntegral p
    conv_rhs => rw [he]
    rw [Lagrange.interpolate_apply, map_sum]
    simp only [eval, h, lagrangeWeight, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A Gaussian rule for `W` uses `n+1` distinct interior roots of a polynomial of degree
`n+1` that is orthogonal through degree `n`, with integrated Lagrange coefficients.
This describes a given rule, not a separate claim about existence of roots or rules.

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §6.7.1, Theorem 6.7, and §6.7.2. -/
def IsGaussian : Prop :=
  Function.Injective Q.node ∧ (∀ i, Q.node i ∈ Ioo a b) ∧
    (∀ i, Q.coeff i = Q.lagrangeWeight W i) ∧
    ∃ q : Polynomial ℝ, q.natDegree = n + 1 ∧ W.IsOrthogonalThrough n q ∧
      ∀ i, q.eval (Q.node i) = 0

/-- An interpolatory rule at the roots of an orthogonal polynomial of degree `n+1`
is exact through degree `2n+1`. The orthogonal polynomial need not be monic.

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §6.7.1, Theorem 6.7 and Eq. (6.33). -/
theorem exactUpTo_of_orthogonal_roots (hex : Q.ExactUpTo W n)
    {q : Polynomial ℝ} (hq : q.natDegree = n + 1) (hortho : W.IsOrthogonalThrough n q)
    (hroot : ∀ i, q.eval (Q.node i) = 0) : Q.ExactUpTo W (2 * n + 1) := by
  have hq₀ : q ≠ 0 := fun h => by simp [h] at hq
  let d := q * C (q.leadingCoeff)⁻¹
  have hmonic : d.Monic := monic_mul_leadingCoeff_inv hq₀
  have hd : d.natDegree = n + 1 := by
    rw [show d = C (q.leadingCoeff)⁻¹ * q from mul_comm _ _]
    rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq₀)), hq]
  have hd₁ : d ≠ 1 := fun h => by simp [h] at hd
  intro f hf
  let p := f /ₘ d
  let r := f %ₘ d
  have hpd : p.natDegree ≤ n := by
    change (f /ₘ d).natDegree ≤ n
    rw [natDegree_divByMonic f hmonic, hd]
    omega
  have hrd : r.natDegree ≤ n := by
    have h := natDegree_modByMonic_lt f hmonic hd₁
    rw [hd] at h
    exact Nat.le_of_lt_succ h
  have hqp : W.polynomialIntegral (d * p) = 0 := by
    have hp' : (C (q.leadingCoeff)⁻¹ * p).natDegree ≤ n := (natDegree_C_mul_le _ _).trans hpd
    change W.polynomialIntegral ((q * C (q.leadingCoeff)⁻¹) * p) = 0
    rw [mul_assoc]
    exact hortho _ hp'
  have he : r + d * p = f := modByMonic_add_div f d
  have hnodal (i : Fin (n + 1)) : f.eval (Q.node i) = r.eval (Q.node i) := by
    rw [← he, eval_add, eval_mul]
    have hz : d.eval (Q.node i) = 0 := by simp [d, hroot i]
    rw [hz, zero_mul, add_zero]
  change Q.eval f.eval = W.polynomialIntegral f
  calc
    _ = Q.eval r.eval := Finset.sum_congr rfl fun i _ => congrArg (Q.coeff i * ·) (hnodal i)
    _ = W.polynomialIntegral r := hex r hrd
    _ = W.polynomialIntegral f := by rw [← he, map_add, hqp, add_zero]

/-- **Gaussian quadrature is exact to degree `2n+1`.** With `n+1` Gaussian nodes for a
weight on `[a,b]`, the weighted integral of every polynomial of degree at most `2n+1`
equals the quadrature sum.

Source: D. Levy, [*Introduction to Numerical Analysis*](https://www.math.umd.edu/~dlevy/resources/notes.pdf), University of Maryland, 4 January 2021, §6.7.1, Theorem 6.7. -/
theorem exactUpTo_of_isGaussian (h : Q.IsGaussian W) : Q.ExactUpTo W (2 * n + 1) := by
  obtain ⟨hinj, _, hcoeff, q, hq, hortho, hroot⟩ := h
  exact Q.exactUpTo_of_orthogonal_roots W ((Q.exactUpTo_iff_lagrangeWeight W hinj).2 hcoeff)
    hq hortho hroot

end QuadratureRule
end MetaMathlibExt
