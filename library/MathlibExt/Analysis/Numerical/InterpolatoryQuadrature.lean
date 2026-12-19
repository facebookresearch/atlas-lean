/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.QuadratureRule
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interpolatory quadrature rules

A quadrature rule with `n + 1` distinct nodes is exact for a weight on the polynomials of degree
at most `n` if and only if each coefficient is the weighted integral of the Lagrange basis
polynomial of its node, that is, if and only if the rule integrates the Lagrange interpolant at
the nodes exactly. With the constant weight `1`, the nodes `a, b` give the trapezoidal rule and
the nodes `a, (a + b) / 2, b` give Simpson's rule.

## References

* [D. Levy, *Introduction to Numerical Analysis* (§§6.2, 6.5, 6.6 and 6.7.1)][levy2021numerical]
-/

@[expose] public section

open MeasureTheory Set Finset Polynomial
open scoped BigOperators

namespace MetaMathlibExt.QuadratureRule

variable {a b : ℝ}

/-- The weighted integral of a finite combination of polynomials is the same combination of
their weighted integrals. -/
private theorem weightedIntegral_sum_mul_eval (W : QuadratureWeight a b) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (q : ι → ℝ[X]) :
    W.weightedIntegral (fun x ↦ ∑ i ∈ s, c i * (q i).eval x) =
      ∑ i ∈ s, c i * W.weightedIntegral (q i).eval := by
  unfold QuadratureWeight.weightedIntegral
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ ↦ (W.integrable_eval_mul_weight (q i)).const_mul (c i)]
  simp only [integral_const_mul]

/-- The moments of the constant weight `1`. -/
private theorem one_weightedIntegral_pow (hab : a < b) (k : ℕ) :
    (QuadratureWeight.one hab).weightedIntegral (fun x ↦ x ^ k) =
      (b ^ (k + 1) - a ^ (k + 1)) / (k + 1) := by
  rw [QuadratureWeight.weightedIntegral_eq_setIntegral _ _ (fun _ ↦ 1) (fun _ ↦ rfl)]
  simp only [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le, integral_pow]

/-- Part 1 of `interpolatory_quadrature`. -/
private theorem exactUpTo_iff {n : ℕ} (W : QuadratureWeight a b) (Q : QuadratureRule a b (n + 1))
    (hQ : Function.Injective Q.node) :
    (Q.ExactUpTo W n ↔
        ∀ i, Q.coeff i = W.weightedIntegral (Lagrange.basis univ Q.node i).eval) ∧
      (Q.ExactUpTo W n ↔ ∀ f : ℝ → ℝ,
        Q.eval f =
          W.weightedIntegral (Lagrange.interpolate univ Q.node fun i ↦ f (Q.node i)).eval) := by
  have hcard : (univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  have hdeg_lt {p : ℝ[X]} (hp : p.natDegree ≤ n) :
      p.degree < (univ : Finset (Fin (n + 1))).card := by
    rw [hcard]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hbasis (i : Fin (n + 1)) : (Lagrange.basis univ Q.node i).natDegree ≤ n := by
    rw [Lagrange.natDegree_basis hQ.injOn (Finset.mem_univ i), hcard, Nat.add_sub_cancel]
  have hbasis_eval (i : Fin (n + 1)) : Q.eval (Lagrange.basis univ Q.node i).eval = Q.coeff i := by
    unfold QuadratureRule.eval
    dsimp only
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hQ.injOn (Finset.mem_univ i), mul_one]
    · intro j _ hji
      rw [Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hinterp (p : ℝ[X]) (hp : p.natDegree ≤ n) :
      W.weightedIntegral p.eval =
        ∑ i, p.eval (Q.node i) * W.weightedIntegral (Lagrange.basis univ Q.node i).eval := by
    conv_lhs => rw [Lagrange.eq_interpolate hQ.injOn (hdeg_lt hp), Lagrange.interpolate_apply]
    simp only [eval_finsetSum, eval_mul, eval_C]
    exact weightedIntegral_sum_mul_eval W univ _ _
  refine ⟨⟨fun h i ↦ (hbasis_eval i).symm.trans (h _ (hbasis i)), fun h p hp ↦ ?_⟩,
    ⟨fun h f ↦ ?_, fun h p hp ↦ ?_⟩⟩
  · rw [hinterp p hp]
    unfold QuadratureRule.eval
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only; rw [h i, mul_comm]
  · set P := Lagrange.interpolate univ Q.node fun i ↦ f (Q.node i)
    have hP : P.natDegree ≤ n := by
      have := natDegree_le_of_degree_le (Lagrange.degree_interpolate_le
        (s := univ) (r := fun i ↦ f (Q.node i)) hQ.injOn)
      rwa [hcard, Nat.add_sub_cancel] at this
    have hPf : Q.eval P.eval = Q.eval f := by
      unfold QuadratureRule.eval
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only
        rw [Lagrange.eval_interpolate_at_node _ hQ.injOn (Finset.mem_univ i)]
    rw [← hPf]
    exact h P hP
  · rw [h p.eval, ← Lagrange.eq_interpolate hQ.injOn (hdeg_lt hp)]

/-- A rule exact through degree `n` on `n + 1` distinct nodes evaluates every function as the
rule whose coefficients are the weighted integrals of the Lagrange basis. -/
private theorem sum_basis_mul_eq_eval {n : ℕ} (W : QuadratureWeight a b)
    (Q : QuadratureRule a b (n + 1)) (hQ : Function.Injective Q.node) (hex : Q.ExactUpTo W n)
    (f : ℝ → ℝ) :
    ∑ i, W.weightedIntegral (Lagrange.basis univ Q.node i).eval * f (Q.node i) = Q.eval f := by
  unfold QuadratureRule.eval
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← ((exactUpTo_iff W Q hQ).1.mp hex i)]

/-- **Interpolatory quadrature rules.** Let $w$ be a weight on the open interval $(a, b)$ (a
continuous, nonnegative function with positive integral), let $n \ge 0$, and let $Q$ be a
quadrature rule on $[a, b]$ with $n + 1$ distinct nodes $x_0, \dots, x_n \in [a, b]$ and real
coefficients $A_0, \dots, A_n$. Write
$\ell_i(x) = \prod_{j \ne i} \frac{x - x_j}{x_i - x_j}$ for the Lagrange basis polynomials of the
nodes and $P_f = \sum_{i=0}^{n} f(x_i)\, \ell_i$ for the Lagrange interpolant of
$f : \mathbb{R} \to \mathbb{R}$ at the nodes. Then $Q$ is exact for $w$ on the real polynomials of
degree at most $n$ if and only if
$$A_i = \int_a^b \ell_i(x)\, w(x)\, dx \quad \text{for every } i,$$
and also if and only if $\sum_{i=0}^{n} A_i f(x_i) = \int_a^b P_f(x)\, w(x)\, dx$ for every
function $f : \mathbb{R} \to \mathbb{R}$. All integrals are taken over $(a, b)$.

Moreover, for $a < b$ and the constant weight $1$, these coefficients give the Newton–Cotes rules
with two and three equally spaced nodes: for every function $f$, the trapezoidal rule on the
nodes $a, b$:
$$\sum_{i} \Bigl(\int_a^b \ell_i(x)\, dx\Bigr) f(x_i) = \frac{b - a}{2}\bigl(f(a) + f(b)\bigr),$$
and Simpson's rule on the nodes $a, \tfrac{a + b}{2}, b$:
$$\sum_{i} \Bigl(\int_a^b \ell_i(x)\, dx\Bigr) f(x_i)
  = \frac{b - a}{6}\Bigl(f(a) + 4 f\bigl(\tfrac{a + b}{2}\bigr) + f(b)\Bigr).$$

Sources: [D. Levy, *Introduction to Numerical Analysis* (§6.2, (6.7)–(6.8) and items 1 and 2 of
the remarks after (6.11), pp. 104–107, for the weight $1$; §6.6, (6.28)–(6.29), p. 115, for the
coefficients of a weighted rule and its value $\int_a^b P_f(x)\, w(x)\, dx$; §6.7.1, the
equivalence stated with (6.31)–(6.32), p. 116; §6.2, (6.9) and Example 6.1, (6.10), pp. 104–105,
for the Newton–Cotes rules and the trapezoidal rule; Example 6.5, (6.20), and the derivation by
interpolation at $a, \tfrac{a + b}{2}, b$ at the start of §6.5, p. 111, for Simpson's
rule)][levy2021numerical].
The equivalence with the interpolant condition for every $f$ is derived here from (6.7) and
(6.28). -/
theorem interpolatory_quadrature :
    (∀ (n : ℕ) (W : QuadratureWeight a b) (Q : QuadratureRule a b (n + 1)),
      Function.Injective Q.node →
        (Q.ExactUpTo W n ↔
            ∀ i, Q.coeff i = W.weightedIntegral (Lagrange.basis univ Q.node i).eval) ∧
          (Q.ExactUpTo W n ↔ ∀ f : ℝ → ℝ,
            Q.eval f =
              W.weightedIntegral (Lagrange.interpolate univ Q.node fun i ↦ f (Q.node i)).eval)) ∧
      ∀ (hab : a < b) (f : ℝ → ℝ),
        ∑ i, (QuadratureWeight.one hab).weightedIntegral (Lagrange.basis univ ![a, b] i).eval *
            f (![a, b] i) = (b - a) / 2 * (f a + f b) ∧
        ∑ i, (QuadratureWeight.one hab).weightedIntegral
              (Lagrange.basis univ ![a, (a + b) / 2, b] i).eval * f (![a, (a + b) / 2, b] i) =
          (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
  refine ⟨fun n W Q hQ ↦ exactUpTo_iff W Q hQ, fun hab f ↦ ⟨?_, ?_⟩⟩
  · let Q : QuadratureRule a b 2 :=
      { node := ![a, b]
        node_mem := fun i ↦ by fin_cases i <;> simp [hab.le]
        coeff := ![(b - a) / 2, (b - a) / 2] }
    have hQ : Function.Injective Q.node := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Q, hab.ne, hab.ne']
    have hex : Q.ExactUpTo (QuadratureWeight.one hab) 1 := by
      refine (Q.exactUpTo_iff_moments _).mpr fun k hk ↦ ?_
      rw [one_weightedIntegral_pow]
      interval_cases k <;>
      · simp only [QuadratureRule.eval, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
        sum_const, Finset.card_singleton, one_smul, Q, Nat.cast_zero, Nat.cast_one]
        ring
    refine (sum_basis_mul_eq_eval _ Q hQ hex f).trans ?_
    simp only [QuadratureRule.eval, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
      sum_const, Finset.card_singleton, one_smul, Q]
    ring
  · let Q : QuadratureRule a b 3 :=
      { node := ![a, (a + b) / 2, b]
        node_mem := by
          have h1 : a ≤ (a + b) / 2 := by linarith
          have h2 : (a + b) / 2 ≤ b := by linarith
          intro i
          fin_cases i <;> simp [h1, h2, hab.le]
        coeff := ![(b - a) / 6, 4 * (b - a) / 6, (b - a) / 6] }
    have hQ : Function.Injective Q.node := by
      intro i j h
      have h1 : a ≠ (a + b) / 2 := by intro h; linarith
      have h2 : (a + b) / 2 ≠ b := by intro h; linarith
      fin_cases i <;> fin_cases j <;> simp_all [Q, hab.ne, hab.ne', h1.symm, h2.symm]
    have hex : Q.ExactUpTo (QuadratureWeight.one hab) 2 := by
      refine (Q.exactUpTo_iff_moments _).mpr fun k hk ↦ ?_
      rw [one_weightedIntegral_pow]
      interval_cases k <;>
      · simp only [QuadratureRule.eval, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
        sum_const, Finset.card_singleton, one_smul, Q, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
        ring
    refine (sum_basis_mul_eq_eval _ Q hQ hex f).trans ?_
    simp only [QuadratureRule.eval, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
      sum_const, Finset.card_singleton, one_smul, Q]
    ring

end MetaMathlibExt.QuadratureRule
