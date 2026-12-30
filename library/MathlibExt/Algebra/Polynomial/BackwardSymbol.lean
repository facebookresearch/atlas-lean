/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# A sum of backward shifts and its symbol

The operator and its symbol use the same weights, indexed from zero through the order.
-/

open Polynomial

@[expose] public section

namespace BackwardSymbol

/-- The $j$-fold unit backward shift on real polynomials substitutes $X-j$ for $X$.
This is `Polynomial.taylor` at $-j$, by `Polynomial.taylor_apply`. -/
noncomputable abbrev shift (j : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  taylor (-(j : ℝ))

/-- **Backward shift operator and symbol.** For $k \in \mathbb N$ and real weights $a_0,\ldots,a_k$
with $a_k \ne 0$, the pair consists of the linear operator on real polynomials sending $p$ to
$\sum_{j=0}^k a_j p(X-j)$ and the polynomial $\sum_{j=0}^k a_j X^j$. The hypothesis `_ha`
fixes the order at $k$, although both sums make sense without it. The term at $j=0$ uses $p$
itself. For $k=0$ the operator is scalar multiplication by $a_0$ and the symbol is $a_0$.

Source: [P. Lakatos, review of *Elements of Pólya-Schur theory in the finite difference setting*
(Zbl 1353.26012, paragraph 5, the coefficients and their polynomial)][lakatos2016elements]
(not read; unverified)

Source: [P. Brändén, I. Krasikov and B. Shapiro, *Elements of Pólya-Schur theory in finite
difference setting* (arXiv:1204.2963v2, §1, (1) and the order convention on p. 2,
(2) and the symbol in Theorem 3 on p. 3)][branden2013elements] (not read; unverified)

Source: [P. Brändén, I. Krasikov and B. Shapiro, *Elements of Pólya-Schur theory in the finite
difference setting* (Proc. Amer. Math. Soc. 144 (2016), no. 11, pp. 4831–4843)][branden2016elements]
(not read; unverified) -/
noncomputable def pair {k : ℕ} (a : Fin (k + 1) → ℝ) (_ha : a (Fin.last k) ≠ 0) :
    (ℝ[X] →ₗ[ℝ] ℝ[X]) × ℝ[X] :=
  (∑ j, a j • shift j.val, ∑ j, C (a j) * X ^ j.val)

/-- For real weights $a_0,\ldots,a_k$ with $a_k \ne 0$, evaluation of the operator at $x$ gives
$\sum_{j=0}^k a_j p(x-j)$ for every real polynomial $p$. The symbol is $\sum_{j=0}^k a_j X^j$
with coefficient $a_j$ at each index $0 \le j \le k$. Shift zero is the identity. For every
nonzero real $b_0$, the order-zero pair multiplies by $b_0$ and has constant symbol $b_0$.

The evaluation uses `Polynomial.taylor_eval` and `Polynomial.eval_finsetSum`. The coefficient
and order-zero identities use `Polynomial.coeff_C_mul_X_pow` and `Polynomial.taylor_zero`. -/
theorem rules {k : ℕ} (a : Fin (k + 1) → ℝ) (ha : a (Fin.last k) ≠ 0) :
    (∀ p x, ((pair a ha).1 p).eval x = ∑ j, a j * p.eval (x - j.val)) ∧
    (pair a ha).2 = (∑ j, C (a j) * X ^ j.val) ∧
    (∀ j : Fin (k + 1), (pair a ha).2.coeff j.val = a j) ∧
    (∀ p, shift 0 p = p) ∧
    (∀ (b : Fin 1 → ℝ) (hb : b (Fin.last 0) ≠ 0),
      (∀ p, (pair b hb).1 p = b 0 • p) ∧ (pair b hb).2 = C (b 0)) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro p x
    simp [pair, LinearMap.sum_apply, eval_finsetSum, shift, taylor_eval, sub_eq_add_neg]
  · intro i
    simp only [pair, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Fintype.sum_ite_eq]
  · simp [shift]
  · intro b hb
    simp [pair, shift]

end BackwardSymbol
