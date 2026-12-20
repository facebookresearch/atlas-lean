/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The rational function determined by Welch–Berlekamp key equations

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.1, Claim 12.1.5 and Eqs. (12.4)–(12.5), pp. 241–242. The book
proves ratio uniqueness for solutions of the finite-field decoding equations. Here the identity
and the resulting polynomial-quotient test are proved for arbitrary received data over any
field.
-/

public section

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial

variable {F : Type*} [Field F] {n k e : ℕ} {α : Fin n → F} {y : Fin n → F}
variable {Q₁ E₁ Q₂ E₂ : F[X]}

private lemma mixed_degree_lt {Q E : F[X]} (hQ : Q.degree < ↑(e + k))
    (hE : E.natDegree = e) (h : 2 * e + k ≤ n) : (Q * E).degree < (n : WithBot ℕ) := by
  by_cases h0 : Q = 0
  · simp [h0]
  · have hd := (natDegree_lt_iff_degree_lt h0).mpr hQ
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (show (Q * E).natDegree < n from
      (natDegree_mul_le ..).trans_lt (by omega))

private lemma cross_eq (hα : Function.Injective α) (hlen : 2 * e + k ≤ n)
    (h₁ : IsKeySolution α k e y Q₁ E₁) (h₂ : IsKeySolution α k e y Q₂ E₂) :
    Q₁ * E₂ = Q₂ * E₁ := by
  obtain ⟨_, hE₁, hQ₁, h₁⟩ := h₁
  obtain ⟨_, hE₂, hQ₂, h₂⟩ := h₂
  by_contra hne
  have h0 : Q₁ * E₂ - Q₂ * E₁ ≠ 0 := sub_ne_zero.mpr hne
  apply h0
  apply (Q₁ * E₂ - Q₂ * E₁).eq_zero_of_natDegree_lt_card_of_eval_eq_zero hα
  · intro i
    rw [eval_sub, eval_mul, eval_mul, h₁ i, h₂ i]; ring
  · rw [Fintype.card_fin]
    exact (natDegree_lt_iff_degree_lt h0).mpr ((degree_sub_le ..).trans_lt
      (max_lt (mixed_degree_lt hQ₁ hE₂ hlen) (mixed_degree_lt hQ₂ hE₁ hlen)))

/-- **Uniqueness of the key-equation ratio.** Over a field, fix $n$ distinct evaluation nodes
$\alpha_i$, any received symbols $y_i$, and natural $e,k$ with $2e+k\le n$. Consider any two
pairs $(Q_j,E_j)$ for which $E_j$ is monic of degree $e$, $\deg Q_j<e+k$, and
$Q_j(\alpha_i)=y_iE_j(\alpha_i)$ at each node. Their fractions $Q_1/E_1$ and $Q_2/E_2$
are equal in the rational function field. The assertion does not require a transmitted
polynomial within the decoding radius.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.1, Claim 12.1.5 and Eqs. (12.4)–(12.5), p. 242. The claim
compares two solutions in the Welch–Berlekamp decoding setting. Here monic degree-$e$
denominators and $2e+k\le n$ suffice over any field, without assuming a nearby transmitted
word. -/
theorem keyRatio_eq (hα : Function.Injective α) (hlen : 2 * e + k ≤ n)
    (h₁ : IsKeySolution α k e y Q₁ E₁) (h₂ : IsKeySolution α k e y Q₂ E₂) :
    algebraMap F[X] (RatFunc F) Q₁ / algebraMap F[X] (RatFunc F) E₁ =
      algebraMap F[X] (RatFunc F) Q₂ / algebraMap F[X] (RatFunc F) E₂ := by
  have hz (P : F[X]) (hp : P ≠ 0) : algebraMap F[X] (RatFunc F) P ≠ 0 :=
    RatFunc.algebraMap_ne_zero hp
  apply (div_eq_div_iff (hz _ h₁.1.ne_zero) (hz _ h₂.1.ne_zero)).mpr
  simpa only [← map_mul] using congrArg (algebraMap F[X] (RatFunc F)) (cross_eq hα hlen h₁ h₂)

/-- **The polynomial-quotient check is independent of the solver.** Fix distinct nodes in a
field, an arbitrary word of $n$ received symbols, and $2e+k\le n$. Suppose both pairs
$(Q_j,E_j)$ satisfy the same Welch–Berlekamp equations: each $E_j$ is monic of degree $e$,
each numerator has degree below $e+k$, and its value at each node is the received symbol
times the corresponding denominator value. For every polynomial $P$, the first pair has
$Q_1=PE_1$ exactly when the second has $Q_2=PE_2$. In particular, either both division
checks succeed with the same polynomial quotient, or neither succeeds.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.1, Claim 12.1.5 and Algorithm 12.1.1, pp. 241–242, for
uniqueness of the ratio used by the polynomial division check. -/
theorem keyPolynomial_eq_iff (hα : Function.Injective α) (hlen : 2 * e + k ≤ n)
    (h₁ : IsKeySolution α k e y Q₁ E₁) (h₂ : IsKeySolution α k e y Q₂ E₂) (P : F[X]) :
    Q₁ = P * E₁ ↔ Q₂ = P * E₂ := by
  have h := cross_eq hα hlen h₁ h₂
  constructor
  · intro hp; apply mul_right_cancel₀ h₁.1.ne_zero
    rw [← h, hp]; ring
  · intro hp; apply mul_right_cancel₀ h₂.1.ne_zero
    rw [h, hp]; ring

end Cslib.CodingTheory.ReedSolomon
