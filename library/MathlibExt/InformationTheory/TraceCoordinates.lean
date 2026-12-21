/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Trace polynomials for coordinates over a finite field

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282. The proposition gives
existence and the trace description of linear coordinate bijections. Here a supplied bijection
is represented by trace polynomials, with the leading coefficients identified explicitly.
-/

public section

namespace InformationTheory

open Module Polynomial

private lemma tracePolynomial_top_term {L : Type*} [Field L] {q m : ℕ} (hq : 1 < q) (hm : 0 < m)
    {a : L} (ha : a ≠ 0) :
    let P := ∑ j ∈ Finset.range m, (C a * X) ^ (q ^ j)
    let d := q ^ (m - 1)
    P.coeff d = a ^ d ∧ P.degree = (d : WithBot ℕ) := by
  dsimp only
  simp_rw [mul_pow, ← C_pow, C_mul_X_pow_eq_monomial]
  have mono : StrictMono (fun j : ℕ ↦ q ^ j) := pow_right_strictMono₀ hq
  have hcoeff : (∑ j ∈ Finset.range m, monomial (q ^ j) (a ^ (q ^ j))).coeff (q ^ (m - 1)) =
      a ^ (q ^ (m - 1)) := by
    rw [finsetSum_coeff, Finset.sum_eq_single (m - 1)]
    · simp
    · intro j _ hj
      have hne : q ^ j ≠ q ^ (m - 1) := fun he ↦ hj (mono.injective he)
      simp [coeff_monomial, hne]
    · simp [show m - 1 < m by omega]
  refine ⟨hcoeff, degree_eq_of_le_of_coeff_ne_zero (degree_le_of_natDegree_le ?_) ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans
      (mono.monotone (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))
  · exact hcoeff ▸ pow_ne_zero _ ha

/-- **Coordinates as trace polynomials.** For any $K$-linear isomorphism $\Phi:L\to K^m$ of a
finite field extension, there are $K$-linearly independent multipliers $a_i\in L$ such that
$\Phi(z)_i=\operatorname{Tr}_{L/K}(a_i z)$. Writing $q=|K|$ and embedding the coordinate in
$L$, it is the value at $z$ of $P_i(X)=\sum_{j=0}^{m-1}(a_i X)^{q^j}$. Its ordinary degree
is exactly $d=q^{m-1}$ and its coefficient at $X^d$ is $a_i^d\ne0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282. The proposition gives
independent trace multipliers and exact polynomial degree for a coordinate bijection over a
finite field. Here the bijection is supplied and the coefficient at degree $q^{m-1}$ is
identified as $a_i^{q^{m-1}}\ne0$. -/
theorem exists_trace_coordinate_polynomials {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Finite L] {m : ℕ} (Φ : L ≃ₗ[K] (Fin m → K)) :
    ∃ a : Fin m → L, LinearIndependent K a ∧ ∀ i,
      let q := Nat.card K
      let P := ∑ j ∈ Finset.range m, (C (a i) * X) ^ (q ^ j)
      let d := q ^ (m - 1)
      (∀ z, Φ z i = Algebra.trace K L (a i * z) ∧ algebraMap K L (Φ z i) = P.eval z) ∧
        P.coeff d = a i ^ d ∧ a i ^ d ≠ 0 ∧ P.degree = (d : WithBot ℕ) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let := Fintype.ofFinite K
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hm : finrank K L = m := Φ.finrank_eq.trans (finrank_fin_fun K)
  let b := Basis.ofEquivFun Φ
  refine ⟨b.traceDual, b.traceDual.linearIndependent, fun i ↦ ?_⟩
  have ht (z : L) : Φ z i = Algebra.trace K L (b.traceDual i * z) := calc
    Φ z i = b.repr z i := (Basis.ofEquivFun_repr_apply Φ z i).symm
    _ = _ := by simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply, mul_comm z] using
                  b.traceDual.traceDual_repr_apply z i
  obtain ⟨hcoeff, hdeg⟩ :=
    tracePolynomial_top_term hq (Nat.zero_lt_of_lt i.isLt) (b.traceDual.ne_zero i)
  refine ⟨fun z ↦ ⟨ht z, ?_⟩, hcoeff, pow_ne_zero _ (b.traceDual.ne_zero i), hdeg⟩
  rw [ht, FiniteField.algebraMap_trace_eq_sum_pow, hm]
  simp [eval_finsetSum]

end InformationTheory
