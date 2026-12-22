/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Sharp degree of a lifted coordinate power

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.5, p. 283, and §13.4, Exercise 13.19, p.
288.
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open Polynomial Module Finset

private noncomputable abbrev trPoly {L : Type*} [Field L] (q m : ℕ) (a : L) : L[X] :=
  ∑ j ∈ range m, monomial (q ^ j) (a ^ (q ^ j))

private lemma trace_top {L : Type*} [Field L] {q m : ℕ} (hq : 1 < q) (hm : 0 < m)
    {a : L} (ha : a ≠ 0) :
    (trPoly q m a).natDegree = q ^ (m - 1) ∧ trPoly q m a ≠ 0 := by
  let d := q ^ (m - 1)
  have hc : (trPoly q m a).coeff d = a ^ d := by
    rw [trPoly, finsetSum_coeff, sum_eq_single_of_mem (m - 1) (mem_range.mpr (by omega))]
    · exact Finsupp.single_eq_same
    · intro j _ hj
      have hne : d ≠ q ^ j := fun h ↦ hj (((pow_right_strictMono₀ hq).injective h).symm)
      exact Finsupp.single_eq_of_ne hne
  have hn : (trPoly q m a).coeff d ≠ 0 := hc ▸ pow_ne_zero _ ha
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hn, fun h ↦ hn (by rw [h, coeff_zero])⟩
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_pred_of_lt (mem_range.mp hj)))

/-- **Sharp low-order degree for prescribed coordinates.** Let $K$ be a field with $q$
elements, $L$ a finite extension, and $\Phi:L\simeq_K K^m$ any linear coordinate bijection.
Fix a natural number $r<q$ and put $b=rq^{\max(m-1,0)}$. In fact $m>0$. For each coordinate
$i$, the polynomial $f=X_i^r$ over $K$ has total degree $r$. Its table, viewed on $L$ by
sending $z$ to $f(\Phi(z))$ and embedding the value in $L$, is represented by a univariate
polynomial $P$ of ordinary degree exactly $b$. Here reduced means of degree less than $|L|$.
Every polynomial $Q$ over $L$ with the same evaluations has degree at least $b$, and if $Q$
is reduced, it equals $P$. This includes $r=0$, when the chosen table is constant one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.3, Proposition 13.3.5, p. 283, states $R_{q,m}(r)=rq^{m-1}$ in
the low-order case; §13.4, Exercise 13.19, p. 288, asks for a lower bound via a product with
prescribed roots. Here each prescribed coordinate power $X_i^r$ is shown to attain the bound
for every linear coordinate bijection, with a unique reduced representative, including $r=0$. -/
theorem sharp_coordinate_power_lift {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Fintype L] {m r : ℕ} (Φ : L ≃ₗ[K] (Fin m → K)) (hr : r < Fintype.card K) :
    0 < m ∧ ∀ i : Fin m, let f := (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ r
      let b := r * Fintype.card K ^ (m - 1)
      f.totalDegree = r ∧ ∃ P : L[X], P.degree = ↑b ∧ P.natDegree < Fintype.card L ∧
        (∀ z, P.eval z = algebraMap K L (MvPolynomial.eval (Φ z) f)) ∧
        ∀ Q : L[X], (∀ z, Q.eval z = P.eval z) →
          (Q.natDegree < Fintype.card L → Q = P) ∧ (b : WithBot ℕ) ≤ Q.degree := by
  let q := Fintype.card K
  have hdim : finrank K L = m := Φ.finrank_eq.trans (finrank_fin_fun K)
  have hm : 0 < m := hdim ▸ (finrank_pos (R := K) (M := L))
  refine ⟨hm, fun i ↦ ⟨MvPolynomial.totalDegree_X_pow i r, ?_⟩⟩
  -- The trace representative for this particular coordinate is a nonzero dual basis vector.
  let B := Basis.ofEquivFun Φ
  let a := B.traceDual i
  have ht (z : L) : Algebra.trace K L (a * z) = Φ z i := by
    have h := B.traceDual.traceDual_repr_apply z i
    rw [Basis.traceDual_traceDual, Algebra.traceForm_apply, mul_comm z] at h
    exact h.symm.trans (Basis.ofEquivFun_repr_apply Φ z i)
  obtain ⟨hd, hn⟩ := trace_top (q := q) Fintype.one_lt_card hm (B.traceDual.ne_zero i)
  let P := trPoly q m a ^ r
  have hdP : P.natDegree = r * q ^ (m - 1) := (natDegree_pow _ _).trans (congrArg (r * ·) hd)
  have hdeg := (degree_eq_natDegree (pow_ne_zero r hn)).trans
    (congrArg (fun n : ℕ ↦ (n : WithBot ℕ)) hdP)
  have hlen : Fintype.card L = q ^ m :=
    (Fintype.card_congr Φ.toEquiv).trans (Fintype.card_pi_const K m)
  have hsmall : P.natDegree < Fintype.card L := by
    rw [hdP, hlen, ← Nat.sub_add_cancel hm, pow_succ' q (m - 1)]
    simpa using Nat.mul_lt_mul_of_pos_right hr (pow_pos (show 0 < q from Fintype.card_pos) (m - 1))
  refine ⟨P, hdeg, hsmall, fun z ↦ ?_, fun Q hQ ↦ ?_⟩
  · have hz := FiniteField.algebraMap_trace_eq_sum_pow K L (a * z)
    rw [hdim, ht, Nat.card_eq_fintype_card] at hz
    simpa only [P, trPoly, eval_pow, eval_finsetSum, eval_monomial, MvPolynomial.eval_pow,
      MvPolynomial.eval_X, map_pow, mul_pow, q] using congrArg (fun u : L ↦ u ^ r) hz.symm
  · have huniq (h : Q.natDegree < Fintype.card L) : Q = P :=
      eq_of_natDegree_lt_card_of_eval_eq Q P Function.injective_id hQ (max_lt h hsmall)
    refine ⟨huniq, ?_⟩
    by_cases h : Q.natDegree < Fintype.card L
    · exact (huniq h) ▸ hdeg.ge
    · have hnQ : Q ≠ 0 := fun hz ↦ h (by simpa [hz] using (Fintype.card_pos : 0 < Fintype.card L))
      rw [degree_eq_natDegree hnQ]
      exact_mod_cast (hdP ▸ hsmall.le.trans (not_lt.mp h))

end Cslib.CodingTheory.ReedMuller
