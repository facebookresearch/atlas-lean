/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Partial Bell polynomials

The definition follows Miloud Mihoubi, *Some Congruences for the Partial Bell
Polynomials*, Journal of Integer Sequences 12 (2009), Article 09.4.1.
-/

open scoped BigOperators

namespace MetaMathlibExt

@[expose]
public section

/-- **Partial Bell polynomial.** Let $R$ be a commutative semiring, let $n, k \in \mathbb{N}$
and let $x_1, x_2, \dots$ be a sequence in $R$. The partial Bell polynomial $B_{n,k}(x)$ is
the sum, over all tuples $(m_1, \dots, m_{n+1})$ of natural numbers with
$\sum_j j\, m_j = n$ and $\sum_j m_j = k$, of
$$\frac{n!}{\prod_j m_j!\,(j!)^{m_j}} \prod_j x_j^{m_j},$$
where the quotient is a natural number, mapped into $R$.

Source: Mihoubi, *Some Congruences for the Partial Bell Polynomials*, J. Integer Seq. 12
(2009), Article 09.4.1; concept `jis_sem_a0ee8baeec8938655a1c8c9a`.
-/
def partialBellPolynomial {R : Type*} [CommSemiring R]
    (n k : ℕ) (x : ℕ → R) : R :=
  ∑ m ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (n + 1)).filter
      (fun m => (∑ i, (i.val + 1) * m i = n) ∧ ∑ i, m i = k),
    (↑(n.factorial / ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i) : R) *
      ∏ i, x (i.val + 1) ^ m i

/-- **Two descriptions of the index set of a partial Bell polynomial.** For natural numbers $n$
and $k$, the tuples $m : \{0, \ldots, n\} \to \mathbb{N}$ with $\sum_i (i + 1) m_i = n$ and
$\sum_i m_i = k$ are the same whether drawn from the tuples with entries at most $n$, as in the
definition of `partialBellPolynomial n k`, or from all tuples with sum $k$. -/
theorem partialBellPolynomial_indexSet_eq_filter_piAntidiag (n k : ℕ) :
    (Fintype.piFinset (fun _ : Fin (n + 1) => Finset.range (n + 1))).filter
        (fun m => (∑ i, (i.val + 1) * m i = n) ∧ ∑ i, m i = k) =
      (Finset.univ.piAntidiag k).filter
        (fun m : Fin (n + 1) → ℕ => n = ∑ i, m i * (i.val + 1)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_piAntidiag, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_univ, implies_true, and_true]
  have hcomm : ∑ i, m i * (i.val + 1) = ∑ i, (i.val + 1) * m i :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  rw [hcomm]
  constructor
  · rintro ⟨_, hn, hk⟩
    exact ⟨hk, hn.symm⟩
  · rintro ⟨hk, hn⟩
    refine ⟨fun i => ?_, hn.symm, hk⟩
    have hle : (i.val + 1) * m i ≤ ∑ j, (j.val + 1) * m j :=
      Finset.single_le_sum (f := fun j : Fin (n + 1) => (j.val + 1) * m j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have : m i ≤ (i.val + 1) * m i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

/-- **The coefficients of a partial Bell polynomial are integers.** If
$m : \{0, \ldots, n\} \to \mathbb{N}$ satisfies $\sum_i (i + 1) m_i = n$, then
$\prod_i m_i!\,((i + 1)!)^{m_i}$ divides $n!$, so the quotient in each summand of
`partialBellPolynomial` is exact. -/
theorem prod_factorial_mul_factorial_pow_dvd_factorial {n : ℕ} (m : Fin (n + 1) → ℕ)
    (hm : ∑ i, (i.val + 1) * m i = n) :
    ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i ∣ n.factorial := by
  calc ∏ i, (m i).factorial * (i.val + 1).factorial ^ m i
      ∣ ∏ i, ((i.val + 1) * m i).factorial := Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
        Dvd.intro_left (Nat.uniformBell (m i) (i.val + 1)) (by
          rw [mul_comm (i.val + 1), ← Nat.uniformBell_mul_eq (m i) (Nat.succ_ne_zero i.val)]
          ring)
    _ ∣ (∑ i, (i.val + 1) * m i).factorial := Nat.prod_factorial_dvd_factorial_sum _ _
    _ = n.factorial := by rw [hm]

end

end MetaMathlibExt
