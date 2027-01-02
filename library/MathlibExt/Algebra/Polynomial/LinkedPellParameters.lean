/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Constancy of linked Pell parameters

Polynomials `T₁, …, Tₑ` and `W₁, …, Wₑ` over a commutative ring without zero divisors are linked
when `T_{j+1} = W_{j+1} ∏_{k=1}^{j} ((T_k ^ 2 - 1) W_k)` for `1 ≤ j < e`. If one of the linked
parameters `T_N` with `2 ≤ N ≤ e` is a nonzero constant, then `W₁, …, W_N` and `T₁, …, T_{N-1}`
are constant.

## Main statements

* `Polynomial.linkedPellParameters_eq_C`: a nonzero constant `T_N` makes `W₁, …, W_N` and
  `T₁, …, T_{N-1}` constant polynomials.

## Conventions

The families are maps `ℕ → R[X]`; only the indices `1, …, e` enter, through the linking
equations. A polynomial is constant when it is `C a` for some `a : R`. The repository page works
over `ℂ`; the statement here holds over every commutative ring without zero divisors.

## References

* [A. Kanel-Belov, A. Chilikov, I. Ivanov-Pogodaev, S. Malev, E. Plotkin, J.-T. Yu and W. Zhang,
  *Nonstandard Analysis, Deformation Quantization and Some Logical Aspects of (Non)Commutative
  Algebraic Geometry* (Section 3.2.2, equation (3.28) and Lemma 3.6,
  pp. 26–27)][kanelbelov2020nonstandard] (not read; unverified)
-/

public section

namespace Polynomial

/-- **A nonzero constant linked Pell parameter forces earlier parameters to be constant.** Let
$R$ be a commutative ring without zero divisors, let $e$ and $N$ be integers with
$2 \le N \le e$, and let $T_1, \dots, T_e, W_1, \dots, W_e \in R[t]$ satisfy, for every integer
$j$ with $1 \le j < e$,
$T_{j+1} = W_{j+1} \prod_{k=1}^{j} \bigl((T_k^2 - 1) W_k\bigr)$.
If $T_N$ is a nonzero constant, then $W_1, \dots, W_N$ and $T_1, \dots, T_{N-1}$ are constant
polynomials.

Source: as stated over $\mathbb C$ on the repository page *A nonzero constant linked Pell
parameter forces earlier parameters to be constant*
(`undecidable-problems-for-varieties/linked-pell-parameter-constancy.md` under
`graph/roadmap/AlgebraicGeometry/varieties-and-projective-geometry`), which credits
[A. Kanel-Belov, A. Chilikov, I. Ivanov-Pogodaev, S. Malev, E. Plotkin, J.-T. Yu and W. Zhang,
*Nonstandard Analysis, Deformation Quantization and Some Logical Aspects of (Non)Commutative
Algebraic Geometry* (Section 3.2.2, equation (3.28) and Lemma 3.6,
pp. 26–27)][kanelbelov2020nonstandard] (not read; unverified). -/
theorem linkedPellParameters_eq_C {R : Type*} [CommRing R] [NoZeroDivisors R] {e N : ℕ}
    {T W : ℕ → R[X]}
    (hlink : ∀ j, 1 ≤ j → j < e →
      T (j + 1) = W (j + 1) * ∏ k ∈ Finset.Icc 1 j, ((T k ^ 2 - 1) * W k))
    (hN : 2 ≤ N) (hNe : N ≤ e) {c : R} (hc : c ≠ 0) (hTN : T N = C c) :
    (∀ k ∈ Finset.Icc 1 N, ∃ a, W k = C a) ∧ ∀ k ∈ Finset.Icc 1 (N - 1), ∃ a, T k = C a := by
  have : Nontrivial R := ⟨⟨c, 0, hc⟩⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have hprod := hlink j (by omega) (by omega)
  rw [hTN] at hprod
  have hne : W (j + 1) * ∏ k ∈ Finset.Icc 1 j, ((T k ^ 2 - 1) * W k) ≠ 0 := by
    rw [← hprod]
    exact C_ne_zero.mpr hc
  obtain ⟨hWne, hPne⟩ := mul_ne_zero_iff.mp hne
  have hfac : ∀ k ∈ Finset.Icc 1 j, (T k ^ 2 - 1) * W k ≠ 0 := Finset.prod_ne_zero_iff.mp hPne
  have hdeg := congrArg natDegree hprod
  rw [natDegree_C, natDegree_mul hWne hPne, natDegree_prod _ _ hfac] at hdeg
  have hWdeg : (W (j + 1)).natDegree = 0 := by omega
  have hsum : ∀ k ∈ Finset.Icc 1 j, ((T k ^ 2 - 1) * W k).natDegree = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega)
  have hpair : ∀ k ∈ Finset.Icc 1 j,
      (T k ^ 2 - 1).natDegree = 0 ∧ (W k).natDegree = 0 := by
    intro k hk
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp (hfac k hk)
    have := hsum k hk
    rw [natDegree_mul h1 h2] at this
    omega
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases (Finset.mem_Icc.mp hk) with ⟨hk1, hk2⟩
    rcases Nat.lt_or_ge k (j + 1) with hlt | hge
    · exact ⟨_, eq_C_of_natDegree_eq_zero (hpair k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).2⟩
    · obtain rfl : k = j + 1 := by omega
      exact ⟨_, eq_C_of_natDegree_eq_zero hWdeg⟩
  · have hk' : k ∈ Finset.Icc 1 j := by simpa using hk
    have hT := (hpair k hk').1
    rw [← C_1, natDegree_sub_C, natDegree_pow] at hT
    exact ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩

end Polynomial
