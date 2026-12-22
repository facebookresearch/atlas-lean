/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.LinearAlgebra.Matrix.AdjMatrixPowWalk

/-!
# Walk length generating functions (transfer-matrix method)

This module proves the transfer-matrix theorem for walk-length generating functions on a finite
weighted digraph with $k \times k$ weighted adjacency matrix $G$ over a commutative ring $R$:

* The $(i, j)$ entry of the formal power series matrix $F = \mathrm{walkGenMatrix}(G)$ has $n$-th
  coefficient $(G^n)_{ij}$, so $F = \sum_{n \ge 0} z^n G^n$ and $F(0) = I$.
* $F$ is the two-sided inverse of $I - z G$ in $M_k(R[[z]])$:
  $(I - z G) F = I$ and $F (I - z G) = I$.
* $\det(I - z G) \cdot F = \operatorname{adj}(I - z G)$ and
  $[z^0] \det(I - z G) = 1$.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  §V.5.1, Proposition V.6(i), pp. 336–338.
* R. Pemantle, M. C. Wilson, and S. Melczer, *Analytic Combinatorics in Several Variables*,
  2nd ed., Cambridge University Press, 2024, §12.4, p. 410.
-/

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

/-- The $k \times k$ matrix of formal power series whose $(i, j)$ entry has $n$-th coefficient
equal to the sum of product weights of all $n$-step walks from $i$ to $j$ in $G$. -/
def walkGenMatrix {k : ℕ} {R : Type*} [CommSemiring R] (G : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin k) (Fin k) (PowerSeries R) :=
  Matrix.of fun (i j : Fin k) => PowerSeries.mk fun (n : ℕ) =>
    ∑ p ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => (Finset.univ : Finset (Fin k)))).filter
      (fun p => p 0 = i ∧ p (Fin.last n) = j),
      ∏ t : Fin n, G (p t.castSucc) (p t.succ)

/-- The transfer-matrix denominator $I - z G \in M_k(R[[z]])$. -/
noncomputable def walkGenDenominator {k : ℕ} {R : Type*} [CommRing R]
    (G : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin k) (Fin k) (PowerSeries R) :=
  1 - (PowerSeries.X : PowerSeries R) • G.map PowerSeries.C

/-- **Walk length generating functions (transfer-matrix method).** Let $R$ be a commutative ring
and $G$ a $k \times k$ matrix over $R$, the weighted adjacency matrix of a weighted digraph on
$k$ vertices (finiteness is `Fin k`; loops are permitted and absent edges have weight zero, so
$G$ is arbitrary; $R$ covers real weights and rings of independent indeterminates). Let $F$ be
the matrix of formal power series whose $(i, j)$ entry has $n$-th coefficient the sum of the
product weights of all $n$-step walks from $i$ to $j$. Then the $n$-th coefficient of $F_{ij}$
equals $(G^n)_{ij}$ (the conclusion of `adjMatrix_pow_weighted_walk_sum`), so
$F = \sum_{n \ge 0} z^n G^n$; $F$ equals $(I - zG)^{-1}$: both $(I - zG) F = 1$ and
$F (I - zG) = 1$ hold. Moreover $\det(I - zG) \cdot F = adj(I - zG)$, the constant coefficient
of $F$ is the identity matrix, and the constant coefficient of $\det(I - zG)$ is $1$.

Source: Philippe Flajolet and Robert Sedgewick, _Analytic Combinatorics_, first edition,
Cambridge University Press, 2009, §V.5.1, (78)–(79), Proposition V.6(i), (80) and proof
(adjugate convention), printed pp. 336–338, https://ac.cs.princeton.edu/home/AC.pdf; Robin
Pemantle, Mark C. Wilson and Stephen Melczer, _Analytic Combinatorics in Several Variables_,
expanded second edition, Cambridge University Press, 2024, §12.4, opening transfer-matrix
identity before Example 12.10, printed p. 410,
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410. -/
public theorem walkGenMatrix_transferMatrix {k : ℕ} {R : Type*} [CommRing R]
    (G : Matrix (Fin k) (Fin k) R) :
    (∀ (n : ℕ) (i j : Fin k),
      PowerSeries.coeff n (walkGenMatrix G i j) = (G ^ n) i j) ∧
    Matrix.map (walkGenMatrix G) PowerSeries.constantCoeff = 1 ∧
    walkGenDenominator G * walkGenMatrix G = 1 ∧
    walkGenMatrix G * walkGenDenominator G = 1 ∧
    Matrix.det (walkGenDenominator G) • walkGenMatrix G =
      Matrix.adjugate (walkGenDenominator G) ∧
    PowerSeries.constantCoeff (Matrix.det (walkGenDenominator G)) = 1 := by
  have hcoeff : ∀ (n : ℕ) (i j : Fin k),
      PowerSeries.coeff n (walkGenMatrix G i j) = (G ^ n) i j := fun n i j => by
    simp only [walkGenMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
    exact (adjMatrix_pow_weighted_walk_sum G n i j).symm
  have hconst : Matrix.map (walkGenMatrix G) PowerSeries.constantCoeff = 1 := by
    ext i j
    simp only [Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff, hcoeff 0 i j, pow_zero]
  have hleft : walkGenDenominator G * walkGenMatrix G = 1 := by
    rw [walkGenDenominator, sub_mul, one_mul, Matrix.smul_mul]
    ext i j n
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, map_sub]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, sub_zero, hcoeff 0 i j, pow_zero]
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ m =>
      simp only [PowerSeries.coeff_succ_X_mul, map_sum, hcoeff (m + 1) i j,
        PowerSeries.coeff_C_mul, hcoeff m _ j]
      have hmul : ∑ u : Fin k, G i u * (G ^ m) u j = (G ^ (m + 1)) i j := by
        rw [pow_succ', Matrix.mul_apply]
      rw [hmul, sub_self, Matrix.one_apply]
      split_ifs <;> simp
  have hright : walkGenMatrix G * walkGenDenominator G = 1 := by
    rw [walkGenDenominator, mul_sub, mul_one, Matrix.mul_smul]
    ext i j n
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, map_sub]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, sub_zero, hcoeff 0 i j, pow_zero]
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ m =>
      simp only [PowerSeries.coeff_succ_X_mul, map_sum, hcoeff (m + 1) i j,
        PowerSeries.coeff_mul_C, hcoeff m i _]
      have hmul : ∑ u : Fin k, (G ^ m) i u * G u j = (G ^ (m + 1)) i j := by
        rw [pow_succ, Matrix.mul_apply]
      rw [hmul, sub_self, Matrix.one_apply]
      split_ifs <;> simp
  have hadj : Matrix.det (walkGenDenominator G) • walkGenMatrix G =
      Matrix.adjugate (walkGenDenominator G) := by
    calc Matrix.det (walkGenDenominator G) • walkGenMatrix G
        = walkGenMatrix G * (Matrix.det (walkGenDenominator G) • (1 : Matrix (Fin k) (Fin k) _)) :=
          by rw [Matrix.mul_smul, mul_one]
      _ = walkGenMatrix G * (walkGenDenominator G * Matrix.adjugate (walkGenDenominator G)) := by
          rw [Matrix.mul_adjugate]
      _ = (walkGenMatrix G * walkGenDenominator G) * Matrix.adjugate (walkGenDenominator G) := by
          rw [Matrix.mul_assoc]
      _ = Matrix.adjugate (walkGenDenominator G) := by rw [hright, one_mul]
  have hdet0 : PowerSeries.constantCoeff (Matrix.det (walkGenDenominator G)) = 1 := by
    rw [RingHom.map_det]
    have hmap : PowerSeries.constantCoeff.mapMatrix (walkGenDenominator G) = 1 := by
      ext i j
      simp [walkGenDenominator, Matrix.one_apply]
    rw [hmap, Matrix.det_one]
  exact ⟨hcoeff, hconst, hleft, hright, hadj, hdet0⟩

end MetaMathlibExt
