/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Friedland–Karlin's diagonal-scaling inequality

Let $r>0$ be the Perron root of the original matrix $A$ and $v$ a positive right Perron vector.
The matrix $K_{ij}=A_{ij}v_j/(rv_i)$ is stochastic. The products of left and right Perron
coordinates are stationary weights. Applying concavity of the logarithm row by row, and summing with
those weights, cancels the logarithms of the ratios of the two right eigenvectors. -/

public section

namespace Matrix
namespace PerronScaling

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma scaled_irreducible {A : Matrix ι ι ℝ} (h : A.IsIrreducible)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (diagonal d * A).IsIrreducible := by
  have graph : (diagonal d * A).toQuiver = A.toQuiver := by
    unfold toQuiver
    simp only [diagonal_mul, mul_pos_iff_of_pos_left (hd _)]
  constructor
  · intro i j; rw [diagonal_mul]; exact mul_nonneg (hd i).le (h.nonneg i j)
  · rw [graph]; exact h.connected

private lemma weighted_bound {A : Matrix ι ι ℝ} (h : ∀ i j, 0 ≤ A i j)
    {u v x d : ι → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i) (hd : ∀ i, 0 < d i)
    (norm : u ⬝ᵥ v = 1) (left : u ᵥ* A = r • u) (right : A *ᵥ v = r • v)
    (scaled : (diagonal d * A) *ᵥ x = s • x) : r * ∏ i, d i ^ (u i * v i) ≤ s := by
  let p (i : ι) := u i * v i
  let K (i j : ι) := A i j * v j / (r * v i)
  let y (i : ι) := x i / v i
  have pp (i) : 0 < p i := mul_pos (hu i) (hv i)
  have yp (i) : 0 < y i := div_pos (hx i) (hv i)
  have mass : ∑ i, p i = 1 := norm
  have nn (i j) : 0 ≤ K i j := div_nonneg (mul_nonneg (h i j) (hv j).le) (mul_pos hr (hv i)).le
  have rows (i) : ∑ j, K i j = 1 := by
    have e := congrFun right i; change ∑ j, A i j * v j = r * v i at e
    dsimp [K]; rw [← sum_div, e, div_self (mul_pos hr (hv i)).ne']
  have stat (j) : ∑ i, p i * K i j = p j := by
    have e := congrFun left j; change ∑ i, u i * A i j = r * u j at e
    calc ∑ i, p i * K i j = ∑ i, (u i * A i j) * (v j / r) := by
           apply sum_congr rfl; intro i _; dsimp [p, K]; field_simp [(hv i).ne']
         _ = _ := by rw [← sum_mul, e]; dsimp [p]; field_simp
  have scaledRow (i) : ∑ j, K i j * y j = s * y i / (r * d i) := by
    have e := congrFun scaled i
    change ∑ j, (diagonal d * A) i j * x j = s * x i at e
    simp_rw [diagonal_mul, mul_assoc] at e; rw [← mul_sum] at e
    calc ∑ j, K i j * y j = (∑ j, A i j * x j) / (r * v i) := by
           rw [sum_div]; apply sum_congr rfl; intro j _; dsimp [K, y]; field_simp [(hv j).ne']
         _ = _ := by dsimp [y]; field_simp [(hd i).ne', (hv i).ne']; linarith
  have each (i) : ∑ j, K i j * Real.log (y j) ≤
      Real.log s - Real.log r + Real.log (y i) - Real.log (d i) := by
    have e := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun j _ ↦ nn i j) (rows i)
      (fun j _ ↦ show y j ∈ Set.Ioi (0 : ℝ) from yp j)
    simp only [smul_eq_mul, scaledRow] at e
    rw [Real.log_div (mul_pos hs (yp i)).ne' (mul_pos hr (hd i)).ne',
      Real.log_mul hs.ne' (yp i).ne', Real.log_mul hr.ne' (hd i).ne'] at e
    linarith
  have cancel : (∑ i, p i * ∑ j, K i j * Real.log (y j)) = ∑ j, p j * Real.log (y j) := by
    simp_rw [mul_sum, ← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul, stat]
  have total := sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (each i) (pp i).le)
  rw [cancel] at total
  simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, mass, one_mul] at total
  apply (Real.log_le_log_iff (mul_pos hr (prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hd i) _)) hs).mp
  rw [Real.log_mul hr.ne' (prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hd i) _).ne',
    Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (hd i) _).ne')]
  simp_rw [Real.log_rpow (hd _)]
  change Real.log r + ∑ i, p i * Real.log (d i) ≤ _; linarith

end PerronScaling

open PerronScaling in
/-- **Friedland–Karlin diagonal-scaling inequality.** Let $A$ be an irreducible nonnegative
real matrix, $D=\operatorname{diag}(d_i)$ with $d_i>0$, and let $u,v$ be positive left and
right Perron vectors of $A$, normalized by $u^Tv=1$. Then
$\rho(A)\prod_i d_i^{u_i v_i}\le\rho(DA)$, where the spectral radii are taken over $\mathbb C$.

Source: C. W. Tan, S. Friedland and S. Low, *Nonnegative matrix inequalities and their
application to nonconvex power control optimization*, SIAM J. Matrix Anal. Appl. 32 (2011),
1030–1055, [DOI](https://doi.org/10.1137/090757137),
[author-hosted paper](https://cheewtan.github.io/resources/TanFriedlandLow-SIAM2011.pdf),
Appendix A, Theorem A.1, (A.1), p. 1051. The proof identifies positive $d$ as the case
of Friedland–Karlin [10, Theorem 3.1] (not read). Only the inequality is asserted here. -/
theorem IsIrreducible.spectralRadius_diagonal_mul_ge_geomMean {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (d u v : ι → ℝ) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (norm : u ⬝ᵥ v = 1)
    (left : u ᵥ* A = (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal • u)
    (right : A *ᵥ v = (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal • v) :
    (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal * (∏ i, d i ^ (u i * v i)) ≤
      (spectralRadius ℂ ((diagonal d * A).map (algebraMap ℝ ℂ))).toReal := by
  obtain ⟨r, w, hr, hw, eig, bound⟩ := hA.perron_frobenius
  have rad := spectralRadius_eq_of_perron hA.nonneg hr hw eig bound
  have hB := scaled_irreducible hA hd
  obtain ⟨s, x, hs, hx, scaled, bound'⟩ := hB.perron_frobenius
  have rad' := spectralRadius_eq_of_perron hB.nonneg hs hx scaled bound'
  rw [rad, ENNReal.toReal_ofReal hr.le] at left right ⊢
  rw [rad', ENNReal.toReal_ofReal hs.le]
  exact weighted_bound hA.nonneg hr hs hu hv hx hd norm left right scaled

end Matrix
