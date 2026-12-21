/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Cheminformatics.EigenspectrumDistance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the eigenspectrum distance

Small matrices whose sorted spectra can be read off: a diagonal matrix with eigenvalues of equal
absolute value and opposite signs (the tie rule puts the positive one first), zero padding between
matrices of different sizes, a rotation, which has no real eigenvalue, a molecule and its
relabelling at distance zero although their Coulomb matrices differ, the opposite-sign crossing
for `a = 2`, and an equilateral configuration of three unit charges in Euclidean three-space.
-/

namespace Domains.Chemistry.Cheminformatics.EigenspectrumDistance

open Matrix Polynomial CoulombMatrix

private theorem roots_charpoly_two (M : Matrix (Fin 2) (Fin 2) ℝ) {x y : ℝ}
    (h : M.charpoly = (X - C x) * (X - C y)) : M.charpoly.roots = ↑[x, y] := by
  rw [h, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]
  rfl

/-- The tie rule puts `1` before `-1`. -/
example : magnitudeSortedSpectrum (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) = [1, -1] := by
  symm
  rw [eq_magnitudeSortedSpectrum_iff, roots_charpoly_two _ (x := 1) (y := -1)
    (Polynomial.funext fun t => by rw [eval_charpoly, det_fin_two]; simp [scalar_apply])]
  refine ⟨rfl, ?_⟩
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  exact Or.inr ⟨by simp, by norm_num⟩

/-- Sorting by absolute value puts `-2` before `1`. -/
example : magnitudeSortedSpectrum (!![1, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ) = [-2, 1] := by
  symm
  rw [eq_magnitudeSortedSpectrum_iff, roots_charpoly_two _ (x := 1) (y := -2)
    (Polynomial.funext fun t => by rw [eval_charpoly, det_fin_two]; simp [scalar_apply])]
  refine ⟨Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _), ?_⟩
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  exact Or.inl (by norm_num)

/-- A `1 × 1` matrix against a `2 × 2` one: the shorter list `(3)` is extended to `(3, 0)` and
compared with `(4, 3)`. -/
example : eigenspectrumDistance (!![3] : Matrix (Fin 1) (Fin 1) ℝ)
    (!![4, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ) = √10 := by
  have h1 : magnitudeSortedSpectrum (!![3] : Matrix (Fin 1) (Fin 1) ℝ) = [3] := by
    symm
    rw [eq_magnitudeSortedSpectrum_iff]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    have hc : (!![3] : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X - C 3 := by
      refine Polynomial.funext fun t => ?_
      rw [eval_charpoly, det_fin_one]
      simp [scalar_apply]
    rw [hc, roots_X_sub_C]
    rfl
  have h2 : magnitudeSortedSpectrum (!![4, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ) = [4, 3] := by
    symm
    rw [eq_magnitudeSortedSpectrum_iff, roots_charpoly_two _ (x := 4) (y := 3)
      (Polynomial.funext fun t => by rw [eval_charpoly, det_fin_two]; simp [scalar_apply])]
    refine ⟨rfl, ?_⟩
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact Or.inl (by norm_num)
  rw [eigenspectrumDistance, h1, h2]
  norm_num [Finset.sum_range_succ]

/-- A rotation by a quarter turn has no real eigenvalue, so its list is empty and it is at
distance zero from the zero matrix: off the symmetric matrices only real roots count. -/
example : magnitudeSortedSpectrum (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = [] ∧
    eigenspectrumDistance (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  have hroots : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.roots = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    have hr := (Polynomial.mem_roots (charpoly_monic _).ne_zero).mp hx
    rw [IsRoot, eval_charpoly, det_fin_two] at hr
    simp [scalar_apply] at hr
    nlinarith [sq_nonneg x]
  have h0 : magnitudeSortedSpectrum (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = [] := by
    rw [magnitudeSortedSpectrum, hroots, Multiset.sort_zero]
  have hz : magnitudeSortedSpectrum (0 : Matrix (Fin 2) (Fin 2) ℝ) = [0, 0] := by
    symm
    rw [eq_magnitudeSortedSpectrum_iff, roots_charpoly_two _ (x := 0) (y := 0)
      (Polynomial.funext fun t => by rw [eval_charpoly, det_fin_two]; simp [scalar_apply])]
    refine ⟨rfl, ?_⟩
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact Or.inr ⟨rfl, le_rfl⟩
  refine ⟨h0, ?_⟩
  rw [eigenspectrumDistance, h0, hz]
  norm_num [Finset.sum_range_succ]

/-- Swapping the labels of a hydrogen and a helium nucleus changes the Coulomb matrix but not the
distance, which is zero. -/
example : coulombMatrix (![2, 1] : Fin 2 → ℝ) (![3, 0] : Fin 2 → ℝ) ≠
      coulombMatrix (![1, 2] : Fin 2 → ℝ) (![0, 3] : Fin 2 → ℝ) ∧
    eigenspectrumDistance (coulombMatrix (![2, 1] : Fin 2 → ℝ) (![3, 0] : Fin 2 → ℝ))
      (coulombMatrix (![1, 2] : Fin 2 → ℝ) (![0, 3] : Fin 2 → ℝ)) = 0 := by
  have hσ : coulombMatrix (![2, 1] : Fin 2 → ℝ) (![3, 0] : Fin 2 → ℝ) =
      coulombMatrix ((![1, 2] : Fin 2 → ℝ) ∘ Equiv.swap 0 1)
        ((![0, 3] : Fin 2 → ℝ) ∘ Equiv.swap 0 1) := by
    congr 1 <;> ext i <;> fin_cases i <;> simp
  refine ⟨fun h => ?_, ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp only [coulombMatrix_diag, Matrix.cons_val_zero, Real.one_rpow] at h00
    have : (1 : ℝ) < 2 ^ (12 / 5 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith
  · have h := eigenspectrumDistance_coulombMatrix (ι := Fin 2) (κ := Fin 2) ![1, 2]
      (![0, 3] : Fin 2 → ℝ)
      ![1, 2] (![0, 3] : Fin 2 → ℝ) (Equiv.swap 0 1) (Equiv.refl _) isometry_id isometry_id
    simp only [Equiv.coe_refl, Function.comp_id, Function.id_comp] at h
    rw [hσ, h, eigenspectrumDistance_self]

/-- The opposite-sign crossing for `a = 2`: at `b = √2` the sorted spectrum is `(6, 1, -1)`. -/
example : magnitudeSortedSpectrum
    (!![2, 3 * 2 / 2, 2 / √2; 3 * 2 / 2, 2, 2 / √2; 2 / √2, 2 / √2, 2] :
      Matrix (Fin 3) (Fin 3) ℝ) = [3 * 2, 2 / 2, -(2 / 2)] :=
  (magnitudeSortedSpectrum_crossing (by norm_num : (0 : ℝ) < 2)).1

/-- Three unit charges at the vertices of an equilateral triangle of side `4` in Euclidean
three-space: their Coulomb matrix is positive definite, with the repeated eigenvalue `1/4`. -/
example : (coulombMatrix (fun _ : Fin 3 => (1 : ℝ))
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![4, 0, 0], WithLp.toLp 2 ![2, 2 * √3, 0]] :
        Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
    magnitudeSortedSpectrum (coulombMatrix (fun _ : Fin 3 => (1 : ℝ))
      ![(WithLp.toLp 2 ![0, 0, 0] : EuclideanSpace ℝ (Fin 3)), WithLp.toLp 2 ![4, 0, 0],
        WithLp.toLp 2 ![2, 2 * √3, 0]]) =
      [1 / 2 + 2 * (1 ^ 2 / 4), 1 / 2 - 1 ^ 2 / 4, 1 / 2 - 1 ^ 2 / 4] := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : ∀ x y : Fin 3 → ℝ,
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) =
        √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
    intro x y
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  have hR : ∀ i j : Fin 3, i ≠ j →
      dist ((![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![4, 0, 0],
        WithLp.toLp 2 ![2, 2 * √3, 0]] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i)
        ((![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![4, 0, 0],
          WithLp.toLp 2 ![2, 2 * √3, 0]] : Fin 3 → EuclideanSpace ℝ (Fin 3)) j) = 4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
         rw [key, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
         simp
         nlinarith [h3])
  obtain ⟨hpos, hsort, -⟩ := coulombMatrix_equilateral (κ := Fin 1) (Z := 1) (a := 1 / 2) (r := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR 0
  exact ⟨hpos, hsort⟩

end Domains.Chemistry.Cheminformatics.EigenspectrumDistance
