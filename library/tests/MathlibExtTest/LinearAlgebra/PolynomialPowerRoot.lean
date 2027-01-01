/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.PolynomialPowerRoot
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Module Polynomial Matrix LinearMap

namespace Module.End

-- The rational quarter-turn is a square root of minus the identity on the plane, but no
-- polynomial in minus the identity can be one: its eigenvalue −1 has no rational square root.
example : let T := algebraMap ℚ (End ℚ (Fin 2 → ℚ)) (-1)
    (∃ S : End ℚ (Fin 2 → ℚ), S ^ 2 = T) ∧ ¬ ∃ p : ℚ[X], (aeval T p) ^ 2 = T := by
  intro T
  have ht : T = -1 := by simp [T]
  constructor
  · let M : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
    have hM : M ^ 2 = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨M.toLin', ?_⟩
    rw [← Matrix.toLin'_pow, hM, map_neg, Matrix.toLin'_one, ht]; rfl
  · have hmin : minpoly ℚ T = X - C (-1 : ℚ) := minpoly.eq_X_sub_C (End ℚ (Fin 2 → ℚ)) _
    have he : T.HasEigenvalue (-1) := hasEigenvalue_iff_isRoot.mpr (by simp [hmin])
    have hu : IsUnit T := by
      rw [ht]; exact (isUnit_one : IsUnit (1 : End ℚ (Fin 2 → ℚ))).neg
    rw [exists_aeval_pow_eq_iff_eigenvalue_roots T hu 2 (by norm_num)
      (hmin ▸ Splits.X_sub_C _)]
    intro h; obtain ⟨b, hb⟩ := h _ he
    nlinarith [sq_nonneg b]

-- In F₂, both eigenvalues of the nonidentity unipotent block are 1 (counting multiplicity),
-- a square in the base field. But its repeated factor obstructs lifting when m = 2.
example : let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
    IsUnit J ∧ J.charpoly = (X - 1) ^ 2 ∧ ¬ ∃ S, S ^ 2 = J := by
  intro J
  have hJ : J * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨⟨J, J, hJ, hJ⟩, rfl⟩, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two]
    have tr : J.trace = 0 := by decide
    have dt : J.det = 1 := by decide
    rw [tr, dt]; simp [sq, sub_eq_add_neg, CharTwo.neg_eq, add_mul, mul_add, add_assoc]
    rw [← add_assoc X X 1, CharTwo.add_self_eq_zero, zero_add]
  · rintro ⟨S, hS⟩
    have hs (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M i j) hS
    have a := hs 0 0
    have d := hs 1 1
    have b := hs 0 1
    simp [J, sq, Matrix.mul_apply, Fin.sum_univ_two] at a b d
    have hpow (x : ZMod 2) : x * x = x := by revert x; decide
    rw [hpow] at a d
    have had : S 0 0 = S 1 1 := by
      rw [mul_comm (S 1 0), add_comm] at d
      exact add_right_cancel (a.trans d.symm)
    rw [had, mul_comm (S 0 1), CharTwo.add_self_eq_zero] at b
    exact zero_ne_one b

-- Interpolation must accommodate both primary factors, including a repeated one at 4.
example : let M : Matrix (Fin 3) (Fin 3) ℚ := !![4, 1, 0; 0, 4, 0; 0, 0, 9]
    ∃ p : ℚ[X], (aeval M.toLin' p) ^ 2 = M.toLin' := by
  intro M
  let T : End ℚ (Fin 3 → ℚ) := M.toLin'
  have hcp : T.charpoly = (X - C 4) ^ 2 * (X - C 9) := by
    have hu : M.IsUpperTriangular := by
      intro i j h; fin_cases i <;> fin_cases j <;> norm_num [M, Fin.lt_def] at *
    rw [show T.charpoly = M.charpoly from Matrix.charpoly_toLin' _,
      M.charpoly_of_isUpperTriangular hu]
    simp [M, Fin.prod_univ_succ, sq, mul_assoc]
  have split : T.charpoly.Splits := hcp ▸ ((Splits.X_sub_C (4 : ℚ)).pow 2).mul (Splits.X_sub_C 9)
  have hu : IsUnit T := by
    rw [T.isUnit_iff_ker_eq_bot, ← T.eigenspace_zero]
    by_contra h
    have root := (T.hasEigenvalue_iff_isRoot_charpoly 0).mp h
    norm_num [hcp, IsRoot] at root
  apply (exists_aeval_pow_eq_iff_eigenvalue_roots T hu 2 (by norm_num)
    (split.of_dvd T.charpoly_monic.ne_zero T.minpoly_dvd_charpoly)).mpr
  intro a ha
  have root := (T.hasEigenvalue_iff_isRoot_charpoly a).mp ha
  rw [hcp] at root
  simp [IsRoot, sub_eq_zero] at root
  rcases root with rfl | rfl
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

end Module.End

namespace NonsplitCubeTest

local notation "F" => ((X : ℚ[X]) ^ 2 + 1)
local notation "P" => (F ^ 2)
local notation "Q" => AdjoinRoot P
local notation "u" => AdjoinRoot.root P
local notation "T" => Algebra.lmul ℚ Q u

private theorem monic_factor : Monic F := by
  simpa using monic_X_pow_add_C (1 : ℚ) (n := 2) (by decide)

private theorem minpoly_mul_X : minpoly ℚ T = P := by
  have hm := monic_factor.pow 2
  rw [minpoly.algHom_eq _ Algebra.lmul_injective, AdjoinRoot.minpoly_root hm.ne_zero,
    hm.leadingCoeff, inv_one, map_one, mul_one]

private theorem not_splits_minpoly : ¬ (minpoly ℚ T).Splits := by
  rw [minpoly_mul_X]
  intro hs
  have hsF := hs.of_dvd (monic_factor.pow 2).ne_zero (show F ∣ P from dvd_pow_self _ (by decide))
  obtain ⟨a, ha⟩ := hsF.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by simp))
  simp only [eval_add, eval_pow, eval_X, eval_one] at ha
  nlinarith [sq_nonneg a]

private theorem unit_mul_X : IsUnit T := by
  have hrel : (u ^ 2 + 1) ^ 2 = 0 := by
    calc
      _ = AdjoinRoot.mk P P := by
        rw [(AdjoinRoot.mk P).map_pow, (AdjoinRoot.mk P).map_add,
          (AdjoinRoot.mk P).map_pow, (AdjoinRoot.mk P).map_one, AdjoinRoot.mk_X]
      _ = 0 := AdjoinRoot.mk_self
  have inv_identity {A : Type} [CommRing A] (z : A) :
      z * -(z ^ 3 + 2 * z) = 1 - (z ^ 2 + 1) ^ 2 := by ring
  have hu : IsUnit u := by
    refine isUnit_iff_exists_inv.mpr ⟨-(u ^ 3 + 2 * u), ?_⟩
    calc
      u * -(u ^ 3 + 2 * u) = 1 - (u ^ 2 + 1) ^ 2 := inv_identity u
      _ = 1 := by rw [hrel, sub_zero]
  exact hu.map (Algebra.lmul ℚ Q)

private theorem cube_error : (-X : ℚ[X]) ^ 3 - X = (-X) * F := by ring

private theorem residue_cube (q : ℚ[X]) (hq : Irreducible q) (hdiv : q ∣ minpoly ℚ T) :
    ∃ x : ℚ[X] ⧸ Ideal.span ({q} : Set ℚ[X]), x ^ 3 = Ideal.Quotient.mk _ X := by
  rw [minpoly_mul_X] at hdiv
  have hqF : q ∣ F := hq.prime.dvd_of_dvd_pow hdiv
  refine ⟨Ideal.Quotient.mk _ (-X), ?_⟩
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton, cube_error]
  exact hqF.trans (dvd_mul_left _ _)

private theorem not_cube_neg_X : (-u) ^ 3 ≠ u := by
  intro heq
  have hdiv : P ∣ (-X : ℚ[X]) ^ 3 - X := AdjoinRoot.mk_eq_mk.mp (by
    rw [(AdjoinRoot.mk P).map_pow, (AdjoinRoot.mk P).map_neg, AdjoinRoot.mk_X]
    exact heq)
  rw [pow_two F, cube_error] at hdiv
  have hsmall := natDegree_le_of_dvd ((mul_dvd_mul_iff_right monic_factor.ne_zero).mp hdiv)
    (neg_ne_zero.mpr (X_ne_zero : (X : ℚ[X]) ≠ 0))
  simp at hsmall

/-- The abstract criterion produces a polynomial cube root, but the witness `-X` for the
residue condition does not itself work modulo the squared quadratic. -/
example :
    minpoly ℚ T = P ∧ ¬ (minpoly ℚ T).Splits ∧ IsUnit T ∧
      (∃ p : ℚ[X], (aeval T p) ^ 3 = T) ∧ (-u) ^ 3 ≠ u := by
  have hfd : FiniteDimensional ℚ Q := (monic_factor.pow 2).finite_adjoinRoot
  have hcriterion := Module.End.exists_aeval_pow_eq_iff_residue_roots T unit_mul_X 3 (by norm_num)
  have hpos : ∃ p : ℚ[X], (aeval T p) ^ 3 = T := hcriterion.mpr residue_cube
  exact ⟨minpoly_mul_X, not_splits_minpoly, unit_mul_X, hpos, not_cube_neg_X⟩

end NonsplitCubeTest
