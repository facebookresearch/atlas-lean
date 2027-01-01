/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SymmetricSphere
import Mathlib.Tactic

open Polynomial Topology.SymmetricProduct AlgebraicTopology.SymmetricSphere CategoryTheory Limits
open scoped OnePoint LinearAlgebra.Projectivization Topology.SymmetricProduct

noncomputable section

local notation "O" => OnePoint ℂ

-- A repeated nonreal root and two copies of infinity, using a nonmonic polynomial. The two
-- infinite entries are not two extra roots at zero, and scaling does not change the answer.
private def p : ℂ[X] := C (2 : ℂ) * (X - C Complex.I) ^ 2
private lemma pn : p ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num))
  (pow_ne_zero _ (X_sub_C_ne_zero _))
private lemma pd : p.natDegree = 2 := by
  rw [p, natDegree_C_mul (by norm_num), natDegree_pow, natDegree_X_sub_C, mul_one]
private def line : ℙ ℂ (Fin 5 → ℂ) := Projectivization.mk ℂ (fun j ↦ p.coeff j)
  (by intro h; exact leadingCoeff_ne_zero.mpr pn (congrFun h ⟨p.natDegree, by rw [pd]; decide⟩))

example : ((rootHomeomorph 4).symm line).val =
    {((Complex.I : ℂ) : O), ((Complex.I : ℂ) : O), (∞ : O), (∞ : O)} := by
  have h := rootHomeomorph_symm_coeffs (n := 4) p (by rw [pd]; decide) pn
  change ((rootHomeomorph 4).symm line).val = _ at h
  rw [h, pd, p, roots_C_mul _ (by norm_num), roots_pow, roots_X_sub_C]
  rfl

-- A finite root at 3 represented by [6:2], and infinity by [5:0]. The homogeneous factors
-- yield 30 - 10X, the same projective line as X - 3 (not X + 3).
private def rep : Fin 2 → {w : Fin 2 → ℂ // w ≠ 0} :=
  ![⟨![6, 2], by intro h; have := congrFun h 0; norm_num at this⟩,
    ⟨![5, 0], by intro h; have := congrFun h 0; norm_num at this⟩]

example : rootHomeomorph 2 (unordered ![((3 : ℂ) : O), ∞]) =
    Projectivization.mk ℂ ![30, -10, 0] (by intro h; have := congrFun h 0; norm_num at this) := by
  obtain ⟨hz, h⟩ := rootHomeomorph_unordered_mk rep
  have hr : (fun i ↦ (OnePoint.homeomorphProjectivization ℂ).symm
      (Projectivization.mk' ℂ (rep i))) = ![((3 : ℂ) : O), ∞] := by
    funext i
    change (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ (rep i).val _) = _
    refine (OnePoint.equivProjectivization_symm_apply_mk ℂ (rep i).val (rep i).prop).trans ?_
    fin_cases i <;> norm_num [rep]
  rw [hr] at h; refine h.trans ?_
  congr 1; funext i
  simp only [Fin.prod_univ_two]; fin_cases i <;>
    norm_num [rep, coeff_sub, coeff_mul, coeff_C_mul_X, coeff_C, coeff_X,
      Finset.Nat.antidiagonal_succ]

-- A constant polynomial has all entries at infinity, including at the empty stage n=0.
example (n : ℕ) :
    ∃ h : (fun j : Fin (n + 1) ↦ (1 : ℂ[X]).coeff j) ≠ 0,
      ((rootHomeomorph n).symm (Projectivization.mk ℂ (fun j ↦ (1 : ℂ[X]).coeff j) h)).val =
        Multiset.replicate n ∞ := by
  refine ⟨fun h ↦ (by simpa using congrFun h 0 : False), ?_⟩
  simpa using rootHomeomorph_symm_coeffs (n := n) (1 : ℂ[X]) (by simp) one_ne_zero

-- The equality at the actual colimit legs holds after *arbitrarily many* padding steps, not
-- just on a choice of representative. Both sides start with the same point of the metric S² stage.
example {i j : ℕ} (h : i ≤ j) (s : sphereStages.obj i) :
    infiniteHomeomorph (colimit.ι sphereStages j (sphereStages.map (homOfLE h) s)) =
      colimit.ι projectiveStages i (sphereHomeomorph i s) := by
  have hw := ConcreteCategory.congr_hom (colimit.w sphereStages (homOfLE h)) s
  exact (congrArg infiniteHomeomorph hw).trans (infiniteHomeomorph_ι i s)

end
