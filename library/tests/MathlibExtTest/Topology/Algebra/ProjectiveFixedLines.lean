/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.ProjectiveFixedLines
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Fixed lines, parity and the role of complex conjugation -/

open Function Projectivization
open scoped LinearAlgebra.Projectivization ComplexConjugate

-- Minus the identity has no nonzero fixed vector, but fixes every real projective point.
example (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    let T := LinearEquiv.neg ℝ (M := Fin 3 → ℝ)
    T v ≠ v ∧ IsFixedPt (map T.toLinearMap T.injective) (mk ℝ v hv) := by
  intro T
  refine ⟨fun h => hv (neg_eq_self.mp h), ?_⟩
  exact (map_mk_isFixedPt_iff _ _ _ hv).mpr ⟨-1, (neg_one_smul ℝ v).symm⟩

-- An odd real vector dimension precludes a fixed-point-free projective linear automorphism;
-- four real coordinates, not three, allow one.
example :
    (¬ ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), ∀ p, map e.toLinearMap e.injective p ≠ p) ∧
    (∃ e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ), ∀ p, map e.toLinearMap e.injective p ≠ p) := by
  rw [exists_free_real_linear_iff_even_finrank, exists_free_real_linear_iff_even_finrank]
  norm_num [Module.finrank_pi]
  exact ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩

-- Without conjugation the complex quarter-turn fixes [1:i], since (i,−1) = i(1,i).
example :
    let T : Module.End ℂ (ℂ × ℂ) := (LinearMap.snd ℂ ℂ ℂ).prod (-(LinearMap.fst ℂ ℂ ℂ))
    ∃ hi : Injective T, IsFixedPt (map T hi) (mk ℂ (1, Complex.I) (by simp)) := by
  intro T
  have hi : Injective T := by
    intro x y h
    apply Prod.ext
    · exact neg_injective (congrArg Prod.snd h)
    · exact congrArg Prod.fst h
  refine ⟨hi, (map_mk_isFixedPt_iff _ _ _ _).mpr ⟨Complex.I, ?_⟩⟩
  apply Prod.ext
  · exact (mul_one _).symm
  · exact Complex.I_mul_I.symm

-- On CP¹ there is a fixed-point-free involutive homeomorphism. No complex-linear automorphism
-- can have the same projective action, even if one is allowed to choose its matrix freely.
example :
    ∃ h : ℙ ℂ (Fin 2 → ℂ) ≃ₜ ℙ ℂ (Fin 2 → ℂ), Involutive h ∧ (∀ p, h p ≠ p) ∧
      ∀ e : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ), ∃ p, h p ≠ map e.toLinearMap e.injective p := by
  have d : Even (Module.finrank ℂ (Fin 2 → ℂ)) := by simp
  obtain ⟨h, hi, hf⟩ := exists_free_projective_involution_of_even_finrank d
  refine ⟨h, hi, hf, fun e => ?_⟩
  obtain ⟨p, hp⟩ := exists_fixed_map_of_isAlgClosed e.toLinearMap e.injective
  exact ⟨p, fun he => hf p (he.trans hp)⟩

-- The formula for J on an actual complex vector checks the conjugations in both blocks and
-- the sign of the second output, which are invisible if tested only on real coordinate axes.
example : conjQuarterTurn ℂ Unit (fun _ => 1 + Complex.I, fun _ => Complex.I) =
    (fun _ => -Complex.I, fun _ => -1 + Complex.I) := by
  apply Prod.ext <;> funext i <;> simp [conjQuarterTurn]
  ring
