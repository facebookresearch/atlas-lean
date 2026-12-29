/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasiChemicalMap
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! # Tests for chemical vector fields and the quasi-chemical map -/

open MvPolynomial Domains.Biology.Dynamics.QuasiChemicalMap
open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)

namespace DomainsTest.Biology.Dynamics.QuasiChemicalMap

/-! ### Chemical polynomials -/

-- The constant polynomial `-1` in one variable is not chemical in the coordinate `0`.
example : ¬ IsChemicalIn 0 (C (-1) : MvPolynomial (Fin 1) ℝ) := by
  rw [isChemicalIn_iff]
  intro h
  exact h 0 (by simp) rfl

-- The polynomial `-2 x₀` in two variables is chemical in the coordinate `0`.
example : IsChemicalIn 0 (C (-2) * X 0 : MvPolynomial (Fin 2) ℝ) := by
  rw [isChemicalIn_iff]
  intro ν hν hν0
  rw [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero] at hν
  split_ifs at hν with h
  · rw [← h, Finsupp.single_eq_same] at hν0
    exact one_ne_zero hν0
  · exact lt_irrefl 0 hν

-- The polynomial `-2 x₀` in two variables is not chemical in the coordinate `1`.
example : ¬ IsChemicalIn 1 (C (-2) * X 0 : MvPolynomial (Fin 2) ℝ) := by
  rw [isChemicalIn_iff]
  intro h
  refine h (Finsupp.single 0 1) ?_ (by simp)
  rw [coeff_C_mul, coeff_X]
  norm_num

/-! ### Mass-action fields -/

-- The constant field `3` on `Fin 1 → ℝ` is chemical (checked through
-- `isChemical_iff_exists_massActionField`, with the inflow reaction `∅ → X` at rate `3`).
example : IsChemical (fun _ : Fin 1 => (C 3 : MvPolynomial (Fin 1) ℝ)) := by
  rw [isChemical_iff_exists_massActionField]
  refine ⟨Unit, inferInstance, ⟨fun _ _ => 0, fun _ _ => 1⟩, fun _ => 3, fun _ => by norm_num,
    fun x => ?_⟩
  funext i
  simp [ReactionNetwork.massActionField]

-- No reaction network on one species, with finitely many reactions and positive rate constants,
-- has the constant field `-1` as its mass-action field.
example : ¬ ∃ (ρ : Type) (_ : Fintype ρ) (R : ReactionNetwork (Fin 1) ρ) (k : ρ → ℝ),
    (∀ r, 0 < k r) ∧
      ∀ x, R.massActionField k x = fun i => eval x ((fun _ => C (-1)) i) := by
  rw [← isChemical_iff_exists_massActionField]
  intro h
  exact isChemicalIn_iff.1 (isChemical_iff.1 h 0) 0 (by simp) rfl

/-! ### The quasi-chemical map of two scalar systems -/

-- The field `f(y) = -1` on `Fin 1 → ℝ` is not chemical.
example : ¬ IsChemical (fun _ : Fin 1 => (C (-1) : MvPolynomial (Fin 1) ℝ)) := by
  intro h
  have h0 := isChemicalIn_iff.1 (isChemical_iff.1 h 0) 0 (by simp)
  exact h0 rfl

-- For every real `μ`, with `q = 0` and `T = 1`, the quasi-chemical field of `f(y) = -1` is chemical
-- and takes the value `-μ x` at every `x`.
example (μ : ℝ) :
    IsChemical (quasiChemicalMap (fun _ : Fin 1 => (C (-1) : MvPolynomial (Fin 1) ℝ)) 0 1 μ) ∧
      ∀ x : Fin 1 → ℝ,
        eval x (quasiChemicalMap (fun _ : Fin 1 => (C (-1) : MvPolynomial (Fin 1) ℝ)) 0 1 μ 0) =
          -(μ * x 0) := by
  refine ⟨isChemical_quasiChemicalMap
    (isChemical_iff.2 fun _ => isChemicalIn_def.2 fun ν hν => by simp at hν), fun x => ?_⟩
  simp [quasiChemicalMap_zero]

-- For every real `μ ≠ 0`, with `q = 0` and `T = 1`, the quasi-chemical field of `f(y) = 1 - y` is
-- chemical, has total degree at most 2, takes the value `μ x (1 + 1 / μ - x)` at every `x`, and
-- takes the value `f(z) + μ z f(z)` at `x = z + 1 / μ`.
example (μ : ℝ) (hμ : μ ≠ 0) :
    IsChemical (quasiChemicalMap (fun _ : Fin 1 => (1 - X 0 : MvPolynomial (Fin 1) ℝ)) 0 1 μ) ∧
      (quasiChemicalMap (fun _ : Fin 1 => (1 - X 0 : MvPolynomial (Fin 1) ℝ)) 0 1 μ 0).totalDegree
        ≤ 2 ∧
      (∀ x : Fin 1 → ℝ,
        eval x (quasiChemicalMap (fun _ : Fin 1 => (1 - X 0 : MvPolynomial (Fin 1) ℝ)) 0 1 μ 0) =
          μ * x 0 * (1 + 1 / μ - x 0)) ∧
      ∀ z : Fin 1 → ℝ,
        eval (z + μ⁻¹ • 1)
            (quasiChemicalMap (fun _ : Fin 1 => (1 - X 0 : MvPolynomial (Fin 1) ℝ)) 0 1 μ 0) =
          (1 - z 0) + μ * z 0 * (1 - z 0) := by
  refine ⟨isChemical_quasiChemicalMap
    (isChemical_iff.2 fun _ => isChemicalIn_def.2 fun ν hν => by simp at hν), ?_, fun x => ?_,
    fun z => ?_⟩
  · refine totalDegree_quasiChemicalMap_le (n := 1) (fun _ => ?_) (fun _ => by simp) 0
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    rw [totalDegree_X]
  · simp only [quasiChemicalMap_zero, map_mul, map_sub, map_one, eval_C, eval_X, aeval_X,
      map_add, Pi.one_apply]
    ring
  · rw [eval_quasiChemicalMap_add hμ (by norm_num) z]
    simp

end DomainsTest.Biology.Dynamics.QuasiChemicalMap
