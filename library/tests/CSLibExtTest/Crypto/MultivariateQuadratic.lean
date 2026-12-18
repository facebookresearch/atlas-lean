/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.MultivariateQuadratic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for the Multivariate Quadratic (MQ) problem
-/

@[expose] public section

namespace MultivariateQuadraticTests

open MultivariateQuadratic MvPolynomial

/-- There are finitely many quadratic maps over a finite field. -/
example : Finite (QuadraticMap (ZMod 2) 2 3) := inferInstance

/-- With no variables or no equations the type is still nonempty. -/
example : Nonempty (QuadraticMap (ZMod 2) 0 0) := inferInstance

/-- The quadratic map `x ↦ x ^ 2 + x + 1` on `GF(2)`, one variable and one equation. -/
noncomputable def noRoot : QuadraticMap (ZMod 2) 1 1 :=
  ⟨fun _ => X 0 ^ 2 + X 0 + 1, fun _ => by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X_pow]
    · rw [totalDegree_X]; omega
    · rw [totalDegree_one]; omega⟩

/-- The constant map `x ↦ 1` is a quadratic map: constant polynomials are included. -/
noncomputable def constOne : QuadraticMap (ZMod 2) 1 1 :=
  ⟨fun _ => 1, fun _ => by rw [totalDegree_one]; omega⟩

theorem evaluate_noRoot (x : Fin 1 → ZMod 2) :
    evaluate noRoot x = fun _ => x 0 ^ 2 + x 0 + 1 := by
  funext k
  simp only [evaluate, noRoot, map_add, map_pow, map_one, eval_X]

/-- `x ^ 2 + x + 1 = 0` has no solution over `GF(2)`, so the decision predicate fails. -/
example : ¬ (multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).val.1.1 noRoot 0 := by
  rw [(multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).property.1]
  rintro ⟨x, hx⟩
  have h := congrFun hx 0
  rw [evaluate_noRoot] at h
  revert h
  generalize x 0 = a
  revert a
  decide

/-- The target `1` is reached by every point, so the decision predicate holds. -/
example : (multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).val.1.1 noRoot 1 := by
  rw [(multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).property.1]
  refine ⟨0, ?_⟩
  rw [evaluate_noRoot]
  funext k
  simp

/-- For the constant map `1` and target `1`, every point is a valid search output. -/
example (x : Fin 1 → ZMod 2) (h : ∃ x : Fin 1 → ZMod 2, evaluate constOne x = 1) :
    x ∈ (multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).val.1.2 constOne ⟨1, h⟩ := by
  rw [(multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).property.2.1]
  funext k
  simp [evaluate, constOne]

/-- A target outside the image gets probability zero under the random-instance law. -/
example : (multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).val.2 (noRoot, 0) = 0 := by
  rw [(multivariateQuadratic (ZMod 2) 1 1 one_pos one_pos).property.2.2]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · exfalso
    have h := congrFun hx 0
    rw [evaluate_noRoot] at h
    revert h
    generalize x 0 = a
    revert a
    decide
  · rfl

end MultivariateQuadraticTests
