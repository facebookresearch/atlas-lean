/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

/-! # Polynomial networks: an edge from an exponent vector to itself -/

open MathlibExt.Biology.Dynamics.ComplexBalanced

private def loop : ReactionNetwork Unit Unit where
  src := fun _ _ => 2
  prod := fun _ _ => 2

example (k : Unit → ℝ) (x : Unit → ℝ) : loop.massActionField k x = 0 := by
  funext s
  simp [ReactionNetwork.massActionField, loop]

example : loop.IsWeaklyReversible := fun _ => .refl

example : Finite loop.complexes := inferInstance

-- With zero displacement, the origin gives a boundary singleton and a negative base point
-- gives an empty class.
example : loop.stoichiometricCompatibilityClass 0 = {0} ∧
    loop.stoichiometricCompatibilityClass (fun _ => -1) = ∅ := by
  have h : loop.stoichiometricSubspace = ⊥ := by
    simp [ReactionNetwork.stoichiometricSubspace, loop]
    rfl
  constructor
  · ext c
    simp [ReactionNetwork.stoichiometricCompatibilityClass, h]
    rintro rfl s
    exact le_rfl
  · ext c
    simp [ReactionNetwork.stoichiometricCompatibilityClass, h, sub_eq_zero]
    rintro hc rfl
    exact (neg_lt_zero.mpr zero_lt_one).not_ge (hc ())

-- Each reaction's product belongs to the class of its source.
example {S ρ : Type*} (N : ReactionNetwork S ρ) (r : ρ) :
    (fun s => (N.prod r s : ℝ)) ∈ N.stoichiometricCompatibilityClass (fun s => N.src r s) :=
  ⟨fun _ => Nat.cast_nonneg _, Submodule.subset_span ⟨r, rfl⟩⟩
