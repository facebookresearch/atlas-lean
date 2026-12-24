/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.MassActionInjectivity
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for injectivity of mass-action networks

The isomerization `A ⇌ B` (`isomerization`, reaction `0 : A → B` and reaction `1 : B → A`) is
closed: its stoichiometric subspace lies in the kernel of the coordinate sum
(`sum_eq_zero_of_mem`) and misses `(1, 0)` (`stoichiometricSubspace_ne_top`). It is injective
(`isInjective_isomerization`), it has no outflow reaction (`missingOutflows_isomerization`), and
the Jacobian determinant of its fully open extension at the unit state is `κ₀ + κ₁ + 1`
(`eval_openJacobianDet_isomerization`). The network `A → 0`, `A → B` (`decayAndConversion`) has
an outflow reaction for `A` only (`missingOutflows_decayAndConversion`).
-/

namespace DomainsTest.Biology.Dynamics.MassActionInjectivity

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.Dynamics.MassActionInjectivity

/-- The isomerization `A ⇌ B` on the species `0 = A` and `1 = B`, with reaction `0 : A → B` and
reaction `1 : B → A`. -/
def isomerization : ReactionNetwork (Fin 2) (Fin 2) where
  src r := Pi.single r 1
  prod r := Pi.single (1 - r) 1

/-- The coordinates of every vector of the stoichiometric subspace of the isomerization sum to
zero. -/
theorem sum_eq_zero_of_mem {v : Fin 2 → ℝ} (hv : v ∈ isomerization.stoichiometricSubspace) :
    v 0 + v 1 = 0 := by
  let σ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have hle : isomerization.stoichiometricSubspace ≤ LinearMap.ker σ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    fin_cases r <;> simp [σ, isomerization]
  simpa [σ] using hle hv

/-- The isomerization is closed: its stoichiometric subspace is not the whole space. -/
theorem stoichiometricSubspace_ne_top : isomerization.stoichiometricSubspace ≠ ⊤ := by
  intro h
  have := sum_eq_zero_of_mem (v := ![1, 0]) (h ▸ Submodule.mem_top)
  simp at this

/-- The isomerization is injective: two positive states of one stoichiometric class with the same
mass-action field are equal. -/
theorem isInjective_isomerization : IsInjective isomerization := by
  intro k hk a b ha hb hab hf
  have hsum := sum_eq_zero_of_mem hab
  have h0 := congrFun hf 0
  simp [ReactionNetwork.massActionField, isomerization, Fin.sum_univ_two] at h0 hsum
  have hprod : (k 0 + k 1) * (a 0 - b 0) = 0 := by linear_combination -h0 + k 1 * hsum
  have hd : a 0 = b 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (add_pos (hk 0) (hk 1)).ne')
  funext i
  fin_cases i
  · exact hd
  · simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- The isomerization has no outflow reaction. -/
theorem missingOutflows_isomerization : missingOutflows isomerization = Finset.univ := by
  decide

/-- At the unit state, the Jacobian determinant of the fully open isomerization, with rates
`κ₀, κ₁` on the isomerization and `1` on the two added outflows, is `κ₀ + κ₁ + 1`. -/
theorem eval_openJacobianDet_isomerization (k : Fin 2 → ℝ) :
    MvPolynomial.eval k (openJacobianDet isomerization fun _ => 1) = k 0 + k 1 + 1 := by
  rw [openJacobianDet, missingOutflows_isomerization, RingHom.map_det, Matrix.det_fin_two]
  simp [isomerization, Fin.sum_univ_two]
  ring

/-- The network `A → 0`, `A → B` on the species `0 = A` and `1 = B`. -/
def decayAndConversion : ReactionNetwork (Fin 2) (Fin 2) where
  src _ := ![1, 0]
  prod r := if r = 0 then 0 else ![0, 1]

/-- In the network `A → 0`, `A → B`, only `B` lacks an outflow reaction. -/
theorem missingOutflows_decayAndConversion : missingOutflows decayAndConversion = {1} := by
  decide

end DomainsTest.Biology.Dynamics.MassActionInjectivity
