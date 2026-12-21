/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MonomolecularNetworks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Tests for monomolecular networks

On one species with inflow `0 → X` and outflow `X → 0` (`testNet`, monomolecular by
`testNet_reactant`) at positive rates `(2, 3)` (`testK`, `testK_pos`), the mass-action
field is the affine map `x ↦ 2 - 3 * x` (`testField_eq`, via `testLin` and `testD`),
the point `2 / 3` (`testX`) is a positive (`testX_pos`) nondegenerate (`testX_nondeg`)
steady state (`testX_steady`), using the derivative `testLin` (`testFderiv`, pointwise
by `testLin_apply`), its bijectivity (`testLin_bij`) and the full stoichiometric
subspace (`testS_eq_top`). Any two positive nondegenerate steady states in one
stoichiometric compatibility class coincide (`test_unique`), so the test point is the
unique such steady state in its class (`testX_is_unique`).

Source: E. Gross, H. Harrington, N. Meshkat and A. Shiu, "Joining and decomposing reaction
networks", Journal of Mathematical Biology (2020), Section 5, Definitions 5.1–5.2 and
Proposition 5.3, `https://doi.org/10.1007/s00285-020-01477-y`.
-/

namespace DomainsTest.Biology.Dynamics.MonomolecularNetworks

open Domains.Biology.Dynamics.MonomolecularNetworks
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- Test network: one species with inflow `0 → X` and outflow `X → 0`. -/
private def testNet : ReactionNetwork (Fin 1) (Fin 2) where
  src := ![![0], ![1]]
  prod := ![![1], ![0]]

/-- The test network is monomolecular: reaction `0` has the zero reactant complex and
reaction `1` has the single-species reactant complex. -/
private theorem testNet_reactant : ∀ r, (∀ s, testNet.src r s = 0) ∨
    ∃ s, testNet.src r s = 1 ∧ ∀ t, t ≠ s → testNet.src r t = 0 := by
  decide

/-- Test rate constants `k = (2, 3)`. -/
private def testK : Fin 2 → ℝ := ![2, 3]

/-- The test rate constants are positive. -/
private theorem testK_pos : ∀ r, 0 < testK r := by
  intro r
  fin_cases r <;> norm_num [testK]

/-- Test steady state `x* = 2 / 3`: the unique zero of `2 - 3 * x`. -/
private noncomputable def testX : Fin 1 → ℝ := ![2 / 3]

/-- The test steady state is positive. -/
private theorem testX_pos : ∀ s, 0 < testX s := by
  intro s
  fin_cases s
  norm_num [testX]

/-- The test point is a steady state of the test field. -/
private theorem testX_steady : testNet.massActionField testK testX = 0 := by
  funext s
  fin_cases s
  norm_num [ReactionNetwork.massActionField, testNet, testK, testX, Fin.sum_univ_two,
    Fin.prod_univ_one]

/-- The linear part of the test field: `h ↦ fun _ => h 0 * -3`. -/
private noncomputable def testLin : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  (ContinuousLinearMap.proj 0).smulRight (fun _ => -3)

/-- The constant part of the test field. -/
private def testD : Fin 1 → ℝ := fun _ => 2

/-- The test field is the affine map `z ↦ testLin z + testD`. -/
private theorem testField_eq (z : Fin 1 → ℝ) :
    testNet.massActionField testK z = testLin z + testD := by
  funext s
  have hs0 : s = 0 := Subsingleton.elim s 0
  rw [hs0]
  simp [ReactionNetwork.massActionField, testNet, testK, testLin, testD, Fin.sum_univ_two,
    smul_eq_mul]
  ring

/-- The derivative of the test field is `testLin`. -/
private theorem testFderiv :
    fderiv ℝ (testNet.massActionField testK) testX = testLin := by
  have heq : testNet.massActionField testK = fun z => testLin z + testD :=
    funext testField_eq
  rw [heq]
  exact (testLin.hasFDerivAt.add_const _).fderiv

/-- The test linear map acts by `h s ↦ h 0 * -3`. -/
private theorem testLin_apply (h : Fin 1 → ℝ) (s : Fin 1) :
    testLin.toLinearMap h s = h 0 * -3 := by
  change testLin h s = h 0 * -3
  simp [testLin, smul_eq_mul]

/-- The test linear map is bijective. -/
private theorem testLin_bij : Function.Bijective testLin.toLinearMap := by
  constructor
  · intro h1 h2 h12
    have e0 := congrArg (fun h : Fin 1 → ℝ => h 0) h12
    rw [testLin_apply, testLin_apply] at e0
    have heq : h1 0 = h2 0 := mul_right_cancel₀ (by norm_num) e0
    funext s
    have hs0 : s = 0 := Subsingleton.elim s 0
    rw [hs0]
    exact heq
  · intro h
    refine ⟨fun _ => h 0 / -3, ?_⟩
    funext s
    have hs0 : s = 0 := Subsingleton.elim s 0
    rw [hs0, testLin_apply]
    exact div_mul_cancel₀ _ (by norm_num)

/-- The stoichiometric subspace of the test network is everything. -/
private theorem testS_eq_top : testNet.stoichiometricSubspace = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro h
  have h1 : (fun _ : Fin 1 => (1 : ℝ)) ∈ testNet.stoichiometricSubspace := by
    refine Submodule.subset_span ⟨0, ?_⟩
    funext s
    have hs0 : s = 0 := Subsingleton.elim s 0
    rw [hs0]
    norm_num [testNet]
  have hdecomp : h = (h 0) • (fun _ : Fin 1 => (1 : ℝ)) := by
    funext s
    have hs0 : s = 0 := Subsingleton.elim s 0
    rw [hs0]
    simp
  rw [hdecomp]
  exact Submodule.smul_mem _ _ h1

/-- The test steady state is nondegenerate. -/
private theorem testX_nondeg :
    testNet.stoichiometricSubspace.map
      (fderiv ℝ (testNet.massActionField testK) testX).toLinearMap =
      testNet.stoichiometricSubspace := by
  rw [testFderiv, testS_eq_top, Submodule.eq_top_iff']
  intro h
  obtain ⟨g, hg⟩ := testLin_bij.2 h
  exact Submodule.mem_map.mpr ⟨g, trivial, hg⟩

/-- Any two positive nondegenerate steady states of the test network in one
stoichiometric compatibility class coincide. -/
private theorem test_unique (x y : Fin 1 → ℝ)
    (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxy : x - y ∈ testNet.stoichiometricSubspace)
    (hxe : testNet.massActionField testK x = 0)
    (hye : testNet.massActionField testK y = 0)
    (hxnd : testNet.stoichiometricSubspace.map
      (fderiv ℝ (testNet.massActionField testK) x).toLinearMap =
      testNet.stoichiometricSubspace)
    (hynd : testNet.stoichiometricSubspace.map
      (fderiv ℝ (testNet.massActionField testK) y).toLinearMap =
      testNet.stoichiometricSubspace) :
    x = y :=
  eq_of_pos_nondegenerate_steadyState testNet testNet_reactant testK_pos hx hy hxy hxe
    hye hxnd hynd

/-- The test point is the unique positive nondegenerate steady state in its
stoichiometric compatibility class. -/
private theorem testX_is_unique (x : Fin 1 → ℝ)
    (hx : ∀ s, 0 < x s)
    (hxx : x - testX ∈ testNet.stoichiometricSubspace)
    (hxe : testNet.massActionField testK x = 0)
    (hxnd : testNet.stoichiometricSubspace.map
      (fderiv ℝ (testNet.massActionField testK) x).toLinearMap =
      testNet.stoichiometricSubspace) :
    x = testX :=
  test_unique x testX hx testX_pos hxx hxe testX_steady hxnd testX_nondeg

end DomainsTest.Biology.Dynamics.MonomolecularNetworks
