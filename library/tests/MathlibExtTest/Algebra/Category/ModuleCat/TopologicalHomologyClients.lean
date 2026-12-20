/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.Algebra.Category.ModuleCat.Topology.Homology
import MathlibExt.Algebra.Category.ModuleCat.Topology.Zero
import Mathlib.Topology.Instances.Int
public meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.NormNum

/-!
# A discrete topological homology quotient with torsion

The cochain complex of discrete integer modules has differential multiplication by two
from degree zero to degree one and zero thereafter. The cycle one represents a nonzero
degree-one homology class: the explicit boundary criterion would otherwise give an integer
whose double is one. The homology quotient is discrete and its projection is surjective.
The zero module is realized as functions on the empty finite set, while the integer module
is not a categorical zero object.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

namespace MathlibExtTest.TopologicalHomology

abbrev Z : TopModuleCat.{0} ℤ := TopModuleCat.of ℤ ℤ

def differential : (n : ℕ) → Z ⟶ Z
  | 0 => TopModuleCat.ofHom ((2 : ℤ) • ContinuousLinearMap.id ℤ ℤ)
  | _ + 1 => 0

abbrev K : CochainComplex (TopModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun _ => Z) differential (by
    intro n
    cases n <;> simp [differential])

lemma d12 : K.d 1 2 = 0 := by
  rw [show K.d 1 2 = differential 1 from CochainComplex.of_d (fun _ => Z) differential 1]
  rfl

def cycleCoordinate : K.cycles 1 ≅ Z := K.iCyclesIso 1 2 (by simp) d12
def cycleOne : K.cycles 1 := cycleCoordinate.inv (1 : ℤ)
def classOne : K.homology 1 := K.homologyπ 1 cycleOne

lemma cycle_inclusion : K.iCycles 1 cycleOne = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom (K.iCyclesIso_inv_hom_id 1 2 (by simp) d12) (1 : ℤ)
  change K.iCycles 1 cycleOne = (1 : ℤ) at h
  exact h

example : DiscreteTopology (K.homology 1) := K.discreteTopology_homology 1

example : Function.Surjective (K.homologyπ 1) :=
  K.homologyπ_surjective 0 1 ((ComplexShape.up ℕ).prev_eq' rfl)

example : classOne ≠ 0 := by
  intro h
  obtain ⟨b, hb⟩ :=
    (K.homologyπ_eq_zero_iff_exists_boundary 0 1
      ((ComplexShape.up ℕ).prev_eq' rfl) cycleOne).mp h
  rw [cycle_inclusion] at hb
  rw [show K.d 0 1 = differential 0 from CochainComplex.of_d (fun _ => Z) differential 0] at hb
  change (1 : ℤ) = 2 * b at hb
  omega

example : IsZero (TopModuleCat.of ℤ (Fin 0 → ℤ)) :=
  TopModuleCat.isZero_of_subsingleton _

example : ¬ IsZero Z := by
  intro h
  have hid : (𝟙 Z : Z ⟶ Z) = 0 := h.eq_of_src _ _
  have hbad := ConcreteCategory.congr_hom hid 1
  change (1 : ℤ) = 0 at hbad
  exact one_ne_zero hbad

end MathlibExtTest.TopologicalHomology
