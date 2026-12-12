/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.OrbitProduct
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

noncomputable section

open Function Set Topology OrbitProduct

namespace OrbitProductTest

private abbrev turns := Multiplicative ↥(AddSubgroup.zmultiples (1 : ℝ))
private abbrev circle := AddCircle (1 : ℝ)
private abbrev reduce (x : ℝ) : circle := x
private lemma circleCover : IsQuotientCoveringMap reduce turns :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _ _
private instance : ContinuousConstSMul turns ℝ := circleCover.toContinuousConstSMul
private instance : Nontrivial turns := by
  refine ⟨⟨Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples _⟩, 1, ?_⟩⟩
  intro h
  have := congrArg (fun t : turns ↦ (t.toAdd.val : ℝ)) h
  exact one_ne_zero this

-- The product group moves the two coordinates independently, not in lockstep.
example : letI := pairedAction turns turns ℝ ℝ
    IsQuotientCoveringMap (Prod.map reduce reduce) (turns × turns) :=
  prodMap circleCover circleCover

example (x y : ℝ) : letI := pairedAction turns turns ℝ ℝ
    (prodHomeomorph turns turns ℝ ℝ).symm
      (Quotient.mk (MulAction.orbitRel turns ℝ) x, Quotient.mk (MulAction.orbitRel turns ℝ) y) =
      Quotient.mk _ (x, y) := by
  apply (prodHomeomorph turns turns ℝ ℝ).injective
  rw [Homeomorph.apply_symm_apply, prodHomeomorph_mk]

-- A countable product of the real circle coverings is an open quotient map, not a covering.
private abbrev allReduce := Pi.map fun _ : ℕ ↦ reduce
example : IsOpenQuotientMap allReduce ∧ ¬ IsCoveringMap allReduce := by
  refine ⟨IsOpenQuotientMap.piMap fun _ ↦ circleCover.isOpenQuotientMap, ?_⟩
  intro hc
  rcases (isCoveringMap_pi_iff fun _ : ℕ ↦ circleCover).mp hc with he | hs
  · exact he.false (fun _ ↦ 0)
  · have hu : {i : ℕ | Nontrivial turns} = univ := Set.eq_univ_of_forall fun _ ↦ inferInstance
    exact Set.infinite_univ (hu ▸ hs)

example (x : ℕ → ℝ) :
    (piHomeomorph (fun _ : ℕ ↦ turns) (fun _ ↦ ℝ)).symm
      (fun i ↦ Quotient.mk (MulAction.orbitRel turns ℝ) (x i)) = Quotient.mk _ x := by
  apply (piHomeomorph (fun _ : ℕ ↦ turns) (fun _ ↦ ℝ)).injective
  rw [Homeomorph.apply_symm_apply, piHomeomorph_mk]

-- Conversely, one infinite group at a single index and trivial groups everywhere else
-- still give a covering. The criterion concerns the indices, not group cardinalities.
private abbrev active (i : ℕ) : Subgroup (Multiplicative ℤ) := if i = 0 then ⊤ else ⊥
private lemma factor (i : ℕ) :
    IsQuotientCoveringMap (QuotientGroup.mk (s := active i)) (active i) :=
  (active i).isQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete

example :
    IsQuotientCoveringMap (Pi.map fun i ↦ QuotientGroup.mk (s := active i)) (∀ i, active i) := by
  apply (isQuotientCoveringMap_pi_iff factor).mpr
  apply Or.inr
  apply (Set.finite_singleton 0).subset
  intro i hi
  by_contra hn
  have he : active i = ⊥ := ite_eq_right hn
  change Nontrivial (active i) at hi
  rw [he] at hi
  exact not_nontrivial_iff_subsingleton.mpr inferInstance hi


private instance : MulAction turns PEmpty.{1} where
  smul _ x := x.elim
  one_smul x := x.elim
  mul_smul _ _ x := x.elim

private lemma emptyCover : IsQuotientCoveringMap (id : PEmpty.{1} → PEmpty) turns where
  __ := IsQuotientMap.id
  continuous_const_smul _ := continuous_of_discreteTopology
  apply_eq_iff_mem_orbit := fun {x} ↦ x.elim
  disjoint x := x.elim

-- The exception for empty total space is real, even with an infinite group at every index.
example : IsQuotientCoveringMap (Pi.map fun _ : ℕ ↦ (id : PEmpty.{1} → PEmpty)) (ℕ → turns) :=
  (isQuotientCoveringMap_pi_iff fun _ : ℕ ↦ emptyCover).mpr (Or.inl ⟨fun x ↦ (x 0).elim⟩)

private abbrev S₃ := Equiv.Perm (Fin 3)
private instance : ContinuousConstSMul S₃ (Fin 3) := ⟨fun _ ↦ continuous_of_discreteTopology⟩

-- A nonfree action also has the product orbit homeomorphism; the transposition fixing 0
-- rules out a quotient covering with this acting group.
example : (∃ g : S₃, g ≠ 1 ∧ g • (0 : Fin 3) = 0) ∧
    Continuous (prodHomeomorph S₃ turns (Fin 3) ℝ).symm := by
  refine ⟨⟨Equiv.swap 1 2, ?_, ?_⟩, (prodHomeomorph S₃ turns (Fin 3) ℝ).symm.continuous⟩
  · intro h
    have hh := Equiv.congr_fun h 1
    simp at hh
  · change Equiv.swap 1 2 (0 : Fin 3) = 0
    decide


-- The conclusion for the actual orbit projection, not merely for the map with product codomain.
example {G H E F : Type*} [Group G] [Group H] [MulAction G E] [MulAction H F]
    [TopologicalSpace E] [TopologicalSpace F]
    (hG : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G)
    (hH : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel H F)) H) :
    letI := pairedAction G H E F
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (G × H) (E × F))) (G × H) := by
  let := pairedAction G H E F
  have := hG.toContinuousConstSMul
  have := hH.toContinuousConstSMul
  let e := prodHomeomorph G H E F
  convert (prodMap hG hH).homeomorph_comp e.symm using 1
  funext x
  apply e.injective
  exact (prodHomeomorph_mk x).trans (e.apply_symm_apply _).symm

end OrbitProductTest
