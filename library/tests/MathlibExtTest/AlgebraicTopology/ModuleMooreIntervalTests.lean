/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModuleMooreComplex
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
meta import Mathlib.Tactic.FinCases

/-!
# Moore coordinates on the free interval module

The raw degree-one input is the interval edge minus the constant edge at its source.
Its positive face is zero, while its zeroth face is target minus source. Actual Moore
terms are obtained from the inclusion's proved range, independently of termEquiv.
-/

noncomputable section
open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

namespace ModuleMooreIntervalTests

private abbrev D : SSet.{0} := Δ[1]
private abbrev C := ModuleCat.{0} ℤ
private abbrev M : SimplicialObject C := D ⋙ ModuleCat.free ℤ
private abbrev N := (normalizedMooreComplex C).obj M
private abbrev inclusion := inclusionOfMooreComplexMap M
private def edge : D _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
private def source : D _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 0)
private def target : D _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 1)
private def degenerate : D _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (⦋1⦌.const ⦋1⦌ 0)

private lemma edge_face_zero : D.δ (0 : Fin 2) edge = target := by
  apply SSet.stdSimplex.objEquiv.injective
  change SimplexCategory.δ 0 ≫ 𝟙 ⦋1⦌ = ⦋0⦌.const ⦋1⦌ 1
  ext i
  fin_cases i
  rfl

private lemma edge_face_one : D.δ (1 : Fin 2) edge = source := by
  apply SSet.stdSimplex.objEquiv.injective
  change SimplexCategory.δ 1 ≫ 𝟙 ⦋1⦌ = ⦋0⦌.const ⦋1⦌ 0
  ext i
  fin_cases i
  rfl

private lemma degenerate_face (i : Fin 2) : D.δ i degenerate = source := by
  apply SSet.stdSimplex.objEquiv.injective
  change SimplexCategory.δ i ≫ (⦋1⦌.const ⦋1⦌ 0) = ⦋0⦌.const ⦋1⦌ 0
  ext j
  fin_cases j
  rfl

private lemma face_generator {n : ℕ} (i : Fin (n + 2)) (x : D _⦋n + 1⦌) :
    (M.δ i).hom (ModuleCat.freeMk (R := ℤ) x) =
      ModuleCat.freeMk (R := ℤ) (D.δ i x) :=
  ModuleCat.free_map_apply (R := ℤ) (D.δ i) x

private def raw : M.obj (op ⦋1⦌) :=
  ModuleCat.freeMk (R := ℤ) edge - ModuleCat.freeMk (R := ℤ) degenerate

private lemma positive_face : (M.δ (1 : Fin 2)).hom raw = 0 := by
  rw [raw, map_sub, face_generator, face_generator, edge_face_one, degenerate_face, sub_self]

private lemma zeroth_face : (M.δ (0 : Fin 2)).hom raw =
    ModuleCat.freeMk (R := ℤ) target - ModuleCat.freeMk (R := ℤ) source := by
  rw [raw, map_sub, face_generator, face_generator, edge_face_zero, degenerate_face]

private lemma raw_member : raw ∈ ModuleMooreComplex.normalizedSubmodule M 1 := by
  apply (ModuleMooreComplex.mem_normalizedSubmodule M 0 raw).2
  intro j
  fin_cases j
  exact positive_face

private lemma lift_exists : ∃ z : N.X 1, (inclusion.f 1).hom z = raw := by
  have h := raw_member
  rw [← ModuleMooreComplex.inclusion_range M 1] at h
  exact h
private def normalizedEdge : N.X 1 := Classical.choose lift_exists
private lemma normalizedEdge_inclusion : (inclusion.f 1).hom normalizedEdge = raw :=
  Classical.choose_spec lift_exists

private lemma zero_lift_exists : ∃ z : N.X 0,
    (inclusion.f 0).hom z = ModuleCat.freeMk (R := ℤ) source := by
  have h : ModuleCat.freeMk (R := ℤ) source ∈
      ModuleMooreComplex.normalizedSubmodule M 0 := trivial
  rw [← ModuleMooreComplex.inclusion_range M 0] at h
  exact h
private def normalizedSource : N.X 0 := Classical.choose zero_lift_exists
private lemma normalizedSource_inclusion : (inclusion.f 0).hom normalizedSource =
    ModuleCat.freeMk (R := ℤ) source := Classical.choose_spec zero_lift_exists

private lemma source_ne_target : source ≠ target := by
  intro h
  have hv := congrArg (fun x : D _⦋0⦌ => x 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) hv

private lemma edge_ne_degenerate : edge ≠ degenerate := by
  intro h
  have hv := congrArg (fun x : D _⦋1⦌ => x 1) h
  exact (by decide : (1 : Fin 2) ≠ 0) hv

example : ModuleMooreComplex.normalizedSubmodule M 0 = ⊤ := rfl

example : (show D _⦋0⦌ →₀ ℤ from
    (ModuleMooreComplex.termEquiv M 0 normalizedSource).val) source = (1 : ℤ) := by
  rw [ModuleMooreComplex.termEquiv_value, normalizedSource_inclusion]
  exact Finsupp.single_eq_same

example : (M.δ (1 : Fin 2)).hom raw = 0 := positive_face

example : (M.δ (0 : Fin 2)).hom raw =
    ModuleCat.freeMk (R := ℤ) target - ModuleCat.freeMk (R := ℤ) source := zeroth_face

example : raw ∈ ModuleMooreComplex.normalizedSubmodule M 1 := raw_member

example : ModuleCat.freeMk (R := ℤ) edge ∉ ModuleMooreComplex.normalizedSubmodule M 1 := by
  intro h
  have hv := (ModuleMooreComplex.mem_normalizedSubmodule M 0 _).1 h (0 : Fin 1)
  rw [face_generator] at hv
  change ModuleCat.freeMk (R := ℤ) (D.δ (1 : Fin 2) edge) = 0 at hv
  rw [edge_face_one] at hv
  have hc := congrArg (fun f : D _⦋0⦌ →₀ ℤ => f source) hv
  simp only [ModuleCat.freeMk, Finsupp.single_eq_same, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

example : (ModuleMooreComplex.termEquiv M 1 normalizedEdge).val = raw := by
  rw [ModuleMooreComplex.termEquiv_value]
  exact normalizedEdge_inclusion

example : (ModuleMooreComplex.termEquiv M 0 ((N.d 1 0).hom normalizedEdge)).val =
    ModuleCat.freeMk (R := ℤ) target - ModuleCat.freeMk (R := ℤ) source := by
  rw [ModuleMooreComplex.termEquiv_d_value, ModuleMooreComplex.termEquiv_value,
    normalizedEdge_inclusion]
  exact zeroth_face

example : (show D _⦋0⦌ →₀ ℤ from
    (ModuleMooreComplex.termEquiv M 0 ((N.d 1 0).hom normalizedEdge)).val) target =
    (1 : ℤ) := by
  rw [ModuleMooreComplex.termEquiv_d_value, ModuleMooreComplex.termEquiv_value,
    normalizedEdge_inclusion, zeroth_face]
  have hcoord : ((Finsupp.single target (1 : ℤ) - Finsupp.single source 1) :
      D _⦋0⦌ →₀ ℤ) target = 1 := by
    rw [Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne source_ne_target.symm, sub_zero]
  exact hcoord

example : raw ≠ 0 := by
  intro h
  have hc : ((Finsupp.single edge (1 : ℤ) - Finsupp.single degenerate 1) :
      D _⦋1⦌ →₀ ℤ) edge = 0 := by
    exact congrArg (fun f : D _⦋1⦌ →₀ ℤ => f edge) h
  have hcoord : ((Finsupp.single edge (1 : ℤ) - Finsupp.single degenerate 1) :
      D _⦋1⦌ →₀ ℤ) edge = 1 := by
    rw [Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne edge_ne_degenerate, sub_zero]
  exact one_ne_zero (hcoord.symm.trans hc)

end ModuleMooreIntervalTests
