/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinFeaturesVertexCoverDecPolyManyOneRedMinFeatures
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.FinCases

/-!
# Tests for `vertexCoverDec_polyManyOneRed_minFeatures`

The reduction is applied to the triangle on three vertices: it has a vertex cover of two
vertices but none of one vertex, so the reduced MIN-FEATURES instance is a yes-instance for
`k = 2` and a no-instance for `k = 1`. An undecodable bit string is mapped to a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinFeaturesVertexCoverDecPolyManyOneRedMinFeatures

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.MinFeatures

/-- The triangle on three vertices, with `k = 2`. -/
def triangle2 : List Bool := encodeKG 2 3 [true, true, true]

/-- The triangle on three vertices, with `k = 1`. -/
def triangle1 : List Bool := encodeKG 1 3 [true, true, true]

theorem triangle_adj (a b : Fin 3) (h : a ≠ b) : (toGraph 3 [true, true, true]).Adj a b := by
  refine ⟨h, ?_⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide

theorem vc_triangle2 : vertexCoverDec triangle2 = true := by
  rw [triangle2, vertexCoverDec, kgDec_encodeKG_eq_true]
  refine ⟨by decide, {0, 1}, by decide, ?_⟩
  intro v w hvw
  have hne := hvw.ne
  fin_cases v <;> fin_cases w <;> simp_all

theorem vc_triangle1 : vertexCoverDec triangle1 = false := by
  rw [Bool.eq_false_iff, ne_eq, triangle1, vertexCoverDec, kgDec_encodeKG_eq_true]
  rintro ⟨-, S, hS, hcov⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hS
  fin_cases v
  · have := hcov (triangle_adj 1 2 (by decide))
    simp at this
  · have := hcov (triangle_adj 0 2 (by decide))
    simp at this
  · have := hcov (triangle_adj 0 1 (by decide))
    simp at this

theorem vc_nil : vertexCoverDec [] = false := by
  simp [vertexCoverDec, kgDec, encodeKG]

/-- The reduction maps the triangle with `k = 2` to a MIN-FEATURES yes-instance, the triangle
with `k = 1` to a no-instance, and the empty bit string to a no-instance. -/
theorem reduction_on_examples :
    ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
      minFeaturesDec (reduce triangle2) = true ∧
      minFeaturesDec (reduce triangle1) = false ∧
      minFeaturesDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ := vertexCoverDec_polyManyOneRed_minFeatures
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect, vc_triangle2]
  · rw [← hcorrect, vc_triangle1]
  · rw [← hcorrect, vc_nil]

/-- MIN-FEATURES is at least as hard as VERTEX COVER: any problem reducing to VERTEX COVER
reduces to MIN-FEATURES. -/
theorem reduces_through {L : DecisionProblem} (reduce : List Bool → List Bool)
    (hpoly : IsPolyTime reduce) (h : ∀ x, L x = vertexCoverDec (reduce x)) :
    ∃ g : List Bool → List Bool, IsPolyTime g ∧ ∀ x, L x = minFeaturesDec (g x) := by
  obtain ⟨r, hr, hc⟩ := vertexCoverDec_polyManyOneRed_minFeatures
  exact ⟨fun x => r (reduce x), MetaMathlibExt.ComplexityTheory.IsPolyTime.comp hpoly hr, fun x => by rw [h, hc]⟩

end CSLibExtTest.Complexity.NPComplete.MinFeaturesVertexCoverDecPolyManyOneRedMinFeatures
