/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace MathlibExt.GroupTheory.QuaternionPresentationWanted

/-- **Presentation of the quaternion group.** In Hamilton's quaternions over `ℝ`, let
`i = (0, 1, 0, 0)`, `j = (0, 0, 1, 0)` and `k = (0, 0, 0, 1)`. The eight elements
`{±1, ±i, ±j, ±k}`, represented as a subgroup of quaternion units, are isomorphic to
`⟨a, b | a⁴ = 1, b² = a², b⁻¹ab = a⁻¹⟩` by an isomorphism sending `a` to `i` and `b` to `j`.
Each relation `w = w'` is encoded by the relator `w * (w')⁻¹`.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01 (November 6, 2025), Chapter 7, Example 7.56 (p. 119), with Chapter 1,
Example 1.18 (p. 14). -/
public theorem_wanted exists_mulEquiv_quaternion_of_relations :
    let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let k : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let rels : Set (FreeGroup (Fin 2)) :=
      {a ^ 4, b ^ 2 * (a ^ 2)⁻¹, (b⁻¹ * a * b) * (a⁻¹)⁻¹}
    ∃ Q₈ : Subgroup (Quaternion ℝ)ˣ,
      (∀ u : (Quaternion ℝ)ˣ,
        u ∈ Q₈ ↔ (u : Quaternion ℝ) ∈ ({1, -1, i, -i, j, -j, k, -k} : Set (Quaternion ℝ))) ∧
      ∃ e : PresentedGroup rels ≃* Q₈,
        ((e (PresentedGroup.of (0 : Fin 2)) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = i ∧
        ((e (PresentedGroup.of (1 : Fin 2)) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = j

end MathlibExt.GroupTheory.QuaternionPresentationWanted
