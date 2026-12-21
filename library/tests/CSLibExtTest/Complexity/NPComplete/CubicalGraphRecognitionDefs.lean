/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CubicalGraphRecognitionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open _root_.SimpleGraph (hypercubeGraph hypercubeGraph_adj)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CubicalGraphRecognitionInstance) :
    cubicalGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ CubicalGraphRecognitionFeasible i := by
  simp [cubicalGraphRecognitionDec, bitDecode_bitEncode]

/-- The two corners of the one-dimensional cube. -/
private def corner : Fin 2 → Fin 1 → Bool := fun v _ => v = 1

/-- The single edge is the one-dimensional cube. -/
private theorem edge_feasible : CubicalGraphRecognitionFeasible (2, [(0, 1)]) := by
  have hinj : Function.Injective corner := by decide
  refine ⟨1, ⟨⟨corner, fun {a b} h => ?_⟩, hinj⟩⟩
  rw [hypercubeGraph_adj]
  refine ⟨0, ?_, fun j _ => Subsingleton.elim j 0⟩
  fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, corner]

/-- The decision problem accepts the single edge. -/
example :
    cubicalGraphRecognitionDec (bitEncode ((2, [(0, 1)]) : CubicalGraphRecognitionInstance)) =
      true := by
  have hw : WellFormed ((2, [(0, 1)]) : CubicalGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [cubicalGraphRecognitionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- No three cube vertices are pairwise adjacent: if `y` and `z` each differ from `x` in one
coordinate, they are equal (the same coordinate) or differ in two coordinates. -/
private theorem no_cube_triangle {d : ℕ} {x y z : Fin d → Bool}
    (hxy : (hypercubeGraph d).Adj x y) (hxz : (hypercubeGraph d).Adj x z)
    (hyz : (hypercubeGraph d).Adj y z) : y = z := by
  rw [hypercubeGraph_adj] at hxy hxz hyz
  obtain ⟨i, hi, hiu⟩ := hxy
  obtain ⟨j, hj, hju⟩ := hxz
  have ey : ∀ k, k ≠ i → x k = y k := fun k hk => by_contra fun h => hk (hiu k h)
  have ez : ∀ k, k ≠ j → x k = z k := fun k hk => by_contra fun h => hk (hju k h)
  by_cases hij : i = j
  · subst hij
    funext k
    by_cases hk : k = i
    · subst hk
      revert hi hj
      cases x k <;> cases y k <;> cases z k <;> simp
    · exact (ey k hk).symm.trans (ez k hk)
  · obtain ⟨l, -, hlu⟩ := hyz
    have hyi : y i ≠ z i := by rw [← ez i hij]; exact Ne.symm hi
    have hyj : y j ≠ z j := by rw [← ey j (Ne.symm hij)]; exact hj
    exact absurd ((hlu i hyi).trans (hlu j hyj).symm) hij

/-- The triangle is not cubical: a cube contains no triangle. -/
private theorem triangle_infeasible :
    ¬ CubicalGraphRecognitionFeasible (3, [(0, 1), (1, 2), (2, 0)]) := by
  rintro ⟨d, ⟨f⟩⟩
  have adj : ∀ a b : Fin 3, a ≠ b → (Graph (3, [(0, 1), (1, 2), (2, 0)])).Adj a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h := no_cube_triangle (f.toHom.map_adj (adj 0 1 (by decide)))
    (f.toHom.map_adj (adj 0 2 (by decide))) (f.toHom.map_adj (adj 1 2 (by decide)))
  exact absurd (f.injective h) (by decide)

/-- It rejects the well-formed triangle. -/
example : WellFormed ((3, [(0, 1), (1, 2), (2, 0)]) : CubicalGraphRecognitionInstance) ∧
    cubicalGraphRecognitionDec
      (bitEncode ((3, [(0, 1), (1, 2), (2, 0)]) : CubicalGraphRecognitionInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [cubicalGraphRecognitionDec, bitDecode_bitEncode, triangle_infeasible]⟩

/-- Malformed but feasible: the edge listed twice is still the one-dimensional cube; the
decision problem rejects it only through `WellFormed`. -/
example : CubicalGraphRecognitionFeasible (2, [(0, 1), (0, 1)]) ∧ cubicalGraphRecognitionDec
    (bitEncode ((2, [(0, 1), (0, 1)]) : CubicalGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (0, 1)]) : CubicalGraphRecognitionInstance) := by
    unfold WellFormed; decide
  have hg : Graph (2, [(0, 1), (0, 1)]) = Graph (2, [(0, 1)]) := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨?_, by simp [cubicalGraphRecognitionDec, bitDecode_bitEncode, hw]⟩
  unfold CubicalGraphRecognitionFeasible
  rw [hg]
  exact edge_feasible

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cubicalGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := CubicalGraphRecognitionInstance) [true] = none := rfl
  simp [cubicalGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition
