/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKMemNP

/-!
# Certificates at the lower endpoint `K = 4`

Within a single polynomial certificate bound, a verifier admits a witness for a path with mixed
edge orientations but none for the same path with a repeated undirected edge or for a truncated
input.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK

private abbrev chain : FixedLengthInstance := (5, [(1, 0), (1, 2), (3, 2), (3, 4)], 0, 4, 1)
private abbrev repeated : FixedLengthInstance := (5, (0, 1) :: chain.2.1, 0, 4, 1)

private theorem accepted : fixedLengthDec 4 (bitEncode chain) = true := by
  let p : (Graph (withLength chain 4)).Walk ⟨0, by decide⟩ ⟨4, by decide⟩ := by
    refine .cons (v := ⟨1, by decide⟩) ?_ (.cons (v := ⟨2, by decide⟩) ?_
      (.cons (v := ⟨3, by decide⟩) ?_ (.cons ?_ .nil))) <;>
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp only [fixedLengthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, by decide, by decide, fun _ => p,
    Function.injective_of_subsingleton _, fun _ => ⟨?_, rfl⟩, ?_⟩
  · apply SimpleGraph.Walk.IsPath.mk'
    simp [p]
  · exact fun a b h => (h (Subsingleton.elim a b)).elim

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w, List.length w ≤ p.eval (bitEncode chain).length ∧ V (bitEncode chain, w) = true) ∧
    ∀ x ∈ [bitEncode repeated, [true]], ∀ w, List.length w ≤ p.eval x.length → V (x, w) ≠ true := by
  obtain ⟨p, V, hp, h⟩ := maximumFixedLengthDisjointPathsFixedK_mem_NP 4 le_rfl
  refine ⟨p, V, hp, (h _).mp accepted, ?_⟩
  intro x hx w hw hv
  have hx' := (h x).mpr ⟨w, hw, hv⟩
  have hr : ¬ WellFormed (withLength repeated 4) := by unfold WellFormed; decide
  have ht : bitDecode (α := FixedLengthInstance) [true] = none := rfl
  rw [List.mem_cons, List.mem_singleton] at hx
  rcases hx with rfl | rfl
  · simp [fixedLengthDec, hr] at hx'
  · simp [fixedLengthDec, ht] at hx'

end CSLibExtTest.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKMemNP
