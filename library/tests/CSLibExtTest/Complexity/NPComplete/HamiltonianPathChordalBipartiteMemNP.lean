/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartiteMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for HAMILTONIAN PATH on chordal bipartite graphs belongs to NP

Tests in this file:
- Public NP membership theorem `hamiltonianPathChordalBipartite_mem_NP`.
- Existence of a polynomially bounded witness for the accepted single-vertex instance `(1, [])`
  and non-existence for the rejected undecodable bitstring `[true]`, extracted from the NP
  membership witness.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathChordalBipartiteMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite
  (hamiltonianPathChordalBipartiteDec hamiltonianPathChordalBipartite_mem_NP)

/-- Public NP membership theorem. -/
example : hamiltonianPathChordalBipartiteDec ∈ Cslib.Complexity.NP :=
  hamiltonianPathChordalBipartite_mem_NP

/-- Witness behavior on an accepted degenerate instance and a rejected undecodable input. -/
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)).length ∧
      V (bitEncode ((1, []) : HamiltonianPathUndirectedInstance), w) = true) ∧
    (∀ w, w.length ≤ p.eval ([true] : List Bool).length → V ([true], w) = false) := by
  obtain ⟨p, V, hpoly, hspec⟩ := hamiltonianPathChordalBipartite_mem_NP
  refine ⟨p, V, hpoly, ?_, ?_⟩
  · rw [← hspec]
    have hwf : HamiltonianPathChordalBipartite.WellFormed
        ((1, []) : HamiltonianPathUndirectedInstance) :=
      ⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
        ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => by
          simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩,
        fun k hk ⟨f⟩ => by
          have := Fintype.card_le_of_injective f f.injective
          simp at this
          omega⟩
    have hfeas : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (1, []) :=
      ⟨[0], by decide, by decide, fun v => by fin_cases v; decide, fun j hj => by simp at hj⟩
    simp [hamiltonianPathChordalBipartiteDec, bitDecode_bitEncode, hwf, hfeas]
  · intro w hw
    by_contra htrue
    have hv : V ([true], w) = true := by cases hV : V ([true], w) <;> simp_all
    have hdec : hamiltonianPathChordalBipartiteDec [true] = true := (hspec [true]).mpr ⟨w, hw, hv⟩
    have hnone : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
    simp [hamiltonianPathChordalBipartiteDec, hnone] at hdec

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathChordalBipartiteMemNP
