/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanarHamiltonianPathFourRegularPlanarMemNP

namespace CSLibExtTest.Complexity.NPComplete
namespace HamiltonianPathFourRegularPlanarHamiltonianPathFourRegularPlanarMemNP

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar

open MetaMathlibExt BitstringEncoding Complexity.NPComplete

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    ∀ i : HamiltonianPathUndirected.HamiltonianPathUndirectedInstance,
      (WellFormed i ∧ HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i ↔
        ∃ w, List.length w ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) = true) := by
  obtain ⟨p, R, hp, h⟩ := hamiltonianPathFourRegularPlanar_mem_NP
  refine ⟨p, R, hp, fun i => ?_⟩
  simpa only [hamiltonianPathFourRegularPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
    using h (bitEncode i)

private def triangle : HamiltonianPathUndirected.HamiltonianPathUndirectedInstance :=
  (3, [(0, 1), (1, 2), (2, 0)])

-- A triangle has a Hamiltonian path, but no certificate may pass the degree check.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ x, hamiltonianPathFourRegularPlanarDec x = true ↔
      ∃ w, List.length w ≤ p.eval x.length ∧ R (x, w) = true) ∧
    ∀ w, List.length w ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false := by
  classical
  obtain ⟨p, R, hp, h⟩ := hamiltonianPathFourRegularPlanar_mem_NP
  refine ⟨p, R, hp, h, ?_⟩
  intro w bound
  apply Bool.eq_false_iff.mpr
  intro ok
  have yes := (h (bitEncode triangle)).mpr ⟨w, bound, ok⟩
  simp only [hamiltonianPathFourRegularPlanarDec, bitDecode_bitEncode, decide_eq_true_eq] at yes
  let v : Fin triangle.1 := ⟨0, by decide⟩
  have four := yes.1.2.2 v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at four
  have small := Finset.card_le_univ ((HamiltonianPathUndirected.Graph triangle).neighborFinset v)
  rw [Fintype.card_fin] at small
  have : triangle.1 = 3 := rfl
  omega

end HamiltonianPathFourRegularPlanarHamiltonianPathFourRegularPlanarMemNP
end CSLibExtTest.Complexity.NPComplete
