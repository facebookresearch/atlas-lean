/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularHamiltonianCircuitPlanarRegularMemNP
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# Tests for Hamiltonian circuits on planar regular graphs

Both allowed degrees supply polynomially checkable certificates for accepted inputs.
The degree condition and the planar degree-sum bound exclude graphs on too few vertices.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace HamiltonianCircuitPlanarRegularHamiltonianCircuitPlanarRegularMemNP

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular

private def completeInput (n : ℕ) : HamiltonianCycleUndirectedInstance :=
  (n, (List.range n).flatMap fun a => ((List.range n).filter (fun b => a < b)).map
    (fun b => (a, b)))

private theorem rejects_dense {k : ℕ} {i : HamiltonianCycleUndirectedInstance}
    (hn : 3 ≤ i.1) (hd : 6 * i.1 - 12 < i.1 * k) :
    hamiltonianCircuitPlanarRegularDec k (bitEncode i) = false := by
  classical
  rw [← Bool.not_eq_true]
  intro h
  simp only [hamiltonianCircuitPlanarRegularDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  have hs := (h.1.2.1.degree_sum_bounds (Graph i) (by simpa using hn)).1
  have hdeg (v : Fin i.1) : (Graph i).degree v = k := h.1.2.2 v
  have hs' : (∑ v : Fin i.1, (Graph i).degree v) = i.1 * k := by
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
  rw [hs', Fintype.card_fin] at hs
  exact (not_lt_of_ge hs) hd

-- The same verifier accepts every yes-instance and rejects every bounded
-- certificate for the indicated complete graph.
private def verifierExcludes (k n : ℕ) : Prop :=
  ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ x, hamiltonianCircuitPlanarRegularDec k x →
      ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w)) ∧
    ∀ w : List Bool, w.length ≤ q.eval (bitEncode (completeInput n)).length →
      V (bitEncode (completeInput n), w) = false

private theorem verifierExcludes_of_np {k n : ℕ}
    (h : hamiltonianCircuitPlanarRegularDec k ∈ Cslib.Complexity.NP)
    (hn : 3 ≤ n) (hd : 6 * n - 12 < n * k) : verifierExcludes k n := by
  obtain ⟨q, V, hV, spec⟩ := h
  refine ⟨q, V, hV, fun x => (spec x).mp, fun w hw => ?_⟩
  rw [← Bool.not_eq_true]
  intro hv
  have accepted := (spec _).mpr ⟨w, hw, hv⟩
  rw [rejects_dense (i := completeInput n) hn hd] at accepted
  contradiction

example : verifierExcludes 4 5 :=
  verifierExcludes_of_np (hamiltonianCircuitPlanarRegular_mem_NP 4 (Or.inl rfl))
    (by decide) (by decide)

example : verifierExcludes 5 6 :=
  verifierExcludes_of_np (hamiltonianCircuitPlanarRegular_mem_NP 5 (Or.inr rfl))
    (by decide) (by decide)

end HamiltonianCircuitPlanarRegularHamiltonianCircuitPlanarRegularMemNP
end CSLibExtTest.Complexity.NPComplete
