/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorMemNP

/-!
# MINIMUM WIENER CONNECTOR membership tests

The two endpoints of an edge, queried in decreasing order, cost exactly one, not two. An
isolated vertex outside the query invalidates the whole instance even for a singleton query.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumWienerConnector

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector

private def edge : MinimumWienerConnectorInstance := (2, [(0, 1)], [1, 0], 1)

private theorem accepted : minimumWienerConnectorDec (bitEncode edge) = true := by
  classical
  simp only [minimumWienerConnectorDec, bitDecode_bitEncode, decide_eq_true_eq, edge]
  let G := Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]
  have hadj : ∀ u v : Fin 2, u ≠ v → G.Adj u v := by
    simp only [G, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have conn : G.Connected := by
    constructor
    intro u v
    by_cases h : u = v
    · exact h ▸ .refl _
    exact (hadj u v h).reachable
  let S : Finset (Fin 2) := Finset.univ
  let a : S := ⟨0, Finset.mem_univ _⟩
  let b : S := ⟨1, Finset.mem_univ _⟩
  have hab : S.attach = {a, b} := by
    ext v
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hv : v.val = 0 ∨ v.val = 1 := by omega
    exact hv.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have : Nonempty S := ⟨a⟩
  refine ⟨⟨by decide, conn, by decide, by decide, by decide⟩, S, ?_, ⟨fun u v => ?_⟩, ?_⟩
  · simp [S]
  · by_cases h : u = v
    · exact h ▸ .refl _
    exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr
      (hadj _ _ fun he => h (Subtype.ext he)))
  · change wienerIndex G S ≤ 1
    have d : (G.induce (S : Set (Fin 2))).dist a b = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.induce_adj.mpr (hadj _ _ (by decide)))
    have ne : a ≠ b := by decide
    rw [wienerIndex, SimpleGraph.wienerIndex, hab]
    simp [ne, show a < b by decide, show ¬b < a by decide, d]

private def disconnected : MinimumWienerConnectorInstance := (2, [], [0], 1)

private theorem rejected : minimumWienerConnectorDec (bitEncode disconnected) = false := by
  simp only [minimumWienerConnectorDec, bitDecode_bitEncode, decide_eq_false_iff_not, disconnected]
  rintro ⟨hw, -⟩
  have h := hw.2.1 (0 : Fin 2) 1
  obtain ⟨p⟩ := h
  cases p with
  | cons ha _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at ha

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode edge).length ∧ R (bitEncode edge, w) = true) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval (bitEncode disconnected).length ∧
      R (bitEncode disconnected, w) = true := by
  obtain ⟨p, R, hR, spec⟩ := minimumWienerConnector_mem_NP
  exact ⟨p, R, hR, (spec _).mp accepted, fun h => by simpa [rejected] using (spec _).mpr h⟩

end CSLibExtTest.Complexity.NPComplete.MinimumWienerConnector
