/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThicknessDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on graphs of bounded thickness

The reduction to 2-connected cubic planar bipartite graphs (Akiyama, Nishizeki and Saito) is
reused with its encoding unchanged. Each of its outputs is either the instance `(0, [])`,
rejected by both problems, or a well-formed instance with a planar graph. A planar graph has
thickness at most `1 ≤ k` (one layer holds every edge), so on such an instance the two problems
ask the same question.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness

open MetaMathlibExt.BitstringEncoding

/-- **SAT reduces to HAMILTONIAN CIRCUIT on graphs of thickness at most `k` for every fixed `k ≥
1`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37], comment; Garey, Johnson
and Tarjan (1976); Johnson (1985), Table 1. -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitThickness (k : ℕ) (_hk : 1 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (hamiltonianCircuitThicknessDec k) := by
  apply HamiltonianCircuitCubicPlanarBipartiteBiconnected.satDec_polyManyOneRed_of_agree
  · intro i hw _ hpl _
    have ht : WellFormed k i := ⟨hw, GraphThickness.GraphThicknessFeasible.of_isPlanar _hk hpl⟩
    simp only [hamiltonianCircuitThicknessDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact and_iff_right ht
  · simp [hamiltonianCircuitThicknessDec, bitDecode_bitEncode,
      HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness
