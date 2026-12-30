/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeManiaMemNP
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.NPComplete.PipeMania.Circuit
import CSLibExt.Complexity.NPComplete.PipeMania.Encode
import CSLibExt.Complexity.NPComplete.PipeMania.Projection
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PIPE MANIA is NP-complete

The input specifies a rectangular obstacle grid, a source and its outlet, and the required
number of traversals in binary. The route lists the tiles after the source. It may stop at a
second visit to a cross. Failed decoding and malformed instances are rejected.

For hardness, reduce EXACT COVER BY 3-SETS to a circuit of four-port switches and lay out
its wires on the grid. The target forces straight passages at the wire intersections and
charges 24 steps for each selected switch. A single circuit must reach every element, so the
budget of `q` switches for `3q` elements enforces exact coverage.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

private theorem from_exact_cover : Cslib.Complexity.PolyManyOneRed
    ExactCoverBy3Sets.exactCoverBy3SetsDec pipeManiaDec := by
  apply Layout.reduction_of_circuit
  intro q c hp hq hw hc
  have hn := hp.trans_le hq
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨s, hs⟩ := Layout.lifts_of_route hn hq h
    have hu := hs.single hq h
    exact ⟨s, hu.card_eq hw hc (hs.card_le hn h), hu⟩
  · rintro ⟨s, he, hs⟩
    exact Layout.feasible_of_single hn hs he

/-- **PIPE MANIA is NP-complete.** Source: Viglietta (2014), Section 3.7. -/
public theorem pipeMania_npComplete :
    pipeManiaDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pipeManiaDec := by
  refine ⟨pipeMania_mem_NP, fun L hL => ?_⟩
  have h := Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL
  exact (h.trans ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets).trans from_exact_cover

end MetaMathlibExt.Complexity.NPComplete.PipeMania
