/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MatchingCutMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.PairedCertificates

/-!
# MATCHING CUT on planar graphs belongs to NP

Pair a matching cut certificate with a drawing of the vertices incident to edges.
The arc list used for the drawing has the same underlying graph as the edge list.
Only the matching cut check needs to exclude an edge listed in both directions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut

open BitstringEncoding MatchingCut PlanarKernelDegreeBounded

/-- **MATCHING CUT on planar graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem planarMatchingCut_mem_NP :
    planarMatchingCutDec ∈ Cslib.Complexity.NP := by
  have h : planarMatchingCutDec = fun x => matchingCutDec x && planarDec x := by
    funext x
    cases hx : bitDecode (α := MatchingCutInstance) x with
    | none => simp [planarMatchingCutDec, matchingCutDec, planarDec, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [planarMatchingCutDec, matchingCutDec, planarDec, hx, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hw, hp⟩, hf⟩
        refine ⟨⟨hw, hf⟩, ⟨hw.1, ?_⟩, hp⟩
        intro e he
        obtain ⟨hu, hv, hn, -⟩ := hw.2 e he
        exact ⟨hu, hv, hn⟩
      · rintro ⟨⟨hw, hf⟩, -, hp⟩
        exact ⟨⟨hw, hp⟩, hf⟩
  rw [h]
  exact Cslib.Complexity.and_mem_NP matchingCut_mem_NP planar_mem_np

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut
