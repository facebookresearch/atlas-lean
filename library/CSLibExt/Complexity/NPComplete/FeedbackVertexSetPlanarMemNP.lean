/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetForestCertificate
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime

/-!
# Feedback vertex set on planar graphs

View each listed edge as a directed arc for the planarity certificate. Forgetting the
orientations recovers the graph used by the forest certificate. The forest verifier
also excludes a repeated edge listed in the opposite direction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode)
open FeedbackVertexSet (FeedbackVertexSetInstance)
open PlanarKernelDegreeBounded (planarDec planar_mem_np)

/-- **FEEDBACK VERTEX SET on planar graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetPlanar_mem_NP :
    feedbackVertexSetPlanarDec ∈ Cslib.Complexity.NP := by
  classical
  apply FeedbackVertexSet.mem_NP_of_graph_restriction planar_mem_np
  intro x
  cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
  | none => simp [feedbackVertexSetPlanarDec, hx]
  | some i =>
    simp only [feedbackVertexSetPlanarDec, hx, decide_eq_true_eq, Option.some.injEq,
      exists_eq_left', planarDec, bitDecode_bitEncode]
    constructor
    · rintro ⟨⟨hw, hp, hk, hn⟩, hf⟩
      refine ⟨hk, hn, hw, hf, ⟨hw.1, ?_⟩, hp⟩
      intro e he
      obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
      exact ⟨hu, hv, hne⟩
    · rintro ⟨hk, hn, hw, hf, -, hp⟩
      exact ⟨⟨hw, hp, hk, hn⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar
