/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SyntenicDistanceMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SyntenicDistance

open MetaMathlibExt BitstringEncoding

example : syntenicDistanceDec ∈ Cslib.Complexity.NP := syntenicDistance_mem_NP

/-- One fission splits the chromosome `{0, 1}` into `{0}` and `{1}`. -/
private abbrev splitCert : Cert := ([([], [], [], [[0, 1]], [], [[0]], [[1]])], [])

private theorem accept_split : accept ([[0, 1]], [[0], [1]], 1) splitCert := by
  refine ⟨⟨by simp, by simp, by decide, by decide⟩, by simp, ?_, by simp, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨rfl, rfl, by simp, by simp, .inr (by simp), by decide, by decide⟩
  · exact ⟨.cons rfl .nil, .cons rfl (.cons rfl .nil)⟩

-- The verifier accepts the encodings of the instance and of the certificate.
example : certCheck (bitEncode (([[0, 1]], [[0], [1]], 1) : SyntenicDistanceInstance))
    (bitEncode splitCert) = true :=
  certCheck_iff.mpr ⟨_, _, bitDecode_bitEncode _, bitDecode_bitEncode _, accept_split⟩

-- With no move allowed, the same certificate is rejected.
example : ¬ accept ([[0, 1]], [[0], [1]], 0) splitCert := fun h => by
  have := h.2.1
  simp at this

-- A lone continuation bit is a truncated certificate encoding.
example : certCheck (bitEncode (([[0]], [[0]], 0) : SyntenicDistanceInstance)) [true] = false := by
  have h : bitDecode (α := Cert) [true] = none := rfl
  simp [certCheck, h]

-- A swap record reorders two chromosomes.
example : SwapOK ([], [], [], [[0]], [[1]], [[1]], [[0]]) := ⟨.cons rfl .nil, .cons rfl .nil⟩

example : after ([], [], [], [[0]], [[1]], [[1]], [[0]]) = [[1], [0]] := rfl

-- A record that replaces one chromosome by one chromosome is not a move record.
example : ¬ MoveOK ([], [], [], [[0]], [], [[0]], []) := fun h => by
  have := h.2.2.2.2.1
  simp at this

-- The chromosomes of a genome form a multiset: listing order does not matter.
example : genome [[0], [1]] = genome [[1], [0]] := by
  simp only [genome, List.map_cons, List.map_nil, Multiset.coe_eq_coe]
  exact List.Perm.swap _ _ _

end MetaMathlibExt.Complexity.NPComplete.SyntenicDistance
