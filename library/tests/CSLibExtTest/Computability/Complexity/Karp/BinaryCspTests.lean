/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect
public meta import CSLibExt.Computability.Complexity.Karp.BinaryCsp

/-! Tests for the 3-COLOR to BINARY CONSTRAINT SATISFACTION reduction. -/

namespace Cslib.Complexity.Karp.BinaryCspTests

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BinaryCsp

-- The CSP of a triangle: three variables over `[0, 1, 2]`, one inequality constraint per edge.
#guard cspOfGraph 3 [(0, 1), (1, 2), (2, 0)] =
  ([[0, 1, 2], [0, 1, 2], [0, 1, 2]], [(0, 1, cspNe), (1, 2, cspNe), (2, 0, cspNe)])

-- A loop gets the equality relation; its endpoint is still range-checked by `WellFormed`.
#guard cspOfGraph 2 [(1, 1)] = ([[0, 1, 2], [0, 1, 2]], [(1, 1, cspEq)])

-- Decodable input goes to the canonical encoding of its CSP; undecodable input to `noCsp`.
#guard reduceCsp (encodeE 3 [(0, 1), (1, 2), (2, 0)]) =
  bitEncode (cspOfGraph 3 [(0, 1), (1, 2), (2, 0)])
#guard reduceCsp [true] = bitEncode noCsp
#guard reduceCsp [] = bitEncode noCsp

-- The size bound on a dense and a looped instance.
#guard (reduceCsp (encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])).length ≤
  57 * (encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).length + 3
#guard (reduceCsp (encodeE 1 [(0, 0)])).length ≤ 57 * (encodeE 1 [(0, 0)]).length + 3

/-- The triangle is a yes-instance: the reduction's image is accepted. -/
example : binaryCspDec (reduceCsp (encodeE 3 [(0, 1), (1, 2), (2, 0)])) = true := by
  simp only [reduceCsp, decodeE_encodeE]
  refine (binaryCspDec_bitEncode_eq_true_iff _).2
    ⟨(wellFormed_cspOfGraph_iff _ _).2 (by decide), [0, 1, 2], rfl, ?_, ?_⟩
  · intro d hd
    have hd' : d < 3 := by simpa [cspOfGraph] using hd
    obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    all_goals decide
  · intro c hc
    simp only [cspOfGraph, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

/-- A loop forbids nothing: one vertex with a loop is a yes-instance of both problems. -/
example : col3Dec (encodeE 1 [(0, 0)]) = true ∧
    binaryCspDec (reduceCsp (encodeE 1 [(0, 0)])) = true := by
  have h : col3Dec (encodeE 1 [(0, 0)]) = true := by
    simp only [col3Dec, decide_eq_true_eq]
    refine ⟨1, [(0, 0)], rfl, by decide, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩⟩
    intro u v huv
    simp only [edgeGraph, SimpleGraph.fromRel_adj] at huv
    exact absurd (Subsingleton.elim u v) huv.1
  exact ⟨h, (col3Dec_eq_binaryCspDec_reduceCsp _) ▸ h⟩

/-- An edge with an endpoint outside the vertex set is a no-instance. -/
example : binaryCspDec (reduceCsp (encodeE 2 [(0, 2)])) = false := by
  simp only [reduceCsp, decodeE_encodeE]
  cases h : binaryCspDec (bitEncode (cspOfGraph 2 [(0, 2)]))
  · rfl
  · have := ((wellFormed_cspOfGraph_iff _ _).1 ((binaryCspDec_bitEncode_eq_true_iff _).1 h).1)
    exact absurd (this (0, 2) (by simp)) (by decide)

/-- K4 is not 3-colorable, so its image is rejected. -/
example : binaryCspDec (reduceCsp (encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) =
    false := by
  simp only [reduceCsp, decodeE_encodeE]
  cases h : binaryCspDec (bitEncode (cspOfGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]))
  · rfl
  · obtain ⟨hw, hf⟩ := (binaryCspDec_bitEncode_eq_true_iff _).1 h
    obtain ⟨C⟩ := (binaryCspFeasible_cspOfGraph_iff ((wellFormed_cspOfGraph_iff _ _).1 hw)).1 hf
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt C (by simp)
    have key : ∀ a b : Fin 4, a ≠ b → (((a : ℕ), (b : ℕ)) ∈
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] ∨ ((b : ℕ), (a : ℕ)) ∈
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by decide
    exact absurd he (C.valid (by
      simp only [edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨hab, key a b hab⟩))

/-- Undecodable input is a no-instance of BINARY CONSTRAINT SATISFACTION. -/
example : binaryCspDec (reduceCsp [true]) = false := by
  rw [← col3Dec_eq_binaryCspDec_reduceCsp]
  simp only [col3Dec, decide_eq_false_iff_not]
  rintro ⟨n, es, h, -⟩
  have := decodeE_encodeE n es
  rw [h, show decodeE [true] = none by decide] at this
  cases this

end Cslib.Complexity.Karp.BinaryCspTests
