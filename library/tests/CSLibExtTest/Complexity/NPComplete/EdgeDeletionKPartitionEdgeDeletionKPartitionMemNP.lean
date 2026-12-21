/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EdgeDeletionKPartitionEdgeDeletionKPartitionMemNP

/-!
# Certificate tests on a weighted triangle

With two colors the cheapest monochromatic edge costs two. With three colors the
same graph has a proper coloring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition

open MetaMathlibExt.BitstringEncoding

private def triangle (K : ℕ) : EdgeDeletionKPartitionInstance :=
  (4, [(0, 1, 3), (1, 2, 4), (2, 0, 2)], K)

private theorem triangle_valid (K : ℕ) (h : 0 < K) : WellFormed (triangle K) := by
  simp [WellFormed, edges, triangle, h]

private theorem two_colors : edgeDeletionKPartitionDec 2 (bitEncode (triangle 2)) = true := by
  simp only [edgeDeletionKPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨triangle_valid _ (by decide), [0, 1, 0, 0], rfl, by decide, by decide⟩

private theorem too_small : edgeDeletionKPartitionDec 2 (bitEncode (triangle 1)) = false := by
  simp only [edgeDeletionKPartitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, C, -, h, hb⟩
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  simp only [monochromaticWeight, triangle, List.filter_cons, List.filter_nil,
    decide_eq_true_eq] at hb
  split_ifs at hb <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hb <;>
    omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 2)).length ∧
      R (bitEncode (triangle 2), w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 1)).length →
      R (bitEncode (triangle 1), w) = false := by
  obtain ⟨p, R, hp, h⟩ := edgeDeletionKPartition_mem_NP 2 le_rfl
  refine ⟨p, R, hp, (h _).mp two_colors, fun w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  exact Bool.false_ne_true (too_small.symm.trans ((h _).mpr ⟨w, hw, hr⟩))

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode (triangle 1)).length ∧ R (bitEncode (triangle 1), w) := by
  obtain ⟨p, R, hp, h⟩ := edgeDeletionKPartition_mem_NP 3 (by decide)
  refine ⟨p, R, hp, (h _).mp ?_⟩
  simp only [edgeDeletionKPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨triangle_valid _ (by decide), [0, 1, 2, 0], rfl, by decide, by decide⟩

-- No bounded witness can rescue a decoding failure or a malformed graph.
example (k : ℕ) (hk : 2 ≤ k) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      Cslib.Complexity.IsPolyTime R ∧ ∀ x : List Bool,
        (∀ i : EdgeDeletionKPartitionInstance, bitDecode x = some i → ¬ WellFormed i) →
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, h⟩ := edgeDeletionKPartition_mem_NP k hk
  refine ⟨p, R, hp, fun x hx w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  have ha := (h x).mpr ⟨w, hw, hr⟩
  unfold edgeDeletionKPartitionDec at ha
  cases hd : bitDecode (α := EdgeDeletionKPartitionInstance) x with
  | none => simp [hd] at ha
  | some i => simp [hd, hx i hd] at ha

end MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition
