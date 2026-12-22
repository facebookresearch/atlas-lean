/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueMemNP

/-!
# MAXIMUM EDGE BICLIQUE NP membership tests

The tests cover a `K_{2, 2}` yes-instance inside a larger bipartite graph, a no-instance (a
perfect matching on two plus two vertices with bound `2`), degenerate inputs (empty sides, empty
edge set, zero bound), malformed instances (duplicate edges, out-of-range endpoints), an
undecodable bit string, noncanonical binary encodings of a yes-instance and a duplicate-edge
malformed instance, and witness extraction from `maximumEdgeBiclique_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumEdgeBicliqueMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique

/-- A `3 × 2` bipartite graph containing a `K_{2, 2}` on `{0, 2} × {0, 1}` with bound `4`. -/
private def k22InBipartite : MaximumEdgeBicliqueInstance :=
  (3, 2, [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)], 4)

private theorem k22InBipartite_accepted :
    maximumEdgeBicliqueDec (bitEncode k22InBipartite) = true := by
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed k22InBipartite; decide,
    ({0, 2} : Finset (Fin 3)), ({0, 1} : Finset (Fin 2)), by decide, by decide⟩

/-- A perfect matching on two plus two vertices with bound `2` has no biclique of two edges. -/
private def matching2 : MaximumEdgeBicliqueInstance :=
  (2, 2, [(0, 0), (1, 1)], 2)

private theorem matching2_rejected :
    maximumEdgeBicliqueDec (bitEncode matching2) = false := by
  classical
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, A, B, hAB, hK⟩
  have hlt : ∀ (A B : Finset (Fin 2)),
      (∀ a ∈ A, ∀ b ∈ B, ((a : ℕ), (b : ℕ)) ∈ [(0, 0), (1, 1)]) → A.card * B.card < 2 := by
    decide
  exact absurd hK (Nat.not_le.mpr (hlt A B hAB))

/-- Empty side `p = 0` with `K = 1` is rejected. -/
example : maximumEdgeBicliqueDec
    (bitEncode ((0, 2, [], 1) : MaximumEdgeBicliqueInstance)) = false := by
  classical
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, A, B, -, hK⟩
  dsimp only at hK
  have : A.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty A)
  rw [this, zero_mul] at hK
  omega

/-- Empty edge list with positive sides and `K = 1` is rejected. -/
example : maximumEdgeBicliqueDec
    (bitEncode ((2, 2, [], 1) : MaximumEdgeBicliqueInstance)) = false := by
  classical
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, A, B, hAB, hK⟩
  dsimp only at hAB hK
  have hA : A.Nonempty := Finset.card_pos.mp (by
    by_contra h; have h0 : A.card = 0 := by omega
    rw [h0, zero_mul] at hK; omega)
  have hB : B.Nonempty := Finset.card_pos.mp (by
    by_contra h; have h0 : B.card = 0 := by omega
    rw [h0, mul_zero] at hK; omega)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact List.not_mem_nil (hAB a ha b hb)

/-- Bound `K = 0` makes the instance malformed. -/
example : maximumEdgeBicliqueDec
    (bitEncode ((1, 1, [(0, 0)], 0) : MaximumEdgeBicliqueInstance)) = false := by
  classical
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed; decide)

/-- Duplicate edges make the instance malformed. -/
example : maximumEdgeBicliqueDec
    (bitEncode ((1, 1, [(0, 0), (0, 0)], 1) : MaximumEdgeBicliqueInstance)) = false := by
  classical
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed; decide)

/-- An edge out of range makes the instance malformed. -/
example : maximumEdgeBicliqueDec
    (bitEncode ((1, 1, [(0, 0), (1, 0)], 1) : MaximumEdgeBicliqueInstance)) = false := by
  classical
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed; decide)

/-- A truncated bit string fails decoding and is rejected. -/
example : maximumEdgeBicliqueDec [true] = false := by
  have hd : bitDecode (α := MaximumEdgeBicliqueInstance) [true] = none := rfl
  simp [maximumEdgeBicliqueDec, hd]

/-- A noncanonical binary encoding of `(2, 2, [(0, 0), (0, 1)], 2)` (using `[false]` for `2`,
instead of `[false, true]`) decodes to the same yes-instance and is accepted by the NP verifier. -/
private def noncanonYes : List Bool :=
  delimit [false] ++ delimit [false] ++
    delimit (bitEncode ([(0, 0), (0, 1)] : List (ℕ × ℕ))) ++ [false]

private theorem noncanonYes_decode :
    bitDecode (α := MaximumEdgeBicliqueInstance) noncanonYes =
      some (2, 2, [(0, 0), (0, 1)], 2) := by
  decide

private theorem noncanonYes_accepted : maximumEdgeBicliqueDec noncanonYes = true := by
  simp only [maximumEdgeBicliqueDec, noncanonYes_decode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, ({0} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2)),
    by decide, by decide⟩

/-- A noncanonical binary encoding whose edge list contains `(2, 0)` twice under distinct raw
payloads (`[false]` and `[false, true]`) is malformed and rejected. -/
private def noncanonDup : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit (bitEncode (1 : ℕ)) ++
    delimit (delimit (delimit [false] ++ []) ++ delimit (delimit [false, true] ++ [])) ++
    bitEncode (1 : ℕ)

private theorem noncanonDup_decode :
    bitDecode (α := MaximumEdgeBicliqueInstance) noncanonDup =
      some (3, 1, [(2, 0), (2, 0)], 1) := by
  decide

private theorem noncanonDup_rejected : maximumEdgeBicliqueDec noncanonDup = false := by
  classical
  simp only [maximumEdgeBicliqueDec, noncanonDup_decode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed; decide)

/-- The NP membership theorem produces a polynomial-time verifier accepting `k22InBipartite` and
`noncanonYes` with short certificates and rejecting `matching2` and `noncanonDup` on every bounded
certificate. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode k22InBipartite).length ∧
      R (bitEncode k22InBipartite, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanonYes.length ∧ R (noncanonYes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode matching2).length →
      R (bitEncode matching2, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval noncanonDup.length →
      R (noncanonDup, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumEdgeBiclique_mem_NP
  refine ⟨p, R, hR, (h _).mp k22InBipartite_accepted, (h _).mp noncanonYes_accepted,
    fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode matching2, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [matching2_rejected] at ha
      contradiction
  · cases hr : R (noncanonDup, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [noncanonDup_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.MaximumEdgeBicliqueMemNP
