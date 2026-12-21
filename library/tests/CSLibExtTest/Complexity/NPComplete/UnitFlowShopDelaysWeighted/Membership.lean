/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted.Membership
import Mathlib.Algebra.BigOperators.Fin

/-!
# `F2|p_ij=1;t_j|Σw_jC_j` membership tests

The verifier that NP membership provides accepts a bounded certificate for the empty instance,
for a single job with delay `1` and weight `1` at bound `3`, for a zero-weight job with delay `5`
at bound `0`, for two jobs without delay at bound `5`, for a weighted two-job instance
`([(0, 1), (2, 3)], 15)` where running the delayed heavier job first is optimal, and for a
non-canonical binary encoding of `([(2, 1)], 4)`. It rejects every bounded certificate when the
bound is too tight (`2` for the single job, `4` for the two unit-weight jobs, `14` for the
weighted two-job instance), on a truncated encoding, and when a job entry inside the list fails
to decode as a pair.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopDelaysWeighted.Membership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode delimit)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted

private theorem accepts_encoding (i : UnitFlowShopDelaysWeightedInstance) :
    unitFlowShopDelaysWeightedDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopDelaysWeightedFeasible i := by
  simp [unitFlowShopDelaysWeightedDec, bitDecode_bitEncode]

private theorem empty_yes :
    unitFlowShopDelaysWeightedDec (bitEncode (([] , 0) : UnitFlowShopDelaysWeightedInstance)) =
      true :=
  (accepts_encoding _).2 ⟨trivial, Fin.elim0, Fin.elim0, by decide, by decide, by decide, by decide⟩

private theorem one_yes :
    unitFlowShopDelaysWeightedDec (bitEncode (([(1, 1)], 3) : UnitFlowShopDelaysWeightedInstance)) =
      true :=
  (accepts_encoding _).2 ⟨trivial, fun _ => 0, fun _ => 2, by decide, by decide, by decide, by decide⟩

private theorem zero_weight_yes :
    unitFlowShopDelaysWeightedDec (bitEncode (([(5, 0)], 0) : UnitFlowShopDelaysWeightedInstance)) =
      true :=
  (accepts_encoding _).2 ⟨trivial, fun _ => 0, fun _ => 6, by decide, by decide, by decide, by decide⟩

private theorem two_yes :
    unitFlowShopDelaysWeightedDec
      (bitEncode (([(0, 1), (0, 1)], 5) : UnitFlowShopDelaysWeightedInstance)) = true :=
  (accepts_encoding _).2
    ⟨trivial, fun j => j.1, fun j => j.1 + 1, by decide, by decide, by decide, by decide⟩

private theorem weighted_yes :
    unitFlowShopDelaysWeightedDec
      (bitEncode (([(0, 1), (2, 3)], 15) : UnitFlowShopDelaysWeightedInstance)) = true :=
  (accepts_encoding _).2
    ⟨trivial, ![1, 0], ![2, 3], by decide, by decide, by decide, by decide⟩

private theorem noncanonical_yes :
    unitFlowShopDelaysWeightedDec
      (delimit (delimit (delimit [false] ++ [true])) ++ [false, false]) = true := by
  have h : bitDecode (α := UnitFlowShopDelaysWeightedInstance)
      (delimit (delimit (delimit [false] ++ [true])) ++ [false, false]) = some ([(2, 1)], 4) := rfl
  simp only [unitFlowShopDelaysWeightedDec, h, decide_eq_true_eq]
  exact ⟨trivial, fun _ => 0, fun _ => 3, by decide, by decide, by decide, by decide⟩

private theorem one_no :
    unitFlowShopDelaysWeightedDec (bitEncode (([(1, 1)], 2) : UnitFlowShopDelaysWeightedInstance)) =
      false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, s₁, s₂, -, -, hd, hK⟩
  have h := hd ⟨0, by decide⟩
  change s₁ _ + 1 + 1 ≤ s₂ _ at h
  change ∑ j : Fin 1, (([(1, 1)] : List (ℕ × ℕ)).get j).2 * (s₂ j + 1) ≤ 2 at hK
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hK
  change 1 * (s₂ ⟨0, by decide⟩ + 1) ≤ 2 at hK
  omega

private theorem two_no :
    unitFlowShopDelaysWeightedDec
      (bitEncode (([(0, 1), (0, 1)], 4) : UnitFlowShopDelaysWeightedInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, s₁, s₂, -, h₂, hd, hK⟩
  have d := h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have o0 := hd ⟨0, by decide⟩
  have o1 := hd ⟨1, by decide⟩
  change s₁ _ + 1 + 0 ≤ s₂ _ at o0 o1
  change ∑ j : Fin 2, (([(0, 1), (0, 1)] : List (ℕ × ℕ)).get j).2 * (s₂ j + 1) ≤ 4 at hK
  rw [Fin.sum_univ_two] at hK
  change 1 * (s₂ ⟨0, by decide⟩ + 1) + 1 * (s₂ ⟨1, by decide⟩ + 1) ≤ 4 at hK
  omega

private theorem weighted_no :
    unitFlowShopDelaysWeightedDec
      (bitEncode (([(0, 1), (2, 3)], 14) : UnitFlowShopDelaysWeightedInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, s₁, s₂, h₁, -, hd, hK⟩
  have d₁ := h₁ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have o0 := hd ⟨0, by decide⟩
  have o1 := hd ⟨1, by decide⟩
  change s₁ _ + 1 + 0 ≤ s₂ _ at o0
  change s₁ _ + 1 + 2 ≤ s₂ _ at o1
  change ∑ j : Fin 2, (([(0, 1), (2, 3)] : List (ℕ × ℕ)).get j).2 * (s₂ j + 1) ≤ 14 at hK
  rw [Fin.sum_univ_two] at hK
  change 1 * (s₂ ⟨0, by decide⟩ + 1) + 3 * (s₂ ⟨1, by decide⟩ + 1) ≤ 14 at hK
  omega

private theorem truncated_no : unitFlowShopDelaysWeightedDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopDelaysWeightedInstance) [true] = none := rfl
  simp [unitFlowShopDelaysWeightedDec, h]

private theorem bad_job_pair_no :
    unitFlowShopDelaysWeightedDec (delimit (delimit [true])) = false := by
  have h : bitDecode (α := UnitFlowShopDelaysWeightedInstance) (delimit (delimit [true])) = none :=
    rfl
  simp [unitFlowShopDelaysWeightedDec, h]

/-- The verifier given by `unitFlowShopDelaysWeighted_mem_NP` accepts a bounded certificate for
every yes-instance above and rejects every bounded certificate for every no-instance above. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x ∈ [bitEncode (([], 0) : UnitFlowShopDelaysWeightedInstance),
        bitEncode (([(1, 1)], 3) : UnitFlowShopDelaysWeightedInstance),
        bitEncode (([(5, 0)], 0) : UnitFlowShopDelaysWeightedInstance),
        bitEncode (([(0, 1), (0, 1)], 5) : UnitFlowShopDelaysWeightedInstance),
        bitEncode (([(0, 1), (2, 3)], 15) : UnitFlowShopDelaysWeightedInstance),
        delimit (delimit (delimit [false] ++ [true])) ++ [false, false]],
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ x ∈ [bitEncode (([(1, 1)], 2) : UnitFlowShopDelaysWeightedInstance),
        bitEncode (([(0, 1), (0, 1)], 4) : UnitFlowShopDelaysWeightedInstance),
        bitEncode (([(0, 1), (2, 3)], 14) : UnitFlowShopDelaysWeightedInstance),
        [true], delimit (delimit [true])],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unitFlowShopDelaysWeighted_mem_NP
  refine ⟨p, R, hR, fun x hx => ?_, fun x hx w hw => ?_⟩
  · have hyes : unitFlowShopDelaysWeightedDec x = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [empty_yes, one_yes, zero_weight_yes, two_yes, weighted_yes, noncanonical_yes]
    exact (h x).mp hyes
  · have hno : unitFlowShopDelaysWeightedDec x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [one_no, two_no, weighted_no, truncated_no, bad_job_pair_no]
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hno] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopDelaysWeighted.Membership
