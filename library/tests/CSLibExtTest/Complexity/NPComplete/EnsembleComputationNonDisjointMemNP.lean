/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EnsembleComputationNonDisjointMemNP

/-!
# ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3: NP membership tests

The tests decide three instances: the members `{2}` and `{0, 2}` within two operations, written
canonically and with the payload `[false]` for the entry `2`, and the members `{0}` and `{1}`
within one operation, which is impossible. From NP membership they obtain a verifier that accepts
a short certificate for both encodings of the first instance and accepts only long certificates
for the second; the use of the verifier follows the tests
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.EnsembleComputationNonDisjointMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EnsembleComputationNonDisjoint
open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
  (EnsembleComputationInstance operandValue toSubset)

-- The members `{2}` and `{0, 2}` of subsets of `{0, 1, 2}`, with at most two operations.
private def twoMembers : EnsembleComputationInstance := (3, [[2], [0, 2]], 2)

-- `z₀ = {2} ∪ {2}` uses overlapping operands, and `z₁ = {0} ∪ z₀`.
private theorem twoMembers_feasible : EnsembleComputationNonDisjointFeasible twoMembers := by
  unfold twoMembers
  refine ⟨2, le_rfl, fun t => if t = 0 then {2} else {0, 2},
    fun t => if t = 0 then .inl 2 else .inl 0, fun t => if t = 0 then .inl 2 else .inr 0,
    by decide, by decide, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private theorem twoMembers_accepted :
    ensembleComputationNonDisjointDec (bitEncode twoMembers) = true := by
  have hw : WellFormed twoMembers := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.EnsembleComputation.WellFormed twoMembers
    decide
  simp [ensembleComputationNonDisjointDec, bitDecode_bitEncode, hw, twoMembers_feasible]

-- The same instance with the entry `2` of the member `{2}` written as the payload `[false]`
-- instead of the canonical `[false, true]`.
private def twoMembersRaw : List Bool :=
  delimit [true, true] ++
    delimit (delimit (delimit [false]) ++ delimit (delimit [] ++ delimit [false, true])) ++
    [false, true]

example : twoMembersRaw ≠ bitEncode twoMembers := by decide

private theorem twoMembersRaw_accepted :
    ensembleComputationNonDisjointDec twoMembersRaw = true := by
  have hd : bitDecode (α := EnsembleComputationInstance) twoMembersRaw = some twoMembers := rfl
  rw [← twoMembers_accepted]
  simp [ensembleComputationNonDisjointDec, hd, bitDecode_bitEncode]

-- The members `{0}` and `{1}` are two different results, so one operation is not enough.
private def twoSingletons : EnsembleComputationInstance := (2, [[0], [1]], 1)

private theorem twoSingletons_rejected :
    ensembleComputationNonDisjointDec (bitEncode twoSingletons) = false := by
  have hf : ¬ EnsembleComputationNonDisjointFeasible twoSingletons := by
    rintro ⟨j, hj, z, -, -, -, -, -, hc⟩
    obtain ⟨t₀, h₀⟩ := hc [0] (by simp [twoSingletons])
    obtain ⟨t₁, h₁⟩ := hc [1] (by simp [twoSingletons])
    have hj1 : j ≤ 1 := hj
    have ht : t₀ = t₁ := Fin.ext (by omega)
    rw [ht, h₁] at h₀
    exact absurd h₀ (by decide)
  simp [ensembleComputationNonDisjointDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoMembers).length ∧
      R (bitEncode twoMembers, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval twoMembersRaw.length ∧ R (twoMembersRaw, w) = true) ∧
    ∀ w : List Bool, R (bitEncode twoSingletons, w) = true →
      p.eval (bitEncode twoSingletons).length < w.length := by
  obtain ⟨p, R, hR, h⟩ := ensembleComputationNonDisjoint_mem_NP
  refine ⟨p, R, hR, (h _).mp twoMembers_accepted, (h _).mp twoMembersRaw_accepted,
    fun w hw => ?_⟩
  by_contra hle
  have ha := (h _).mpr ⟨w, not_lt.mp hle, hw⟩
  rw [twoSingletons_rejected] at ha
  exact Bool.false_ne_true ha

end CSLibExtTest.Complexity.NPComplete.EnsembleComputationNonDisjointMemNP
