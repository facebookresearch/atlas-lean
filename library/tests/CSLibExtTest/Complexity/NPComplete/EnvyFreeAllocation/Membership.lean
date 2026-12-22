/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership

/-!
# ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS membership tests

The verifier that NP membership provides accepts a bounded certificate for two players who value
two goods `(1, 2)` and `(2, 1)`: each gets the good it values more. It rejects every bounded
certificate when one good is valued `1` by both players, when a row has the wrong number of
utilities, and on a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.EnvyFreeAllocation.Membership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

private theorem accepts_encoding (i : EnvyFreeAllocationInstance) :
    envyFreeAllocationDec (bitEncode i) = true ↔
      WellFormed i ∧ EnvyFreeAllocationFeasible i := by
  simp [envyFreeAllocationDec, bitDecode_bitEncode]

/-- Two goods valued `(1, 2)` by player `0` and `(2, 1)` by player `1`: giving good `1` to player
`0` and good `0` to player `1` is envy-free. -/
private theorem swap_goods : envyFreeAllocationDec (bitEncode
    ((2, [[1, 2], [2, 1]]) : EnvyFreeAllocationInstance)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, ![1, 0], by decide⟩

/-- One good valued `1` by both players: whoever gets it is envied by the other. -/
private theorem one_good : envyFreeAllocationDec (bitEncode
    ((1, [[1], [1]]) : EnvyFreeAllocationInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, A, hA⟩
  have key : ∀ A : Fin 1 → Fin 2, ¬ ∀ p q : Fin 2,
      bundleUtility ((1, [[1], [1]]) : EnvyFreeAllocationInstance) A p q ≤
        bundleUtility ((1, [[1], [1]]) : EnvyFreeAllocationInstance) A p p := by
    decide
  exact key A hA

/-- The row `[1]` lists one utility for two goods, so the instance is malformed. -/
private theorem short_row : envyFreeAllocationDec (bitEncode
    ((2, [[1], [1, 2]]) : EnvyFreeAllocationInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd (h _ List.mem_cons_self) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
private theorem truncated : envyFreeAllocationDec [true] = false := by
  have h : bitDecode (α := EnvyFreeAllocationInstance) [true] = none := rfl
  simp [envyFreeAllocationDec, h]

/-- The verifier given by `envyFreeAllocation_mem_NP` accepts a bounded certificate for the
yes-instance and rejects every bounded certificate of the no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [[1, 2], [2, 1]]) : EnvyFreeAllocationInstance)).length ∧
      R (bitEncode ((2, [[1, 2], [2, 1]]) : EnvyFreeAllocationInstance), w) = true) ∧
    ∀ x ∈ [bitEncode ((1, [[1], [1]]) : EnvyFreeAllocationInstance),
        bitEncode ((2, [[1], [1, 2]]) : EnvyFreeAllocationInstance), [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := envyFreeAllocation_mem_NP
  refine ⟨p, R, hR, (h _).mp swap_goods, fun x hx w hw => ?_⟩
  have hno : envyFreeAllocationDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [one_good, short_row, truncated]
  cases hr : R (x, w) with
  | false => rfl
  | true =>
    have ha := (h x).mpr ⟨w, hw, hr⟩
    rw [hno] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.EnvyFreeAllocation.Membership
