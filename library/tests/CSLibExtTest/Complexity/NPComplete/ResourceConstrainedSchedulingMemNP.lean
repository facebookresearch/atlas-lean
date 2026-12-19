/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# RESOURCE CONSTRAINED SCHEDULING NP membership tests

The tests decide an instance that one processor schedules in two slots, an instance whose only
slot exceeds a resource bound, an instance with a requirement above its bound and an undecodable
bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

-- One processor, one resource of bound `2`, and two tasks needing `1` and `2` of it, by time `2`.
private def twoSlots : ResourceConstrainedSchedulingInstance := (1, 1, [2], [[1], [2]], 2)

private theorem twoSlots_accepted :
    resourceConstrainedSchedulingDec (bitEncode twoSlots) = true := by
  classical
  simp only [resourceConstrainedSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hcard : ∀ u, (running twoSlots (fun t => t.val) u).card ≤ 1 := fun u =>
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
  have hreq : ∀ t : Task twoSlots, req twoSlots t 0 ≤ 2 := by
    rintro ⟨t, ht⟩
    match t, ht with
    | 0, _ => simp [req, twoSlots]
    | 1, _ => simp [req, twoSlots]
    | n + 2, h =>
      have h' : n + 2 < 2 := h
      omega
  refine ⟨by simp [WellFormed, twoSlots], fun t => t.val, fun t => ?_, hcard, fun u k hk => ?_⟩
  · have ht : t.val < 2 := t.isLt
    show t.val + 1 ≤ 2
    omega
  · have hk0 : k = 0 := by
      have hk' : k < 1 := hk
      omega
    subst hk0
    calc ∑ t ∈ running twoSlots (fun t => t.val) u, req twoSlots t 0
        ≤ ∑ _t ∈ running twoSlots (fun t => t.val) u, 2 := Finset.sum_le_sum fun t _ => hreq t
      _ ≤ 2 := by
        rw [Finset.sum_const, smul_eq_mul]
        have := hcard u
        omega
      _ = bound twoSlots 0 := rfl

-- Two processors, but both tasks must run in the only slot, where they need `3` of a resource of
-- bound `2`.
private def overBound : ResourceConstrainedSchedulingInstance := (2, 1, [2], [[1], [2]], 1)

private theorem overBound_rejected :
    resourceConstrainedSchedulingDec (bitEncode overBound) = false := by
  classical
  simp only [resourceConstrainedSchedulingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, hD, -, hB⟩
  have h0 : ∀ t, σ t = 0 := fun t => by
    have h : σ t + 1 ≤ 1 := hD t
    omega
  have hrun : running overBound σ 0 = Finset.univ := by
    ext t
    simp [running, h0]
  have h := hB 0 0 (by decide)
  rw [hrun] at h
  have hsum : ∑ t : Task overBound, req overBound t 0 = 3 := by decide
  rw [hsum] at h
  exact absurd h (by decide)

-- A requirement above its bound makes the instance malformed.
example : resourceConstrainedSchedulingDec
    (bitEncode ((1, 1, [2], [[3]], 1) : ResourceConstrainedSchedulingInstance)) = false := by
  classical
  simp [resourceConstrainedSchedulingDec, WellFormed]

example : resourceConstrainedSchedulingDec [true] = false := by
  have hd : bitDecode (α := ResourceConstrainedSchedulingInstance) [true] = none := rfl
  simp [resourceConstrainedSchedulingDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoSlots).length ∧
      R (bitEncode twoSlots, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode overBound).length →
      R (bitEncode overBound, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := resourceConstrainedScheduling_mem_NP
  refine ⟨p, R, hR, (h _).mp twoSlots_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode overBound, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [overBound_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
