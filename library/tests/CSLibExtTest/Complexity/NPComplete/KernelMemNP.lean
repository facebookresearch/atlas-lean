/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KernelMemNP
import Mathlib.Tactic.FinCases

/-!
# KERNEL NP membership tests

The tests decide a digraph with two opposite arcs and a vertex on no arc, the directed triangle,
which has no kernel, and an arc list that repeats an arc, and they extract the verifier that NP
membership provides: it accepts a short certificate for the first instance and rejects every short
certificate for the other two.
-/

namespace CSLibExtTest.Complexity.NPComplete.KernelMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Kernel

-- The arcs `0 → 1` and `1 → 0`, with the vertex `2` on no arc.
private abbrev opposite : KernelInstance := (3, [(0, 1), (1, 0)])

-- `{0, 2}` is a kernel: `1` has the arc `1 → 0`, and the vertex `2` on no arc belongs to it.
private theorem opposite_accepted : kernelDec (bitEncode opposite) = true := by
  simp only [kernelDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed opposite; decide, {0, 2}, fun u hu v hv huv => ?_,
    fun u hu => ⟨0, by simp, ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [Graph, opposite] at huv
  · have : u = 1 := by
      fin_cases u <;> simp_all
    subst this
    simp [Graph, opposite]

-- The directed triangle `0 → 1 → 2 → 0`.
private abbrev triangle : KernelInstance := (3, [(0, 1), (1, 2), (2, 0)])

-- No vertex set of the directed triangle is a kernel: a kernel holds a vertex `a`, then not the
-- vertex `b` after it, whose only arc leads to the vertex `c` before `a`, which the kernel cannot
-- hold either. The proof is adapted from the private `cycle3_not_feasible` of the test module
-- `CSLibExtTest.Complexity.NPComplete.KernelDefs`.
private theorem triangle_rejected : kernelDec (bitEncode triangle) = false := by
  simp only [kernelDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨S, hind, hdom⟩
  have cyc : ∀ a b c : Fin 3, a ∈ S → (Graph triangle).Adj a b → (Graph triangle).Adj c a →
      (∀ v, (Graph triangle).Adj b v → v = c) → False := by
    intro a b c ha hab hca hb
    obtain ⟨v, hv, hbv⟩ := hdom b fun h => hind a ha b h hab
    rw [hb v hbv] at hv
    exact hind c hv a ha hca
  obtain ⟨u, hu⟩ : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨v, hv, -⟩ := hdom 0 (by simp [h])
    simp [h] at hv
  fin_cases u
  · exact cyc 0 1 2 hu (by simp [Graph]) (by simp [Graph]) fun v hv => by
      fin_cases v <;> simp_all [Graph]
  · exact cyc 1 2 0 hu (by simp [Graph]) (by simp [Graph]) fun v hv => by
      fin_cases v <;> simp_all [Graph]
  · exact cyc 2 0 1 hu (by simp [Graph]) (by simp [Graph]) fun v hv => by
      fin_cases v <;> simp_all [Graph]

-- The arc `0 → 1`, listed twice.
private abbrev repeated : KernelInstance := (2, [(0, 1), (0, 1)])

-- A repeated arc makes the instance malformed.
private theorem repeated_rejected : kernelDec (bitEncode repeated) = false := by
  have hw : ¬WellFormed repeated := by unfold WellFormed repeated; decide
  simp [kernelDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode opposite).length ∧
      R (bitEncode opposite, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length →
      R (bitEncode repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := kernel_mem_NP
  have rejects (x : List Bool) (hx : kernelDec x = false) (w : List Bool)
      (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp opposite_accepted, rejects _ triangle_rejected,
    rejects _ repeated_rejected⟩

end CSLibExtTest.Complexity.NPComplete.KernelMemNP
