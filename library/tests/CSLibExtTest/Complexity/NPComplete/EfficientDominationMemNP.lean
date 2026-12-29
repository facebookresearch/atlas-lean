/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EfficientDominationMemNP

/-!
# EFFICIENT DOMINATION NP membership tests

The tests decide a path and an edge with two isolated vertices, which have efficient dominating
sets, and the 4-cycle, which has none, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.EfficientDominationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EfficientDomination

-- The path `0 - 1 - 2`: the middle vertex dominates every vertex exactly once.
private abbrev path : EfficientDominationInstance := (3, [(0, 1), (1, 2)])

private theorem path_accepted : efficientDominationDec (bitEncode path) = true := by
  simp only [efficientDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {1}, fun v => ⟨1, ⟨Finset.mem_singleton_self _, ?_⟩,
    fun u hu => Finset.mem_singleton.mp hu.1⟩⟩
  fin_cases v <;> simp [path, Graph, Cslib.Complexity.Karp.edgeGraph]

-- The edge `0 - 1` with the isolated vertices `2` and `3`: every isolated vertex dominates itself.
example : efficientDominationDec
    (bitEncode ((4, [(0, 1)]) : EfficientDominationInstance)) = true := by
  simp only [efficientDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {0, 2, 3}, fun v => ?_⟩
  fin_cases v
  · exact ⟨0, ⟨by decide, Or.inl rfl⟩, fun u hu => by
      fin_cases u <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  · exact ⟨0, ⟨by decide, Or.inr (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])⟩,
      fun u hu => by fin_cases u <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  · exact ⟨2, ⟨by decide, Or.inl rfl⟩, fun u hu => by
      fin_cases u <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  · exact ⟨3, ⟨by decide, Or.inl rfl⟩, fun u hu => by
      fin_cases u <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

-- The 4-cycle `0 - 1 - 2 - 3 - 0`: no set of vertices meets every closed neighbourhood exactly
-- once.
private abbrev cycle : EfficientDominationInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

private theorem cycle_rejected : efficientDominationDec (bitEncode cycle) = false := by
  simp only [efficientDominationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS⟩
  have hadj : ∀ u v : Fin 4, (Graph cycle).Adj u v ↔
      (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [cycle, Graph, Cslib.Complexity.Karp.edgeGraph]
  have hex : ∀ v : Fin 4, ∃ u ∈ S, u = v ∨ (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val :=
    fun v => by simpa only [hadj] using (hS v).exists
  have huq : ∀ v u w : Fin 4, u ∈ S → (u = v ∨ (Graph cycle).Adj u v) → w ∈ S →
      (w = v ∨ (Graph cycle).Adj w v) → u = w :=
    fun v u w hu huv hw hwv => (hS v).unique ⟨hu, huv⟩ ⟨hw, hwv⟩
  simp only [hadj] at huq
  -- Some vertex `a` of `S` dominates `0`, and some vertex `b` of `S` dominates the vertex
  -- `a + 2` opposite `a`. If `b` is next to `a`, then `a` and `b` both dominate `a`; otherwise
  -- `b = a + 2`, and `a` and `b` both dominate `a + 1`.
  obtain ⟨a, ha, hav⟩ := hex 0
  obtain ⟨b, hb, hbv⟩ := hex (a + 2)
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hav (by decide)
    | exact absurd hbv (by decide)
    | exact absurd (huq 0 _ _ ha (by decide) hb (by decide)) (by decide)
    | exact absurd (huq 1 _ _ ha (by decide) hb (by decide)) (by decide)
    | exact absurd (huq 2 _ _ ha (by decide) hb (by decide)) (by decide)

-- Every verifier and bound that NP membership provides: a certificate the verifier accepts for the
-- 4-cycle must be longer than the bound, and the path has an accepted certificate within it.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ w : List Bool, R (bitEncode cycle, w) = true → p.eval (bitEncode cycle).length < w.length) ∧
    ∃ w : List Bool, R (bitEncode path, w) = true ∧ w.length ≤ p.eval (bitEncode path).length := by
  obtain ⟨p, R, hR, h⟩ := efficientDomination_mem_NP
  refine ⟨p, R, hR, fun w hw => Nat.lt_of_not_le fun hle => ?_, ?_⟩
  · have hdec := (h (bitEncode cycle)).mpr ⟨w, hle, hw⟩
    rw [cycle_rejected] at hdec
    exact Bool.false_ne_true hdec
  · obtain ⟨w, hle, hw⟩ := (h (bitEncode path)).mp path_accepted
    exact ⟨w, hw, hle⟩

end CSLibExtTest.Complexity.NPComplete.EfficientDominationMemNP
