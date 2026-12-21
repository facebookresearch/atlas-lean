/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanMultiprocessorTaskOpenShopPrecedenceMakespanMemNP

/-!
# Tests for membership in NP of `OMPT|prec; p_ij = 1|C_max`

The membership theorem is unfolded to its polynomial certificate bound and verifier, applied to
the encoding of a concrete yes-instance (two machines, stages with machine sets `{M_1}` and
`{M_1, M_2}`, two unit-time jobs with `J_1 → J_2`, and bound `K = 4`), to the encoding of a
malformed instance whose precedence arcs form a cycle, and to the empty bitstring, which decodes
to no instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan

open MetaMathlibExt BitstringEncoding
open MultiprocessorTaskFlowShopPrecedenceMakespan
  (MultiprocessorTaskFlowShopPrecedenceMakespanInstance WellFormed)

/-- The theorem, restated. -/
example : multiprocessorTaskOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopPrecedenceMakespan_mem_NP

/-- Unfolded: a polynomial bound and a polynomial-time verifier exist. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime R ∧ ∀ x, multiprocessorTaskOpenShopPrecedenceMakespanDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  multiprocessorTaskOpenShopPrecedenceMakespan_mem_NP

/-- A small yes-instance: two machines, stages on `{M_1}` and `{M_1, M_2}`, two unit-time jobs,
`J_1 → J_2`, and `K = 4`. -/
private def sample : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 1]], [(0, 1)], 4)

/-- A malformed instance: the arcs `J_1 → J_2 → J_1` form a cycle. -/
private def cyclic : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 1]], [(0, 1), (1, 0)], 4)

private theorem sample_wellFormed : WellFormed sample := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, by decide, fun j hj => ?_⟩
  · unfold UnitFlowShopPrecedenceMakespan.UnitJobs
    decide
  have key : ∀ a b : Fin 2, Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec sample.2.2.2.1)
      a b → a.val < b.val := by
    intro a b h
    induction h with
    | single hp =>
      simp only [UnitFlowShopPrecedenceMakespan.Prec, sample, List.mem_singleton,
        Prod.mk.injEq] at hp
      omega
    | tail _ hp ih =>
      simp only [UnitFlowShopPrecedenceMakespan.Prec, sample, List.mem_singleton,
        Prod.mk.injEq] at hp
      omega
  exact lt_irrefl _ (key j j hj)

/-- In the sample, all four operations share machine `M_1`; job `J_i` runs stage `s` at time
`2 i + s`. -/
private theorem sample_feasible : MultiprocessorTaskOpenShopPrecedenceMakespanFeasible sample := by
  refine ⟨fun j s => 2 * j.val + s.val, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i s s' h
    fin_cases i <;> fin_cases s <;> fin_cases s' <;> simp_all [sample]
  · intro i s i' s' h _
    fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;> simp_all [sample]
  · intro i k h s
    fin_cases i <;> fin_cases k <;> fin_cases s <;>
      simp_all [UnitFlowShopPrecedenceMakespan.Prec,
        MultipurposeFlowShopPrecedenceMakespan.completionTime, sample]
  · intro j
    fin_cases j <;>
      simp [MultipurposeFlowShopPrecedenceMakespan.completionTime, sample]

/-- The encoding of the sample is a yes-instance, so it has a short accepted certificate. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode sample).length ∧ R (bitEncode sample, w) = true := by
  obtain ⟨p, R, hR, h⟩ := multiprocessorTaskOpenShopPrecedenceMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  simp [multiprocessorTaskOpenShopPrecedenceMakespanDec, bitDecode_bitEncode,
    sample_wellFormed, sample_feasible]

private theorem cyclic_not_wellFormed : ¬ WellFormed cyclic := by
  rintro ⟨-, -, -, hc⟩
  apply hc ⟨0, by decide⟩
  refine Relation.TransGen.tail (b := ⟨1, by decide⟩) (Relation.TransGen.single ?_) ?_ <;>
    simp [UnitFlowShopPrecedenceMakespan.Prec, cyclic]

/-- The encoding of the cyclic instance is a no-instance, so no certificate is accepted. -/
example : ∀ p : Polynomial ℕ, ∀ R : List Bool × List Bool → Bool,
    (∀ x, multiprocessorTaskOpenShopPrecedenceMakespanDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) →
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode cyclic).length ∧
      R (bitEncode cyclic, w) = true := by
  intro p R h hw
  have := (h _).mpr hw
  simp [multiprocessorTaskOpenShopPrecedenceMakespanDec, bitDecode_bitEncode,
    cyclic_not_wellFormed] at this

/-- The empty bitstring decodes to no instance, so no short certificate is accepted for it. -/
example : ∀ p : Polynomial ℕ, ∀ R : List Bool × List Bool → Bool,
    (∀ x, multiprocessorTaskOpenShopPrecedenceMakespanDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) →
    ¬ ∃ w : List Bool, w.length ≤ p.eval 0 ∧ R ([], w) = true := by
  intro p R h hw
  have hd : multiprocessorTaskOpenShopPrecedenceMakespanDec [] = false := rfl
  have := (h []).mpr hw
  rw [hd] at this
  exact Bool.false_ne_true this

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan
