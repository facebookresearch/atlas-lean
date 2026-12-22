/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanMultiprocessorTaskFlowShopPrecedenceMakespanMemNP

/-!
# Tests for membership in NP of `FMPT|prec; p_ij = 1|C_max`

The membership theorem is unfolded to its polynomial certificate bound and verifier, applied to
the encoding of a concrete yes-instance (two stages with the overlapping machine sets `{M_1}`
and `{M_1, M_2}`, two unit-time jobs, the precedence `J_1 → J_2`, and bound `K = 4`), to the
encoding of an instance whose arcs form a cycle, and to the empty bitstring, which decodes to
no instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan

open MetaMathlibExt BitstringEncoding
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open UnitFlowShopPrecedenceMakespan (Prec)

/-- The theorem, restated. -/
example : multiprocessorTaskFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP

/-- Unfolded: a polynomial bound and a polynomial-time verifier exist. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime R ∧
      ∀ x, multiprocessorTaskFlowShopPrecedenceMakespanDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP

/-- A small yes-instance: two machines, stages with machine sets `{M_1}` and `{M_1, M_2}`, two
unit-time jobs, `J_1 → J_2`, and `K = 4`. -/
private def sample : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 1]], [(0, 1)], 4)

private theorem sample_wellFormed : WellFormed sample := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, by decide, ?_⟩
  · simp [UnitFlowShopPrecedenceMakespan.UnitJobs, sample]
  · intro j hj
    have key : ∀ a b : Fin sample.2.2.1.length,
        Relation.TransGen (Prec sample.2.2.2.1) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h =>
        simp only [Prec, sample, List.mem_singleton, Prod.mk.injEq] at h
        omega
      | tail _ h ih =>
        simp only [Prec, sample, List.mem_singleton, Prod.mk.injEq] at h
        omega
    exact (key j j hj).false

/-- In the sample, job `J_i` runs its stage `s` at time `2 i + s`, so the operations are
processed one at a time and `J_2` starts when `J_1` is completed. -/
private theorem sample_feasible : MultiprocessorTaskFlowShopPrecedenceMakespanFeasible sample := by
  refine ⟨fun i s => 2 * i.val + s.val, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i s hs
    dsimp only
    omega
  · intro i s i' s' hne _
    have hi : i.val < 2 := i.isLt
    have hi' : i'.val < 2 := i'.isLt
    have hs : s.val < 2 := s.isLt
    have hs' : s'.val < 2 := s'.isLt
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ico] at h₁ h₂
    have e₁ : i = i' := Fin.ext (by omega)
    have e₂ : s = s' := Fin.ext (by omega)
    exact hne (by rw [e₁, e₂])
  · intro i k h s
    simp only [Prec, sample, List.mem_singleton, Prod.mk.injEq] at h
    simp only [completionTime, Finset.sup_le_iff, Finset.mem_univ, true_implies]
    intro t
    have ht : t.val < 2 := t.isLt
    omega
  · intro j
    have hj : j.val < 2 := j.isLt
    simp only [completionTime, Finset.sup_le_iff, Finset.mem_univ, true_implies]
    intro t
    have ht : t.val < 2 := t.isLt
    show 2 * j.val + t.val + 1 ≤ 4
    omega

/-- The encoding of the sample is a yes-instance, so it has a short accepted certificate. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode sample).length ∧ R (bitEncode sample, w) = true := by
  obtain ⟨p, R, hR, h⟩ := multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode,
    sample_wellFormed, sample_feasible]

/-- The sample with the arcs `J_1 → J_2` and `J_2 → J_1`, which form a cycle. -/
private def cyclic : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 1]], [(0, 1), (1, 0)], 4)

private theorem cyclic_not_wellFormed : ¬ WellFormed cyclic := by
  intro h
  have h₁ : Prec cyclic.2.2.2.1 (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩ := by
    simp [Prec, cyclic]
  have h₂ : Prec cyclic.2.2.2.1 (⟨1, by decide⟩ : Fin 2) ⟨0, by decide⟩ := by
    simp [Prec, cyclic]
  exact h.2.2.2 ⟨0, by decide⟩ (Relation.TransGen.tail (Relation.TransGen.single h₁) h₂)

/-- The encoding of the cyclic instance is a no-instance, so no short certificate is accepted
for it. -/
example : ∀ p : Polynomial ℕ, ∀ R : List Bool × List Bool → Bool,
    (∀ x, multiprocessorTaskFlowShopPrecedenceMakespanDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) →
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode cyclic).length ∧
      R (bitEncode cyclic, w) = true := by
  intro p R h hw
  have := (h _).mpr hw
  simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode,
    cyclic_not_wellFormed] at this

/-- The empty bitstring decodes to no instance, so no short certificate is accepted for it. -/
example : ∀ p : Polynomial ℕ, ∀ R : List Bool × List Bool → Bool,
    (∀ x, multiprocessorTaskFlowShopPrecedenceMakespanDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) →
    ¬ ∃ w : List Bool, w.length ≤ p.eval 0 ∧ R ([], w) = true := by
  intro p R h hw
  have hd : multiprocessorTaskFlowShopPrecedenceMakespanDec [] = false := rfl
  have := (h []).mpr hw
  rw [hd] at this
  exact Bool.false_ne_true this

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan
