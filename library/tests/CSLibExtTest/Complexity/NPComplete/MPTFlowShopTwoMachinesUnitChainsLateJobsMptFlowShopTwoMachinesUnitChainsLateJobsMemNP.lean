/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsMptFlowShopTwoMachinesUnitChainsLateJobsMemNP

/-!
# Tests for MPT flow-shop membership in NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs

open BitstringEncoding ComplexityTheory
open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance

private def shop (k : ℕ) : Instance := ([[0, 1], [1]], [2, 3], [(0, 1)], k)

private theorem shopWellFormed (k : ℕ) : WellFormed (shop k) := by
  refine ⟨⟨by change [[0, 1], [1]] ≠ []; decide, ?_,
    by change ([[0, 1], [1]].map List.toFinset).Nodup; decide⟩,
    by change [(0, 1)].Nodup; decide, ?_, ?_, ?_, ?_⟩
  · simp [shop]
  · simp [shop]
  · simp [shop]
  · simp [shop]
  · intro j hj
    have forward {a b : ℕ} (h : Relation.TransGen (fun a b => (a, b) ∈ (shop k).2.2.1) a b) :
        a < b := by
      induction h with
      | single h => simp [shop] at h; omega
      | tail _ h ih => simp [shop] at h; omega
    exact (lt_irrefl j) (forward hj)

private theorem accepts :
    mptFlowShopTwoMachinesUnitChainsLateJobsDec (bitEncode (shop 1)) = true := by
  classical
  simp only [mptFlowShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨shopWellFormed 1, fun j s => 2 * j.val + s.val, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s hs
    rfl
  · intro j s k t hne _
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    intro h
    have hj := j.isLt
    have hs := s.isLt
    have hk := k.isLt
    have ht := t.isLt
    change j.val < 2 at hj
    change s.val < 2 at hs
    change k.val < 2 at hk
    change t.val < 2 at ht
    change 2 * j.val + s.val = 2 * k.val + t.val at h
    have heJobs : j.val = k.val := by omega
    have heStages : s.val = t.val := by omega
    exact hne (Prod.ext (Fin.ext heJobs) (Fin.ext heStages))
  · intro j k ha t
    change (j.val, k.val) ∈ [(0, 1)] at ha
    simp only [List.mem_singleton, Prod.mk.injEq] at ha
    apply Finset.sup_le_iff.mpr
    intro s _
    have hs := s.isLt
    change s.val < 2 at hs
    change 2 * j.val + s.val + 1 ≤ 2 * k.val + t.val
    omega
  · decide

private theorem rejectsTightBound :
    mptFlowShopTwoMachinesUnitChainsLateJobsDec (bitEncode (shop 0)) = false := by
  classical
  simp only [mptFlowShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, σ, hσ, hcard⟩
  let a : Fin (shop 0).2.1.length := ⟨0, by decide⟩
  let b : Fin (shop 0).2.1.length := ⟨1, by decide⟩
  let s : Fin (shop 0).1.length := ⟨0, by decide⟩
  let t : Fin (shop 0).1.length := ⟨1, by decide⟩
  have hnext : s.val + 1 < (shop 0).1.length := by change 1 < 2; decide
  have ha := hσ.1.1 a s hnext
  have hb := hσ.1.1 b s hnext
  have hp := hσ.2 a b (by change (0, 1) ∈ [(0, 1)]; simp) s
  have h₁ : σ a t + 1 ≤ completionTime (fun _ _ => 1) σ a :=
    Finset.le_sup (f := fun u => σ a u + 1) (Finset.mem_univ t)
  have h₂ : σ b t + 1 ≤ completionTime (fun _ _ => 1) σ b :=
    Finset.le_sup (f := fun u => σ b u + 1) (Finset.mem_univ t)
  change σ a s + 1 ≤ σ a t at ha
  change σ b s + 1 ≤ σ b t at hb
  have hlate : (shop 0).2.1.get b < completionTime (fun _ _ => 1) σ b := by
    change 3 < _
    omega
  have hmem : b ∈ (Finset.univ.filter fun j =>
      (shop 0).2.1.get j < completionTime (fun _ _ => 1) σ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlate⟩
  exact (Nat.not_succ_le_zero 0) ((Finset.card_pos.mpr ⟨b, hmem⟩).trans_le hcard)

private def repeatedStage : Instance := ([[0, 1], [1, 0]], [2, 3], [(0, 1)], 1)

private theorem rejectsRepeatedStage :
    mptFlowShopTwoMachinesUnitChainsLateJobsDec (bitEncode repeatedStage) = false := by
  simp only [mptFlowShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  intro h
  have hnd := h.1.1.2.2
  exact (by decide : ¬ (repeatedStage.1.map List.toFinset).Nodup) hnd

private theorem rejectsUndecodable :
    mptFlowShopTwoMachinesUnitChainsLateJobsDec [] = false := rfl

example : ∃ (p : Polynomial ℕ) (v : (List Bool × List Bool) → Bool), IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode (shop 1)).length ∧ v (bitEncode (shop 1), w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (shop 0)).length → v (bitEncode (shop 0), w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode repeatedStage).length →
      v (bitEncode repeatedStage, w) = false) ∧
    (∀ w, w.length ≤ p.eval 0 → v ([], w) = false) := by
  obtain ⟨p, v, hv, h⟩ := mptFlowShopTwoMachinesUnitChainsLateJobs_mem_NP
  refine ⟨p, v, hv, (h _).mp accepts, ?_, ?_, ?_⟩
  · intro w hw
    cases e : v (bitEncode (shop 0), w)
    · rfl
    · simpa [rejectsTightBound] using (h (bitEncode (shop 0))).mpr ⟨w, hw, e⟩
  · intro w hw
    cases e : v (bitEncode repeatedStage, w)
    · rfl
    · simpa [rejectsRepeatedStage] using (h (bitEncode repeatedStage)).mpr ⟨w, hw, e⟩
  · intro w hw
    cases e : v ([], w)
    · rfl
    · simpa [rejectsUndecodable] using (h []).mpr ⟨w, hw, e⟩

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs
