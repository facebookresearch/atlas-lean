/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletionMpmOpenShopTwoMachinesUnitChainsWeightedCompletionMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for open-shop membership in NP

The instance has two stages on different machines and two jobs linked by a precedence arc.
The verifier characterization is exercised on an accepted budget, a rejected budget,
a decoded instance with no stages, and an undecodable input.
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime Prec)
open MultipurposeOpenShopPrecedenceMakespan
  (IsMPMOpenShopPrecedenceSchedule IsMPMOpenShopSchedule)

private def shop (K : ℕ) : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance :=
  ([[0], [1]], [2, 3], [(0, 1)], K)

private theorem shop_wellFormed (K : ℕ) : WellFormed (shop K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change StagesWellFormed 2 [[0], [1]]
    unfold StagesWellFormed
    decide
  · change ∀ M ∈ ([[0], [1]] : List (List ℕ)), M ≠ []
    decide
  · change ([(0, 1)] : List (ℕ × ℕ)).Nodup
    decide
  · change ∀ e ∈ ([(0, 1)] : List (ℕ × ℕ)), e.1 < 2 ∧ e.2 < 2
    decide
  · change ∀ e ∈ ([(0, 1)] : List (ℕ × ℕ)), ∀ f ∈ ([(0, 1)] : List (ℕ × ℕ)),
      e.1 = f.1 → e = f
    decide
  · change ∀ e ∈ ([(0, 1)] : List (ℕ × ℕ)), ∀ f ∈ ([(0, 1)] : List (ℕ × ℕ)),
      e.2 = f.2 → e = f
    decide
  · intro j hj
    have hlt {a b : ℕ} (h : Relation.TransGen (fun p q => (p, q) ∈ (shop K).2.2.1) a b) :
        a < b := by
      have edge {p q : ℕ} (he : (p, q) ∈ (shop K).2.2.1) : p < q := by
        simp [shop] at he
        omega
      induction h with
      | single h => exact edge h
      | tail _ he ih => exact ih.trans (edge he)
    exact (Nat.lt_irrefl _) (hlt hj)

private theorem dec_bitEncode (i : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance) :
    mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  unfold mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec
  rw [bitDecode_bitEncode]
  classical
  exact decide_eq_true_iff

private theorem shop_yes :
    mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode (shop 16)) = true := by
  refine (dec_bitEncode _).mpr ⟨shop_wellFormed 16, fun j s => 2 * j.val + s.val, fun _ s => s, ?_, ?_⟩
  · change IsMPMOpenShopPrecedenceSchedule 2 [[0], [1]] [(0, 1)]
      (fun (j s : Fin 2) => 2 * j.val + s.val) (fun _ s => s)
    unfold IsMPMOpenShopPrecedenceSchedule IsMPMOpenShopSchedule Prec
    decide
  · decide

private theorem shop_no :
    mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode (shop 0)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_, σ, _, _, hb⟩ := (dec_bitEncode _).mp h
  let j : Fin (shop 0).2.1.length := ⟨0, by decide⟩
  let s : Fin (shop 0).1.length := ⟨0, by decide⟩
  have hC : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  have ht : (shop 0).2.1.get j * completionTime (fun _ _ => 1) σ j ≤ (shop 0).2.2.2 :=
    (Finset.single_le_sum (f := fun k => (shop 0).2.1.get k * completionTime (fun _ _ => 1) σ k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hb
  change 2 * completionTime (fun _ _ => 1) σ j ≤ 0 at ht
  omega

private def noStages : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance :=
  ([], [2, 3], [(0, 1)], 16)

private theorem noStages_no :
    mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode noStages) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => ((dec_bitEncode _).mp h).1.1.1 rfl

example : ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
    ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (shop 16)).length ∧ R (bitEncode (shop 16), w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (shop 0)).length →
      R (bitEncode (shop 0), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode noStages).length →
      R (bitEncode noStages, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 0 → R ([], w) = false := by
  obtain ⟨p, R, hR, hs⟩ := mpmOpenShopTwoMachinesUnitChainsWeightedCompletion_mem_NP
  refine ⟨p, R, hR, (hs _).mp shop_yes, ?_, ?_, ?_⟩
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hr
    exact Bool.false_ne_true (shop_no ▸ (hs _).mpr ⟨w, hw, hr⟩)
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hr
    exact Bool.false_ne_true (noStages_no ▸ (hs _).mpr ⟨w, hw, hr⟩)
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hr
    have hd : mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec [] = false := rfl
    exact Bool.false_ne_true (hd ▸ (hs _).mpr ⟨w, hw, hr⟩)
