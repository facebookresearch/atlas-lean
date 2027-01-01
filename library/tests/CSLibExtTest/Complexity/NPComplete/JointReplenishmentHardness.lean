/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JointReplenishmentHardness
import CSLibExt.Complexity.NPComplete.JointReplenishmentMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import Mathlib.Algebra.BigOperators.Fin

/-! Boundary cases, concrete pair-gadget instances and NP-completeness transfer for the
JOINT REPLENISHMENT (FINITE HORIZON) hardness reduction. -/

namespace CSLibExtTest.JointReplenishmentHardness

open Cslib.Complexity Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.JointReplenishment

-- Combining membership and the SAT reduction establishes NP-completeness.
example : NPComplete jointReplenishmentDec :=
  ⟨jointReplenishment_mem_NP,
    NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_jointReplenishment⟩

-- The reduction preserves satisfiable, unsatisfiable, empty-formula, empty-clause and malformed
-- bitstrings (empty and truncated).
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    jointReplenishmentDec (f (encodeCNF [[(0, true), (1, false)], [(0, false), (1, true)]])) =
      true ∧
    jointReplenishmentDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    jointReplenishmentDec (f (encodeCNF [])) = true ∧
    jointReplenishmentDec (f (encodeCNF [[]])) = false ∧
    jointReplenishmentDec (f []) = false ∧
    jointReplenishmentDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_jointReplenishment
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h1 := hv [(0, true)] (by simp)
    have h2 := hv [(0, false)] (by simp)
    simp at h1 h2
    rw [h1] at h2
    cases h2
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
    simp at hm
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

-- Degenerate zero-period, zero-item instance (the image of the empty graph with k = 0).
example : jointReplenishmentDec
    (bitEncode ((0, [], [], [], 3, 0) : JointReplenishmentInstance)) = true := by
  have hw : WellFormed ((0, [], [], [], 3, 0) : JointReplenishmentInstance) := by
    unfold WellFormed numItems; decide
  have hf : JointReplenishmentFeasible ((0, [], [], [], 3, 0) : JointReplenishmentInstance) :=
    ⟨fun a _ => Fin.elim0 a, fun a _ => Fin.elim0 a, by decide⟩
  simp [jointReplenishmentDec, bitDecode_bitEncode, hw, hf]

-- Four-period single-edge gadget (n = 2, edge (0, 1)): anchors at periods 0 and 2, vertex items
-- at periods 1 and 3, and one two-demand edge item at periods 1 and 3 with minor cost 6.
private abbrev k2Gadget (B : ℕ) : JointReplenishmentInstance :=
  (4,
    [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 1, 0, 1]],
    [B + 1, B + 1, 3, 6, 3],
    [0, 0, 0, 0, 6],
    9,
    B)

-- Covering edge (0, 1) with vertex 0 (opening periods 0, 1, 2) achieves cost 45 using one order
-- of 2 units for the edge item at period 1.
example : jointReplenishmentDec (bitEncode (k2Gadget 45)) = true := by
  have hw : WellFormed (k2Gadget 45) := by unfold WellFormed numItems; decide
  let x : Fin (numItems (k2Gadget 45)) → Fin 4 → ℕ
    | ⟨0, _⟩, t => if t.1 = 0 then 1 else 0
    | ⟨1, _⟩, t => if t.1 = 2 then 1 else 0
    | ⟨2, _⟩, t => if t.1 = 1 then 1 else 0
    | ⟨3, _⟩, t => if t.1 = 2 then 1 else 0
    | ⟨4, _⟩, t => if t.1 = 1 then 2 else 0
  have hf : JointReplenishmentFeasible (k2Gadget 45) := ⟨x, by decide, by decide⟩
  simp [jointReplenishmentDec, bitDecode_bitEncode, hw, hf]

-- Covering edge (0, 1) with vertex 1 (opening periods 0, 2, 3) also achieves cost 45 using two
-- unit orders for the edge item at periods 0 and 3.
example : JointReplenishmentFeasible (k2Gadget 45) := by
  let x : Fin (numItems (k2Gadget 45)) → Fin 4 → ℕ
    | ⟨0, _⟩, t => if t.1 = 0 then 1 else 0
    | ⟨1, _⟩, t => if t.1 = 2 then 1 else 0
    | ⟨2, _⟩, t => if t.1 = 0 then 1 else 0
    | ⟨3, _⟩, t => if t.1 = 3 then 1 else 0
    | ⟨4, _⟩, t => if t.1 = 0 ∨ t.1 = 3 then 1 else 0
  exact ⟨x, by decide, by decide⟩

-- Two unit demands on one item with minor cost 3, holding cost 2 and major cost 0 cannot meet
-- budget 4: one order at period 0 pays 3 + 2 = 5, while two orders pay 3 + 3 = 6.
example : jointReplenishmentDec
    (bitEncode ((2, [[1, 1]], [2], [3], 0, 4) : JointReplenishmentInstance)) = false := by
  have hinfeas : ¬ JointReplenishmentFeasible ((2, [[1, 1]], [2], [3], 0, 4)) := by
    rintro ⟨x, hd, hc⟩
    let i : JointReplenishmentInstance := (2, [[1, 1]], [2], [3], 0, 4)
    let a0 : Fin (numItems i) := ⟨0, by decide⟩
    have h0 := hd a0 (0 : Fin 2)
    have h1 := hd a0 (1 : Fin 2)
    have hd0 : demanded i a0 (0 : Fin 2) = 1 := by decide
    have hd1 : demanded i a0 (1 : Fin 2) = 2 := by decide
    have ho0 : ordered i x a0 (0 : Fin 2) = x a0 (0 : Fin 2) := by
      unfold ordered
      have hflt : (Finset.univ.filter fun s : Fin 2 => s ≤ (0 : Fin 2)) = {(0 : Fin 2)} := by
        decide
      rw [hflt, Finset.sum_singleton]
    have ho1 : ordered i x a0 (1 : Fin 2) = x a0 (0 : Fin 2) + x a0 (1 : Fin 2) := by
      unfold ordered
      have hflt : (Finset.univ.filter fun s : Fin 2 => s ≤ (1 : Fin 2)) = Finset.univ := by decide
      rw [hflt, Fin.sum_univ_two]
    rw [hd0, ho0] at h0
    rw [hd1, ho1] at h1
    have hmin_le : (∑ t : Fin 2, if x a0 t ≠ 0 then minorCost i a0 else 0) ≤
        ∑ a : Fin (numItems i), ∑ t : Fin 2, if x a t ≠ 0 then minorCost i a else 0 :=
      Finset.single_le_sum
        (f := fun a : Fin (numItems i) => ∑ t : Fin 2, if x a t ≠ 0 then minorCost i a else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a0)
    have hhold_le : (∑ t : Fin 2, holdingCost i a0 * (ordered i x a0 t - demanded i a0 t)) ≤
        ∑ a : Fin (numItems i), ∑ t : Fin 2,
          holdingCost i a * (ordered i x a t - demanded i a t) :=
      Finset.single_le_sum
        (f := fun a : Fin (numItems i) =>
          ∑ t : Fin 2, holdingCost i a * (ordered i x a t - demanded i a t))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a0)
    rw [Fin.sum_univ_two] at hmin_le hhold_le
    rw [hd0, hd1, ho0, ho1] at hhold_le
    have hmc : minorCost i a0 = 3 := rfl
    have hhc : holdingCost i a0 = 2 := rfl
    rw [hmc] at hmin_le
    rw [hhc] at hhold_le
    unfold planCost at hc
    change _ + (∑ a : Fin (numItems i), ∑ t : Fin 2, if x a t ≠ 0 then minorCost i a else 0) +
      (∑ a : Fin (numItems i), ∑ t : Fin 2,
        holdingCost i a * (ordered i x a t - demanded i a t)) ≤ 4 at hc
    split_ifs at hmin_le <;> omega
  simp [jointReplenishmentDec, bitDecode_bitEncode, hinfeas]

end CSLibExtTest.JointReplenishmentHardness
