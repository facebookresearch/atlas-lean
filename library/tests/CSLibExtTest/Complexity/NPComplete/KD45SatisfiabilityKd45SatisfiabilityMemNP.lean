/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KD45SatisfiabilityKd45SatisfiabilityMemNP

/-!
# Certificate consequences of KD45 satisfiability in NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Modal
open ModalLogicS5Satisfiability (ModalLogicS5SatisfiabilityInstance WellFormed parse)

private abbrev enc (i : ModalLogicS5SatisfiabilityInstance) : List Bool := bitEncode i

-- The root falsifies the atom while its successor satisfies it.
private theorem acceptsBeliefWithoutTruth :
    kd45SatisfiabilityDec (enc (1, [3, 2, 3, 1, 0])) = true := by
  simp only [enc, kd45SatisfiabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, _, rfl, Bool, ?_⟩
  let M : KripkeModel Bool ℕ := ⟨⟨false⟩, fun _ v => v = true, fun v _ => v = true⟩
  refine ⟨M, false, ⟨fun _ => ⟨true, rfl⟩⟩, ⟨fun _ _ _ _ h => h⟩, ⟨fun _ h => h⟩, ?_⟩
  change M.Satisfies false (Formula.and (.box (.atom 0)) (Formula.neg (.atom 0)))
  simp [M]

-- Seriality rules out believing both an atom and its negation.
private theorem rejectsInconsistentBeliefs :
    kd45SatisfiabilityDec (enc (1, [3, 2, 3, 1, 2, 0])) = false := by
  have hn : ¬ KD45SatisfiabilityFeasible (1, [3, 2, 3, 1, 2, 0]) := by
    rintro ⟨φ, hp, W, M, root, hserial, _, _, hs⟩
    have he : parse [3, 2, 3, 1, 2, 0] [] =
        some (Formula.and (.box (.atom 0)) (.box (Formula.neg (.atom 0)))) := rfl
    change parse [3, 2, 3, 1, 2, 0] [] = some φ at hp
    rw [he] at hp
    have hf := Option.some.inj hp
    subst φ
    obtain ⟨ha, hb⟩ := (KripkeModel.satisfies_and M root _ _).mp hs
    obtain ⟨v, hrv⟩ := hserial.serial root
    exact hb v hrv (ha v hrv)
  simp [enc, kd45SatisfiabilityDec, bitDecode_bitEncode, hn]

example :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      Cslib.Complexity.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (enc (1, [3, 2, 3, 1, 0])).length ∧
        R (enc (1, [3, 2, 3, 1, 0]), w)) ∧
      (∀ w, w.length ≤ p.eval (enc (0, [3])).length →
        R (enc (0, [3]), w) = false) ∧
      (∀ w, w.length ≤ p.eval 1 → R ([true], w) = false) ∧
      (∀ w, w.length ≤ p.eval (enc (1, [3, 2, 3, 1, 2, 0])).length →
        R (enc (1, [3, 2, 3, 1, 2, 0]), w) = false) := by
  obtain ⟨p, R, hR, hc⟩ := kd45Satisfiability_mem_NP
  refine ⟨p, R, hR, (hc _).mp acceptsBeliefWithoutTruth, ?_, ?_, ?_⟩
  · intro w hw
    cases h : R (enc (0, [3]), w) with
    | false => rfl
    | true =>
      have ha := (hc _).mpr ⟨w, hw, h⟩
      have hm : ¬ WellFormed (0, [3]) := by unfold WellFormed; decide
      simp [enc, kd45SatisfiabilityDec, bitDecode_bitEncode, hm] at ha
  · intro w hw
    cases h : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (hc [true]).mpr ⟨w, hw, h⟩
      have hd : bitDecode (α := ModalLogicS5SatisfiabilityInstance) [true] = none := rfl
      simp [kd45SatisfiabilityDec, hd] at ha

  · intro w hw
    cases h : R (enc (1, [3, 2, 3, 1, 2, 0]), w) with
    | false => rfl
    | true =>
      have ha := (hc _).mpr ⟨w, hw, h⟩
      rw [rejectsInconsistentBeliefs] at ha
      contradiction

end MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability
