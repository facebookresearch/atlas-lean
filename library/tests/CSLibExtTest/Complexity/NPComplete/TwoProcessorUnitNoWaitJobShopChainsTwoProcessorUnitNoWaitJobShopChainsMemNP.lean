/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsTwoProcessorUnitNoWaitJobShopChainsMemNP

/-!
# Certificate tests for two chained jobs

Each job runs on processor one and then processor two. The arc forces all four tasks
to run in sequence, so reducing the deadline from four to three changes the answer.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains

open MetaMathlibExt.BitstringEncoding

private def chain (d : ℕ) : TwoProcessorUnitNoWaitJobShopChainsInstance :=
  ((2, [[(1, 1), (1, 2)], [(1, 1), (1, 2)]], d), [(0, 1)])

private theorem ordered (j k) (h : Relation.TransGen (Arc (chain 4)) j k) :
    j.val < k.val := by
  have step (a b) (e : Arc (chain 4) a b) : a.val < b.val := by
    simp [Arc, chain] at e
    omega
  induction h with
  | single e => exact step _ _ e
  | tail _ e ih => exact ih.trans (step _ _ e)

private theorem onTime : twoProcessorUnitNoWaitJobShopChainsDec (bitEncode (chain 4)) := by
  simp only [twoProcessorUnitNoWaitJobShopChainsDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · refine ⟨?_, rfl, ?_, ?_, ?_, ?_, fun j h => lt_irrefl _ (ordered j j h)⟩
    · simp [JobShopScheduling.WellFormed, chain]
      omega
    · simp [chain]
      omega
    all_goals simp [chain]
  · refine ⟨fun t => 2 * t.1.val + t.2.val, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [JobShopScheduling.Task, Sigma.forall, Arc, chain] <;> decide

private theorem late : ¬ twoProcessorUnitNoWaitJobShopChainsDec (bitEncode (chain 3)) := by
  simp only [twoProcessorUnitNoWaitJobShopChainsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨-, σ, -, -, hw, hd, ha⟩
  let j : Fin (chain 3).1.2.1.length := ⟨0, by decide⟩
  let k : Fin (chain 3).1.2.1.length := ⟨1, by decide⟩
  have a := hw j ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have b := hw k ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have c := ha j k (by simp [Arc, chain, j, k]) ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl
  have d := hd k ⟨1, by decide⟩ rfl
  simp [JobShopScheduling.taskLength, j, k, chain] at a b c d
  omega

private def cyclic : TwoProcessorUnitNoWaitJobShopChainsInstance :=
  ((chain 4).1, [(0, 1), (1, 0)])

private theorem malformed : ¬ twoProcessorUnitNoWaitJobShopChainsDec (bitEncode cyclic) := by
  simp only [twoProcessorUnitNoWaitJobShopChainsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨⟨-, -, -, -, -, -, acyclic⟩, -⟩
  let j : Fin cyclic.1.2.1.length := ⟨0, by decide⟩
  let k : Fin cyclic.1.2.1.length := ⟨1, by decide⟩
  have a : Arc cyclic j k := by simp [Arc, cyclic, j, k]
  have b : Arc cyclic k j := by simp [Arc, cyclic, j, k]
  exact acyclic j (.tail (.single a) b)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 4)).length ∧
      R (bitEncode (chain 4), w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (chain 3)).length →
      ¬ R (bitEncode (chain 3), w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode cyclic).length →
      ¬ R (bitEncode cyclic, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval 0 → ¬ R ([], w) := by
  obtain ⟨p, R, hR, h⟩ := twoProcessorUnitNoWaitJobShopChains_mem_NP
  refine ⟨p, R, hR, (h _).mp onTime, fun w hw e => late ((h _).mpr ⟨w, hw, e⟩),
    fun w hw e => malformed ((h _).mpr ⟨w, hw, e⟩), fun w hw e => ?_⟩
  have hnil : twoProcessorUnitNoWaitJobShopChainsDec [] = false := rfl
  exact Bool.false_ne_true (hnil.symm.trans ((h []).mpr ⟨w, hw, e⟩))

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains
