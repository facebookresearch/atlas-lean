/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.RealizableSampleCodes
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.List

/-! # Realizable codes for an explicit computable sample encoding -/

namespace Cslib.MachineLearning.PACLearning

-- Encode a pair by doubling its input and adding its label, then encode the list.
private def pairCode : ℕ × Bool ≃ ℕ :=
  (Equiv.prodComm ℕ Bool).trans Equiv.boolProdNatEquivNat

private def sampleCode : List (ℕ × Bool) ≃ ℕ :=
  (Equiv.listEquivOfEquiv pairCode).trans Equiv.listNatEquivNat

private lemma computable_sampleCode : Computable sampleCode := by
  have hp : Primrec pairCode := by
    have h : Primrec (fun z : ℕ × Bool ↦ cond z.2 (2 * z.1 + 1) (2 * z.1)) :=
      Primrec.cond Primrec.snd (Primrec.nat_double_succ.comp Primrec.fst)
        (Primrec.nat_double.comp Primrec.fst)
    apply h.of_eq
    rintro ⟨n, _ | _⟩
    · exact (Nat.bit_false_apply n).symm
    · exact (Nat.bit_true_apply n).symm
  have hm : Primrec (fun S : List (ℕ × Bool) ↦ S.map pairCode) :=
    Primrec.list_map (g := fun _ ↦ pairCode) Primrec.id (hp.comp Primrec.snd).to₂
  exact (Primrec.encode.comp hm).to_comp

-- Zero codes the empty list. It needs a witness even though there are no labels.
example : 0 ∉ realizableSampleCodes sampleCode computable_sampleCode ∅ (by simp) := by
  rw [← show sampleCode [] = 0 by decide, nil_mem_realizableSampleCodes]
  simp

example : 0 ∈ realizableSampleCodes sampleCode computable_sampleCode {fun _ ↦ true}
    (by simpa using Computable.const (α := ℕ) true) := by
  rw [← show sampleCode [] = 0 by decide, nil_mem_realizableSampleCodes]
  exact Set.singleton_nonempty _

-- The singleton version space keeps its predictor through repeated equal labels.
example : sampleCode [(7, false), (7, false)] ∈ realizableSampleCodes sampleCode
    computable_sampleCode (↑({fun _ ↦ false} : Finset (ℕ → Bool)))
    (by simpa using Computable.const (α := ℕ) false) := by
  rw [mem_realizableSampleCodes_finset_iff]
  exact ⟨fun _ ↦ false, by simp [Halving.versionSpace]⟩

-- Even all computable hypotheses together cannot realize conflicting labels.
example : sampleCode [(3, true), (8, false), (3, false)] ∉
    realizableSampleCodes sampleCode computable_sampleCode {h | Computable h} (fun _ h ↦ h) := by
  rw [realizableSampleCodes_eq_image, Set.mem_image_equiv, sampleCode.symm_apply_apply]
  rintro ⟨h, _, ha⟩
  have ht : h 3 = true := ha (3, true) (by simp)
  have hf : h 3 = false := ha (3, false) (by simp)
  cases ht.symm.trans hf

end Cslib.MachineLearning.PACLearning
