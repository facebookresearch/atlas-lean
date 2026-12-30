/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.SequenceFormMixed

/-! Examples for realization plans of mixed strategies.

The tree: one player moves twice at the same information set, so the player forgets the first
move and does not have perfect recall. Every hypothesis of the theorems used is proved:

* the realization plan of every mixed strategy is a sequence flow, without perfect recall;
* for the behavior strategy choosing each action with probability `1/2`, the sequence "first
  `true`, then `false`" has behavior realization probability `1/4`, while its product mixture of
  pure plans gives it probability `0`: a pure plan chooses one action at the information set.
  Without perfect recall the two realization plans differ. -/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.SequenceFormMixed

open MathlibExt.GameTheory ExtensiveFormGame

noncomputable section

/-- One player, one information set, Boolean actions. -/
abbrev G := ExtensiveFormGame Unit (fun _ => Unit) (fun _ _ => Bool)

/-- The player moves twice at the same information set. -/
def twice : G := .decision () () fun _ => .decision () () fun _ => .terminal fun _ => 0

/-- The sequence of the terminal history "first true, then false". -/
def trueFalse : List (OwnMove (fun (_ : Unit) (_ : Unit) => Bool) ()) :=
  [⟨(), true⟩, ⟨(), false⟩]

theorem trueFalse_mem : trueFalse ∈ twice.sequenceSet () := by
  unfold sequenceSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨(some ⟨true, (some ⟨false, PUnit.unit⟩ :
    Option (Σ _ : Bool, (ExtensiveFormGame.terminal fun _ => 0 : G).Occurrence))⟩ :
      Option (Σ _ : Bool, (ExtensiveFormGame.decision () () fun _ =>
        ExtensiveFormGame.terminal fun _ => 0 : G).Occurrence)), rfl⟩

/-- The realization plan of every mixed strategy is a sequence flow. -/
theorem isSequenceFlow_twice (μ : MixedStrategy (fun (_ : Unit) (_ : Unit) => Bool) ()) :
    twice.IsSequenceFlow () (twice.mixedSequenceVector () μ) :=
  isSequenceFlow_mixedSequenceVector twice () μ

/-- The behavior strategy that chooses each action with probability $1/2$. -/
def half : BehaviorStrategy (fun (_ : Unit) (_ : Unit) => Bool) () :=
  fun _ => PMF.ofFintype (fun _ => (2 : ENNReal)⁻¹) (by
    simpa using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)

theorem sequenceVector_half :
    twice.sequenceVector () half ⟨trueFalse, trueFalse_mem⟩ = 1 / 4 := by
  simp only [sequenceVector, trueFalse, half, ownReach_cons, ownReach_nil, PMF.ofFintype_apply,
    mul_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

theorem mixedSequenceVector_half :
    twice.mixedSequenceVector () (behaviorToMixed half) ⟨trueFalse, trueFalse_mem⟩ = 0 := by
  have hempty : {s : PureStrategy (fun (_ : Unit) (_ : Unit) => Bool) () |
      Consistent s trueFalse} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun s (hs : Consistent s trueFalse) => ?_
    have h1 := hs ⟨(), true⟩ (by simp [trueFalse])
    have h2 := hs ⟨(), false⟩ (by simp [trueFalse])
    simp only at h1 h2
    rw [h1] at h2
    exact Bool.true_eq_false.mp h2 |>.elim
  simp [mixedSequenceVector, seqMass, hempty]

/-- Without perfect recall, the realization plan of the product mixture of a behavior strategy
can differ from the realization plan of the behavior strategy. -/
theorem mixedSequenceVector_ne_sequenceVector :
    twice.mixedSequenceVector () (behaviorToMixed half) ≠ twice.sequenceVector () half := by
  intro h
  have := congrFun h ⟨trueFalse, trueFalse_mem⟩
  rw [mixedSequenceVector_half, sequenceVector_half] at this
  norm_num at this

end

end MathlibExtTest.GameTheory.ExtensiveFormGame.SequenceFormMixed
