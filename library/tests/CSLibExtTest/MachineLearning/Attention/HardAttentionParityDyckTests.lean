/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.HardAttentionParityDyck

@[expose] public section

/-!
# Tests for the limits of hard-attention transformers

* The languages of Hahn's hard-attention transformers are not the even-parity language, with or
  without the empty string, nor the Dyck language over two bracket pairs.
* The transformers are not trivial: one layer with one head recognizes the binary strings that
  contain a one.
-/

open Cslib.ChomskySchutzenbergerWanted
open Cslib.MachineLearning.TransformerRecognizer

namespace CSLibExtTest.MachineLearning.Attention.HardAttentionParityDyckTests

/-- No hard-attention transformer has the strings with an even number of ones as its language. -/
theorem language_ne_even {k m L H : ℕ} (T : HahnTransformer Bool k m L H) :
    T.language .hard ≠ {w | Even (w.count true)} := fun h =>
  HahnTransformer.hard_not_recognizes_parity_or_dyck.1 T fun w _ => by rw [h]; rfl

/-- No hard-attention transformer has the nonempty strings with an even number of ones as its
language. -/
theorem language_ne_even_nonempty {k m L H : ℕ} (T : HahnTransformer Bool k m L H) :
    T.language .hard ≠ {w | w ≠ [] ∧ Even (w.count true)} := fun h =>
  HahnTransformer.hard_not_recognizes_parity_or_dyck.1 T fun w hw => by
    rw [h]
    exact and_iff_right hw

/-- No hard-attention transformer has the Dyck words over two bracket pairs as its language. -/
theorem language_ne_dyck {k m L H : ℕ} (T : HahnTransformer (Fin 2 × Bool) k m L H) :
    T.language .hard ≠ dyckLanguage 2 := fun h =>
  HahnTransformer.hard_not_recognizes_parity_or_dyck.2.2 T fun w _ => by
    rw [h]
    exact Iff.rfl

/-- One layer with one head that attends to a one if there is one. -/
noncomputable def containsOne : HahnTransformer Bool 1 1 1 1 where
  embed s := fun _ => if s = some true then 1 else 0
  pos := 0
  combine v _ := v
  score _ _ _ y := y 0
  act _ b := b 0
  out y := decide (0 < y 0)

/-- With hard attention, `containsOne` recognizes the binary strings that contain a one. -/
theorem containsOne_language : containsOne.language .hard = {w | true ∈ w} := by
  ext w
  let y : Fin (w.length + 1) → Fin 1 → ℝ :=
    fun i _ => if endMarked w i = some true then 1 else 0
  have hsum : ∑ j, HahnAttention.hard.weights (fun j => y j 0) j • y j =
      uniqueHardPool y fun j => y j 0 := by
    simp [HahnAttention.weights, uniqueHardPool, ite_smul]
  have h : containsOne.Accepts .hard w ↔ 0 < uniqueHardPool y (fun j => y j 0) 0 := by
    change decide (0 < (∑ j, HahnAttention.hard.weights (fun j => y j 0) j • y j) 0) = true ↔ _
    rw [hsum, decide_eq_true_iff]
  change containsOne.Accepts .hard w ↔ true ∈ w
  rw [h]
  unfold uniqueHardPool TieBreak.select
  have hmem := Finset.min'_mem _
    (bestPositions_nonempty (Finset.univ_nonempty (α := Fin (w.length + 1))) fun j => y j 0)
  have hmax := (Finset.mem_filter.mp hmem).2
  constructor
  · intro hpos
    simp only [y] at hpos
    split_ifs at hpos with hj
    · exact List.mem_of_getElem? hj
    · exact absurd hpos (lt_irrefl 0)
  · intro hw
    obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hw
    refine lt_of_lt_of_le ?_ (hmax ⟨i, by omega⟩ (Finset.mem_univ _))
    simp [y, endMarked, hi, hiw]

end CSLibExtTest.MachineLearning.Attention.HardAttentionParityDyckTests
