/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.TransformerRecognizers
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the transformer language recognizers

* Hahn's hard and soft attention weights are probability vectors over the row.
* Unique hard attention selects the leftmost position when all scores tie.
* A feedforward ReLU network with one hidden layer computes `|x| = max x 0 + max (-x) 0`.
* A generalized transformer with no layers accepts a word exactly when its output function holds
  at the initial activation of the end-of-sequence symbol.
* A masked hard-attention transformer with no layers, embedding `true ↦ 1` and `false ↦ -1` and
  the identity readout accepts exactly the nonempty words over `Bool` that end in `true`; in
  particular it rejects the empty word.
-/

set_option autoImplicit false

open Cslib.MachineLearning
open Cslib.MachineLearning.TransformerRecognizer

namespace CSLibExtTest.MachineLearning.Attention.TransformerRecognizersTests

/-- Hahn's hard attention weights sum to one over the row. -/
theorem sum_weights_hard {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ j, HahnAttention.hard.weights a j = 1 := by
  simp [HahnAttention.weights]

/-- Hahn's soft attention weights sum to one over the row. -/
theorem sum_weights_soft {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ j, HahnAttention.soft.weights a j = 1 :=
  sum_softmax a

/-- When all scores tie, unique hard attention selects the first position. -/
theorem uniqueHardPool_const {A : Type*} {n : ℕ} (y : Fin (n + 1) → A) (c : ℝ) :
    uniqueHardPool y (fun _ => c) = y 0 := by
  have h : bestPositions (Finset.univ : Finset (Fin (n + 1))) (fun _ => c) = Finset.univ := by
    ext j
    simp [bestPositions]
  unfold uniqueHardPool TieBreak.select
  congr 1
  simp only [h]
  exact le_antisymm (Finset.min'_le _ _ (Finset.mem_univ 0)) (Fin.zero_le _)

/-- A network with one hidden layer of two ReLU units computing `|x|`. -/
def absNet : ReLUNet ℚ 1 1 :=
  .layer !![1; -1] 0 (.affine !![1, 1] 0)

/-- The network `absNet` computes the absolute value. -/
theorem absNet_eval (x : ℚ) : absNet.eval ![x] 0 = |x| := by
  simp [absNet, ReLUNet.eval, dotProduct, Fin.sum_univ_two]

/-- A generalized transformer with no layers accepts a word exactly when its output function
holds at the initial activation of the end-of-sequence symbol. -/
theorem accepts_zero_layers {α A : Type*} {H : ℕ} (T : GeneralizedTransformer α A 0 H)
    (w : List α) :
    T.Accepts w ↔ T.out (T.input none (w.length + 1) (w.length + 1)) = true := by
  simp [GeneralizedTransformer.Accepts, GeneralizedTransformer.activations, endMarked]

/-- A masked hard-attention transformer with no layers, reading the sign of the last symbol. -/
def lastTrue : MaskedHardAttentionTransformer Bool 1 where
  emb b := fun _ => if b then 1 else -1
  layers := []
  readout := fun _ => 1

/-- `lastTrue` accepts a nonempty word exactly when it ends in `true`. -/
theorem lastTrue_accepts (w : List Bool) (hw : w ≠ []) :
    lastTrue.Accepts w ↔ w.getLast hw = true := by
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hlast : w[w.length - 1] = w.getLast hw := (List.getLast_eq_getElem hw).symm
  simp only [MaskedHardAttentionTransformer.Accepts, MaskedHardAttentionTransformer.output,
    lastTrue, List.foldl_nil, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, one_mul]
  change (∃ _ : 0 < w.length, (0 : ℝ) ≤ if w[w.length - 1] = true then 1 else -1) ↔ _
  rw [hlast]
  cases w.getLast hw <;> simp [hpos]

/-- `lastTrue` rejects the empty word. -/
theorem lastTrue_not_accepts_nil : ¬ lastTrue.Accepts [] := by
  simp [MaskedHardAttentionTransformer.Accepts]

end CSLibExtTest.MachineLearning.Attention.TransformerRecognizersTests
