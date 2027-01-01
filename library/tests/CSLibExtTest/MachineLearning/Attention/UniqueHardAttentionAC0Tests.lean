/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.UniqueHardAttentionAC0
public import Mathlib.Tactic.Linarith

/-!
# Tests for unique-hard-attention transformers in AC⁰

* A generalized unique hard attention transformer with one layer and one head accepts exactly the
  words over `Bool` that contain `true`. Written with one bit per symbol, its language is therefore
  in `AC0`: this applies the theorem to a transformer that attends.
* There is a unique hard attention transformer of dimension `1` without layers, so the second part
  of the theorem is not vacuous.
* With `0` bits per symbol the encoding of a one-letter alphabet is still injective, but the encoded
  language no longer tells words apart: `0 < s` is needed in `encodedLanguage_encodeWord`.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.Attention.UniqueHardAttentionAC0Tests

open Cslib.MachineLearning.TransformerRecognizer Cslib.Complexity.Classes

/-- One bit per symbol of `Bool`. -/
def bit (b : Bool) : Fin 1 → Bool := fun _ => b

/-- Distinct symbols have distinct bits. -/
theorem bit_injective : Function.Injective bit := fun _ _ h => congrFun h 0

/-- With one bit per symbol of `Bool`, every word is its own encoding. -/
theorem encodeWord_bit (w : List Bool) : encodeWord bit w = w := by
  simp [encodeWord, bit]

/-- A transformer whose single head attends to the leftmost symbol `true`, if there is one. -/
noncomputable def searchTrue : GeneralizedTransformer Bool Bool 1 1 where
  input σ _ _ := σ = some true
  score _ _ _ b := if b then 1 else 0
  pool _ _ y a := uniqueHardPool y a
  act _ _ b := b 0
  out := id

/-- `searchTrue` is a generalized unique hard attention transformer. -/
theorem searchTrue_isGUHAT : searchTrue.IsGUHAT := fun _ _ _ _ => rfl

/-- `searchTrue` accepts exactly the words that contain `true`. -/
theorem searchTrue_accepts (w : List Bool) : searchTrue.Accepts w ↔ true ∈ w := by
  let y : Fin (w.length + 1) → Bool := fun j => endMarked w j = some true
  let a : Fin (w.length + 1) → ℝ := fun j => if y j then 1 else 0
  have hy : searchTrue.Accepts w ↔ uniqueHardPool y a = true := by
    simp [GeneralizedTransformer.Accepts, GeneralizedTransformer.activations, searchTrue, y, a]
  have hpool : ∀ b, uniqueHardPool y a = b → ∃ j, y j = b ∧ ∀ j', a j' ≤ a j := by
    intro b hb
    obtain ⟨j, _, hj, h⟩ := (maskedUniqueHardPool_eq_iff (μ := .none) (i := 0)).mp hb
    exact ⟨j, hj, fun j' => (h j' (Finset.mem_univ j')).1⟩
  rw [hy]
  constructor
  · intro h
    obtain ⟨j, hj, _⟩ := hpool true h
    exact List.mem_of_getElem? (of_decide_eq_true hj)
  · intro h
    by_contra hne
    obtain ⟨j, hj, hmax⟩ := hpool false (Bool.eq_false_iff.mpr hne)
    obtain ⟨i, hi, hw⟩ := List.getElem_of_mem h
    have hyi : y ⟨i, by omega⟩ = true := by simp [y, endMarked, hi, hw]
    have := hmax ⟨i, by omega⟩
    simp only [a, hj, hyi, ite_true, Bool.false_eq_true, ite_false] at this
    linarith

/-- The language of the bitstrings that contain a true bit is in `AC0`. -/
theorem any_mem_AC0 : (fun x : List Bool => decide (true ∈ x)) ∈ AC0 := by
  have h := (uniqueHardAttention_encodedLanguage_mem_AC0 bit_injective).1 _ searchTrue
    searchTrue_isGUHAT
  convert h using 1
  funext x
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← searchTrue_accepts]
  conv_rhs => rw [← encodeWord_bit x]
  exact (encodedLanguage_encodeWord bit_injective Nat.one_pos searchTrue.language x).symm

/-- There is a unique hard attention transformer of dimension `1` without layers. -/
theorem exists_isUHAT :
    ∃ T : GeneralizedTransformer Bool (Fin 1 → ℚ) 0 1, T.IsUHAT := by
  classical
  refine ⟨{ input := fun _ _ _ => 0, score := fun k => k.elim0,
            pool := maskedUniqueHardPool .past, act := fun k => k.elim0,
            out := fun y => decide ((1 : ℝ) / 2 ≤ Cslib.MachineLearning.softmax (fun c =>
              (((ReLUNet.affine 0 0 : ReLUNet ℚ 1 2).eval y c : ℚ) : ℝ)) 1) },
    ⟨⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => by simp⟩, fun k => k.elim0, fun k => k.elim0,
      ReLUNet.affine 0 0, fun y => ?_⟩, .past, fun _ _ _ _ => rfl⟩
  congr

/-- With `0` bits per symbol, the encoded language of `{[()]}` holds of the encoding of the empty
word. -/
theorem encodedLanguage_zero_bits :
    encodedLanguage (fun (_ : Unit) (t : Fin 0) => t.elim0) {[()]}
      (encodeWord (fun (_ : Unit) (t : Fin 0) => t.elim0) []) = true := by
  simp [encodedLanguage, encodeWord]

end CSLibExtTest.MachineLearning.Attention.UniqueHardAttentionAC0Tests
