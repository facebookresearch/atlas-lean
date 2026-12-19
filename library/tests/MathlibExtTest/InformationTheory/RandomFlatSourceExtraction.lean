/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomFlatSourceExtraction

open InformationTheory.RandomFlatSource MeasureTheory Finset Real

-- Two distinct input atoms out of three, with the third entry never queried. For the
-- singleton output event {true}, threshold 1/2 above the mean is met exactly if both hit.
-- Two of the eight FULL tables satisfy this (not just one table, since the third bit is free).
private def src : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
example : (tableLaw (Fin 3) Bool).real {f | (1 : ℝ) ≤
    (output src f).toMeasure.real (({true} : Finset Bool) : Set Bool)} = 1 / 4 := by
  let B := (univ : Finset (Fin 3 → Bool)).filter (fun f ↦ f 0 = true ∧ f 1 = true)
  have he : {f | (1 : ℝ) ≤ (output src f).toMeasure.real (({true} : Finset Bool) : Set Bool)} =
      (B : Set (Fin 3 → Bool)) := by
    ext f
    change 1 ≤ (output src f).toMeasure.real _ ↔ f ∈ B
    rw [output_event, card_filter, Fin.sum_univ_two]
    cases h₀ : f 0 <;> cases h₁ : f 1 <;>
      norm_num [src, Fin.castLEEmb_apply, B, h₀, h₁]
  rw [he, table_event, show B.card = 2 by decide]; norm_num

-- K=64, M=4, e=1/4. The dyadic criterion is exactly at m+2b=k; it still yields exp(−4).
example : (tableLaw (Fin 64) (Fin 4)).real {f | (1 / 4 : ℝ) <
    error (Function.Embedding.refl (Fin 64)) f} ≤ exp (-4) := by
  have h := dyadic (X := Fin 64) (Y := Fin 4) 6 2 2 (by decide) (by decide)
    (Function.Embedding.refl (Fin 64))
  norm_num at h ⊢; exact h

-- Quantifiers reversed: any fixed function on four inputs has a constant two-point support.
example (f : Fin 4 → Bool) : ∃ (x : Fin 2 ↪ Fin 4) (b : Bool), output x f = PMF.pure b :=
  adversarial_bit (by decide) f
