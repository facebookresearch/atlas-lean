/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NormalNumber.Binary
import Mathlib.Tactic.NormNum

open Filter MeasureTheory
open scoped Topology

namespace MetaMathlibExt.NormalNumber

-- All finite words have the stated frequency along the same almost-everywhere set.
example :
    ∀ᵐ s : ℕ → Fin 2 ∂Measure.infinitePi
        (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))),
      ∀ (k : ℕ) (w : Fin k → Fin 2),
        Tendsto (fun n : ℕ ↦
          (((Finset.range n).filter (fun i ↦ ∀ j : Fin k, s (i + j) = w j)).card : ℝ) / n)
          atTop (𝓝 (1 / (2 : ℝ) ^ k)) :=
  ae_tendsto_binaryWordFrequency

-- The word 11 has frequency 1/4 when occurrences at consecutive starts are counted.
example :
    ∀ᵐ s : ℕ → Fin 2 ∂Measure.infinitePi
        (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))),
      Tendsto (fun n : ℕ ↦
        (((Finset.range n).filter (fun i ↦ s i = 1 ∧ s (i + 1) = 1)).card : ℝ) / n)
        atTop (𝓝 (1 / 4)) := by
  filter_upwards [ae_tendsto_binaryWordFrequency] with s hs
  have h := hs 2 (fun _ ↦ 1)
  norm_num [Fin.forall_fin_succ] at h
  exact h

-- The all-zero stream has no one-letter word consisting of a one.
example :
    ¬ Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter (fun i ↦
        ∀ j : Fin 1, (fun _ : ℕ ↦ (0 : Fin 2)) (i + j) = (fun _ : Fin 1 ↦ 1) j)).card : ℝ) / n)
      atTop (𝓝 (1 / (2 : ℝ) ^ 1)) := by
  intro h
  simp at h

-- The empty word occurs at every start, including in a constant stream.
example (s : ℕ → Fin 2) (w : Fin 0 → Fin 2) :
    Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter (fun i ↦ ∀ j : Fin 0, s (i + j) = w j)).card : ℝ) / n)
      atTop (𝓝 1) := by
  have h (n : ℕ) :
      (((Finset.range n).filter (fun i ↦ ∀ j : Fin 0, s (i + j) = w j)).card : ℝ) = n := by
    simp
  simp only [h]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  exact (div_self hn').symm

example : ∃ x ∈ Set.Ioo (0 : ℝ) 1, IsNormalInBase 2 x :=
  exists_isNormalInBase_two

example : ∃ x ∈ Set.Ioo (0 : ℝ) 1, IsSimplyNormalInBase 2 x := by
  obtain ⟨x, hx, hnormal⟩ := exists_isNormalInBase_two
  exact ⟨x, hx, hnormal.isSimplyNormalInBase⟩

end MetaMathlibExt.NormalNumber
