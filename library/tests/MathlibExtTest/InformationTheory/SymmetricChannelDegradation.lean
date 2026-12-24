/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SymmetricChannelDegradation
import Mathlib.Tactic

open InformationTheory Finset
open MathlibExt.Probability.MarkovMixing

-- Uninformative rows are included: the extracted bit-flip channel has crossover one half.
example {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (pn : ∑ y, p y = 1) :
    ∃ t : Y → ℝ, (∀ y, t y ∈ Set.Icc 0 1) ∧ (∑ y, p y * t y) = 1 / 2 ∧
      (∑ y, p y * (1 - t y)) = 1 / 2 := by
  simpa [tvDist] using (symmetric_channel_degradation p p hp hp pn pn (Equiv.refl Y)
    (fun _ => rfl) (fun _ => rfl)).2.1

-- Equal rows: the erasure channel always erases, and the common law is the row itself.
example {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (pn : ∑ y, p y = 1) :
    ∃ c : Y → ℝ, ((∀ y, 0 ≤ c y) ∧ (∑ y, c y) = 1) ∧ ∀ y, p y = c y := by
  obtain ⟨c, _, _, hc, -, -, h⟩ := (symmetric_channel_degradation p p hp hp pn pn (Equiv.refl Y)
    (fun _ => rfl) (fun _ => rfl)).2.2
  exact ⟨c, hc, fun y => by simpa [tvDist] using (h y).1⟩

-- Disjoint point masses: zero crossover and no erasure.
example : let p : Fin 2 → ℝ := ![1, 0]; let q : Fin 2 → ℝ := ![0, 1]
    (∃ t : Fin 2 → ℝ, (∀ y, t y ∈ Set.Icc 0 1) ∧ (∑ y, p y * t y) = 0 ∧
      (∑ y, q y * (1 - t y)) = 0) ∧
    ∃ c u v : Fin 2 → ℝ, ∀ y, p y = 0 * c y + 1 * u y ∧ q y = 0 * c y + 1 * v y := by
  intro p q
  have hs : tvDist p q = 1 := by
    rw [tvDist_eq_sum_abs_sub_div_two]; simp [p, q, Fin.sum_univ_two]
  have h := symmetric_channel_degradation p q (fun y => by fin_cases y <;> simp [p])
    (fun y => by fin_cases y <;> simp [q]) (by simp [p, Fin.sum_univ_two])
    (by simp [q, Fin.sum_univ_two]) (Equiv.swap 0 1)
    (fun y => by fin_cases y <;> simp [p, q]) (fun y => by fin_cases y <;> simp [p, q])
  simp only [hs] at h
  obtain ⟨-, ⟨t, ht, h1, h2⟩, c, u, v, -, -, -, hr⟩ := h
  exact ⟨⟨t, ht, by simpa using h1, by simpa using h2⟩, c, u, v, fun y => by simpa using hr y⟩

-- An interior case with a positive-mass tie at the last output: `s = 1/4`, crossover `3/8`
-- for both rows, and erasure weight `3/4` in both row reconstructions.
example : let p : Fin 3 → ℝ := ![1/2, 1/4, 1/4]; let q : Fin 3 → ℝ := ![1/4, 1/2, 1/4]
    (∃ t : Fin 3 → ℝ, (∀ y, t y ∈ Set.Icc 0 1) ∧ (∑ y, p y * t y) = 3/8 ∧
      (∑ y, q y * (1 - t y)) = 3/8) ∧
    ∃ c u v : Fin 3 → ℝ, ∀ y, p y = 3/4 * c y + 1/4 * u y ∧ q y = 3/4 * c y + 1/4 * v y := by
  intro p q
  have hs : tvDist p q = 1/4 := by
    rw [tvDist_eq_sum_abs_sub_div_two]; simp [p, q, Fin.sum_univ_three]; norm_num [abs_of_pos]
  have h := symmetric_channel_degradation p q (fun y => by fin_cases y <;> norm_num [p])
    (fun y => by fin_cases y <;> norm_num [q]) (by norm_num [p, Fin.sum_univ_three])
    (by norm_num [q, Fin.sum_univ_three]) (Equiv.swap 0 1)
    (fun y => by fin_cases y <;> simp [p, q, Equiv.swap_apply_of_ne_of_ne])
    (fun y => by fin_cases y <;> simp [p, q, Equiv.swap_apply_of_ne_of_ne])
  simp only [hs] at h
  obtain ⟨-, ⟨t, ht, h1, h2⟩, c, u, v, -, -, -, hr⟩ := h
  refine ⟨⟨t, ht, by rw [h1]; norm_num, by rw [h2]; norm_num⟩, c, u, v, fun y => ?_⟩
  obtain ⟨a, b⟩ := hr y; norm_num at a b; exact ⟨a, b⟩
