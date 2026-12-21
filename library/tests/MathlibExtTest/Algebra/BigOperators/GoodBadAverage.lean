/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.BigOperators.GoodBadAverage

-- Gaudron and Rémond's shape: `N^{2g}` points, `t_N` of them bad, `f ≥ a` off them and `f ≥ -X`
-- on them, with the proportion `t_N / N^{2g}`.
example {α : Type*} [DecidableEq α] (s t : Finset α) (hts : t ⊆ s) (hs : s.Nonempty)
    (f : α → ℝ) (a X : ℝ) (hgood : ∀ x ∈ s \ t, a ≤ f x) (hbad : ∀ x ∈ t, -X ≤ f x) :
    a * (1 - (t.card : ℝ) / s.card) - X * ((t.card : ℝ) / s.card) ≤
      (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x :=
  Finset.sub_mul_le_average_of_le_of_le s t hts hs f a X hgood hbad

-- No bad points: the average is at least `a`.
example {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (a : ℝ)
    (h : ∀ x ∈ s, a ≤ f x) : a ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
  have := Finset.sub_mul_le_average_of_le_of_le s ∅ (Finset.empty_subset s) hs f a 0
    (fun x hx => h x (Finset.mem_sdiff.1 hx).1) (by simp)
  simpa using this

-- A concrete instance: on `{0, 1, 2, 3}` with the bad point `3`.
example : (2 : ℝ) * (1 - 1 / 4) - 8 * (1 / 4) ≤
    ((Finset.range 4).card : ℝ)⁻¹ * ∑ x ∈ Finset.range 4, (if x = 3 then (-8 : ℝ) else 2) := by
  have := Finset.sub_mul_le_average_of_le_of_le (Finset.range 4) {3} (by decide)
    ⟨0, by simp⟩ (fun x => if x = 3 then (-8 : ℝ) else 2) 2 8
    (fun x hx => by simp [Finset.mem_sdiff] at hx; simp [hx.2]) (fun x hx => by simp at hx; simp [hx])
  simpa using this

#print axioms Finset.sub_mul_le_average_of_le_of_le
