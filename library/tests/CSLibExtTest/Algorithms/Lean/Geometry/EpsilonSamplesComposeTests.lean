/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EpsilonSamplesCompose
import Mathlib.Tactic.NormNum

/-!
# Tests for composing ε-samples

Four points 0, 1, 2 and 3 carry the two ranges {0, 1} and {2, 3}.

* The points 0 and 2 are a 0-sample of the four points.
* On the points 0 and 2, whose projected ranges are {0} and {2}, the point 0 alone is a
  1/2-sample.
* So the point 0 alone is a 1/2-sample of the four points, and no error below 1/2 works for it:
  the bound 0 + 1/2 is attained.

The first sample must have no repeated points. With the single range {0}, the points 0, 1, 1 and 1,
counted with multiplicity, are a 0-sample of the four points, and the points 0 and 1 are a
0-sample of the projection onto the points 0 and 1; but the points 0 and 1 are not an
ε-sample of the four points for any ε below 1/4.
-/

namespace CSLibExtTest.Algorithms.Lean.Geometry.EpsilonSamplesCompose

open Hypergraph

private def points : Finset ℕ := {0, 1, 2, 3}

private def low : Set ℕ := {0, 1}

private def high : Set ℕ := {2, 3}

private def evens : Finset ℕ := {0, 2}

-- The four points with the ranges {0, 1} and {2, 3}.
private def twoRanges : Hypergraph ℕ where
  vertexSet := points
  edgeSet := {low, high}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro t (rfl | rfl) a ha <;>
      simp only [low, high, points, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.coe_insert, Finset.coe_singleton] at ha ⊢ <;> omega

private theorem mem_edgeSet_twoRanges {r : Set ℕ} (hr : r ∈ twoRanges.edgeSet) :
    r = low ∨ r = high :=
  hr

open scoped Classical in
private theorem mass_points {r : Set ℕ} (hr : r = low ∨ r = high) :
    rangeMass points r = 1 / 2 := by
  rw [rangeMass_eq_card_filter]
  rcases hr with rfl | rfl
  · have : points.filter (· ∈ low) = {0, 1} := by
      ext a
      simp only [points, low, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [this]
    norm_num [points]
  · have : points.filter (· ∈ high) = {2, 3} := by
      ext a
      simp only [points, high, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [this]
    norm_num [points]

open scoped Classical in
private theorem mass_evens {r : Set ℕ} (hr : r = low ∨ r = high) :
    rangeMass evens (r ∩ evens) = 1 / 2 := by
  rw [rangeMass_eq_card_filter]
  rcases hr with rfl | rfl
  · have : evens.filter (· ∈ low ∩ (evens : Set ℕ)) = {0} := by
      ext a
      simp only [evens, low, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
        Finset.coe_singleton]
      omega
    rw [this]
    norm_num [evens]
  · have : evens.filter (· ∈ high ∩ (evens : Set ℕ)) = {2} := by
      ext a
      simp only [evens, high, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
        Finset.coe_singleton]
      omega
    rw [this]
    norm_num [evens]

open scoped Classical in
private theorem fraction_evens {r : Set ℕ} (hr : r = low ∨ r = high) :
    ((evens.val.filter (· ∈ r)).card : ℝ) / evens.val.card = 1 / 2 := by
  rw [← Finset.filter_val, Finset.card_val, Finset.card_val]
  rcases hr with rfl | rfl
  · have : evens.filter (· ∈ low) = {0} := by
      ext a
      simp only [evens, low, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [this]
    norm_num [evens]
  · have : evens.filter (· ∈ high) = {2} := by
      ext a
      simp only [evens, high, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [this]
    norm_num [evens]

-- The points 0 and 2 are a 0-sample of the four points.
private theorem isEpsilonSample_evens : twoRanges.IsEpsilonSample points 0 evens.val := by
  classical
  refine ⟨⟨0, by simp [points]⟩, subset_rfl, by norm_num, by simp [evens], fun a ha => ?_,
    fun r hr => ?_⟩
  · rw [Finset.mem_val] at ha
    simp only [evens, points, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    omega
  · have hr' := mem_edgeSet_twoRanges hr
    rw [mass_points hr', fraction_evens hr']
    norm_num

-- On the points 0 and 2, the point 0 alone is a 1/2-sample of the projected range space.
private theorem isEpsilonSample_zero :
    (twoRanges.restrict (evens : Set ℕ)).IsEpsilonSample evens (1 / 2) ({0} : Multiset ℕ) := by
  classical
  refine ⟨⟨0, by simp [evens]⟩, fun a ha => ⟨?_, ha⟩, by norm_num, by simp, fun a ha => ?_,
    fun r' hr' => ?_⟩
  · simp only [evens, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    change a ∈ (points : Set ℕ)
    simp only [points, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  · rw [Multiset.mem_singleton.1 ha]
    simp [evens]
  · obtain ⟨r, hr, rfl⟩ := hr'
    have hr' := mem_edgeSet_twoRanges hr
    rw [mass_evens hr', Multiset.filter_singleton]
    rcases hr' with rfl | rfl
    · rw [ite_eq_left (by simp [low, evens])]
      norm_num
    · rw [ite_eq_right (by simp [high, evens])]
      norm_num

-- So the point 0 alone is a 1/2-sample of the four points.
example : twoRanges.IsEpsilonSample points (1 / 2) ({0} : Multiset ℕ) := by
  have h := isEpsilonSample_evens.trans isEpsilonSample_zero (by norm_num)
  rwa [zero_add] at h

-- No error below 1/2 works for it: the range {0, 1} has mass 1/2 and holds the point 0.
example {ε : ℝ} (hε : ε < 1 / 2) : ¬ twoRanges.IsEpsilonSample points ε ({0} : Multiset ℕ) := by
  classical
  rintro ⟨-, -, -, -, -, h⟩
  have h₀ := h low (Or.inl rfl)
  rw [mass_points (Or.inl rfl), Multiset.filter_singleton, ite_eq_left (by simp [low])] at h₀
  norm_num at h₀
  linarith

private def zero : Set ℕ := {0}

private def lowPair : Finset ℕ := {0, 1}

-- The four points with the single range {0}.
private def oneRange : Hypergraph ℕ where
  vertexSet := points
  edgeSet := {zero}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro t ht a ha
    rw [Set.mem_singleton_iff] at ht
    subst ht
    simp only [zero, Set.mem_singleton_iff] at ha
    simp [ha, points]

open scoped Classical in
private theorem mass_zero : rangeMass points zero = 1 / 4 := by
  rw [rangeMass_eq_card_filter]
  have : points.filter (· ∈ zero) = {0} := by
    ext a
    simp only [points, zero, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_singleton_iff]
    omega
  rw [this]
  norm_num [points]

-- The points 0, 1, 1 and 1, counted with multiplicity, are a 0-sample of the four points.
private theorem isEpsilonSample_repeated :
    oneRange.IsEpsilonSample points 0 ({0, 1, 1, 1} : Multiset ℕ) := by
  classical
  refine ⟨⟨0, by simp [points]⟩, subset_rfl, by norm_num, by simp, fun a ha => ?_,
    fun r hr => ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    simp only [points, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [Set.mem_singleton_iff.1 hr, mass_zero]
    simp [zero, Multiset.insert_eq_cons, Multiset.filter_singleton]

-- The points 0 and 1 are a 0-sample of the projection onto the points 0 and 1.
private theorem isEpsilonSample_lowPair :
    (oneRange.restrict (lowPair : Set ℕ)).IsEpsilonSample lowPair 0 ({0, 1} : Multiset ℕ) := by
  classical
  refine ⟨⟨0, by simp [lowPair]⟩, fun a ha => ⟨?_, ha⟩, by norm_num, by simp, fun a ha => ?_,
    fun r' hr' => ?_⟩
  · simp only [lowPair, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    change a ∈ (points : Set ℕ)
    simp only [points, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    simp only [lowPair, Finset.mem_insert, Finset.mem_singleton]
    omega
  · obtain ⟨r, hr, rfl⟩ := hr'
    rw [Set.mem_singleton_iff.1 hr, rangeMass_eq_card_filter]
    have : lowPair.filter (· ∈ zero ∩ (lowPair : Set ℕ)) = {0} := by
      ext a
      simp only [lowPair, zero, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_inter_iff, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff]
      omega
    rw [this]
    simp [zero, lowPair, Multiset.insert_eq_cons, Multiset.filter_singleton]

-- But the points 0 and 1 are not an ε-sample of the four points for any ε below 1/4.
example {ε : ℝ} (hε : ε < 1 / 4) :
    ¬ oneRange.IsEpsilonSample points ε ({0, 1} : Multiset ℕ) := by
  classical
  rintro ⟨-, -, -, -, -, h⟩
  have h₀ := h zero rfl
  rw [mass_zero] at h₀
  simp [zero, Multiset.insert_eq_cons, Multiset.filter_singleton] at h₀
  norm_num at h₀
  linarith

end CSLibExtTest.Algorithms.Lean.Geometry.EpsilonSamplesCompose
