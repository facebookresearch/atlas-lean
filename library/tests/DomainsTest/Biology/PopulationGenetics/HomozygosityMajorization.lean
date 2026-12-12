/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.HomozygosityMajorization
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.NormNum

/-! # Regression checks for the majorization bounds on homozygosity

Frequency vectors with largest frequency `M = 1/2` and `M = 2/5`: for `M = 1/2` the greedy vector
is `(1/2, 1/2, 0, …)` and the even vector with three alleles is `(1/2, 1/4, 1/4, 0, …)`; for
`M = 2/5` the greedy vector is `(2/5, 2/5, 1/5, 0, …)`. -/

namespace DomainsTest.Biology.PopulationGenetics.HomozygosityMajorization

open Domains.Biology.PopulationGenetics.HomozygosityMajorization

/-- `⌊1/(1/2)⌋ = 2` and `{1/(1/2)} = 0`. -/
lemma floor_fract_half : ⌊1 / (1 / 2 : ℝ)⌋ = 2 ∧ Int.fract (1 / (1 / 2 : ℝ)) = 0 := by
  norm_num

/-- `⌊1/(2/5)⌋ = 2`, `⌈1/(2/5)⌉ = 3` and `{1/(2/5)} = 1/2`. -/
lemma floor_ceil_fract_two_fifths :
    ⌊1 / (2 / 5 : ℝ)⌋ = 2 ∧ ⌈1 / (2 / 5 : ℝ)⌉ = 3 ∧ Int.fract (1 / (2 / 5 : ℝ)) = 1 / 2 := by
  have hf : ⌊1 / (2 / 5 : ℝ)⌋ = 2 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨hf, Int.ceil_eq_iff.2 ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [← Int.self_sub_floor, hf]
  norm_num

/-- Every frequency vector whose most frequent allele has frequency `1/2` has homozygosity at
most `1/2` (item 1 with `f(x) = x ^ 2`). -/
example (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p)
    (hfin : (Function.support p).Finite) (hsum : ∑ᶠ i, p i = 1) (hM : p 0 = 1 / 2) :
    ∑ᶠ i, p i ^ 2 ≤ 1 / 2 := by
  have h := (majorization_bounds_of_most_frequent_allele.1 (fun x : ℝ => x ^ 2)
    (convexOn_pow 2) (by norm_num) (fun x _ => sq_nonneg x) p hp hanti hfin hsum).2
  rw [hM, floor_fract_half.1, floor_fract_half.2] at h
  norm_num at h
  exact h

/-- Every frequency vector with at most three alleles whose most frequent allele has frequency
`1/2` has homozygosity between `(1/2) ^ 2 + 2 * (1/4) ^ 2 = 3/8` and `1/2` (item 3 with
`f(x) = x ^ 2`). -/
example (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p) (hvan : ∀ i, 3 ≤ i → p i = 0)
    (hsum : ∑ᶠ i, p i = 1) (hM : p 0 = 1 / 2) :
    3 / 8 ≤ ∑ᶠ i, p i ^ 2 ∧ ∑ᶠ i, p i ^ 2 ≤ 1 / 2 := by
  have h := majorization_bounds_of_most_frequent_allele.2.2.1 (fun x : ℝ => x ^ 2)
    (convexOn_pow 2) (by norm_num) (fun x _ => sq_nonneg x) 3 (by norm_num) p hp hanti hvan hsum
  rw [hM, floor_fract_half.1, floor_fract_half.2] at h
  norm_num at h
  exact h

/-- For `M = 2/5` the greedy vector of item 2 is `(2/5, 2/5, 1/5, 0, …)`, whose homozygosity
`9/25` is the bound `⌊5/2⌋ * (2/5) ^ 2 + ({5/2} * (2/5)) ^ 2`, equal to
`1 - M * (K - 1) * (2 - K * M)` with `K = 3` (items 2 and 6). -/
example (M : ℝ) (hM : M = 2 / 5) (g : ℕ → ℝ) (hg : ∀ i, g i = if (i : ℤ) + 1 < ⌈1 / M⌉ then M
    else if (i : ℤ) + 1 = ⌈1 / M⌉ then 1 - (⌈1 / M⌉ - 1) * M else 0) :
    g 2 = 1 / 5 ∧ ∑ᶠ i, g i ^ 2 = 9 / 25 ∧
      1 - M * (⌈1 / M⌉ - 1) * (2 - ⌈1 / M⌉ * M) = 9 / 25 := by
  obtain ⟨hfl, hce, hfr⟩ := floor_ceil_fract_two_fifths
  have h := (majorization_bounds_of_most_frequent_allele.2.1 (fun x : ℝ => x ^ 2) (by norm_num)
    M (by rw [hM]; norm_num) (by rw [hM]; norm_num) g hg).2.2.2.2.2
  have h6 := majorization_bounds_of_most_frequent_allele.2.2.2.2.2.1 M (by rw [hM]; norm_num)
    (by rw [hM]; norm_num)
  subst hM
  rw [hfl, hfr] at h h6
  refine ⟨?_, by rw [h]; norm_num, by rw [← h6]; norm_num⟩
  rw [hg, hce]
  norm_num

/-- The even vector `(1/2, 1/4, 1/4, 0, …)` with three alleles attains the lower bound
`(3 * (1/2) ^ 2 - 2 * (1/2) + 1) / 2 = 3/8` of item 7 (items 4 and 7). -/
example (u : ℕ → ℝ) (hu : ∀ i, u i = if i = 0 then 1 / 2 else if i < 3 then (1 - 1 / 2) / (3 - 1)
    else 0) :
    ∑ᶠ i, u i ^ 2 = ((3 : ℕ) * (1 / 2) ^ 2 - 2 * (1 / 2) + 1) / ((3 : ℕ) - 1) := by
  obtain ⟨hnn, hanti, hvan, hsum, h0, -⟩ :=
    majorization_bounds_of_most_frequent_allele.2.2.2.1 (fun x : ℝ => x ^ 2) (by norm_num) 3
      (by norm_num) (1 / 2) (by norm_num) (by norm_num) u (by exact_mod_cast hu)
  have h7 := (majorization_bounds_of_most_frequent_allele.2.2.2.2.2.2 3 (by norm_num) u hnn hanti
    hvan hsum).2
  rw [h0] at h7
  refine h7.2 fun i hi1 hi3 => ?_
  rw [hu, ite_eq_right (by omega), ite_eq_left hi3]
  norm_num

/-- With largest frequency `1/2`, the vector `(1/2, 1/4, 1/4, 0, …)` is not the greedy vector
`(1/2, 1/2, 0, …)`, so its `3`-homozygosity `5/32` lies strictly below the bound
`2 * (1/2) ^ 3 = 1/4` (item 5). -/
example (u : ℕ → ℝ) (hu : ∀ i, u i = if i = 0 then 1 / 2 else if i < 3 then (1 - 1 / 2) / (3 - 1)
    else 0) :
    ∑ᶠ i, u i ^ (3 : ℝ) ≠ ⌊1 / u 0⌋ * u 0 ^ (3 : ℝ) + (Int.fract (1 / u 0) * u 0) ^ (3 : ℝ) := by
  obtain ⟨hnn, hanti, hvan, hsum, h0, -⟩ :=
    majorization_bounds_of_most_frequent_allele.2.2.2.1 (fun x : ℝ => x ^ 2) (by norm_num) 3
      (by norm_num) (1 / 2) (by norm_num) (by norm_num) u (by exact_mod_cast hu)
  have hfin : (Function.support u).Finite :=
    (Set.finite_Iio 3).subset fun i hi => by
      by_contra h
      exact hi (hvan i (not_lt.1 h))
  rw [Ne, ((majorization_bounds_of_most_frequent_allele.2.2.2.2.1 3 (by norm_num) u hnn hanti
    hfin hsum).2.2.1), h0, floor_fract_half.1]
  intro h
  have h1 := h 1
  rw [hu] at h1
  norm_num at h1

/-- The vector `(1, 0, 0, …)` attains the lower bound `M ^ α ≤ J_α(p)` (item 5, with `M = 1`). -/
example (α : ℝ) (hα : 1 < α) (p : ℕ → ℝ) (hp : ∀ i, p i = if i = 0 then 1 else 0) :
    ∑ᶠ i, p i ^ α = p 0 ^ α := by
  have hnn : ∀ i, 0 ≤ p i := fun i => by rw [hp]; split_ifs <;> norm_num
  have hanti : Antitone p := antitone_nat_of_succ_le fun n => by
    rw [hp, hp]; split_ifs <;> first | contradiction | norm_num
  have hfin : (Function.support p).Finite :=
    (Set.finite_Iio 1).subset fun i hi => by
      by_contra h
      exact hi (by rw [hp, ite_eq_right (by simp at h; omega)])
  have hsum : ∑ᶠ i, p i = 1 := by
    rw [finsum_eq_single p 0 fun i hi => by rw [hp, ite_eq_right hi], hp, ite_eq_left rfl]
  exact ((majorization_bounds_of_most_frequent_allele.2.2.2.2.1 α hα p hnn hanti hfin
    hsum).2.2.2).2 (by rw [hp, ite_eq_left rfl])

end DomainsTest.Biology.PopulationGenetics.HomozygosityMajorization
