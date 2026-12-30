/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.OptimalIntegralSampling
import MathlibExt.Analysis.Integration.DarbouxIntegral
import MathlibExt.Analysis.StieltjesRSIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory intervalIntegral MathlibExt.Analysis.Integration

-- Lebl, Basic Analysis I, v6.3, §5.1, Exercise 5.1.7, p. 189: one partition works for every
-- choice of tags for this Riemann-integrable f and positive ε.
example {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : RiemannIntegrable f a b)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : Partition a b, ∀ T : TaggedPartition a b, T.toPartition = P →
      |riemannIntegral f a b - riemannSum f T| < ε := by
  let I := riemannIntegral f a b
  let : Nonempty (Partition a b) := ⟨Partition.uniform hab 1 (by decide)⟩
  have hlo : I - ε < ⨆ P : Partition a b, lowerDarbouxSum f P := by
    change I - ε < lowerDarbouxIntegral f a b; rw [hf.2.2]; exact sub_lt_self _ hε
  have hhi : (⨅ P : Partition a b, upperDarbouxSum f P) < I + ε := lt_add_of_pos_right _ hε
  obtain ⟨L, hL⟩ := exists_lt_of_lt_ciSup hlo
  obtain ⟨U, hU⟩ := exists_lt_of_ciInf_lt hhi
  let P := L.common U
  refine ⟨P, fun T hT => ?_⟩
  have h₁ := (lowerDarbouxSum_le_and_upperDarbouxSum_le_of_isRefinement hf.1 hf.2.1
    (L.common_isRefinement_left U)).1
  have h₂ := (lowerDarbouxSum_le_and_upperDarbouxSum_le_of_isRefinement hf.1 hf.2.1
    (L.common_isRefinement_right U)).2
  have hcell (i : Fin T.n) : Icc (T.points i.castSucc) (T.points i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (T.toPartition.points_mem_Icc _).1 (T.toPartition.points_mem_Icc _).2
  have hloT : lowerDarbouxSum f T.toPartition ≤ riemannSum f T :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (csInf_le (hf.1.mono (image_mono (hcell i))) ⟨_, T.tag_mem i, rfl⟩)
      (T.toPartition.succ_sub_castSucc_nonneg i)
  have hhiT : riemannSum f T ≤ upperDarbouxSum f T.toPartition :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (le_csSup (hf.2.1.mono (image_mono (hcell i))) ⟨_, T.tag_mem i, rfl⟩)
      (T.toPartition.succ_sub_castSucc_nonneg i)
  rw [hT] at hloT hhiT
  change |I - riemannSum f T| < ε
  exact abs_lt.mpr ⟨by linarith [hhiT.trans h₂], by linarith [h₁.trans hloT]⟩

-- At the sharp tolerance for a fixed site, the rule itself is unique on every interval.
example {a b c : ℝ} (hc : c ∈ Icc a b) (A : ℝ → ℝ) :
    (∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc a b) → |(∫ x in a..b, f x) - A (f c)| ≤
      (b - a) ^ 2 / 4 + (c - (a + b) / 2) ^ 2) ↔ A = (fun v => (b - a) * v) := by
  rw [one_sample_integral_error_iff hc A]
  constructor
  · intro h; funext v
    have hz : |(b - a) * v - A v| ≤ 0 := by linarith [h v]
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hz)).symm
  · rintro rfl v; simp

-- Moving the rule's output by β at the best site increases its sharp error by |β|.
example (β e : ℝ) : (∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 1) →
    |(∫ x in (0 : ℝ)..1, f x) - (f (1 / 2) + β)| ≤ e) ↔ |β| + 1 / 4 ≤ e := by
  have hc : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  simpa using (one_sample_integral_error_iff (e := e) hc (fun v => v + β))

-- On [0,1], the tolerance 1/4 forces both the midpoint and the unbiased rule A(v)=v.
example {c : ℝ} (hc : c ∈ Icc 0 1) (A : ℝ → ℝ) :
    (∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 1) → |(∫ t in (0 : ℝ)..1, f t) - A (f c)| ≤ 1 / 4) ↔
      c = 1 / 2 ∧ A = id := by
  rw [one_sample_integral_error_iff hc A]
  norm_num
  constructor
  · intro h
    have h0 := h 0
    have hsq : (c - 1 / 2) ^ 2 = 0 := by nlinarith [abs_nonneg (0 - A 0), sq_nonneg (c - 1 / 2)]
    have hc' : c = 1 / 2 := by nlinarith [sq_eq_zero_iff.mp hsq]
    refine ⟨hc', ?_⟩; funext v
    have hv := h v; rw [hc'] at hv
    simp at hv; exact (sub_eq_zero.mp hv).symm
  · rintro ⟨rfl, rfl⟩ v; simp

-- An endpoint sample cannot guarantee the midpoint tolerance, whatever the estimator.
example : ¬ ∃ A : ℝ → ℝ, ∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc 0 1) →
    |(∫ t in (0 : ℝ)..1, f t) - A (f 0)| ≤ 1 / 4 := by
  rintro ⟨A, h⟩
  have hc : (0 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have he := (one_sample_integral_error_iff hc A).mp h 0
  norm_num at he; linarith [abs_nonneg (A 0)]
