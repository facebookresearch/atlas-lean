/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.Distributions.Semicircle
public import MathlibExt.Probability.WignerSemicircle.MomentProduct
public import MathlibExt.Probability.WignerSemicircle.WalkBounds
public import MathlibExt.Probability.WignerSemicircle.WalkCatalan

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Expected moments of a Wigner matrix with bounded entries

For an array `X i j` (`i, j ∈ ℕ`) of measurable random variables bounded by a constant, whose
entries `X i j`, `i ≤ j`, are independent, identically distributed, centred and of variance `1`,
the expected `k`-th moment `𝔼 [n⁻¹ tr (W_n / √n)^k]` of the empirical
spectral measure converges, for every `k ≥ 1`, to the `k`-th moment of the semicircle law
(Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*, Lemma 2.1.6; Tao, *Topics
in Random Matrix Theory*, §2.3.4).

The expectation is `n^{-1-k/2} ∑_w 𝔼 [∏_t X (e_t)]` over the closed walks `w` of length `k` on
`{0, …, n - 1}`. A walk with an edge traversed once contributes `0`; a walk that traverses each of
its edges at least twice and visits `k / 2 + 1` vertices traverses each edge exactly twice and
contributes `1`, and these walks are counted by `C_{k/2} n (n - 1) ⋯ (n - k/2)`; the remaining
walks visit at most `(k + 1) / 2` vertices, so they number `O(n^{(k+1)/2})` and their total
contribution vanishes in the limit.
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ExpectedMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The closed walks of the leading term: those that traverse each of their edges at least twice
and visit `k / 2 + 1` vertices. -/
private abbrev IsLeading {k n : ℕ} (w : Fin k → Fin n) : Prop :=
  (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) ∧
    2 * (walkVertices (fun t => (w t : ℕ))).card = k + 2

omit [MeasurableSpace Ω] in
private lemma norm_prod_le (X : ℕ → ℕ → Ω → ℝ) {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B) {k : ℕ}
    (w : Fin k → ℕ) (ω : Ω) :
    ‖∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω‖ ≤ B ^ k := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ t, |X (walkEdge w t).1 (walkEdge w t).2 ω| ≤ ∏ _t : Fin k, B :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hbdd _ _ _)
    _ = B ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_prod (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j)) {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B) {k : ℕ}
    (w : Fin k → ℕ) :
    Integrable (fun ω => ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω) μ :=
  Integrable.of_bound
    (Finset.measurable_fun_prod (f := fun t ω => X (walkEdge w t).1 (walkEdge w t).2 ω) univ
      fun _ _ => hmeas _ _).aestronglyMeasurable
    (B ^ k) (Eventually.of_forall (norm_prod_le X hbdd w))

private lemma abs_integral_prod_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B) {k : ℕ} (w : Fin k → ℕ) :
    |∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ| ≤ B ^ k := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall (norm_prod_le X hbdd w))
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h

private lemma integral_eq_prod (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    {k : ℕ} (w : Fin k → ℕ) :
    ∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ =
      ∏ p ∈ walkEdges w, ∫ ω, X p.1 p.2 ω ^ edgeMult w p ∂μ :=
  integral_prod_eq_prod_integral_pow μ X hmeas hindep (walkEdge w) (walkEdge_fst_le_snd w)

private lemma integral_pow_of_mem (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ) {k : ℕ}
    {w : Fin k → ℕ} {p : ℕ × ℕ} (hp : p ∈ walkEdges w) (m : ℕ) :
    ∫ ω, X p.1 p.2 ω ^ m ∂μ = ∫ ω, X 0 0 ω ^ m ∂μ := by
  unfold walkEdges at hp
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
  exact ((hident _ _ 0 0 (walkEdge_fst_le_snd w t) le_rfl).comp
    (continuous_pow m).measurable).integral_eq

private lemma one_le_edgeMult {k : ℕ} {w : Fin k → ℕ} {p : ℕ × ℕ} (hp : p ∈ walkEdges w) :
    1 ≤ edgeMult w p := by
  unfold walkEdges at hp
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
  unfold edgeMult
  exact Nat.succ_le_of_lt (Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)

/-- A closed walk with an edge traversed only once contributes `0`. -/
private lemma integral_eq_zero (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0) {k : ℕ} {w : Fin k → ℕ}
    (hw : ¬ ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) :
    ∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ = 0 := by
  push Not at hw
  obtain ⟨p, hp, hlt⟩ := hw
  have h1 : edgeMult w p = 1 := by
    have := one_le_edgeMult hp
    omega
  rw [integral_eq_prod μ X hmeas hindep w]
  refine Finset.prod_eq_zero hp ?_
  rw [h1, integral_pow_of_mem μ X hident hp]
  simp only [pow_one]
  exact hmean 0 0 le_rfl

/-- A closed walk that traverses each of its edges exactly twice contributes `1`. -/
private lemma integral_eq_one (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) {k : ℕ} {w : Fin k → ℕ}
    (hA : ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) (hv : 2 * (walkVertices w).card = k + 2) :
    ∫ ω, ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω ∂μ = 1 := by
  rw [integral_eq_prod μ X hmeas hindep w]
  refine Finset.prod_eq_one fun p hp => ?_
  rw [edgeMult_eq_two_of_two_mul_card_walkVertices_eq w hA hv p hp,
    integral_pow_of_mem μ X hident hp]
  exact hvar 0 0 le_rfl

private lemma card_walkVertices_coe {k n : ℕ} (w : Fin k → Fin n) :
    (walkVertices fun t => (w t : ℕ)).card = (univ.image w).card := by
  unfold walkVertices
  have h : (univ.image fun t => (w t : ℕ)) = (univ.image w).image Fin.val := by
    rw [Finset.image_image]
    rfl
  rw [h]
  exact Finset.card_image_of_injective _ Fin.val_injective

/-- The expected trace moment splits into the leading walks, each contributing `1`, and the
remaining walks. -/
private lemma integral_traceMoment_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) (n k : ℕ) :
    ∫ ω, traceMoment X n k ω ∂μ =
      ((n : ℝ) * Real.sqrt n ^ k)⁻¹ *
          ((univ.filter fun w : Fin k → Fin n => IsLeading w).card : ℝ) +
        ((n : ℝ) * Real.sqrt n ^ k)⁻¹ *
          ∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w),
            ∫ ω, ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1
              (walkEdge (fun s => (w s : ℕ)) t).2 ω ∂μ := by
  unfold traceMoment
  rw [integral_const_mul, integral_finsetSum _
      (fun (w : Fin k → Fin n) _ => integrable_prod μ X hmeas hbdd (fun s => (w s : ℕ))),
    ← mul_add,
    ← Finset.sum_filter_add_sum_filter_not univ (fun w : Fin k → Fin n => IsLeading w)]
  congr 2
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' := (Finset.mem_filter.1 hw).2
  exact integral_eq_one μ X hmeas hindep hident hvar hw'.1 hw'.2

/-- The remaining walks contribute at most `(n + 1)^v v^k B^k` with `v = (k + 1) / 2`. -/
private lemma abs_sum_rest_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B) (hB : 0 ≤ B)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0) (n k : ℕ) :
    |∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w),
        ∫ ω, ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1
          (walkEdge (fun s => (w s : ℕ)) t).2 ω ∂μ| ≤
      (((n + 1) ^ ((k + 1) / 2) * ((k + 1) / 2) ^ k : ℕ) : ℝ) * B ^ k := by
  calc _ ≤ ∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w),
          |∫ ω, ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1
            (walkEdge (fun s => (w s : ℕ)) t).2 ω ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ univ.filter (fun w : Fin k → Fin n => ¬ IsLeading w),
          if (univ.image w).card ≤ (k + 1) / 2 then B ^ k else 0 := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hw' := (Finset.mem_filter.1 hw).2
        by_cases hA : ∀ p ∈ walkEdges (fun s => (w s : ℕ)), 2 ≤ edgeMult (fun s => (w s : ℕ)) p
        · have h2 := two_mul_card_walkVertices_le _ hA
          have h3 : 2 * (walkVertices fun s => (w s : ℕ)).card ≠ k + 2 := fun h => hw' ⟨hA, h⟩
          rw [card_walkVertices_coe] at h2 h3
          split_ifs with hc
          · exact abs_integral_prod_le μ X hbdd _
          · exact (hc (by omega)).elim
        · rw [integral_eq_zero μ X hmeas hindep hident hmean hA, abs_zero]
          split_ifs
          · exact pow_nonneg hB k
          · exact le_rfl
    _ ≤ ∑ w : Fin k → Fin n, if (univ.image w).card ≤ (k + 1) / 2 then B ^ k else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => ?_
        split_ifs
        · exact pow_nonneg hB k
        · exact le_rfl
    _ = ((univ.filter fun w : Fin k → Fin n => (univ.image w).card ≤ (k + 1) / 2).card : ℝ) *
          B ^ k := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (card_filter_card_image_le k n ((k + 1) / 2))) (pow_nonneg hB k)

private lemma tendsto_descFactorial_div (m : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial (m + 1) : ℝ) / (n : ℝ) ^ (m + 1)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ => (1 - (m : ℝ) / n) ^ (m + 1)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))).pow (m + 1)
    rwa [sub_zero, one_pow] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have h1 : ((n : ℝ) - m) ^ (m + 1) ≤ n.descFactorial (m + 1) := by
      have h2 := Nat.pow_sub_le_descFactorial n (m + 1)
      rw [show n + 1 - (m + 1) = n - m by omega] at h2
      have h3 : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub (by omega)
      rw [← h3]
      exact_mod_cast h2
    rw [one_sub_div hn0.ne', div_pow]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · filter_upwards with n
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.descFactorial_le_pow n (m + 1))
      (by positivity)

private lemma tendsto_pow_succ_div_pow (a : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ a / (n : ℝ) ^ a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [add_div, div_self hn0]
  have h := h1.pow a
  rw [one_pow] at h
  exact h.congr fun n => div_pow _ _ _

/-- The leading term converges to the Catalan number. -/
private lemma tendsto_main (m : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) * Real.sqrt n ^ (2 * m))⁻¹ *
      ((catalan m * n.descFactorial (m + 1) : ℕ) : ℝ)) atTop (𝓝 (catalan m : ℝ)) := by
  have h := (tendsto_descFactorial_div m).const_mul (catalan m : ℝ)
  rw [mul_one] at h
  refine h.congr fun n => ?_
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  ring

/-- The normalization times the bound on the number of remaining walks tends to `0`. -/
private lemma tendsto_rest (k : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) * Real.sqrt n ^ k)⁻¹ * ((n : ℝ) + 1) ^ ((k + 1) / 2)) atTop
      (𝓝 0) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show (2 * m + 1) / 2 = m by omega]
    have h := (tendsto_pow_succ_div_pow m).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    have h := (tendsto_pow_succ_div_pow (m + 1)).mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [pow_succ (Real.sqrt (n : ℝ)) (2 * m), pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring

end ExpectedMoments

open ExpectedMoments in
/-- **Expected moments of a Wigner matrix converge to the semicircle moments.** Let `X i j`
(`i, j ∈ ℕ`) be measurable random variables bounded by `B`, with the entries `X i j`, `i ≤ j`,
independent, identically distributed, of mean `0` and of variance `1`. Then for every `k ≥ 1`,
`𝔼 [traceMoment X n k] → ∫ xᵏ dσ` as `n → ∞`, where `σ` is the semicircle distribution. -/
theorem tendsto_integral_traceMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∫ ω, traceMoment X n k ω ∂μ) atTop
      (𝓝 (∫ x, x ^ k ∂semicircleReal)) := by
  have hbdd' : ∀ i j ω, |X i j ω| ≤ max B 0 := fun i j ω => (hbdd i j ω).trans (le_max_left _ _)
  have hB : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  refine Tendsto.congr
    (fun n => (integral_traceMoment_eq μ X hmeas hindep hident hbdd' hvar n k).symm) ?_
  rw [← add_zero (∫ x, x ^ k ∂semicircleReal)]
  refine Tendsto.add ?_ ?_
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hm : 0 < m := by omega
      rw [integral_pow_two_mul_semicircleReal]
      have hcard : ∀ n, (univ.filter fun w : Fin (2 * m) → Fin n => IsLeading w).card =
          catalan m * n.descFactorial (m + 1) := fun n => by
        rw [← card_filter_treeWalks hm n]
        congr 1
        exact Finset.filter_congr fun w _ => and_congr_right fun _ =>
          ⟨fun h => by omega, fun h => by omega⟩
      simp_rw [hcard]
      exact tendsto_main m
    · rw [integral_pow_two_mul_add_one_semicircleReal]
      have hcard : ∀ n, (univ.filter fun w : Fin (2 * m + 1) → Fin n => IsLeading w).card = 0 :=
        fun n => by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ h
          have := h.2
          omega
      simp only [hcard, Nat.cast_zero, mul_zero]
      exact tendsto_const_nhds
  · refine squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) * Real.sqrt n ^ k)⁻¹ *
        ((n : ℝ) + 1) ^ ((k + 1) / 2) * ((((k + 1) / 2 : ℕ) : ℝ) ^ k * max B 0 ^ k))
      (fun n => ?_) ?_
    · have hc : 0 ≤ ((n : ℝ) * Real.sqrt n ^ k)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      calc _ ≤ ((n : ℝ) * Real.sqrt n ^ k)⁻¹ *
            ((((n + 1) ^ ((k + 1) / 2) * ((k + 1) / 2) ^ k : ℕ) : ℝ) * max B 0 ^ k) :=
            mul_le_mul_of_nonneg_left
              (abs_sum_rest_le μ X hmeas hindep hident hbdd' hB hmean n k) hc
        _ = _ := by push_cast; ring
    · have h := (tendsto_rest k).mul_const ((((k + 1) / 2 : ℕ) : ℝ) ^ k * max B 0 ^ k)
      rwa [zero_mul] at h

end MathlibExt.Probability.WignerSemicircle
