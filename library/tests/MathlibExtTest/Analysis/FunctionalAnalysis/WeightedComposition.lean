/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.WeightedComposition
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Metric Function MathlibExt.WeightedComposition
open scoped Topology OnePoint unitInterval

namespace WeightedCompositionTest

private noncomputable def site (n : ℕ) : I := ⟨1 / ((n : ℝ) + 1), by
  constructor
  · positivity
  · apply (div_le_one₀ (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private lemma site_pos (n : ℕ) : 0 < (site n : ℝ) := by dsimp [site]; positivity

private lemma site_inj : Injective site := by
  intro m n h
  have eq := congrArg Subtype.val h
  change 1 / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) at eq
  simp only [one_div, inv_inj, add_left_inj] at eq; exact_mod_cast eq

private noncomputable def symbol : C(OnePoint ℕ, I) :=
  OnePoint.continuousMapMkNat site 0
    (tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat)

private noncomputable def weight (c : ℝ) : C(OnePoint ℕ, ℝ) :=
  ⟨fun x ↦ c + (symbol x : ℝ), continuous_const.add (continuous_subtype_val.comp symbol.continuous)⟩

private lemma weight_infty (c : ℝ) : weight c ∞ = c := by change c + 0 = c; ring

private lemma fixed_finite (n : ℕ) : ∀ᶠ y in 𝓝 (n : OnePoint ℕ), symbol y = symbol n := by
  have hopen : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa only [image_singleton] using
      OnePoint.isOpenEmbedding_coe.isOpenMap ({n} : Set ℕ) (isOpen_discrete _)
  filter_upwards [hopen.mem_nhds (mem_singleton _)] with y hy
  exact congrArg symbol (mem_singleton_iff.mp hy)

private lemma not_fixed_infty : ¬ ∀ᶠ y in 𝓝 ∞, symbol y = symbol ∞ := by
  intro H
  have lim : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 ∞) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
      (OnePoint.tendsto_coe_infty (X := ℕ))
  obtain ⟨n, hn⟩ := (lim.eventually H).exists
  exact (site_pos n).ne' (congrArg Subtype.val hn)

-- The symbol visits infinitely many sites. Compactness is determined by the weight at infinity.
example (c : ℝ) : IsCompactOperator (op symbol (weight c)) ↔ c = 0 := by
  rw [compact_iff]; constructor
  · intro H; by_contra h; exact not_fixed_infty (H ∞ (by simpa only [weight_infty] using h))
  · rintro rfl; refine OnePoint.forall.mpr ⟨?_, fun n _ ↦ fixed_finite n⟩
    simp [weight_infty]

-- The least error is |c|, including negative shifts and equality at the threshold. It is not
-- generally the norm of the weight: for c=1 the weight reaches two at the first finite site.
example (c : ℝ) : IsLeast {r : ℝ | ∃ A : C(I, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ),
    IsCompactOperator A ∧ ‖op symbol (weight c) - A‖ = r} |c| := by
  have bad : {x | ¬ ∀ᶠ y in 𝓝 x, symbol y = symbol x} = {(∞ : OnePoint ℕ)} := by
    apply Set.ext; refine OnePoint.forall.mpr ⟨?_, ?_⟩
    · exact ⟨fun _ ↦ mem_singleton _, fun _ ↦ not_fixed_infty⟩
    · intro n; simp [fixed_finite n]
  simpa only [bad, image_singleton, weight_infty, csSup_pair, sup_eq_right.mpr (abs_nonneg c)]
    using least_compact_error symbol (weight c)

-- For a negative limit weight of −2 the closed error threshold is exactly two.
example (r : ℝ) (hr : 0 ≤ r) :
    (∃ A : C(I, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ), IsCompactOperator A ∧ ‖op symbol (weight (-2)) - A‖ ≤ r)
      ↔ 2 ≤ r := by
  rw [approximation_iff _ _ hr]; constructor
  · intro H; by_contra! h; exact not_fixed_infty (H ∞ (by simpa [weight_infty] using h))
  · intro h; refine OnePoint.forall.mpr ⟨?_, fun n _ ↦ fixed_finite n⟩
    intro H; rw [weight_infty] at H; norm_num at H; linarith

-- A constant symbol imposes no restriction on the weight.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] (w : C(X, ℝ)) (t : I) :
    IsCompactOperator (op (ContinuousMap.const X t) w) := by
  apply (compact_iff _ _).mpr; intro x _; exact Eventually.of_forall fun _ ↦ rfl

private noncomputable def tent (n : ℕ) : C(I, ℝ) :=
  ⟨fun t ↦ max 0 (1 - |((n : ℝ) + 1) * (t : ℝ) - 1|), by fun_prop⟩
private lemma tent_nn (n : ℕ) (t : I) : 0 ≤ tent n t := le_max_left ..
private lemma tent_le (n : ℕ) (t : I) : tent n t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))
private lemma tent_zero {n : ℕ} {t : I} (h : 2 ≤ ((n : ℝ) + 1) * (t : ℝ)) : tent n t = 0 := by
  apply max_eq_left; linarith [le_abs_self (((n : ℝ) + 1) * (t : ℝ) - 1)]

-- Jiří Lebl, Basic Analysis I, v6.3, §6.1, Exercise 6.1.10(a), p. 233. The tents have
-- distinct unit peaks but tend pointwise to zero on the entire closed interval.
example : Injective site ∧ (∀ n, tent n (site n) = 1) ∧
    ∀ t : I, Tendsto (fun n ↦ tent n t) atTop (𝓝 0) := by
  refine ⟨site_inj, fun n ↦ ?_, fun t ↦ ?_⟩
  · have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [tent, site, hn]
  · by_cases h : (t : ℝ) = 0
    · simp [tent, h]
    · have pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h)
      have large := (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop
        (R := ℝ))).atTop_mul_const pos
      exact EventuallyEq.tendsto ((large.eventually_ge_atTop 2).mono fun _ hn ↦ tent_zero hn)

-- Part (b): no unit peaks can survive convergence uniformly to zero, even at repeated sites.
example (g : ℕ → I → ℝ) (t : ℕ → I) (peak : ∀ n, g n (t n) = 1) :
    ¬ TendstoUniformly g (fun _ ↦ 0) atTop := by
  intro H; obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp H 1 one_pos).exists
  have imp := hn (t n); rw [peak n] at imp; norm_num [Real.dist_eq] at imp

-- The compact weight damps those same unit peaks to a uniformly null output sequence.
example : Tendsto (fun n ↦ op symbol (weight 0) (tent n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1)))
  · intro n; apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
    let t := symbol x
    change |(0 + (t : ℝ)) * tent n t| ≤ _
    rw [zero_add, abs_of_nonneg (mul_nonneg t.2.1 (tent_nn n t))]
    by_cases h : 2 ≤ ((n : ℝ) + 1) * (t : ℝ)
    · rw [tent_zero h, mul_zero]; positivity
    · apply (mul_le_of_le_one_right t.2.1 (tent_le n t)).trans
      rw [← div_eq_mul_one_div]; apply (le_div_iff₀ (by positivity)).mpr
      linarith [lt_of_not_ge h]
  · simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

end WeightedCompositionTest
