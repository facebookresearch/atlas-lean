/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Metric.DiniCompactnessTests
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter Metric MathlibExt.DiniTests
open scoped Topology NNReal

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.10, p. 244: Dini's interval theorem.
-- This uses ordinary pointwise convergence; the functions do not have to become identically zero.
example {a b : ℝ} {f : ℕ → ℝ → ℝ} (hc : ∀ n, ContinuousOn (f n) (Icc a b))
    (hm : ∀ x ∈ Icc a b, Antitone (fun n ↦ f n x))
    (hz : ∀ x ∈ Icc a b, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    TendstoUniformlyOn f (fun _ ↦ 0) atTop (Icc a b) :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hc hm continuousOn_const hz

-- Even without a shared Lipschitz constant, height-one peaks cannot persist on a compact space.
example {X : Type*} [MetricSpace X] [CompactSpace X] {f : ℕ → X → ℝ}
    (hL : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) (hm : Antitone f)
    (hb : ∀ n x, f n x ∈ Icc 0 1) (hz : ∀ x, ∀ᶠ n in atTop, f n x = 0) :
    ∀ᶠ n in atTop, ∀ x, f n x ≠ 1 := by
  have hu := compactSpace_iff_dini_lipschitz_tests.mp ‹CompactSpace X› f hL hm hb hz
  filter_upwards [(Metric.tendstoUniformly_iff.mp hu) 1 zero_lt_one] with n hn
  intro x hx; have H := hn x; simp [hx, Real.dist_eq] at H

private abbrev J := Ioo (0 : ℝ) 1

-- The open unit interval passes every fixed-slope test, but fails a variable-slope one.
example : (∀ f : ℕ → J → ℝ, (∀ n, LipschitzWith 1 (f n)) → Antitone f →
    (∀ n x, f n x ∈ Icc 0 1) → (∀ x, ∀ᶠ n in atTop, f n x = 0) →
    TendstoUniformly f (fun _ ↦ 0) atTop) ∧
    ∃ f : ℕ → J → ℝ, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) ∧ Antitone f ∧
      (∀ n x, f n x ∈ Icc 0 1) ∧ (∀ x, ∀ᶠ n in atTop, f n x = 0) ∧
      ¬TendstoUniformly f (fun _ ↦ 0) atTop := by
  constructor
  · apply totallyBounded_univ_iff_dini_one_lipschitz_tests.mp
    have H := totallyBounded_preimage (f := (Subtype.val : J → ℝ))
      isUniformEmbedding_subtype_val.isUniformInducing (totallyBounded_Ioo (0 : ℝ) 1)
    exact H.subset (fun x _ ↦ x.2)
  · have hn : ¬CompactSpace J := by
      intro hc
      have heq := (isCompact_iff_compactSpace.mpr hc).isClosed.closure_eq
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at heq
      have hbad : (0 : ℝ) ∈ J := heq ▸ (left_mem_Icc.mpr zero_le_one)
      exact lt_irrefl _ hbad.1
    have H := mt (compactSpace_iff_dini_lipschitz_tests (X := J)).mpr hn
    push Not at H
    exact H

-- Passing all fixed-slope tests gives an actual finite net at every positive scale.
example {X : Type*} [MetricSpace X]
    (h : ∀ f : ℕ → X → ℝ, (∀ n, LipschitzWith 1 (f n)) → Antitone f →
      (∀ n x, f n x ∈ Icc 0 1) → (∀ x, ∀ᶠ n in atTop, f n x = 0) →
      TendstoUniformly f (fun _ ↦ 0) atTop) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Finset X, ∀ x, ∃ y ∈ T, dist x y < ε := by
  classical
  obtain ⟨T, ht, hcov⟩ := Metric.totallyBounded_iff.mp
    (totallyBounded_univ_iff_dini_one_lipschitz_tests.mpr h) ε hε
  refine ⟨ht.toFinset, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  exact ⟨y, ht.mem_toFinset.mpr hy, mem_ball.mp hxy⟩
