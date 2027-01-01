/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StratificationOscillation

/-!
# Stratified Monte Carlo for integrands of small oscillation: tests

The `K` equal strata `[i/K, (i+1)/K)` of the uniform law on `[0, 1)` form a stratification
(`equalStrata`), so the hypotheses of item 3 of `variance_estimator_le_of_lipschitz` can be met.
For them the checks derive:

* the within-stratum variance of the identity, `1 / (12 K²)`;
* the variance bound `L² / (12 K² n)` for an `L`-Lipschitz integrand;
* the weaker bound `L² / (4 K² n)` from the oscillation bound `δ_j = L / K` of
  `withinVariance_le_of_oscillation`, which needs no Lipschitz structure on the line.
-/

set_option autoImplicit false

namespace MathlibExt.Probability.Stratification

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

private instance : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ico]⟩

/-- The `K` equal strata `[i/K, (i+1)/K)` of the uniform law on `[0, 1)`. -/
private noncomputable def equalStrata (K : ℕ) (hK : 0 < K) :
    Stratification (volume.restrict (Ico (0 : ℝ) 1)) (Fin K) where
  cell i := Ico ((i : ℝ) / K) (((i : ℝ) + 1) / K)
  measurableSet_cell _ := measurableSet_Ico
  disjoint i j hij := by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rcases lt_or_gt_of_ne hij with h | h
    · refine Set.disjoint_left.2 fun x hx hy => ?_
      have hle : ((i : ℝ) + 1) / K ≤ (j : ℝ) / K :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hK'.le
      linarith [hx.2, hy.1]
    · refine Set.disjoint_left.2 fun x hx hy => ?_
      have hle : ((j : ℝ) + 1) / K ≤ (i : ℝ) / K :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hK'.le
      linarith [hx.1, hy.2]
  covers := by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [ae_restrict_iff' measurableSet_Ico]
    refine ae_of_all _ fun x hx => mem_iUnion.2 ?_
    have hx0 : 0 ≤ x * K := mul_nonneg hx.1 hK'.le
    have hlt : ⌊x * K⌋₊ < K := by
      rw [Nat.floor_lt hx0]
      calc x * K < 1 * K := mul_lt_mul_of_pos_right hx.2 hK'
        _ = K := one_mul _
    refine ⟨⟨⌊x * K⌋₊, hlt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hK']
      exact Nat.floor_le hx0
    · rw [lt_div_iff₀ hK']
      exact Nat.lt_floor_add_one _
  mass_ne_zero i := by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hsub : Ico ((i : ℝ) / K) (((i : ℝ) + 1) / K) ⊆ Ico 0 1 := by
      refine Ico_subset_Ico (div_nonneg (Nat.cast_nonneg _) hK'.le) ?_
      rw [div_le_one hK']
      exact_mod_cast i.isLt
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub, Real.volume_Ico,
      ne_eq, ENNReal.ofReal_eq_zero, not_le, ← sub_div, add_sub_cancel_left]
    exact one_div_pos.mpr hK'

private theorem memLp_id_uniform : MemLp id 2 (volume.restrict (Ico (0 : ℝ) 1)) :=
  MemLp.of_bound measurable_id.aestronglyMeasurable 1
    ((ae_restrict_mem measurableSet_Ico).mono fun x hx => by
      rw [id, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2])

private theorem equalStrata_hyp (K : ℕ) (hK : 0 < K) (i : Fin K) :
    (equalStrata K hK).cell i = Ico ((i : ℝ) / K) ((i : ℝ) / K + 1 / K) ∧
      0 ≤ (i : ℝ) / K ∧ (i : ℝ) / K + 1 / K ≤ 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨by simp [equalStrata, add_div], div_nonneg (Nat.cast_nonneg _) hK'.le, ?_⟩
  rw [← add_div, div_le_one hK']
  exact_mod_cast i.isLt

/-! The within-stratum variance of the identity is `1 / (12 K²)`. -/

example (K : ℕ) (hK : 0 < K) : (equalStrata K hK).withinVariance id = 1 / (12 * K ^ 2) := by
  obtain ⟨h, -⟩ := ((equalStrata K hK).variance_estimator_le_of_lipschitz memLp_id_uniform
    LipschitzWith.id).2.2 rfl _ _ (equalStrata_hyp K hK)
  rw [h]
  ring

/-! An `L`-Lipschitz integrand: the estimator's variance is at most `L² / (12 K² n)`. -/

example (K : ℕ) (hK : 0 < K) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {n : ℕ}
    (hn : 0 < n) {k : Fin K → ℕ} (hk : ∀ i, (k i : ℝ) = n * (equalStrata K hK).weight i) :
    Var[(equalStrata K hK).estimator f k; (equalStrata K hK).sampleLaw k] ≤
      (L : ℝ) ^ 2 / (12 * K ^ 2 * n) := by
  obtain ⟨-, h⟩ := ((equalStrata K hK).variance_estimator_le_of_lipschitz memLp_id_uniform
    hf).2.2 rfl _ _ (equalStrata_hyp K hK)
  refine (h hn hk).trans_eq ?_
  ring

/-! The oscillation route: an `L`-Lipschitz integrand varies by at most `L / K` on each stratum,
which gives the weaker bound `L² / (4 K² n)`. -/

example (K : ℕ) (hK : 0 < K) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {n : ℕ}
    (hn : 0 < n) {k : Fin K → ℕ} (hk : ∀ i, (k i : ℝ) = n * (equalStrata K hK).weight i) :
    Var[(equalStrata K hK).estimator f k; (equalStrata K hK).sampleLaw k] ≤
      (L : ℝ) ^ 2 / (4 * K ^ 2 * n) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hfL : MemLp f 2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    have h : MemLp (fun x => f x - f 0) 2 (volume.restrict (Ico (0 : ℝ) 1)) :=
      memLp_id_uniform.of_le_mul (hf.continuous.sub continuous_const).aestronglyMeasurable
        (ae_of_all _ fun x => by
          have := hf.dist_le_mul x 0
          rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
          simpa only [Real.norm_eq_abs, id] using this)
    convert h.add (memLp_const (f 0)) using 1
    funext x
    simp
  have hδ : ∀ i, ∀ x ∈ (equalStrata K hK).cell i, ∀ y ∈ (equalStrata K hK).cell i,
      |f x - f y| ≤ (L : ℝ) / K := fun i x hx y hy => by
    have h := hf.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at h
    have hxy : |x - y| ≤ 1 / K := by
      simp only [equalStrata, mem_Ico] at hx hy
      have e : ((i : ℝ) + 1) / K - (i : ℝ) / K = 1 / K := by ring
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    calc |f x - f y| ≤ L * |x - y| := h
      _ ≤ L * (1 / K) := mul_le_mul_of_nonneg_left hxy L.coe_nonneg
      _ = (L : ℝ) / K := by ring
  obtain ⟨-, h⟩ := (equalStrata K hK).withinVariance_le_of_oscillation hfL hδ
  refine (h hn hk).trans_eq ?_
  rw [← Finset.sum_div, ← Finset.sum_mul, (equalStrata K hK).sum_weights]
  field_simp

#print axioms withinVariance_le_of_oscillation
#print axioms variance_estimator_le_of_lipschitz

end MathlibExt.Probability.Stratification
