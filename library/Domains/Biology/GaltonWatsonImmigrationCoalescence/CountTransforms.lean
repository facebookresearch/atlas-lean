/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.FounderTransforms
import Domains.Biology.GaltonWatsonImmigrationCoalescence.MarkedProduct
import MathlibExt.Probability.BranchingProcess.CriticalYaglom

/-!
# Transforms of independent immigration counts

For finitely many independent counts of common law `b` and arguments `0 < qᵢ < 1`, the joint
power transform is the product of their generating functions. Weighting it by any real linear
combination of the counts gives an integrable mark whose integral is the product times the
corresponding sum of normalized marked moments.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set Finset
open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open scoped ProbabilityTheory

private theorem pgf_positive (b : Measure ℕ) [IsProbabilityMeasure b] {z : ℝ} (hz : 0 < z)
    (h1 : z ≤ 1) : 0 < pgf id b z := by
  apply (integral_pos_iff_support_of_nonneg (fun j => pow_nonneg hz.le j)
    (integrable_pow_of_abs_le_one (X := id) measurable_id (by simpa [abs_of_pos hz] using h1))).2
  have he : Function.support (fun i : ℕ => z ^ i) = univ := by
    ext i; simp [Function.mem_support, hz.ne']
  rw [he, measure_univ]; exact zero_lt_one

/-- A nondegenerate surviving single founder has a normalizer strictly smaller than one. -/
public theorem founderFactor_lt_one (p : Measure ℕ) [IsProbabilityMeasure p]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p]) {d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (j : ℕ) : founderFactor p d t j < 1 := by
  let f (i : ℕ) := exp (-(t * (i / d)))
  have hle (i) : f i ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg ht.le (div_nonneg (Nat.cast_nonneg i) hd.le)))
  have hI : Integrable f (law p j) := Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
    (ae_of_all _ fun i => (Real.norm_of_nonneg (exp_pos _).le).trans_le (hle i))
  have hpos := (critical_survival_asymptotic p hc hv).1 j
  have H : 0 < (∫ i : ℕ, 1 - f i ∂law p j) := by
    apply (integral_pos_iff_support_of_nonneg (fun i => sub_nonneg.mpr (hle i))
      ((integrable_const _).sub hI)).2
    apply lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hpos).1 (measure_mono ?_)
    intro i hi
    exact (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (mul_pos ht (div_pos (Nat.cast_pos.mpr hi) hd))))).ne'
  rw [integral_sub (integrable_const _) hI, integral_const, probReal_univ, one_smul] at H
  exact sub_pos.mp H

private theorem bounded_count {z : ℝ} (hz : 0 < z) (h1 : z < 1) (i : ℕ) : z ^ i * i ≤
    (-log z)⁻¹ := by
  have hl := log_neg hz h1
  rw [← one_div, le_div_iff₀ (neg_pos.mpr hl)]
  rw [show z ^ i = exp ((i : ℝ) * log z) by rw [exp_nat_mul, exp_log hz]]
  have h := add_one_le_exp (-((i : ℝ) * log z))
  rw [exp_neg] at h
  have h' := (le_div_iff₀ (exp_pos ((i : ℝ) * log z))).1 (show -((i : ℝ) * log z) ≤
      1 / exp ((i : ℝ) * log z) by rw [one_div]; linarith)
  nlinarith only [h']

/-- A power weight at a strict subunit argument makes any count integrable. -/
public theorem weighted_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → ℕ) (hm : Measurable X) {z : ℝ} (hz : 0 < z) (h1 : z < 1) :
    Integrable (fun x => z ^ (X x) * X x) P := by
  refine Integrable.of_bound ((measurable_from_nat (f :=
    fun i : ℕ => z ^ i * i)).comp hm).aestronglyMeasurable
    (-log z)⁻¹ (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.le _) (Nat.cast_nonneg _))]
  exact bounded_count hz h1 _

/-- Transform and marked transform of a finite tuple of independent immigration counts. -/
public theorem immigration_product {m : ℕ} (b : Measure ℕ) [IsProbabilityMeasure b]
    (q w : Fin m → ℝ) (hq : ∀ i, 0 < q i ∧ q i < 1) :
    let C := Measure.pi fun _ : Fin m => b
    let L (v : Fin m → ℕ) := ∏ i, (q i) ^ (v i)
    let U (v : Fin m → ℕ) := ∑ i, (v i : ℝ) * w i
    let g (i : Fin m) := pgf id b (q i)
    (∫ v, L v ∂C) = (∏ i, g i) ∧
      (∫ v, L v * U v ∂C) = (∏ i, g i) * ∑ i, (markedCount b (q i) / g i) * w i ∧
      Integrable (fun v => L v * U v) C := by
  intro C L U g
  let X (i : Fin m) (v : Fin m → ℕ) := v i
  have hL (i) : HasLaw (X i) b C := (measurePreserving_eval (fun _ : Fin m => b) i).hasLaw
  have hi : iIndepFun X C := iIndepFun_pi (X := fun _ x => x) (by fun_prop)
  have h0 (i) : (∫ v, (q i) ^ (X i v) ∂C) = g i :=
    (hL i).integral_comp (f := fun x => q i ^ x) measurable_from_nat.aestronglyMeasurable
  have hG (i) := pgf_positive b (hq i).1 (hq i).2.le
  have hmark (i) : Integrable (fun v => q i ^ (X i v) * ((X i v : ℝ) * w i)) C := by
    simpa only [mul_assoc] using (weighted_int (X i) (measurable_pi_apply i) (hq i).1
      (hq i).2).mul_const (w i)
  constructor
  · simpa only [h0] using hi.integral_fun_prod_comp (f := fun i n => (q i) ^ n)
      (fun i => (hL i).aemeasurable) (fun _ => measurable_from_nat.aestronglyMeasurable)
  constructor
  · apply marked_product univ (fun i => (hL i).aemeasurable) hi (fun i n =>
      q i ^ n) (fun i n => n * w i)
      (fun _ => measurable_from_nat) (fun _ => measurable_from_nat) (fun i n =>
        pow_nonneg (hq i).1.le _)
      (fun i n => pow_le_one₀ (hq i).1.le (hq i).2.le) (fun i _ => hmark i) g _ (fun i _ => h0 i)
    intro i _
    have h := (hL i).integral_comp (f :=
      fun j : ℕ => q i ^ j * (j * w i)) measurable_from_nat.aestronglyMeasurable
    refine h.trans ?_
    simp_rw [← mul_assoc, integral_mul_const]
    change markedCount b (q i) * w i = g i * (markedCount b (q i) / g i) * w i
    field_simp [(show g i ≠ 0 from (hG i).ne')]
  · change Integrable (fun v => (∏ i, q i ^ (X i v)) * ∑ i, (X i v : ℝ) * w i) C
    simp_rw [Finset.mul_sum]
    apply integrable_finsetSum
    intro i _
    apply (hmark i).norm.mono' (by dsimp [X]; fun_prop)
    refine ae_of_all _ fun v => ?_
    rw [← mul_prod_erase univ _ (mem_univ i)]
    simp only [norm_mul]
    have he : ‖∏ x ∈ univ.erase i, q x ^ X x v‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (prod_nonneg fun l _ => pow_nonneg (hq l).1.le _)]
      exact prod_le_one₀ (fun l _ => pow_nonneg (hq l).1.le _) (fun l _ =>
        pow_le_one₀ (hq l).1.le (hq l).2.le)
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) he

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
