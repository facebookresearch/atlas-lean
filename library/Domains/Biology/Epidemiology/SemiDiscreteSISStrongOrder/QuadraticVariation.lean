/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.MartingaleIncrements
public import MathlibExt.Probability.ElementaryItoIntegral
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.BrownianQuadraticVariationMoments

/-!
# Quadratic variation of Brownian motion with adapted weights

For a pre-Brownian motion `B` adapted to a filtration `F`, with increments independent of the
past, and weights `w k` that are `F (t k / n)`-measurable and bounded by `C`,
`E[(∑_{k < n} w k ((ΔB_k)² - t / n))²] ≤ 2 C² t² / n` on the uniform partition of `[0, t]`
(`integral_sum_weight_sq_le`). The proof closely follows that of `integral_weightedQVError_sq_le` in
`MathlibExt.Probability.BrownianQuadraticVariation`, which has the weights `φ (B (t k / n))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- The centered squared increments of a pre-Brownian motion along the uniform mesh: square
integrable, with mean `0` and second moment `2 (t / n)²`. -/
private lemma increment_stats (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n k : ℕ) :
    MemLp (fun ω ↦ (B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n) 2 P ∧
    (∫ ω, ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n) ∂P) = 0 ∧
    (∫ ω, ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n) ^ 2 ∂P) =
      2 * ((t : ℝ) / n) ^ 2 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hg : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 (t / n)) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    refine (memLp_id_gaussianReal (μ := 0) (v := t / n) (4 : ℕ)).integrable_norm_pow'.congr
      (Eventually.of_forall fun x ↦ ?_)
    simp only [id, Real.norm_eq_abs, ← pow_mul]
    exact (by decide : Even 4).pow_abs x
  have h2 : MemLp (fun ω ↦ (B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2) 2 P :=
    (hB.hasLaw_increment_uniformMesh t n k).memLp_comp hg
  have hm := hB.integral_sq_increment_uniformMesh t n k
  have hv := hB.variance_sq_increment_uniformMesh t n k
  rw [variance_eq_integral h2.aestronglyMeasurable.aemeasurable, hm] at hv
  refine ⟨h2.sub (memLp_const _), ?_, hv⟩
  rw [integral_sub (h2.integrable one_le_two) (integrable_const _), hm]
  simp

private lemma indep_past
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    (s t : ℝ≥0) (hst : s ≤ t) {f : Ω → ℝ} (hf : Measurable[F s] f)
    (g : ℝ → ℝ) (hg : Measurable g) :
    IndepFun f (fun ω ↦ g (B t ω - B s ω)) P := by
  apply (IndepFun_iff_Indep _ _ _).2
  exact indep_of_indep_of_le (hInd s t hst).symm hf.comap_le
    (hg.comp (comap_measurable _)).comap_le

/-- For a pre-Brownian motion `B` adapted to `F` and measurable weights `w k` bounded by `C`, the
weighted quadratic-variation error `∑_{k < n} w k ((ΔB_k)² - t / n)` is square integrable. -/
theorem memLp_sum_weight (hB : IsPreBrownianReal B P) (hBF : Adapted F B) (t : ℝ≥0) (n : ℕ)
    (w : ℕ → Ω → ℝ) (hw : ∀ k, Measurable (w k)) {C : ℝ} (hwC : ∀ (k : ℕ) (ω : Ω), |w k ω| ≤ C) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range n, w k ω *
      ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n)) 2 P := by
  refine memLp_finsetSum _ fun k _ ↦ ?_
  have hm (u : ℝ≥0) : Measurable (B u) := (hBF u).mono (F.le u) le_rfl
  refine ((increment_stats hB t n k).1.const_mul |C|).of_le
    ((hw k).mul (((hm _).sub (hm _)).pow_const 2 |>.sub_const _)).aestronglyMeasurable ?_
  filter_upwards [] with ω
  simp only [Real.norm_eq_abs, abs_mul, abs_abs]
  exact mul_le_mul_of_nonneg_right ((hwC _ _).trans (le_abs_self C)) (abs_nonneg _)

/-- **Weighted quadratic variation of Brownian motion with adapted weights.** For a pre-Brownian
motion `B` adapted to `F` with increments independent of the past, and weights `w k` that are
`F (t k / n)`-measurable and bounded by `C`, the second moment of
`∑_{k < n} w k ((ΔB_k)² - t / n)` is at most `2 C² t² / n` (`n ≥ 1`). -/
theorem integral_sum_weight_sq_le (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    (t : ℝ≥0) {n : ℕ} (hn : 0 < n) (w : ℕ → Ω → ℝ)
    (hw : ∀ k : ℕ, Measurable[F (t * k / n)] (w k)) {C : ℝ}
    (hwC : ∀ (k : ℕ) (ω : Ω), |w k ω| ≤ C) :
    ∫ ω, (∑ k ∈ Finset.range n, w k ω *
      ((B (t * (k + 1) / n) ω - B (t * k / n) ω) ^ 2 - (t : ℝ) / n)) ^ 2 ∂P ≤
        2 * C ^ 2 * (t : ℝ) ^ 2 / n := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let u (k : ℕ) : ℝ≥0 := t * k / n
  let D (k : ℕ) (ω : Ω) : ℝ := (B (u (k + 1)) ω - B (u k) ω) ^ 2 - (t : ℝ) / n
  let f (k : ℕ) (ω : Ω) : ℝ := w k ω * D k ω
  have hu {j k : ℕ} (hjk : j ≤ k) : u j ≤ u k := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hjk) t.coe_nonneg) (by positivity)
  have hm (k : ℕ) : Measurable (B (u k)) := (hBF _).mono (F.le _) le_rfl
  have hD (k : ℕ) : Measurable (D k) := by
    dsimp [D]
    fun_prop
  have hstats (k : ℕ) : MemLp (D k) 2 P ∧ (∫ ω, D k ω ∂P) = 0 ∧
      (∫ ω, D k ω ^ 2 ∂P) = 2 * ((t : ℝ) / n) ^ 2 := by
    simpa only [D, u, Nat.cast_add, Nat.cast_one] using increment_stats hB t n k
  have hwm (k : ℕ) : Measurable (w k) := (hw k).mono (F.le _) le_rfl
  have hf (k : ℕ) : MemLp (f k) 2 P := by
    refine ((hstats k).1.const_mul |C|).of_le ((hwm k).mul (hD k)).aestronglyMeasurable ?_
    filter_upwards [] with ω
    simp only [f, Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right ((hwC _ _).trans (le_abs_self C)) (abs_nonneg _)
  have hd (k : ℕ) : ∫ ω, f k ω ^ 2 ∂P ≤ C ^ 2 * (2 * ((t : ℝ) / n) ^ 2) := by
    have hiD := (hstats k).1.integrable_sq
    calc
      _ ≤ ∫ ω, C ^ 2 * D k ω ^ 2 ∂P := by
        apply integral_mono (hf k).integrable_sq (hiD.const_mul (C ^ 2))
        intro ω
        dsimp [f]
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact sq_le_sq.2 ((hwC _ _).trans (le_abs_self C))
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        exact (hstats k).2.2
  have hc (j k : ℕ) (hjk : j < k) : ∫ ω, f j ω * f k ω ∂P = 0 := by
    have hp : Measurable[F (u k)] (fun ω ↦ f j ω * w k ω) := by
      have hj : Measurable[F (u k)] (B (u j)) := (hBF _).mono (F.mono (hu hjk.le)) le_rfl
      have hj1 : Measurable[F (u k)] (B (u (j + 1))) := (hBF _).mono (F.mono (hu hjk)) le_rfl
      have hwj : Measurable[F (u k)] (w j) := (hw j).mono (F.mono (hu hjk.le)) le_rfl
      have hwk : Measurable[F (u k)] (w k) := hw k
      dsimp [f, D]
      fun_prop
    have hind := indep_past hInd (u k) (u (k + 1)) (hu (Nat.le_succ k)) hp
      (fun x : ℝ ↦ x ^ 2 - (t : ℝ) / n) (by fun_prop)
    calc
      _ = ∫ ω, (f j ω * w k ω) * D k ω ∂P := by
        congr 1
        ext ω
        dsimp [f]
        ring
      _ = (∫ ω, f j ω * w k ω ∂P) * ∫ ω, D k ω ∂P :=
        hind.integral_fun_mul_eq_mul_integral
          ((hp.mono (F.le _) le_rfl).aestronglyMeasurable) (hD k).aestronglyMeasurable
      _ = 0 := by rw [(hstats k).2.1, mul_zero]
  have hb : ∫ ω, (∑ k ∈ Finset.range n, f k ω) ^ 2 ∂P ≤ n * (C ^ 2 * (2 * ((t : ℝ) / n) ^ 2)) := by
    rw [integral_sum_sq_eq_of_orthogonal f hf hc n]
    refine (Finset.sum_le_sum fun k _ ↦ hd k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [f, D, u, Nat.cast_add, Nat.cast_one] at hb
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  convert hb using 1
  field_simp

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
