/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.ItoIdentification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expectations of stopped left sums

For bounded adapted coefficients, the elementary martingale has mean zero and its
isometry bounds the second moment. Clipping at a fixed height passes to an almost
sure limit by dominated convergence. The second-moment bound controls the discarded
part uniformly in the mesh.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W H : ℝ≥0 → Ω → ℝ}

private theorem tail_bound {m : ℕ} (hm : 0 < m) (x : ℝ) : |clampValue m x - x| ≤ x ^ 2 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : |x| ≤ m
  · rw [clampValue_eq h, sub_self, abs_zero]
    positivity
  have hx : |x| ≤ x ^ 2 / m := by
    rw [le_div_iff₀ hp, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg _)
  apply le_trans _ hx
  unfold clampValue
  rcases le_total x 0 with h₁|h₁
  · rw [abs_of_nonpos h₁] at h ⊢
    rw [min_eq_right (h₁.trans hp.le), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg h₁] at h ⊢
    rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    linarith

private theorem zero_mean_limit [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {L : Ω → ℝ}
    {C M : ℝ} (hX : ∀ j, MemLp (X j) 2 P) (h₀ : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hC : ∀ j, ∫ ω, (X j ω) ^ 2 ∂P ≤ C) (hM : ∀ ω, |L ω| ≤ M)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => X j ω) atTop (𝓝 (L ω))) :
    Integrable L P ∧ ∫ ω, L ω ∂P = 0 := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hX j).aestronglyMeasurable) hlim
  refine ⟨Integrable.of_bound hm M (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hM ω)), ?_⟩
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with m hm hM'
  let Y := fun j ω => clampValue m (X j ω)
  have hY (j) : AEStronglyMeasurable (Y j) P :=
    (clamp_cont m).comp_aestronglyMeasurable (hX j).aestronglyMeasurable
  have hb (j) : ∀ᵐ ω ∂P, ‖Y j ω‖ ≤ (m : ℝ) :=
    ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (clamp_bound m _)
  have hc : Tendsto (fun j => ∫ ω, Y j ω ∂P) atTop (𝓝 (∫ ω, L ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (m : ℝ)) hY (integrable_const _) hb
    filter_upwards [hlim] with ω hω
    have h := ((clamp_cont m).tendsto _).comp hω
    rwa [clampValue_eq ((hM ω).trans hM')] at h
  apply le_of_tendsto hc.abs
  filter_upwards with j
  have h := norm_integral_le_of_norm_le (f := fun ω => Y j ω - X j ω)
    ((hX j).integrable_sq.div_const (m : ℝ)) (ae_of_all _ fun ω =>
      (Real.norm_eq_abs _).le.trans (tail_bound hm (X j ω)))
  rw [integral_sub (Integrable.of_bound (hY j) _ (hb j)) ((hX j).integrable (by norm_num)),
    h₀, sub_zero, Real.norm_eq_abs, integral_div] at h
  exact h.trans (div_le_div_of_nonneg_right (hC j) (Nat.cast_nonneg _))

private theorem elementary_sq [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (K : ElementaryIntegrand F) (T : ℝ≥0) :
    ∫ ω, K.itoIntegral W T ω ^ 2 ∂P ≤ K.bound ^ 2 * T := by
  let g := fun i => (↑(min (K.time i) T) : ℝ)
  have he : (∑ i : Fin K.n, (g i.succ - g i.castSucc)) = g (Fin.last K.n) - g 0 := by
    have hh := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
    rw [Finset.sum_sub_distrib]
    linarith
  have hb (i : Fin K.n) : (∫ ω, K.coeff i ω ^ 2 ∂P) ≤ K.bound ^ 2 := by
    have hs (ω) : ‖K.coeff i ω ^ 2‖ ≤ K.bound ^ 2 := by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (K.abs_coeff_le i ω) 2
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => K.coeff i ω ^ 2)
      (C := K.bound ^ 2) (ae_of_all _ hs)
  rw [K.integral_itoIntegral_sq_eq_sum hW hWF hInd]
  apply le_trans (b := ∑ i : Fin K.n, K.bound ^ 2 * (g i.succ - g i.castSucc))
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hb i) (sub_nonneg.mpr (NNReal.coe_mono
      (min_le_min (K.monotone_time (Fin.castSucc_le_succ i)) le_rfl)))
  · rw [← Finset.mul_sum, he]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sub_le_self _ (NNReal.coe_nonneg _)).trans (NNReal.coe_mono (min_le_right ..))

/-- If the left sums of a bounded adapted process on the dyadic mesh converge almost
surely to a bounded random variable, that limit is integrable and has integral zero.
The adapted driver has pre-Brownian law and each increment is independent of the past. -/
theorem grid_mean_zero [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hH : Adapted F H) {T : ℝ≥0} {C M : ℝ} (hb : ∀ s, ∀ ω, |H s ω| ≤ C)
    {L : Ω → ℝ} (hM : ∀ ω, |L ω| ≤ M)
    (hp : ∀ᵐ ω ∂P, Tendsto (fun j => ∑ k ∈ Finset.range (2 ^ j),
      H (mesh T j k).toNNReal ω * jump T (fun s => W s.toNNReal ω) j k) atTop (𝓝 (L ω))) :
    Integrable L P ∧ ∫ ω, L ω ∂P = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_ge C
  let K := gridStep hH T m
  have h₀ (j) : (∫ ω, (K j).itoIntegral W T ω ∂P) = 0 := by
    have he := ((K j).martingale_itoIntegral hW hWF hInd).setIntegral_eq
      (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simpa only [setIntegral_univ, ElementaryIntegrand.itoIntegral_zero, Pi.zero_apply,
      integral_zero] using he.symm
  refine zero_mean_limit (X := fun j => (K j).itoIntegral W T) (C := (m : ℝ) ^ 2 * T)
    (fun j => (K j).memLp_itoIntegral hW T) h₀ (fun j => elementary_sq hW hWF hInd (K j) T) hM ?_
  filter_upwards [hp] with ω hω
  apply hω.congr
  intro j
  unfold K
  rw [gridStep_terminal]
  exact Finset.sum_congr rfl fun k _ => by rw [clampValue_eq ((hb _ _).trans hm)]

/-- The terminal change less the integrated generator, evaluated through a time `b`. -/
def balance (u ut ux uxx : ℝ → ℝ → ℝ) (Y B : ℝ → ℝ) (σ a b : ℝ) :=
  u b (Y b) - u a (Y a) - ∫ s in a..b,
    ut s (Y s) + ux s (Y s) * B s + σ ^ 2 / 2 * uxx s (Y s)

/-- A stopped identity for a `TestField` on a closed rectangle and adapted paths
driven by `σ W` and continuous drift on a probability space. The adapted pre-Brownian
driver has increments independent of the past. The paths start at `a ≥ 0` and remain
strictly between `l` and `r` through `τ`, where `a ≤ τ ≤ T`. The live event at `s` is
measurable in the time-`s` filtration. With bounded terminal change less generator,
that difference is integrable and has expectation zero. -/
theorem stopped_mean_zero [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    {T : ℝ≥0} {a σ l r M : ℝ} {τ : Ω → ℝ} {Y B : Ω → ℝ → ℝ}
    {u ut ux uxx : ℝ → ℝ → ℝ} (hu : TestField a T l r u ut ux uxx)
    (ha : 0 ≤ a) (hτ : ∀ ω, τ ω ∈ Icc a (T : ℝ))
    (hlive : ∀ s ∈ Icc a (T : ℝ), MeasurableSet[F s.toNNReal] {ω | s < τ ω})
    (hy : ∀ s ∈ Icc a (T : ℝ), Measurable[F s.toNNReal] (fun ω => Y ω s))
    (hpath : ∀ ω, Driven T a σ (Y ω) (fun t => W t.toNNReal ω) (B ω))
    (hinside : ∀ ω, ∀ s ∈ Icc a (τ ω), Y ω s ∈ Ioo l r)
    (hM : ∀ ω, |balance u ut ux uxx (Y ω) (B ω) σ a (τ ω)| ≤ M) :
    Integrable (fun ω => balance u ut ux uxx (Y ω) (B ω) σ a (τ ω)) P ∧
      ∫ ω, balance u ut ux uxx (Y ω) (B ω) σ a (τ ω) ∂P = 0 := by
  classical
  let H (s : ℝ≥0) (ω : Ω) := if a ≤ s ∧ (s : ℝ) < τ ω then σ * ux s (Y ω s) else 0
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu.space
  have hb (s : ℝ≥0) (ω) : |H s ω| ≤ |σ| * max C 0 := by
    unfold H
    split
    next h =>
      rw [abs_mul]
      have ht : (s : ℝ) ∈ Icc a (T : ℝ) := ⟨h.1, h.2.le.trans (hτ ω).2⟩
      have hx := mem_Icc_of_Ioo (hinside ω s ⟨h.1, h.2.le⟩)
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans
        ((hC (s, Y ω s) ⟨ht, hx⟩).trans (le_max_left ..))) (abs_nonneg _)
    next => simp only [abs_zero]; positivity
  have hH : Adapted F H := by
    intro s
    by_cases hs : (s : ℝ) ∈ Icc a (T : ℝ)
    · have hh := hy s hs
      have he := hlive s hs
      rw [Real.toNNReal_coe] at hh he
      have hr : l ≤ r := by
        obtain ⟨ω⟩ := Measure.nonempty_of_neZero P
        have h := hinside ω a ⟨le_rfl, (hτ ω).1⟩
        exact (h.1.trans h.2).le
      let U := IccExtend hr ((Icc l r).domRestrict (ux s))
      have hU : Continuous U :=
        continuous_IccExtend_iff.mpr (hu.space.uncurry_left _ hs).domRestrict
      have eq : H s = {ω | (s : ℝ) < τ ω}.indicator (fun ω => σ * U (Y ω s)) := by
        funext ω
        by_cases h : (s : ℝ) < τ ω
        · rw [indicator_of_mem (show ω ∈ {ω | (s : ℝ) < τ ω} from h)]
          simp only [H, hs.1, h, and_self, ↓reduceIte, U,
            IccExtend_of_mem hr _ (mem_Icc_of_Ioo (hinside ω s ⟨hs.1, h.le⟩))]
          rfl
        · simp [H, h]
      rw [eq]
      exact (measurable_const.mul (hU.measurable.comp hh)).indicator he
    · have eq : H s = fun _ => 0 := by
        funext ω
        have h : ¬(a ≤ s ∧ (s : ℝ) < τ ω) := fun h => hs ⟨h.1, h.2.le.trans (hτ ω).2⟩
        simp [H, h]
      rw [eq]
      exact measurable_const
  apply grid_mean_zero hW hWF hInd hH (T := T) hb hM
  filter_upwards [ae_dyadic_variation hW T] with ω hw
  apply ((hpath ω).chain_rule hu hw ha (hτ ω).1 (hτ ω).2 (hinside ω)).congr
  intro j
  rw [cells_sum (hτ ω).1 (hτ ω).2]
  apply Finset.sum_congr rfl
  intro k _
  simp only [H, Real.coe_toNNReal _ (mesh_nonneg ..), ite_mul, zero_mul]

end

end Domains.Biology.CancerGenomics.DetectionDelay
