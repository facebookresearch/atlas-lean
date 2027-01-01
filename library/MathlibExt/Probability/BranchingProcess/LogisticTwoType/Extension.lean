/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.SampleLimit
import MathlibExt.Probability.KolmogorovContinuousModification
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous realizations of finite observation limits

Pass the fourth moment bound to pairs of evaluations. The Kolmogorov continuous
modification theorem then gives a continuous process preserving both the unit interval
and the finite observation limits.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

variable {ι : Type} [Finite ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {k : ℕ → ℕ} {R : Regime}

omit [Finite ι] in
/-- For any index type `ι` and continuous real function `G` on `ι → ℝ`, there exists a real
constant bounding `‖G z‖` whenever every coordinate of `z` lies in `[0, 1]`. -/
lemma continuous_cube_bound {G : (ι → ℝ) → ℝ} (hg : Continuous G) :
    ∃ C : ℝ, ∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → ‖G z‖ ≤ C := by
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨C, fun z hz => hc z ⟨fun i => (hz i).1, fun i => (hz i).2⟩⟩

namespace Regime

/-- Finite observation limits with values in the unit interval give convergence of
expectations of every continuous real test of a finite vector, using `Set.projIcc`. -/
lemma FiniteConvergence.integral (h : R.FiniteConvergence k P W)
    (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) (r : ι → ℝ≥0) {G : (ι → ℝ) → ℝ}
    (hg : Continuous G) :
    Tendsto (fun j => ∫ ω, G (fun i => R.localized (k j) (r i) ω) ∂R.inputs (k j)) atTop
      (𝓝 (∫ ω, G (fun i => W (r i) ω) ∂P)) := by
  let := Fintype.ofFinite ι
  obtain ⟨C, hc⟩ := continuous_cube_bound hg
  let f := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : ι → ℝ => G fun i => (Set.projIcc 0 1 zero_le_one (z i) : ℝ))
    (by fun_prop) C
    (fun z => hc _ fun i => (Set.projIcc 0 1 zero_le_one (z i)).property)
  have hh := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (h r).forall_aemeasurable (h r).aemeasurable_limit).mp (h r) f
  simpa only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    Set.projIcc_of_mem zero_le_one (hw _ _),
    Set.projIcc_of_mem zero_le_one (R.localized_mem _ _ _)] using hh

private lemma fourth_limit (h : R.FiniteConvergence k P W) (hk : Tendsto k atTop atTop)
    (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ≥0,
      (∫ ω, (W t ω - W s ω) ^ 4 ∂P) ≤ C * dist t s ^ 2 := by
  obtain ⟨C, hC, _, hm⟩ := R.increment_moments
  have hu (s t : ℝ≥0) (hst : s ≤ t) :
      (∫ ω, (W t ω - W s ω) ^ 4 ∂P) ≤ C * dist t s ^ 2 := by
    have hv : Tendsto
        (fun j => ∫ ω, (R.localized (k j) t ω - R.localized (k j) s ω) ^ 4 ∂R.inputs (k j))
        atTop (𝓝 (∫ ω, (W t ω - W s ω) ^ 4 ∂P)) :=
      h.integral hw (fun b : Bool => if b then t else s)
        (G := fun z => (z true - z false) ^ 4) (by fun_prop)
    let d := (t : ℝ) - s
    have he : C * dist t s ^ 2 = d * (C * d + 0) := by
      rw [NNReal.dist_eq, sq_abs]
      unfold d
      ring
    rw [he]
    have hl : Tendsto (fun ε : ℝ => d * (C * d + ε)) (𝓝[>] 0) (𝓝 (d * (C * d + 0))) :=
      (continuous_const.mul (continuous_const.add continuous_id')).continuousWithinAt
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply le_of_tendsto hv
    filter_upwards [hk.eventually (hm _ hε)] with j hj using hj s t s.coe_nonneg hst
  refine ⟨C, hC, fun s t => ?_⟩
  rcases le_total s t with hst | hst
  · exact hu s t hst
  have he (x y : ℝ) : (x - y) ^ 4 = (y - x) ^ 4 := by ring
  simpa only [he (W s _) (W t _), dist_comm s t] using hu t s hst

private lemma kolmogorov (h : R.FiniteConvergence k P W) (hk : Tendsto k atTop atTop)
    (hm : ∀ t, Measurable (W t)) (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) :
    ∃ M : ℝ≥0, IsKolmogorovProcess W P 4 2 M := by
  obtain ⟨C, hC, h₄⟩ := fourth_limit h hk hw
  let M : ℝ≥0 := ⟨C, hC.le⟩
  refine ⟨M, ?_, ?_, by norm_num, by norm_num⟩
  · intro s t
    rw [← BorelSpace.measurable_eq]
    exact (hm s).prodMk (hm t)
  · intro s t
    have hi : Integrable (fun ω => (W s ω - W t ω) ^ 4) P := by
      refine Integrable.of_bound (((hm s).sub (hm t)).pow_const 4).aestronglyMeasurable 1
        (.of_forall fun ω => ?_)
      obtain ⟨a, b⟩ := hw s ω
      obtain ⟨c, d⟩ := hw t ω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have he := ENNReal.ofReal_le_ofReal (h₄ t s)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by dsimp; positivity),
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow dist_nonneg] at he
    rw [← ENNReal.ofReal_coe_nnreal]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
    simp only [ENNReal.rpow_natCast, edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _),
      Even.pow_abs (by decide : Even 4)]
    exact he

/-- On every sequence of capacities tending to infinity there is a subsequence along
which the localized frequencies converge in all finite observations to a process with
measurable time sections and continuous paths in `[0,1]`, on a probability space in the
lowest universe. -/
theorem subsequence_continuous (R : Regime) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ (l : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → ℝ), StrictMono l ∧
      (∀ t, Measurable (W t)) ∧ (∀ ω, Continuous fun t => W t ω) ∧
      (∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) ∧ R.FiniteConvergence (k ∘ l) P W := by
  obtain ⟨l, Ω, m, P, hP, X, hl, hm, hw, h⟩ := R.subsequence_finite hk
  obtain ⟨M, hc⟩ := kolmogorov h (hk.comp hl.tendsto_atTop) hm hw
  obtain ⟨W, hW, hcont, he, _, hmem⟩ :=
    MathlibExt.Probability.KolmogorovContinuousModification.exists_continuous_modification
      hc (by norm_num)
  refine ⟨l, Ω, m, P, hP, W, hl, hW, hcont, fun t ω =>
    hmem _ isClosed_Icc ω (fun s => hw s ω) t, ?_⟩
  intro ι _ r
  apply (h r).congr (fun _ => .rfl)
  filter_upwards [ae_all_iff.mpr fun i => (he (r i)).symm] with ω hω using funext hω

end Regime

end

end MathlibExt.Probability.LogisticBranching
