/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.SkorokhodEmbedding

/-!
# Tests for the optimal Skorokhod embedding problem

Distances between constant stopped paths, the Polish structure, concatenation, going paths,
stop-go pairs (none for a constant cost, as the defining inequality is strict), barriers, and the
problem for the Dirac target `δ_0`: the stopping time `0` solves (SEP), and for a constant cost the
problem is well posed, with value the constant, attained at `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open MathlibExt.MeasureTheory.OptimalTransport.SkorokhodEmbedding

namespace MathlibExtTest.MeasureTheory.OptimalTransport.SkorokhodEmbedding

-- The constant path `0` stopped at `t`.
private noncomputable def zeroPath (t : ℝ≥0) : StoppedPath := ⟨t, 0, rfl⟩

private lemma extend_zeroPath (t u : ℝ≥0) : (zeroPath t).extend u = 0 := rfl

-- Two constant paths are at distance the difference of their times.
example (s t : ℝ≥0) (h : s ≤ t) : dist (zeroPath s) (zeroPath t) = t - s := by
  rw [StoppedPath.dist_of_time_le _ _ h]
  simp only [extend_zeroPath, sub_self, abs_zero, Real.iSup_const_zero, max_self]
  exact max_eq_left (sub_nonneg.2 (NNReal.coe_le_coe.2 h))

-- The distance is symmetric, also when the times are in the other order.
example (p q : StoppedPath) : dist p q = dist q p := dist_comm p q

-- The space of stopped paths is Polish, so it is a standard Borel space for its Borel sets.
example : PolishSpace StoppedPath := StoppedPath.polishSpace

-- Concatenating the constant path stopped at `0` changes nothing.
example (p : StoppedPath) : p.concat (zeroPath 0) = p :=
  StoppedPath.ext_extend (add_zero _) fun u => by
    change p.extend (min u (p.time + 0)) + (zeroPath 0).extend _ = p.extend u
    rw [extend_zeroPath, add_zero, add_zero, p.extend_min]

-- After the constant path stopped at `s`, the concatenation follows the second path.
example (s : ℝ≥0) (q : StoppedPath) (u : Icc (0 : ℝ≥0) ((zeroPath s).concat q).time)
    (hu : (zeroPath s).time < u) :
    ((zeroPath s).concat q).path u =
      q.path ⟨u - (zeroPath s).time, zero_le, tsub_le_iff_left.2 u.2.2⟩ := by
  rw [StoppedPath.concat_path_of_lt _ _ _ hu]
  exact zero_add _

-- A shorter constant path is a going path of a longer one.
example : zeroPath 1 ∈ goingPaths {zeroPath 2} :=
  ⟨zeroPath 2, rfl, by norm_num [zeroPath], fun _ => rfl⟩

-- A path is not a going path of itself.
example (p : StoppedPath) : p ∉ goingPaths {p} := by
  rintro ⟨q, rfl, h, -⟩
  exact lt_irrefl _ h

-- A pair of paths ending at different points is not a stop-go pair.
example {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (γ : StoppedPath → ℝ) (p q : StoppedPath)
    (h : p.path ⟨p.time, zero_le, le_rfl⟩ ≠ q.path ⟨q.time, zero_le, le_rfl⟩) :
    (p, q) ∉ stopGoPairs B P γ :=
  fun hpq => h hpq.1

-- The empty set is `γ`-monotone.
example {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (γ : StoppedPath → ℝ) : IsGammaMonotone B P γ ∅ := by
  simp [IsGammaMonotone]

-- Root's barrier `{(t, x) : 1 ≤ |x|}` and the region after time `1` are barriers.
example : IsBarrier {y : ℝ≥0 × ℝ | 1 ≤ |y.2|} :=
  ⟨measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable,
    fun _ _ _ h _ => h⟩

example : IsBarrier {y : ℝ≥0 × ℝ | 1 ≤ y.1} :=
  ⟨measurableSet_le measurable_const measurable_fst, fun _ _ _ h hst => h.trans hst.le⟩

-- The region before time `1` is an inverse barrier but not a barrier.
example : IsInverseBarrier {y : ℝ≥0 × ℝ | y.1 ≤ 1} := fun _ _ _ h hts => hts.le.trans h

example : ¬ IsBarrier {y : ℝ≥0 × ℝ | y.1 ≤ 1} := by
  rintro ⟨-, h⟩
  have := h 0 2 0 (by simp) (by norm_num)
  norm_num at this

/-! ## The Dirac target -/

-- `δ_0` is a centered probability measure with finite second moment.
example : IsSkorokhodTarget (Measure.dirac (0 : ℝ)) where
  isProbabilityMeasure := inferInstance
  integrable_sq := integrable_dirac (by simp)
  integral_id := by simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {P : Measure Ω}

-- For a Brownian motion, the stopping time `0` embeds `δ_0`.
private lemma solvesSEP_zero [IsProbabilityMeasure P] (hB : IsBrownianReal B P) :
    SolvesSEP 𝒢 B P (Measure.dirac 0) (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) := by
  refine ⟨isStoppingTime_const 𝒢 0, ?_, ?_⟩
  · rw [stoppedValue_const]
    simpa [gaussianReal_zero_var] using hB.hasLaw_eval 0
  · change ∫⁻ _, (0 : ℝ≥0∞) ∂P < ∞
    simp

-- A constant cost has expectation the constant.
private lemma hasIntegral_const [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (c : ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    HasExtendedLebesgueIntegral
      (fun ω => ((fun _ : StoppedPath => c) (stoppedPathOf B τ ω) : EReal)) (c : ℝ) P := by
  simpa using hasExtendedLebesgueIntegral_of_integrable (μ := P) (g := fun _ : Ω => c)
    measurable_const (integrable_const c)

-- For a constant cost there are no stop-go pairs: with `σ ≡ 1`, both sides of the inequality are
-- `2c`, and the inequality is strict.
example [IsProbabilityMeasure P] (c : ℝ) : stopGoPairs B P (fun _ => c) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hσ : ∀ t : ℝ≥0, MeasurableSet[⨆ u ≤ t, MeasurableSpace.comap (B u) inferInstance]
      {ω : Ω | ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ t} := fun t => MeasurableSet.const _
  have h1 : ∫⁻ _ : Ω, (((1 : ℝ≥0) : WithTop ℝ≥0) : ℝ≥0∞) ∂P = 1 := by
    change ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P = 1
    simp
  have hc : ∀ q : StoppedPath, HasExtendedLebesgueIntegral
      (fun ω => (continuationCost (fun _ => c) q
        (stoppedPathOf B (fun _ => ((1 : ℝ≥0) : WithTop ℝ≥0)) ω) : EReal)) (c : ℝ) P := fun q => by
    simpa [continuationCost] using hasExtendedLebesgueIntegral_of_integrable (μ := P)
      (g := fun _ : Ω => c) measurable_const (integrable_const c)
  have := hx.2 _ hσ (by rw [h1]; exact one_pos) (by rw [h1]; exact ENNReal.one_lt_top) c c
    (hc x.1) (hc x.2) (EReal.coe_ne_bot c) (EReal.coe_ne_top c)
  exact lt_irrefl _ (by simpa only [add_comm] using this)

-- For a constant cost `c` and the target `δ_0`, the problem is well posed, its value is `c`,
-- and the stopping time `0` is optimal.
example [IsProbabilityMeasure P] (hB : IsBrownianReal B P) (c : ℝ) :
    IsWellPosed 𝒢 B P (Measure.dirac 0) (fun _ => c) ∧
      optimalValue 𝒢 B P (Measure.dirac 0) (fun _ => c) = c ∧
      IsOptimalSEP 𝒢 B P (Measure.dirac 0) (fun _ => c)
        (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) := by
  have h0 := solvesSEP_zero (𝒢 := 𝒢) hB
  have hc := hasIntegral_const (P := P) B c (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0))
  have hval : optimalValue 𝒢 B P (Measure.dirac 0) (fun _ => c) = c := by
    refine le_antisymm ?_ ?_
    · exact (iInf_le _ _).trans <| (iInf_le _ (c : EReal)).trans <| iInf_le _ ⟨h0, hc⟩
    · refine le_iInf fun τ => le_iInf fun L => le_iInf fun h => ?_
      exact ((hasIntegral_const B c τ).unique h.2).le
  refine ⟨⟨fun τ _ => ⟨c, EReal.coe_ne_bot c, hasIntegral_const B c τ⟩, _, h0, c, hc⟩, hval,
    h0, ?_⟩
  rw [hval]
  exact hc

end MathlibExtTest.MeasureTheory.OptimalTransport.SkorokhodEmbedding
