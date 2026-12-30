/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.HydrodynamicLimit

/-!
# Checks for the hydrodynamic limit of the zero-range process

The hypotheses of `hydrodynamicLimit` hold together for independent walkers in a constant
environment, started without particles.
-/

open MeasureTheory Filter Topology InformationTheory
open WantedExt.Biology.ZeroRangeChemotaxisWanted
open WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

namespace DomainsTest.Biology.PatternFormation.ZeroRangeChemotaxis

/-- The jump rate of independent walkers. -/
def walkers (n : ℕ) : ℝ := n

theorem isRate_walkers : IsRate walkers 1 1 where
  nonneg n := Nat.cast_nonneg n
  zero_iff n := Nat.cast_eq_zero
  lip n := by simp [walkers]
  slope_pos := one_pos
  lin n := by simp [walkers]

-- The one-site law of independent walkers is a Poisson law, whose mean is its parameter.
theorem siteMean_walkers {ψ : ℝ} (hψ : 0 ≤ ψ) : siteMean walkers ψ = ψ :=
  le_antisymm (by simpa using siteMean_le isRate_walkers hψ)
    (by simpa using le_siteMean isRate_walkers hψ)

-- In a constant environment the macroscopic density of independent walkers is the fugacity.
theorem macroDensity_walkers (u : Torus 1) {φ : ℝ} (hφ : 0 ≤ φ) :
    macroDensity (fun _ => 1) (Measure.dirac 0) walkers u φ = φ := by
  rw [macroDensity, integral_dirac]
  simpa using siteMean_walkers hφ

-- The relative entropy of a point mass is minus the logarithm of the mass of the point.
theorem klDiv_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {ν : Measure α}
    [IsProbabilityMeasure ν] {x : α} (h : ν {x} ≠ 0) :
    klDiv (Measure.dirac x) ν = ENNReal.ofReal (-Real.log (ν.real {x})) := by
  have hac : Measure.dirac x ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem]
    exact fun hx => h (measure_mono_null (Set.singleton_subset_iff.2 hx) h0)
  have h1 : (Measure.dirac x).rnDeriv ν x * ν {x} = 1 := by
    rw [← lintegral_singleton, Measure.setLIntegral_rnDeriv hac]
    simp
  have h2 : ((Measure.dirac x).rnDeriv ν x).toReal * ν.real {x} = 1 := by
    rw [measureReal_def, ← ENNReal.toReal_mul, h1, ENNReal.toReal_one]
  rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac, llr,
    probReal_univ, probReal_univ, add_sub_cancel_right, eq_inv_of_mul_eq_one_left h2, Real.log_inv]

-- The empty configuration is a zero-range evolution.
theorem isZeroRangeEvolution_empty {N : ℕ} (p : Site 1 N → ℝ) :
    IsZeroRangeEvolution walkers p (Measure.dirac 0) fun _ => Measure.dirac 0 := by
  refine ⟨rfl, fun f hf _ => ⟨fun t _ => ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩,
    continuousOn_const, fun t _ => ?_⟩⟩
  have h0 : zeroRangeGen walkers p f 0 = 0 := by simp [zeroRangeGen, walkers]
  rw [integral_dirac (zeroRangeGen walkers p f), h0]
  exact hasDerivAt_const t _

-- All the hypotheses of the hydrodynamic limit hold for the empty system.
example : ∀ᵐ _q ∂(Measure.dirac (0 : Env 1)), ∀ t : ℝ, 0 < t → ∀ G : C(Torus 1, ℝ),
    ∀ δ : ℝ, 0 < δ → Tendsto (fun N => (Measure.dirac (0 : Config 1 N))
      {η | δ ≤ |empiricalMean G η - macroMean G fun _ => 0|}) atTop (𝓝 0) := by
  have hp : ∀ (N : ℕ) (x : Site 1 N), chemEnv (fun _ => 1) (0 : Env 1) x = 1 := fun N x => by
    simp [chemEnv]
  refine hydrodynamicLimit 1 le_rfl (1 / 2) 2 (by norm_num) (by norm_num) (fun _ => 1)
    contDiff_const (fun _ => zero_le_one) (Measure.dirac 0) inferInstance ?_ ?_ ?_ ?_ ?_ walkers
    isRate_walkers.nonneg isRate_walkers.zero_iff ⟨1, isRate_walkers.lip⟩
    ⟨1, one_pos, fun n hn => ?_⟩ (fun _ => 0) MemLp.zero' (fun _ _ => Measure.dirac 0) ?_ ?_ ?_
    (fun _ _ _ => Measure.dirac 0) (fun _ _ _ => inferInstance) ?_ (fun _ r => r) ?_ ?_
    (fun _ _ hr => hr) (fun _ _ => 0) (fun _ => MemLp.zero') (fun _ _ => le_rfl) (fun _ => rfl)
    measurable_const ?_ ?_ ?_
  · intro z
    have hz : Measurable fun q : Env 1 => envShift q z :=
      measurable_pi_iff.2 fun w => measurable_pi_apply (w + z)
    refine ⟨hz, ?_⟩
    rw [Measure.map_dirac' hz]
    rfl
  · intro s hs _
    rw [Measure.dirac_apply' _ hs]
    by_cases h : (0 : Env 1) ∈ s
    · right; simp [h]
    · left; simp [h]
  · simp
  · exact ⟨0, by simp⟩
  · rw [ae_dirac_eq, eventually_pure]
    intro N x
    rw [hp]
    constructor <;> norm_num
  · rw [walkers, div_self (Nat.cast_ne_zero.2 hn)]
  · exact Eventually.of_forall fun _ _ => inferInstance
  · refine Eventually.of_forall fun _ G δ hδ => tendsto_const_nhds.congr fun N => ?_
    rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet, Set.indicator_of_notMem]
    simp [empiricalMean, macroMean, hδ]
  · rw [ae_dirac_eq, eventually_pure]
    refine ⟨1, one_pos, Real.log (partFun walkers 1), fun N => ⟨?_, integrable_dirac (by simp), ?_⟩⟩
    · have hprob : ∀ x : Site 1 N, IsProbabilityMeasure
          (siteLaw walkers ((chemEnv (fun _ => 1) (0 : Env 1) x)⁻¹ * 1)) := fun x => by
        rw [hp]; exact isProbabilityMeasure_siteLaw isRate_walkers (by norm_num)
      have : IsProbabilityMeasure (grandCan walkers (chemEnv (fun _ => 1) (0 : Env 1) :
          Site 1 N → ℝ) 1) := by unfold grandCan; infer_instance
      have hm : (grandCan walkers (chemEnv (fun _ => 1) (0 : Env 1) : Site 1 N → ℝ) 1).real {0} =
          (partFun walkers 1)⁻¹ ^ N := by
        have h1 := mass_grandCan isRate_walkers (p := (chemEnv (fun _ => 1) (0 : Env 1) :
          Site 1 N → ℝ)) (fun x => by rw [hp]; exact one_pos) one_pos 0
        rw [mass] at h1
        rw [h1, gcWeight]
        simp [hp, siteWt_zero]
      have hZ := partFun_pos isRate_walkers (zero_le_one' ℝ)
      rw [klDiv_dirac, hm, Real.log_pow, Real.log_inv, pow_one]
      · exact le_of_eq (by ring_nf)
      · intro h0
        rw [measureReal_def, h0, ENNReal.toReal_zero] at hm
        exact (pow_pos (inv_pos.2 hZ) N).ne hm
    · rw [integral_dirac]
      simpa using mul_nonneg (Real.log_nonneg (one_le_partFun isRate_walkers (zero_le_one' ℝ)))
        (Nat.cast_nonneg N)
  · exact Eventually.of_forall fun q N => isZeroRangeEvolution_empty _
  · intro u r hr s hs hrs
    simp only [macroDensity_walkers u hr, macroDensity_walkers u hs]
    exact hrs
  · exact fun u r hr => macroDensity_walkers u hr
  all_goals simp

end DomainsTest.Biology.PatternFormation.ZeroRangeChemotaxis
