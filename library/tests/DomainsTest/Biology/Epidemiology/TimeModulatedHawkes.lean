/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TimeModulatedHawkes
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Tests for the time-modulated Hawkes epidemic

`mgf_moments_timeModulatedHawkes` applied to the model with no imported cases and no secondary
cases (`σ = μ = ν = 0`, `τ = 1`), realized on a one-point probability space with one mark:
there are no immigrants (`K = 0`), every cluster is its immigrant alone (`F = 1`), and every
case has no offspring. Every hypothesis of the theorem is discharged, and its conclusion gives
`E N(1) = 0` and `E₁(0) = 1`.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.Epidemiology.TimeModulatedHawkesWanted

namespace DomainsTest.Biology.Epidemiology.TimeModulatedHawkes

/-- On a one-point probability space every family of random variables is independent. -/
theorem iIndepFun_dirac_unit {ι : Type*} {β : ι → Type*} {m : ∀ i, MeasurableSpace (β i)}
    (f : ∀ i, Unit → β i) : iIndepFun f (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, () ∈ f i ⁻¹' sets i
  · rw [Measure.dirac_apply_of_mem (Set.mem_iInter₂.2 h)]
    exact (Finset.prod_eq_one fun i hi => Measure.dirac_apply_of_mem (h i hi)).symm
  · simp only [not_forall] at h
    obtain ⟨i, hi, hni⟩ := h
    rw [Measure.dirac_apply, Set.indicator_of_notMem fun hm => hni (Set.mem_iInter₂.1 hm i hi),
      Finset.prod_eq_zero hi (by rw [Measure.dirac_apply, Set.indicator_of_notMem hni])]

/-- The trivial model: no imported cases and no secondary cases. -/
theorem trivial_model :
    (∃ θc : ℝ, 0 < θc ∧
      (∀ z : ℂ, z.re < θc →
        ∫ ω, Complex.exp (z * (totalCases (fun _ : Unit => 0) (fun _ _ => 1) ω : ℂ))
            ∂Measure.dirac () =
          Complex.exp (∫ t in Set.Ico 0 1,
            (clusterMGF (Measure.dirac ()) (fun _ _ => 1) t z - 1) * ((0 : ℝ) : ℂ) ∂volume))) ∧
    ∫ ω, (totalCases (fun _ : Unit => 0) (fun _ _ => 1) ω : ℝ) ∂Measure.dirac () =
      ∫ t in Set.Ico 0 1, clusterMean (Measure.dirac ()) (fun _ _ => 1) t * 0 ∂volume ∧
    clusterMean (Measure.dirac ()) (fun (_ : ℝ) (_ : Unit) => 1) 0 = 1 +
      ∫ v in Set.Ioc 0 1, clusterMean (Measure.dirac ()) (fun _ _ => 1) v * 0 *
        meanKernel (fun (_ : ℝ) (_ : Unit) => (0 : ℝ)) (Measure.dirac ()) (v - 0) ∂volume := by
  have hmass : ∀ t : ℝ, offspringMean (fun _ => (0 : ℝ)) (fun (_ : ℝ) (_ : Unit) => (0 : ℝ))
      1 t () = 0 := fun t => by simp [offspringMean]
  have hjoint : ∀ t : ℝ, offspringJointLaw (fun _ => (0 : ℝ))
      (fun (_ : ℝ) (_ : Unit) => (0 : ℝ)) (Measure.dirac ()) (fun (_ : ℝ) (_ : Unit) => 1) 1 t () =
      Measure.dirac (0, fun _ => (t, 0)) := by
    intro t
    rw [offspringJointLaw, hmass, poissonMeasure_zero]
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single 0 fun J hJ => by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_notMem
        (show (0 : ℕ) ∉ ({J} : Set ℕ) from fun h => hJ (Set.mem_singleton_iff.1 h).symm),
        zero_mul]]
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton 0), one_smul,
      Measure.pi_of_empty (x := fun i => Fin.elim0 i), Measure.map_dirac' Subsingleton.measurable]
    congr
  have hpair : immigrantPairLaw (fun _ => (0 : ℝ)) (Measure.dirac ())
      (fun (_ : ℝ) (_ : Unit) => 1) 1 = Measure.dirac ((0 : ℝ), 1) := by
    have hITL : immigrationTimeLaw (fun _ => (0 : ℝ)) 1 = Measure.dirac 0 := by
      simp [immigrationTimeLaw, immigrationMean]
    have hκ : ∀ v : ℝ, (clusterLaw (Measure.dirac ()) (fun (_ : ℝ) (_ : Unit) => 1) v).map
        (fun s => (v, s)) = Measure.dirac (v, 1) := fun v => by
      rw [clusterLaw, Measure.map_const, measure_univ, one_smul,
        Measure.map_dirac' measurable_prodMk_left]
    rw [immigrantPairLaw, hITL]
    simp_rw [hκ]
    exact Measure.dirac_bind (Measure.measurable_dirac.comp (by fun_prop)) 0
  obtain ⟨⟨θc, hθc, hmgf, -, -⟩, hmean, -, hE₁, -, -⟩ :=
    mgf_moments_timeModulatedHawkes (M := Unit) (Ω := Unit) (Measure.dirac ()) (Measure.dirac ())
      (fun _ => 0) (fun _ => 0) (fun _ _ => 0) 1 (fun _ => 0) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 1) (fun _ _ => ()) (fun t _ => (0, fun _ => (t, 0))) one_pos
      measurable_const (fun _ => le_rfl) (by simp) measurable_const (fun _ => le_rfl) (by simp)
      measurable_const (fun _ _ => le_rfl) (by simp) (by simp [meanKernel]) measurable_const
      ⟨aemeasurable_const, by simp [immigrationMean, poissonMeasure_zero]⟩
      (fun _ => measurable_const)
      (fun _ => ⟨aemeasurable_const, by rw [hpair, Measure.map_const]; simp⟩)
      measurable_const (fun _ => measurable_const) (fun _ => measurable_const)
      (iIndepFun_dirac_unit _)
      (fun t _ g _ => by
        rw [lintegral_dirac, lintegral_dirac, hjoint, lintegral_dirac])
      (fun t _ => ⟨aemeasurable_const, by simp [clusterLaw]⟩)
  exact ⟨⟨θc, hθc, hmgf⟩, hmean, hE₁ 0 ⟨le_rfl, zero_le_one⟩⟩

/-- A constant kernel, for which `R₀ = ∞`: the theorem for bounded rates still applies. There are no
imported cases, the mobility factor is zero, and every mark has kernel `1`. -/
theorem constant_kernel_model :
    ¬ (∫⁻ t in Set.Ioi 0, ENNReal.ofReal
        (meanKernel (fun (_ : ℝ) (_ : Unit) => (1 : ℝ)) (Measure.dirac ()) t) ∂volume < ⊤) ∧
    ∫ ω, (totalCases (fun _ : Unit => 0) (fun _ _ => 1) ω : ℝ) ∂Measure.dirac () =
      ∫ t in Set.Ico 0 1, clusterMean (Measure.dirac ()) (fun _ _ => 1) t * 0 ∂volume := by
  have hR0 : ¬ (∫⁻ t in Set.Ioi 0, ENNReal.ofReal
      (meanKernel (fun (_ : ℝ) (_ : Unit) => (1 : ℝ)) (Measure.dirac ()) t) ∂volume < ⊤) := by
    simp [meanKernel]
  have hmass : ∀ t : ℝ, offspringMean (fun _ => (0 : ℝ)) (fun (_ : ℝ) (_ : Unit) => (1 : ℝ))
      1 t () = 0 := fun t => by simp [offspringMean]
  have hjoint : ∀ t : ℝ, offspringJointLaw (fun _ => (0 : ℝ))
      (fun (_ : ℝ) (_ : Unit) => (1 : ℝ)) (Measure.dirac ()) (fun (_ : ℝ) (_ : Unit) => 1) 1 t () =
      Measure.dirac (0, fun _ => (t, 0)) := by
    intro t
    rw [offspringJointLaw, hmass, poissonMeasure_zero]
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single 0 fun J hJ => by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_notMem
        (show (0 : ℕ) ∉ ({J} : Set ℕ) from fun h => hJ (Set.mem_singleton_iff.1 h).symm),
        zero_mul]]
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton 0), one_smul,
      Measure.pi_of_empty (x := fun i => Fin.elim0 i), Measure.map_dirac' Subsingleton.measurable]
    congr
  have hpair : immigrantPairLaw (fun _ => (0 : ℝ)) (Measure.dirac ())
      (fun (_ : ℝ) (_ : Unit) => 1) 1 = Measure.dirac ((0 : ℝ), 1) := by
    have hITL : immigrationTimeLaw (fun _ => (0 : ℝ)) 1 = Measure.dirac 0 := by
      simp [immigrationTimeLaw, immigrationMean]
    have hκ : ∀ v : ℝ, (clusterLaw (Measure.dirac ()) (fun (_ : ℝ) (_ : Unit) => 1) v).map
        (fun s => (v, s)) = Measure.dirac (v, 1) := fun v => by
      rw [clusterLaw, Measure.map_const, measure_univ, one_smul,
        Measure.map_dirac' measurable_prodMk_left]
    rw [immigrantPairLaw, hITL]
    simp_rw [hκ]
    exact Measure.dirac_bind (Measure.measurable_dirac.comp (by fun_prop)) 0
  obtain ⟨-, hmean, -⟩ :=
    mgf_moments_timeModulatedHawkes_of_bounded (M := Unit) (Ω := Unit) (Measure.dirac ())
      (Measure.dirac ()) (fun _ => 0) (fun _ => 0) (fun _ _ => 1) 1 (fun _ => 0) (fun _ _ => 0)
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => ()) (fun t _ => (0, fun _ => (t, 0))) one_pos
      measurable_const (fun _ => le_rfl) (by simp) measurable_const (fun _ => le_rfl) (by simp)
      measurable_const (fun _ _ => zero_le_one) (by simp) measurable_const
      ⟨aemeasurable_const, by simp [immigrationMean, poissonMeasure_zero]⟩
      (fun _ => measurable_const)
      (fun _ => ⟨aemeasurable_const, by rw [hpair, Measure.map_const]; simp⟩)
      measurable_const (fun _ => measurable_const)
      (iIndepFun_dirac_unit _)
      (fun t _ g _ => by
        rw [lintegral_dirac, lintegral_dirac, hjoint, lintegral_dirac])
      (fun t _ => ⟨aemeasurable_const, by simp [clusterLaw]⟩)
  exact ⟨hR0, hmean⟩

end DomainsTest.Biology.Epidemiology.TimeModulatedHawkes
