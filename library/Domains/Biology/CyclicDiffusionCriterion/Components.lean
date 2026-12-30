/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.NoPair

/-!
# The components of a stationary law

After exclusion on the two-species faces, only the origin, the three axis laws, and the
interior part remain. Each resident rate in the interior part is zero when the law integrates
the growth control.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {μ : Fin 3 → ProbabilityMeasure State}
  {ν : ProbabilityMeasure State}

/-- The interior is a measurable set. -/
public theorem measurable_interior : MeasurableSet interiorStates :=
  Face.full ▸ Face.measurable_states Finset.univ

/-- An invariant law of a type (a) diffusion under the standing assumptions splits into
its origin mass, the axis masses times the prescribed laws, and its restriction to the
interior. -/
public theorem IsInvariant.split (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ) :
    let m := (ν : Measure State)
    m = m {0} • Measure.dirac 0 + (∑ i, m (speciesAxis i) • (μ i : Measure State)) +
      m.restrict interiorStates := by
  intro m
  let A := ⋃ i, speciesAxis i
  have hm : MeasurableSet A := MeasurableSet.iUnion measurable_axis
  have hd₀ : Disjoint ({0} : Set State) A := by
    rw [disjoint_singleton_left]
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact lt_irrefl _ hi.1
  have hdi : Disjoint (({0} : Set State) ∪ A) interiorStates := by
    rw [disjoint_left]
    rintro x (hx | hx) hy
    · rw [mem_singleton_iff] at hx
      exact (hy 0).ne (by simp [hx])
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := exists_ne i
    exact (hy j).ne' (hi.2 _ hj)
  have hd' : Pairwise (fun i j => Disjoint (speciesAxis i) (speciesAxis j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hx hy => hx.1.ne' (hy.2 i hij)
  have he : ∀ᵐ x ∂m, x ∈ ({0} : Set State) ∪ A ∪ interiorStates := by
    filter_upwards [hv.faces hd hp ha] with x hx
    simpa only [mem_union, mem_singleton_iff, A, mem_iUnion, or_assoc] using hx
  have eq := Measure.restrict_eq_self_of_ae_mem he
  rw [Measure.restrict_union hdi measurable_interior, Measure.restrict_union hd₀ hm,
    Measure.restrict_singleton, Measure.restrict_iUnion hd' measurable_axis,
    Measure.sum_fintype] at eq
  simpa only [m, hv.axis hd hp ha] using eq.symm

/-- Integral form of the stationary splitting for an observable integrable under the
stationary law, with the same standing, diffusion, and type (a) assumptions. -/
public theorem IsInvariant.integral (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ)
    {f : State → ℝ} (hf : Integrable f (ν : Measure State)) :
    let m := (ν : Measure State)
    (∫ z, f z ∂m) = m.real {0} * f 0 +
      (∑ i, m.real (speciesAxis i) * ∫ z, f z ∂(μ i : Measure State)) +
      ∫ z in interiorStates, f z ∂m := by
  intro m
  have eq := hv.split hd hp ha
  rw [eq] at hf
  conv_lhs => unfold m; rw [eq]
  obtain ⟨hab, hc⟩ := integrable_add_measure.mp hf
  rw [integral_add_measure hab hc]
  obtain ⟨h₀, h₁⟩ := integrable_add_measure.mp hab
  rw [integral_add_measure h₀ h₁, integral_finsetSum_measure (integrable_finsetSum_measure.mp h₁)]
  simp only [integral_smul_measure, smul_eq_mul, integral_dirac, measureReal_def, m]

/-- Mass balance at the origin, axes, and interior for a stationary law of a type (a)
diffusion under the standing assumptions. -/
public theorem IsInvariant.masses (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ) :
    let m := (ν : Measure State)
    m.real {0} + (∑ i, m.real (speciesAxis i)) + m.real interiorStates = 1 := by
  simpa [setIntegral_const] using
    (hv.integral hd hp ha (integrable_const (1 : ℝ))).symm

private theorem interior_integral (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (hg : Integrable (growthControl d) (ν : Measure State))
    (i : Fin 3) : (∫ z in interiorStates, correctedGrowth d i z ∂(ν : Measure State)) = 0 := by
  rw [← Face.full]
  by_cases hz : (ν : Measure State) (Face.states Finset.univ) = 0
  · exact setIntegral_measure_zero _ hz
  obtain ⟨ρ, hr, hs, e, e'⟩ := hv.component hp hz
  have hi : Integrable (growthControl d) (ρ : Measure State) := by
    rw [e]
    exact hg.restrict.smul_measure (ENNReal.inv_ne_top.mpr hz)
  have h := hr.resident hd hp hs hi (Finset.mem_univ i)
  unfold invasionRate at h
  rw [e', integral_smul_measure, h, smul_zero]

/-- If all three axis scores equal `D`, then the score of any invariant probability
integrating the growth control is the origin contribution plus `D` times the total axis
mass, for a type (a) diffusion under the standing assumptions. -/
public theorem IsInvariant.score_eq (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ)
    (hg : Integrable (growthControl d) (ν : Measure State)) {w : Ambient} {D : ℝ}
    (hw : ∀ i, score d w (μ i) = D) :
    let m := (ν : Measure State)
    score d w ν = m.real {0} * (∑ i, w i * correctedGrowth d i 0) +
      (∑ i, m.real (speciesAxis i)) * D := by
  intro m
  have h (i : Fin 3) : invasionRate d ν i = m.real {0} * correctedGrowth d i 0 +
      ∑ j, m.real (speciesAxis j) * invasionRate d (μ j) i := by
    simpa only [interior_integral hv hd hp hg i, add_zero, invasionRate, m] using
      hv.integral hd hp ha (integrable_corrected hd hg i)
  unfold score
  simp only [h, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hw j, score, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- An invariant law assigning no mass to either the interior or the origin is an axis
mixture for a type (a) diffusion under the standing assumptions. -/
public theorem IsInvariant.hull (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ)
    (hi : (ν : Measure State) interiorStates = 0) (hz : (ν : Measure State) {0} = 0) :
    InAxisConvexHull μ ν := by
  refine ⟨fun i => (ν : Measure State).real (speciesAxis i), fun _ => measureReal_nonneg, ?_, ?_⟩
  · simpa only [measureReal_def, hi, hz, ENNReal.toReal_zero, add_zero, zero_add] using
      hv.masses hd hp ha
  · simpa only [hz, zero_smul, zero_add, Measure.restrict_eq_zero.mpr hi, add_zero,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hv.split hd hp ha

end WantedExt.Biology.StochasticRockPaperScissorsWanted
