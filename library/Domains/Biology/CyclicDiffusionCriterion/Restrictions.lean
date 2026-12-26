/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Stationary
public import Domains.Biology.CyclicDiffusionCriterion.Rates

/-!
# Restricting stationary laws to exact faces

Each exact face is absorbing, so transporting its part of a stationary measure gives a
submeasure on that face of the same mass. In particular, each axis component is a multiple
of the prescribed axis law.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  {μ : Fin 3 → ProbabilityMeasure State} {ν : ProbabilityMeasure State}

/-- The face with all species present is the interior. -/
public theorem Face.full : Face.states Finset.univ = interiorStates := by
  ext x
  simp [Face.states, interiorStates]

/-- The face with no species present is the singleton origin. -/
public theorem Face.empty : Face.states ∅ = {0} := by
  ext x
  constructor
  · intro hx
    apply mem_singleton_iff.mpr
    funext i
    exact nonpos_iff_eq_zero.mp (not_lt.mp fun h => Finset.notMem_empty i ((hx i).mp h))
  rintro (rfl : x = 0)
  simp [Face.states]

/-- The one-species face indexed by `i` is the corresponding species axis. -/
public theorem Face.single (i : Fin 3) : Face.states {i} = speciesAxis i := by
  ext x
  constructor
  · intro hx
    refine ⟨(hx i).mpr (by simp), fun j hj => ?_⟩
    exact nonpos_iff_eq_zero.mp (not_lt.mp fun h => hj (Finset.mem_singleton.mp ((hx j).mp h)))
  rintro ⟨hi, hj⟩ j
  by_cases he : j = i
  · simp [he, hi]
  simp [hj j he, he]

/-- Each species axis is measurable. -/
public theorem measurable_axis (i : Fin 3) : MeasurableSet (speciesAxis i) :=
  Face.single i ▸ Face.measurable_states {i}

/-- For type (a), the given axis law is concentrated on the corresponding exact face. -/
public theorem axis_ae (ha : IsRockPaperScissorsTypeA d P μ) (i : Fin 3) :
    ∀ᵐ z ∂(μ i : Measure State), z ∈ Face.states {i} := by
  rw [Face.single]
  exact (mem_ae_iff_prob_eq_one (measurable_axis i)).mpr (ha.axis_support i)

/-- A stationary initial law gives that marginal at every time under the path mixture. -/
public theorem IsInvariant.marginal (hv : IsInvariant P ν) (t : ℝ≥0) :
    (P ∘ₘ (ν : Measure State)).map (fun ω => ω t) = (ν : Measure State) := by
  rw [Measure.map_comp _ _ (continuous_eval_const t).measurable]
  exact hv t

/-- The restriction of a stationary finite measure to an exact face is stationary for a
Kolmogorov diffusion. -/
public theorem Stationary.restrict (hp : IsKolmogorovDiffusion d P) {ρ : Measure State}
    [IsFiniteMeasure ρ] (h : Stationary P ρ) (S : Finset (Fin 3)) :
    Stationary P (ρ.restrict (Face.states S)) := by
  have := hp.probability
  intro t
  let A := Face.states S
  have ha := Face.measurable_states S
  have hm : transition P t ∘ₘ ρ.restrict A ≤ ρ := by
    calc
      _ ≤ transition P t ∘ₘ ρ.restrict A + transition P t ∘ₘ ρ.restrict Aᶜ :=
        Measure.le_add_right le_rfl
      _ = _ := by rw [← Measure.comp_add, Measure.restrict_add_restrict_compl ha, h t]
  have he : ∀ᵐ y ∂(transition P t ∘ₘ ρ.restrict A), y ∈ A :=
    Measure.ae_comp_of_ae_ae ha ((ae_restrict_mem ha).mono fun _ hx => transition_face hp t hx)
  apply Measure.eq_of_le_of_measure_univ_eq _ Measure.comp_apply_univ
  exact (Measure.restrict_eq_self_of_ae_mem he).symm.trans_le
    (Measure.restrict_mono Subset.rfl hm)

/-- For a Kolmogorov diffusion, if a face has nonzero mass under an invariant probability,
normalizing the restriction gives an invariant probability concentrated on that face.
Multiplying it by the face mass recovers the restriction. -/
public theorem IsInvariant.component (hv : IsInvariant P ν) (hp : IsKolmogorovDiffusion d P)
    (hm : (ν : Measure State) (Face.states S) ≠ 0) :
    ∃ π : ProbabilityMeasure State, IsInvariant P π ∧
      (∀ᵐ z ∂(π : Measure State), z ∈ Face.states S) ∧
      (π : Measure State) = ((ν : Measure State) (Face.states S))⁻¹ •
        (ν : Measure State).restrict (Face.states S) ∧
      (ν : Measure State).restrict (Face.states S) =
        (ν : Measure State) (Face.states S) • (π : Measure State) := by
  let ρ := (ν : Measure State).restrict (Face.states S)
  let a := (ν : Measure State) (Face.states S)
  have ha : a ≠ ∞ := measure_ne_top _ _
  have h : Stationary P ρ := Stationary.restrict hp hv S
  have he : IsProbabilityMeasure (a⁻¹ • ρ) := by
    constructor
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hm ha
  refine ⟨⟨a⁻¹ • ρ, he⟩, ?_, ?_, rfl, ?_⟩
  · intro t
    change transition P t ∘ₘ (a⁻¹ • ρ) = a⁻¹ • ρ
    rw [Measure.comp_smul, h t]
  · exact Measure.ae_smul_measure (ae_restrict_mem (Face.measurable_states S)) a⁻¹
  · change ρ = a • (a⁻¹ • ρ)
    rw [smul_smul, ENNReal.mul_inv_cancel hm ha, one_smul]

/-- For a type (a) diffusion under the standing assumptions, the restriction of an invariant
probability to a species axis is its mass there times the given axis probability. -/
public theorem IsInvariant.axis (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ) (i : Fin 3) :
    (ν : Measure State).restrict (speciesAxis i) =
      (ν : Measure State) (speciesAxis i) • (μ i : Measure State) := by
  rw [← Face.single]
  by_cases h : (ν : Measure State) (Face.states {i}) = 0
  · rw [Measure.restrict_eq_zero.mpr h, h, zero_smul]
  obtain ⟨π, hi, he, _, eq⟩ := hv.component hp h
  have : Nonempty (↥({i} : Finset (Fin 3))) := ⟨⟨i, by simp⟩⟩
  rw [eq, invariant_unique hd hp hi (ha.axis_ergodic i).1 he (axis_ae ha i)]

end WantedExt.Biology.StochasticRockPaperScissorsWanted
