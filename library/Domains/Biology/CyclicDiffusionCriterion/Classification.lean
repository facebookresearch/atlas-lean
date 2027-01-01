/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Total
public import Domains.Biology.CyclicDiffusionCriterion.Weights

/-!
# The two signs of the product sum

For positive sign the score of an occupation limit is nonpositive, but each boundary
component has strictly positive score. For negative sign the boundary obstruction rules
out the interior component of any invariant law. The scores of the remaining occupation
limits equal the same strictly negative number.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {μ : Fin 3 → ProbabilityMeasure State}
  {ν : ProbabilityMeasure State} {w : Ambient} {G : Set Trajectory} {l : Lyapunov d}
  {ω : Trajectory}

local instance instFullNonempty : Nonempty (↥(Finset.univ : Finset (Fin 3))) :=
  ⟨⟨0, Finset.mem_univ _⟩⟩

/-- For each power Lyapunov test, a path starting in the interior almost surely belongs to
some good family on the full face under the standing and diffusion hypotheses. -/
public theorem good_interior (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (l : Lyapunov d) {y : State} (hy : y ∈ interiorStates) :
    ∀ᵐ ω ∂P y, ∃ G, Good l P Finset.univ G ∧ ω ∈ G := by
  rw [← Face.full] at hy
  exact (typical_good hd hp l (singleton_subset_iff.mpr hy)
    (zero_le_one.trans (weight_one l.hc l.ha y)) (by simp)).ae (mem_singleton y)

/-- For positive product sum, every weak occupation limit at times tending to infinity
along a fixed good path on the interior has full interior mass, under the standing,
diffusion, and type (a) hypotheses. -/
public theorem Good.interior_limit (h : Good l P Finset.univ G) (hω : ω ∈ G)
    (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ) (hs : 0 < dichotomyProd d μ)
    {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure ω (t n)) atTop (𝓝 ν)) :
    (ν : Measure State) interiorStates = 1 := by
  have hw' : ∀ n : ℕ, (fun _ => ω) n ∈ G := fun _ => hω
  have hi := h.invariant (fun _ => ω) t ν hw' ht hv
  have hg := h.integrable hd hw' ht hv
  obtain ⟨w, hw, he⟩ := balanced ha
  have hle : score d w ν ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le ?_
    have hz := NNReal.coe_pos.mpr ((h.face ω hω 0 i).mpr (Finset.mem_univ i))
    exact h.rate_le hd hw' ht hv (Finset.mem_univ i) hz (fun _ => le_rfl)
  have h₀ : 0 < ∑ i, w i * correctedGrowth d i 0 :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (ha.origin_positive i)) Finset.univ_nonempty
  have h₁ : 0 ≤ ∑ i, (ν : Measure State).real (speciesAxis i) :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have h₂ : 0 ≤ (ν : Measure State).real {0} := measureReal_nonneg
  rw [hi.score_eq hd hp ha hg he] at hle
  have hz := nonpos_of_mul_nonpos_left
    (le_trans (le_add_of_nonneg_right (mul_nonneg h₁ hs.le)) hle) h₀
  have hn := nonpos_of_mul_nonpos_left
    (le_trans (le_add_of_nonneg_left (mul_nonneg h₂ h₀.le)) hle) hs
  rw [← prob_compl_eq_zero_iff measurable_interior, ← measureReal_eq_zero_iff (measure_ne_top _ _),
    measureReal_compl measurable_interior, probReal_univ]
  linarith [hi.masses hd hp ha]

/-- For positive product sum there is a unique invariant probability of full interior
mass, with almost sure weak occupation convergence from every interior start, under the
standing, diffusion, and type (a) hypotheses. -/
public theorem positive (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ) (hs : 0 < dichotomyProd d μ) :
    ∃ π : ProbabilityMeasure State, IsInvariant P π ∧ (π : Measure State) interiorStates = 1 ∧
      (∀ ν : ProbabilityMeasure State, IsInvariant P ν →
        (ν : Measure State) interiorStates = 1 → ν = π) ∧
      ∀ y ∈ interiorStates, ∀ᵐ ω ∂P y, Tendsto (occupationMeasure ω) atTop (𝓝 π) := by
  have := hp.probability
  obtain ⟨l⟩ := lyapunov hd
  obtain ⟨ω, G, hG, hω⟩ := (good_interior hd hp l (y := 1) (fun _ => one_pos)).exists
  obtain ⟨π, hi, _, k, hk, hv⟩ := hG.extract hd (ω := fun _ => ω) (fun _ => hω)
    (show Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop from tendsto_natCast_atTop_atTop)
  have hm := hG.interior_limit hω hd hp ha hs
    (t := fun n => (k n : ℝ≥0)) (tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop) hv
  have he {ρ : ProbabilityMeasure State} (h : (ρ : Measure State) interiorStates = 1) :
      ∀ᵐ z ∂(ρ : Measure State), z ∈ Face.states Finset.univ := by
    rw [Face.full]
    exact (mem_ae_iff_prob_eq_one measurable_interior).mpr h
  have hu (ρ : ProbabilityMeasure State) (hρ : IsInvariant P ρ)
      (h : (ρ : Measure State) interiorStates = 1) : ρ = π :=
    invariant_unique hd hp hρ hi (he h) (he hm)
  refine ⟨π, hi, hm, hu, ?_⟩
  intro y hy
  filter_upwards [good_interior hd hp l hy] with η hη
  obtain ⟨H, h, hw⟩ := hη
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨ρ, hρ, _, j, hj, ht'⟩ := h.extract hd (ω := fun _ => η) (fun _ => hw) ht
  have eq := hu ρ hρ (h.interior_limit hw hd hp ha hs (ht.comp hj.tendsto_atTop) ht')
  exact ⟨j, eq ▸ ht'⟩

/-- For a boundary law attained from the full face with starting totals uniformly bounded
away from zero, weights that give each axis score equal to the product sum give this law
the same score under the standing, diffusion, and type (a) hypotheses. -/
public theorem boundary_score (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ) (he : ∀ i, score d w (μ i) = dichotomyProd d μ)
    (hv : Attained d P Finset.univ total ν) (hi : (ν : Measure State) interiorStates = 0) :
    score d w ν = dichotomyProd d μ := by
  obtain ⟨h, hg⟩ := hv.law hd
  have hz := hv.no_origin hd hp ha hi
  have hm := h.masses hd hp ha
  simp only [measureReal_def, hz, hi, ENNReal.toReal_zero, zero_add, add_zero] at hm
  rw [h.score_eq hd hp ha hg he]
  simp only [measureReal_def, hz, ENNReal.toReal_zero, zero_mul, zero_add, hm, one_mul]

/-- Under the standing, diffusion, and type (a) hypotheses, negative product sum forces
every invariant probability to give the interior zero mass. -/
public theorem IsInvariant.no_interior (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ)
    (hs : dichotomyProd d μ < 0) : (ν : Measure State) interiorStates = 0 := by
  by_contra hi
  rw [← Face.full] at hi
  obtain ⟨ρ, hρ, hface, _⟩ := hv.component hp hi
  obtain ⟨w, hw, he⟩ := balanced ha
  have hsupp : Supported Finset.univ w := ⟨fun i => (hw i).le, by simp⟩
  let x : State := Pi.single 0 1
  have hx : x ∈ closure (Face.states Finset.univ) := unit_mem_closure (Finset.mem_univ 0)
  have hz : product w x = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) ?_
    simp [x, Real.zero_rpow (hw 1).ne']
  have ht : 0 < total x := by
    simp [total, x]
  obtain ⟨η, hη, h₀, hsc⟩ := barrier hd hp hρ hface hsupp continuous_total hx hz ht
  have hn : (η : Measure State) interiorStates = 0 := by
    rw [← Face.full, measure_eq_zero_iff_ae_notMem]
    exact h₀.mono fun _ h h' => (hsupp.pos h').ne' h
  exact hs.not_ge (hsc.trans_eq (boundary_score hd hp ha he hη hn))

end WantedExt.Biology.StochasticRockPaperScissorsWanted
