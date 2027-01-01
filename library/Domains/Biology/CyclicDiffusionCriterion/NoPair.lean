/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Barrier

/-!
# Exclusion on the two-species faces

Start near the winning axis and use the other coordinate as the product. In the resulting
limit the winner has nonpositive invasion rate. This rules out mass at the origin, leaving
only the axis on which the other coordinate has strictly negative invasion rate.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {μ : Fin 3 → ProbabilityMeasure State}
  {ν : ProbabilityMeasure State} {S : Finset (Fin 3)} {i j : Fin 3}

/-- Under the standing assumptions, integrability of the growth control implies
integrability of each corrected growth rate. -/
public theorem integrable_corrected (hd : StandingAssumptions d)
    (hg : Integrable (growthControl d) (ν : Measure State)) (i : Fin 3) :
    Integrable (correctedGrowth d i) (ν : Measure State) := by
  obtain ⟨C, _, _, hc, _⟩ := noise_bound d
  exact (hg.const_mul C).mono' (corrected_continuous hd i).aestronglyMeasurable
    (.of_forall fun x => hc x i)

/-- The state with unit abundance at `i` and zero elsewhere belongs to the closure of
any exact face containing species `i`. -/
public theorem unit_mem_closure (hi : i ∈ S) :
    (Pi.single i 1 : State) ∈ closure (Face.states S) := by
  let z (r : ℝ≥0) : State := fun j => if j = i then 1 else if j ∈ S then r else 0
  have h : Tendsto z (𝓝[>] 0) (𝓝 (Pi.single i 1)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : j = i
    · simp [z, hj]
    by_cases hm : j ∈ S
    · simpa [z, hj, hm, Pi.single_eq_of_ne hj] using
        (show Tendsto (fun r : ℝ≥0 => r) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds)
    simp [z, hj, hm]
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with r hr j
  have hr' : 0 < r := hr
  by_cases hj : j = i
  · simp [z, hj, hi]
  by_cases hm : j ∈ S <;> simp [z, hj, hm, hr']

private theorem winner (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ) (hi : i ∈ S)
    (h : Attained d P S (fun x => (x i : ℝ)) ν)
    (hz : ∀ᵐ z ∂(ν : Measure State), ∀ j, j ≠ i → z j = 0) : ν = μ i := by
  obtain ⟨hv, hg⟩ := h.law hd
  obtain ⟨_, _, _, _, _, hG, hw, ht, he, hb, hf⟩ := h
  have hr := hG.rate_le hd hw ht he hi hb hf
  have hA := measurable_axis i
  have e : (∫ z in (speciesAxis i)ᶜ, correctedGrowth d i z ∂(ν : Measure State)) =
      (ν : Measure State).real (speciesAxis i)ᶜ * correctedGrowth d i 0 := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA.compl, ae_restrict_of_ae hz] with z h₁ h₂
    have h₀ : z = 0 := by
      funext j
      by_cases hj : j = i
      · subst j
        exact nonpos_iff_eq_zero.mp (not_lt.mp fun hzi => h₁ ⟨hzi, h₂⟩)
      exact h₂ j hj
    exact congrArg _ h₀
  have hs := integral_add_compl hA (integrable_corrected hd hg i)
  rw [hv.axis hd hp ha, integral_smul_measure, smul_eq_mul, e] at hs
  have hr₀ := ha.resident_zero i
  unfold invasionRate at hr₀ hr
  rw [hr₀, mul_zero, zero_add] at hs
  have hm : (ν : Measure State).real (speciesAxis i)ᶜ = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    exact nonpos_of_mul_nonpos_left (hs.trans_le hr) (ha.origin_positive i)
  have hν : ∀ᵐ z ∂(ν : Measure State), z ∈ Face.states {i} := by
    rw [Face.single]
    exact mem_ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hm)
  have : Nonempty (↥({i} : Finset (Fin 3))) := ⟨⟨i, by simp⟩⟩
  exact invariant_unique hd hp hv (ha.axis_ergodic i).1 hν (axis_ae ha i)

private theorem pair (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ) (hij : i ≠ j) (hneg : invasionRate d (μ i) j < 0)
    (hv : IsInvariant P ν) : (ν : Measure State) (Face.states {i, j}) = 0 := by
  by_contra hn
  obtain ⟨ρ, hρ, hs, _⟩ := hv.component hp hn
  let w : Ambient := Pi.single j 1
  have hw : Supported {i, j} w := by
    constructor
    · intro k
      by_cases hk : k = j
      · simp [hk, w]
      simp [w, Pi.single_eq_of_ne hk]
    exact fun k hk => Pi.single_eq_of_ne (show k ≠ j by grind) _
  have ep (x : State) : product w x = (x j : ℝ) := by
    unfold product
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [w]
    intro k _ hk
    simp [w, Pi.single_eq_of_ne hk]
  have hi : i ∈ ({i, j} : Finset (Fin 3)) := by simp
  have : Nonempty (↥({i, j} : Finset (Fin 3))) := ⟨⟨i, hi⟩⟩
  obtain ⟨η, he, h₀, hsc⟩ := barrier hd hp hρ hs hw
    (F := fun z => (z i : ℝ)) (by fun_prop) (unit_mem_closure hi)
    (by simp [ep, Pi.single_eq_of_ne hij.symm]) (by simp)
  have hz : ∀ᵐ z ∂(η : Measure State), ∀ k, k ≠ i → z k = 0 := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : k = j
    · filter_upwards [h₀] with z hz _
      simpa [ep, hk] using hz
    by_cases hk' : k = i
    · simp [hk']
    exact (he.missing (i := k) (by simp [hk, hk'])).mono fun _ h _ => h
  rw [winner hd hp ha hi he hz, score, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hsc
  · exact hneg.not_ge (by simpa [w] using hsc)
  intro k _ hk
  simp [w, Pi.single_eq_of_ne hk]

/-- Under the standing, diffusion, and type (a) hypotheses, every invariant probability
is concentrated on the origin, the three axes, and the interior. -/
public theorem IsInvariant.faces (hv : IsInvariant P ν) (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (ha : IsRockPaperScissorsTypeA d P μ) :
    ∀ᵐ z ∂(ν : Measure State), z = 0 ∨ (∃ i, z ∈ speciesAxis i) ∨ z ∈ interiorStates := by
  obtain ⟨h₂, h₀, h₁⟩ := ha.reverse_negative
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (pair hd hp ha (by decide) h₂ hv),
    measure_eq_zero_iff_ae_notMem.mp (pair hd hp ha (by decide) h₀ hv),
    measure_eq_zero_iff_ae_notMem.mp (pair hd hp ha (by decide) h₁ hv)] with x ha₂ ha₀ ha₁
  let S := Finset.univ.filter (fun i => 0 < x i)
  have hx : x ∈ Face.states S := fun i => by simp [S]
  have cases : ∀ T : Finset (Fin 3), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {2, 0} ∨
      T = {0, 1} ∨ T = {1, 2} ∨ T = Finset.univ := by decide
  rcases cases S with h | h | h | h | h | h | h | h <;> rw [h] at hx
  · left; simpa [Face.empty] using hx
  · exact .inr (.inl ⟨0, Face.single 0 ▸ hx⟩)
  · exact .inr (.inl ⟨1, Face.single 1 ▸ hx⟩)
  · exact .inr (.inl ⟨2, Face.single 2 ▸ hx⟩)
  · exact (ha₂ hx).elim
  · exact (ha₀ hx).elim
  · exact (ha₁ hx).elim
  · exact .inr (.inr (Face.full ▸ hx))

end WantedExt.Biology.StochasticRockPaperScissorsWanted
