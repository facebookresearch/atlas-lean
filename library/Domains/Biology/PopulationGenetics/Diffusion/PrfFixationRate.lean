/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
import Domains.Biology.PopulationGenetics.Diffusion.KimuraAsymptotics

/-!
# Fixation rate of the Poisson random field

One unit of diffusion time sets the window for arrivals. A mutation that arises in this
window counts if it ever fixes, even when fixation comes later.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology
open MathlibExt.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
open MathlibExt.Probability.PoissonPointProcess

namespace Domains.Biology.PopulationGenetics.Diffusion

open NonEquilibriumSpectrum (arrivalIntensity)

/-- **Fixation rate of the Poisson random field.** Let the mutation parameter `θ ≥ 0` and
scaled genic selection `σ` be real. The latter is `2Ns`, with `s` the selection coefficient
per generation. For `N ≥ 1`, take `2N` generations as one time unit. Mutations arrive by a
Poisson process with rate `θ / 2` per generation, each at a distinct site.

On a filtered probability space, consider a Wright–Fisher diffusion under genic selection `σ`
without further mutation, with initial frequency `1 / (2N)` almost surely. Assign an
independent copy to each arrival. Writing `u_σ` for Kimura's fixation probability, each
arrival eventually fixes with probability `u_σ(1 / (2N))`. For the mutations introduced in
one time unit, the expected number of eventual fixations is `R_N = 2N (θ / 2) u_σ(1 / (2N))`.

Neutrality gives `R_N = θ / 2` for all positive `N`. Write `K_σ` for Kimura's slope.
Then `R_N → θ K_σ / 2` as `N → ∞`. For `σ ≠ 0` the limit has the form `θσ / (1 - exp(-2σ))`.
For any selection parameter, set `F(y) = y(1 - y) prfDensity θ σ y`. At each `0 < x < 1`
the current `σ F(x) - F'(x) / 2` equals this same limit.

Source: S. A. Sawyer and D. L. Hartl, Population genetics of polymorphism and divergence,
*Genetics* 132 (1992), 1161–1176, <https://doi.org/10.1093/genetics/132.4.1161>, p. 1165,
(7), (10)–(12) and Table 1, and p. 1174, Theorem 2.

Source: R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
<https://doi.org/10.1007/978-0-387-78168-6>, §7.4, Example 7.12 (the fixation probability from
$1/(2N)$), and §7.11, "Fixation rate", (7.63), with the table of §7.11.1; Durrett's $\gamma$
is $\sigma$ here. Read in the author's copy of the second edition, whose chapter and page
numbers match the published edition. -/
theorem prfFixationRate (θ σ : ℝ) (hθ : 0 ≤ θ) :
    let ν : ℝ≥0 := ⟨θ / 2, div_nonneg hθ zero_le_two⟩
    let R := fun N : ℕ => 2 * (N : ℝ) * (θ / 2) * kimuraFixation σ (1 / (2 * N))
    (∀ N : ℕ, 0 < N →
      (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}, IsWrightFisherSolution σ ℱ μ X →
          (∀ᵐ ω ∂μ, X 0 ω = 1 / (2 * N)) →
          let A := {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X t ω = 1}
          μ.real A = kimuraFixation σ (1 / (2 * N)) ∧
          (∫ η, η.real (univ ×ˢ A) ∂poissonPointProcess
            (arrivalIntensity (2 * N) ν 1 μ)) = R N) ∧
      (σ = 0 → R N = θ / 2)) ∧
    Tendsto R atTop (𝓝 (θ * kimuraSlope σ / 2)) ∧
    (σ ≠ 0 → θ * kimuraSlope σ / 2 = θ * σ / (1 - Real.exp (-2 * σ))) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      let F := fun y => y * (1 - y) * prfDensity θ σ y
      σ * F x - deriv F x / 2 = θ * kimuraSlope σ / 2 := by
  intro ν R
  refine ⟨?_, ?_, ?_, fun _ hx => current_prfDensity θ σ hx⟩
  · intro N hN
    constructor
    · intro Ω mΩ μ _ ℱ X hX hX₀ A
      have hfix := measureReal_fixation hX hX₀
      refine ⟨hfix, ?_⟩
      have hA : MeasurableSet A := by
        have heq : A = ⋃ n : ℕ, ⋂ k : ℕ, {ω | X (n + denseSeq ℝ≥0 k) ω = 1} := by
          ext ω
          simp only [A, mem_ofPred_eq, mem_iUnion, mem_iInter]
          constructor
          · rintro ⟨t₀, ht⟩
            obtain ⟨n, hn⟩ := exists_nat_ge t₀
            exact ⟨n, fun k => ht _ (hn.trans le_self_add)⟩
          · rintro ⟨n, hn⟩
            have hall : (fun u : ℝ≥0 => X (n + u) ω) = fun _ => 1 :=
              (denseRange_denseSeq ℝ≥0).equalizer
                ((hX.2.1 ω).comp (continuous_const.add continuous_id)) continuous_const (funext hn)
            refine ⟨n, fun t ht => ?_⟩
            simpa only [add_tsub_cancel_of_le ht] using congrFun hall (t - n)
        rw [heq]
        exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k =>
          measurableSet_eq_fun (((hX.2.2.1 _).mono (ℱ.le _)).measurable) measurable_const
      have hB : MeasurableSet ((univ : Set ℝ) ×ˢ A) := MeasurableSet.univ.prod hA
      have hbound : ∀ p, |((univ : Set ℝ) ×ˢ A).indicator (1 : ℝ × Ω → ℝ) p| ≤ 1 := by
        intro p
        by_cases hp : p ∈ (univ : Set ℝ) ×ˢ A <;> simp [hp]
      simp_rw [← integral_indicator_one hB]
      rw [MathlibExt.Probability.PoissonPointProcess.integral_integral _
        (measurable_one.indicator hB) hbound, integral_indicator_one hB,
        arrivalIntensity, measureReal_prod_prod, measureReal_nnreal_smul_apply,
        measureReal_restrict_apply_univ, Real.volume_real_Icc]
      push_cast
      simp [show (ν : ℝ) = θ / 2 from rfl, R, show μ.real A = _ from hfix]
    · rintro rfl
      dsimp [R]
      rw [kimuraFixation_neutral]
      field_simp
  · have h₂ : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N (by decide)) tendsto_id
    have h := ((tendsto_natCast_mul_kimuraFixation_one_div σ).comp h₂).const_mul (θ / 2)
    rw [show θ * kimuraSlope σ / 2 = θ / 2 * kimuraSlope σ by ring]
    apply h.congr'
    filter_upwards with N
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, R]
    ring
  · intro hσ
    rw [kimuraSlope_eq_of_ne_zero σ hσ]
    ring

end Domains.Biology.PopulationGenetics.Diffusion
