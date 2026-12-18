/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.InvertedDirichlet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the inverted Dirichlet law of adaptive allele-frequency ratios

Two loci with `Nₑ = 1`, mutation rates `μ = (1/2, 3/2)` and selection strength `s_b = 2`, so the
shapes are `Θ = (1, 3)`. In the state `k = (2, 0)` the next event falls at the reference locus
with probability `(2 + 1) / ((2 + 1) + (0 + 3)) = 1/2`, and the first event falls at the other
locus with probability `3/4` under any positive splitting rate. The inverted Dirichlet density has
total mass `1`. Almost surely the reference count passes `10` and equals `5` at its fifth hitting
time, the ratio converges to a positive limit, and so does each coordinate in distribution. The
exponential trajectory `p t = (e^{2t}, e^{2t} R)` solves the deterministic phase with `Z̄ = 0`, so
its ratio keeps the inverted Dirichlet law. -/

namespace DomainsTest.Biology.PopulationGenetics.InvertedDirichlet

open MeasureTheory ProbabilityTheory Filter Set WantedExt.Biology.InvertedDirichletWanted
open scoped Topology ENNReal

private noncomputable def μ2 : Fin 2 → ℝ := ![1 / 2, 3 / 2]

private theorem μ2_pos : ∀ i, 0 < μ2 i := by
  intro i
  fin_cases i <;> norm_num [μ2]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → ℕ → Fin 2}

/-- In the state `(2, 0)` the next event falls at the reference locus with probability `1/2`. -/
example (hurn : IsYuleEventProcess (fun i => 2 * 1 * μ2 i) 2 P A) :
    eventProb (fun i => 2 * 1 * μ2 i) 2 ![2, 0] 0 = 1 / 2 := by
  obtain ⟨h1, -⟩ :=
    invertedDirichlet_limit_and_preservation 1 1 μ2 one_pos μ2_pos 2 two_pos P A hurn
  rw [h1]
  norm_num [μ2, Fin.sum_univ_succ]

/-- Under splitting rate `5` the first event falls at the other locus with probability `3/4`. -/
example (hurn : IsYuleEventProcess (fun i => 2 * 1 * μ2 i) 2 P A) :
    P {ω | ∀ m < 1, A ω m = 1} = ENNReal.ofReal (3 / 4) := by
  obtain ⟨h1, h2, -⟩ :=
    invertedDirichlet_limit_and_preservation 1 1 μ2 one_pos μ2_pos 2 two_pos P A hurn
  rw [(h2 5 (by norm_num)).2 1 fun _ => 1, Finset.prod_range_one]
  congr 1
  unfold eventProb lineageCount
  norm_num [μ2, Fin.sum_univ_succ]

/-- The inverted Dirichlet density integrates to `1`. -/
example (hurn : IsYuleEventProcess (fun i => 2 * 1 * μ2 i) 2 P A) :
    volume.withDensity (invertedDirichletDensity fun i => 2 * 1 * μ2 i) univ = 1 := by
  obtain ⟨-, -, h3, h4, -⟩ :=
    invertedDirichlet_limit_and_preservation 1 1 μ2 one_pos μ2_pos 2 two_pos P A hurn
  rw [← h4]
  exact measure_univ

/-- The limit ratio is positive and has the gamma-ratio law. -/
example (hurn : IsYuleEventProcess (fun i => 2 * 1 * μ2 i) 2 P A) :
    ∃ R : Ω → Fin 1 → ℝ, HasLaw R (gammaRatioMeasure fun i => 2 * 1 * μ2 i) P ∧
      ∀ᵐ ω ∂P, 0 < R ω 0 ∧ Tendsto (fun n => lineageRatios (A ω) n 0) atTop (𝓝 (R ω 0)) := by
  obtain ⟨-, -, -, -, R, -, hR, hae, -⟩ :=
    invertedDirichlet_limit_and_preservation 1 1 μ2 one_pos μ2_pos 2 two_pos P A hurn
  refine ⟨R, hR, ?_⟩
  filter_upwards [hae] with ω hω
  exact ⟨hω.1 0, tendsto_pi_nhds.mp hω.2.2.2 0⟩

/-- Almost surely the reference count eventually reaches `10` and equals `5` at its fifth
hitting time. -/
example (hurn : IsYuleEventProcess (fun i => 2 * 1 * μ2 i) 2 P A) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, 10 ≤ lineageCount (A ω) n 0) ∧
      lineageCount (A ω) (referenceHit (A ω) 5) 0 = 5 := by
  obtain ⟨-, -, -, -, R, -, -, hae, -⟩ :=
    invertedDirichlet_limit_and_preservation 1 1 μ2 one_pos μ2_pos 2 two_pos P A hurn
  filter_upwards [hae] with ω hω
  exact ⟨hω.2.1.eventually_ge_atTop 10, hω.2.2.1 5⟩

/-- Each ratio converges in distribution, by event number and at the hitting times. -/
example (hurn : IsYuleEventProcess (fun i => 2 * 1 * μ2 i) 2 P A) :
    ∃ R : Ω → Fin 1 → ℝ,
      TendstoInDistribution (fun n ω => lineageRatios (A ω) n 0) atTop (fun ω => R ω 0)
        (fun _ => P) P ∧
      TendstoInDistribution (fun m ω => lineageRatios (A ω) (referenceHit (A ω) m) 0) atTop
        (fun ω => R ω 0) (fun _ => P) P := by
  obtain ⟨-, -, -, -, R, -, -, -, hd1, hd2, -⟩ :=
    invertedDirichlet_limit_and_preservation 1 1 μ2 one_pos μ2_pos 2 two_pos P A hurn
  exact ⟨R, hd1.continuous_comp (continuous_apply 0), hd2.continuous_comp (continuous_apply 0)⟩

/-- The exponential trajectory with `Z̄ = 0` keeps the gamma-ratio law on `[0, 1]`. -/
example (hurn : IsYuleEventProcess (fun i => 2 * 1 * μ2 i) 2 P A) :
    ∃ R : Ω → Fin 1 → ℝ, HasLaw R (gammaRatioMeasure fun i => 2 * 1 * μ2 i) P ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasLaw (fun ω => fun i : Fin 1 =>
            Real.exp (2 * t) * R ω 0 / Real.exp (2 * t) + 0 * (i : ℝ))
          (gammaRatioMeasure fun i => 2 * 1 * μ2 i) P := by
  obtain ⟨-, -, -, -, R, hRm, hR, -, -, -, hpres⟩ :=
    invertedDirichlet_limit_and_preservation 1 1 μ2 one_pos μ2_pos 2 two_pos P A hurn
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Ω → Fin 2 → ℝ,
      p = fun t ω => ![Real.exp (2 * t), Real.exp (2 * t) * R ω 0] := ⟨_, rfl⟩
  have hexp : ∀ t : ℝ, HasDerivAt (fun u => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
    intro t
    exact ((hasDerivAt_id' t).const_mul 2).exp.congr_deriv (by ring)
  have hpm : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (p t) := by
    intro t _
    refine measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [hp]
    · simpa [hp] using ((measurable_pi_apply 0).comp hRm).const_mul (Real.exp (2 * t))
  have hode : ∀ᵐ ω ∂P, (∀ i : Fin 1, p 0 ω i.succ / p 0 ω 0 = R ω i) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, p t ω 0 ≠ 0 ∧
        ∀ i, HasDerivAt (fun u => p u ω i) (2 * p t ω i * (1 - (fun _ _ => (0 : ℝ)) t ω)) t := by
    refine ae_of_all _ fun ω => ⟨fun i => ?_, fun t _ => ⟨?_, ?_⟩⟩
    · fin_cases i
      simp [hp]
    · simp [hp, (Real.exp_pos _).ne']
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simpa [hp] using hexp t
      · simpa [hp, mul_comm, mul_left_comm, mul_assoc] using (hexp t).mul_const (R ω 0)
  obtain ⟨-, hlaw⟩ := hpres 0 1 zero_le_one p (fun _ _ => 0) hpm hode
  refine ⟨R, hR, fun t ht => (hlaw t ht).congr (ae_of_all _ fun ω => ?_)⟩
  funext i
  fin_cases i
  simp [hp]
