/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PreisachVaccinationSIRComplete

/-!
# Tests for `Domains.Biology.Epidemiology.PreisachVaccinationSIRComplete`

Focused nonzero positive test for `tendsto_endemic_or_periodicOrbit`, plus a negative boundary
test showing that dropping `1 < P.R0` falsifies both endemic equilibria and periodic orbits.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.PreisachVaccinationSIRComplete

open Set Filter MeasureTheory Metric
open scoped Topology
open Domains.Biology.Epidemiology.PreisachVaccinationSIR
open WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted

/-- Admissible `Params` with `β = 4`, `γ = 1`, `μ = 1`, `vNat = 0` (`R₀ = 2 > 1`), constant
positive density `q ≡ c` and fixed upper bound `qMax = 1` (for `0 < c ≤ 1`). -/
def constParams (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) : Params where
  β := 4
  γ := 1
  μ := 1
  vNat := 0
  q := fun _ => c
  qMax := 1
  β_pos := by norm_num
  γ_pos := by norm_num
  μ_pos := by norm_num
  vNat_nonneg := le_rfl
  measurable_q := measurable_const
  q_pos := fun _ _ => hc0
  q_le := fun _ _ => hc1

private lemma constParams_R0 (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    1 < (constParams c hc0 hc1).R0 := by
  unfold Params.R0 Params.δ constParams
  norm_num

/-- Positive test: `tendsto_endemic_or_periodicOrbit` applied to an explicit supercritical SIR
system (`R₀ = 2 > 1`) with an endemic equilibrium solution. -/
theorem test_tendsto_endemic_or_periodicOrbit_positive :
    let P := constParams 1 one_pos le_rfl
    ∃ ν I S, IsSolution P ν I S ∧
      ((∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
          Tendsto S atTop (𝓝 (P.δ / P.β))) ∨
        ∃ ν' I' S', IsSolution P ν' I' S' ∧ IsSimplePeriodic I' S' ∧
          Tendsto (fun t => infDist (I t, S t) ((fun τ => (I' τ, S' τ)) '' Ici 0))
            atTop (𝓝 0)) := by
  intro P
  have hR : 1 < P.R0 := constParams_R0 1 one_pos le_rfl
  obtain ⟨x, νe, heq⟩ := exists_isEndemicEquilibrium P hR
  have hsol : IsSolution P νe (fun _ => x) (fun _ => P.δ / P.β) :=
    isSolution_const heq
  exact ⟨νe, fun _ => x, fun _ => P.δ / P.β, hsol,
    tendsto_endemic_or_periodicOrbit hR hsol⟩

/-- Negative boundary test: when `R₀ ≤ 1` (`β = 1, γ = 1, μ = 1, vNat = 0`, so `R₀ = 1/2`),
neither an endemic equilibrium nor any simple periodic solution exists, showing that `1 < P.R0`
is essential in `tendsto_endemic_or_periodicOrbit`. -/
theorem test_boundary_R0_le_one_no_endemic_or_periodic :
    let P : Params :=
      { β := 1, γ := 1, μ := 1, vNat := 0, q := fun _ => 1, qMax := 1,
        β_pos := one_pos, γ_pos := one_pos, μ_pos := one_pos, vNat_nonneg := le_rfl,
        measurable_q := measurable_const, q_pos := fun _ _ => one_pos,
        q_le := fun _ _ => le_rfl }
    P.R0 ≤ 1 ∧
      ¬ (∃ x νe, IsEndemicEquilibrium P x νe) ∧
      ¬ (∃ ν' I' S', IsSolution P ν' I' S' ∧ IsSimplePeriodic I' S') := by
  intro P
  have hR : P.R0 ≤ 1 := by unfold Params.R0 Params.δ P; norm_num
  refine ⟨hR, ?_, ?_⟩
  · rintro ⟨x, νe, heq⟩
    have h1 : 0 < x := heq.2.1
    have h2 : P.vNat ≤ stateRate P νe := by
      unfold stateRate
      have hnn : 0 ≤ ∫ α in plane, P.q α * νe α :=
        setIntegral_nonneg measurableSet_plane fun α hα =>
          mul_nonneg (P.q_pos α hα).le (by rcases (heq.1.2 α hα).1 with h0 | h1 <;> linarith)
      linarith
    have h3 := heq.2.2
    have hP : P.β = 1 ∧ P.γ = 1 ∧ P.μ = 1 ∧ P.vNat = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hδ : P.δ = 2 := by unfold Params.δ; linarith
    rw [hδ, hP.1, hP.2.2.1] at h3
    linarith [hP.2.2.2]
  · rintro ⟨ν', I', S', hsol', p, hp, hper', -⟩
    have hlim := (hsol'.tendsto_of_R0_le_one hR).1
    have hper_nat : ∀ n : ℕ, I' ((n : ℝ) * p) = I' 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have heq : ((n + 1 : ℕ) : ℝ) * p = (n : ℝ) * p + p := by push_cast; ring
        rw [heq, (hper' ((n : ℝ) * p) (by positivity)).1, ih]
    have hto : Tendsto (fun n : ℕ => (n : ℝ) * p) atTop atTop :=
      Tendsto.atTop_mul_const hp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun _ : ℕ => I' 0) atTop (𝓝 0) :=
      (hlim.comp hto).congr fun n => hper_nat n
    have hI0 : I' 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    linarith [hsol'.mem_domain.1]

end DomainsTest.Biology.Epidemiology.PreisachVaccinationSIRComplete
