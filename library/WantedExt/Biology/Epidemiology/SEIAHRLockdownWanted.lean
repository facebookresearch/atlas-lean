/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SEIAHRLockdown
public import MathlibExt.Analysis.ODE.LaSalle
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Thresholds for community and hospital transmission in SEIAHR

The dynamical claims concern the six-compartment field. The comparison with a seventh,
nonmixing class concerns the disease-free equilibrium and the reproduction number.
`SEIAHRParameters.diseaseFree_comparison` gives the algebraic part of the combined statement.
-/

public section

namespace Domains.Biology.Epidemiology.SEIAHRLockdown

open Filter Set Topology MathlibExt.Analysis.ODE

/-- **Community and hospital reproduction numbers and the SEIAHR thresholds.** With positive
recruitment and natural mortality, nonnegative other rates and fractions in $[0,1]$, the
six-class nonnegative orthant admits forward solutions from every point. It and the region
$\Omega$ of nonnegative states with total population at most $\Lambda/\mu$ are invariant
along all solution segments. The distance to $\Omega$ tends to zero along every forward solution
starting in the orthant. Incidence at zero population is zero.

For any nonnegative lockdown entry and return rates both disease-free states are equilibria.
The next-generation spectral radius $R_0$ equals the sum of the symptomatic and asymptomatic
community terms and the hospital term, with the same value under lockdown. For $R_0<1$ the
six-class disease-free state is Lyapunov stable and attracts all nearby forward solutions
and every forward solution from $\Omega$. For $R_0>1$ it is unstable. A nonnegative
equilibrium with positive exposure exists uniquely above one and does not exist at or below
one. No stability conclusion is imposed at equality.

Source: [T. Sardar and S. Rana, *Effective lockdown and role of hospital-based COVID-19
transmission in some Indian states: An outbreak risk analysis* (main text, reproduction-number
decomposition; supplementary analysis, positivity proposition, boundedness lemma, disease-free
stability lemma and theorem,
endemic-equilibrium theorem) (not read; unverified)][sardarRana2020lockdown]. -/
theorem_wanted community_hospital_threshold (p : SEIAHRParameters) (ℓ ω : ℝ)
    (hℓ : 0 ≤ ℓ) (hω : 0 ≤ ω) :
    let Ω : Set (Fin 6 → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i ≤ p.Λ / p.μ}
    let r := p.reproductionNumber p.diseaseFreeState
    let endemic := fun x : Fin 6 → ℝ => 0 ≤ x ∧ p.seiahrField x = 0 ∧ 0 < x 1
    IsForwardInvariant p.seiahrField (Ici 0) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => p.seiahrField) (Icc 0 T) →
      (0 ≤ x 0 → 0 ≤ x T) ∧ (x 0 ∈ Ω → x T ∈ Ω)) ∧
    (∀ x : ℝ → Fin 6 → ℝ, IsIntegralCurveOn x (fun _ => p.seiahrField) (Ici 0) → 0 ≤ x 0 →
      Tendsto (fun t => Metric.infDist (x t) Ω) atTop (𝓝 0)) ∧
    p.seiahrField p.diseaseFreeState = 0 ∧ p.lockdownField ℓ ω (p.lockdownDFE ℓ ω) = 0 ∧
    r = p.communityContribution + p.hospitalContribution ∧
    p.reproductionNumber (p.lockdownDFE ℓ ω).1 = r ∧
    (r < 1 → IsLyapunovStable p.seiahrField p.diseaseFreeState ∧
      (∃ a > 0, ∀ x : ℝ → Fin 6 → ℝ, IsForwardSolution p.seiahrField x →
        ‖x 0 - p.diseaseFreeState‖ < a → Tendsto x atTop (𝓝 p.diseaseFreeState)) ∧
      ∀ x : ℝ → Fin 6 → ℝ, IsIntegralCurveOn x (fun _ => p.seiahrField) (Ici 0) →
        x 0 ∈ Ω → Tendsto x atTop (𝓝 p.diseaseFreeState)) ∧
    (1 < r → ¬ IsLyapunovStable p.seiahrField p.diseaseFreeState) ∧
    (1 < r → ∃! x, endemic x) ∧ (r ≤ 1 → ¬ ∃ x, endemic x)

end Domains.Biology.Epidemiology.SEIAHRLockdown
