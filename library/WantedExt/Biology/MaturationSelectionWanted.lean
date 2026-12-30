/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Demography.MaturationSelectionLimits

/-! # Asymptotic clonal-selection targets

These targets keep the source's rate and initial conditions. They do not
identify the nonlinear feedback of the weak mature-mass limit with the limit
of the feedback, or claim that every isolated tied maximizer survives.

Source: Lorenzi, Marciniak-Czochra and Stiehl, <https://arxiv.org/abs/1907.02842v1>,
Theorem 1 and Corollaries 2–4.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace WantedExt.Biology.MaturationSelectionWanted

open Domains.Biology.Demography.MaturationSelection

/-- Global nonnegative classical solutions, unique on the model's time,
trait, and stage domains. Every compartment's mass is bounded uniformly
in time and in the scaling parameter.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Theorem 1, Parts 1–2,
Appendix B. -/
theorem_wanted wellPosed_mass_bound {m : ℕ} (q : Parameters m) (u₀ : ℕ → ℝ → ℝ)
    (h₀ : InitialData m u₀) :
    ∃ C > (0 : ℝ), ∀ eps > 0, ∀ T > 0, ∃ u,
      Solves q T eps u₀ u ∧
      (∀ i ≤ m + 2, ∀ t ∈ Icc 0 T, traitMass (u i t) ≤ C) ∧
      ∀ v, Solves q T eps u₀ v → ∀ i ≤ m + 2, ∀ t ∈ Icc 0 T, ∀ x ∈ traits,
        u i t x = v i t x

/-- The neutral primitive and limiting stage measures. At positive times the
stem scores vanish precisely at the best traits and the progenitor scores
are negative. At time zero every score is zero. The stage supports are
contained in the best traits, and each limiting stage has positive mass a.e.

Derived here with the feedback primitive as the compactness variable and
support containment in place of the false equality for arbitrary ties.
No pointwise convergence of the instantaneous feedback is assumed. The mature
loss balance can pass positivity one stage back, but positivity in the earlier
stages is a separate analytic step: an averaged negative progenitor coefficient
does not control the sign of its product with a varying density.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Theorem 1, Eqs. (9)–(14),
with corrections described above. -/
theorem_wanted selection_limit {m : ℕ} (q : Parameters m) (T : ℝ) (hT : 0 < T)
    (u₀ : ℕ → ℝ → ℝ) (h₀ : InitialData m u₀)
    (eps : ℕ → ℝ) (heps : ∀ k, 0 < eps k) (hlim : Tendsto eps atTop (𝓝 0))
    (u : ℕ → ℕ → ℝ → ℝ → ℝ) (hu : ∀ k, Solves q T (eps k) u₀ (u k)) :
    ∃ A : ℝ, (∃ x ∈ bestTraits (q.renewal 0), q.renewal 0 x = A) ∧
      ∃ (idx : ℕ → ℕ) (μ : ℕ → ℝ → Measure ℝ), StrictMono idx ∧
        UniformHistory T (fun k => clock q.K (fun t => traitMass (u (idx k) (m + 2) t)))
          (fun t => t / (2 * A)) ∧
        (∀ i < m + 2, UniformScores T
          (fun k t x => growthScore (q.renewal i x) (q.division i x) t
            (clock q.K (fun b => traitMass (u (idx k) (m + 2) b)) t))
          (fun t x => q.division i x * t * (q.renewal i x / A - 1))) ∧
        (∀ i ≤ m + 2, WeakStar T (fun k => u (idx k) i) (μ i)) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i ≤ m + 2,
          0 < μ i t univ ∧ (μ i t).support ⊆ bestTraits (q.renewal 0)

/-- If there is one best trait, each positive limiting stage measure is its
own mass times the Dirac measure at that trait. The measure statement also
applies to the healthy endpoint when that endpoint is the unique maximizer.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Corollary 2, Eq. (44). -/
theorem_wanted singleton_selection (a : ℝ → ℝ) (x : ℝ)
    (hx : bestTraits a = {x}) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ.support ⊆ bestTraits a) : μ = μ univ • Measure.dirac x

/-- For finitely many best traits, a measure confined to them is a finite
weighted sum of Dirac measures. A weight can be zero; no tie-survival
conclusion follows from maximization alone.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Corollary 3, Eq. (45). -/
theorem_wanted finite_selection (a : ℝ → ℝ) (S : Finset ℝ)
    (hS : bestTraits a = (S : Set ℝ)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ.support ⊆ bestTraits a) : μ = ∑ x ∈ S, μ {x} • Measure.dirac x

/-- For a flat stem renewal fraction and strictly positive initial densities,
weak-star limits of the three-stage model have the whole trait interval as
support a.e. This does not assert that the limiting densities are constant.

Derived here as a target using the common stem exponent and uniformly positive
initial densities to obtain positive localized stem mass once stem persistence
is established. Positive lower bounds on the transition fluxes can then pass
that localized positivity forward. Support containment by cumulative damping
is a separate argument and does not establish positivity.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Corollary 4, Eq. (46). -/
theorem_wanted flat_renewal_support (q : Parameters 0) (T : ℝ) (hT : 0 < T)
    (A : ℝ) (hf : ∀ x ∈ traits, q.renewal 0 x = A)
    (u₀ : ℕ → ℝ → ℝ) (h₀ : InitialData 0 u₀)
    (eps : ℕ → ℝ) (heps : ∀ k, 0 < eps k) (hlim : Tendsto eps atTop (𝓝 0))
    (u : ℕ → ℕ → ℝ → ℝ → ℝ) (hu : ∀ k, Solves q T (eps k) u₀ (u k))
    (μ : ℕ → ℝ → Measure ℝ) (hμ : ∀ i ≤ 2, WeakStar T (fun k => u k i) (μ i)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i ≤ 2, (μ i t).support = traits

end WantedExt.Biology.MaturationSelectionWanted
