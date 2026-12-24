/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Profile-likelihood confidence sets and profile-wise prediction sets

Normalized and profile log-likelihoods, the full-likelihood and profile
confidence sets, the full-likelihood and profile-wise prediction sets, the
chi-squared likelihood threshold at a level `q`, and the profile-wise analysis
(PWA) prediction set, the union of the profile-wise prediction sets over a
family of partitions of the parameter, with the coverage-transfer proposition
for the full-likelihood prediction set.
-/

@[expose] public section

namespace WantedExt.Biology.ProfileLikelihoodPredictionWanted

open MeasureTheory

/-- Normalized log-likelihood `ℓ̂(θ; y) = ℓ(θ; y) - sup ℓ(·; y)`: the log-likelihood
at `θ` minus its supremum over the parameter space, where the supremum of a set that is
not bounded above is read as `0`. -/
noncomputable def normLogLik {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (th : Psi × Om) : ℝ :=
  logLik th y - sSup (Set.range (fun th' => logLik th' y))

/-- Profile log-likelihood `ℓ̂_p(ψ; y) = sup_ω ℓ̂(ψ, ω; y)`: the supremum of the
normalized log-likelihood over the nuisance parameter. -/
noncomputable def profileLogLik {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (psi : Psi) : ℝ :=
  sSup (Set.range (fun om : Om => normLogLik logLik y (psi, om)))

/-- `Ω*(ψ; y)`: the set of nuisance values attaining the profile supremum. -/
noncomputable def profileAttainers {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (psi : Psi) : Set Om :=
  {om | normLogLik logLik y (psi, om) = profileLogLik logLik y psi}

/-- Likelihood threshold `ℓ* = -Δ / 2` for a real `Δ`. In the source, `Δ` is the
`q`-quantile of the chi-squared distribution on the relevant degrees of freedom. -/
noncomputable def likThreshold (Delta : ℝ) : ℝ := -Delta / 2

/-- **Chi-squared likelihood threshold at level `q`.** `ℓ*_k = -Δ_{q,k} / 2`, where
`Δ_{q,k}` is the `q`-quantile of the chi-squared law with `k` degrees of freedom: here
`Δ_{q,k} = ProbabilityTheory.chiSquareCriticalValue k (1 - q)`, the cumulative-distribution
quantile `ProbabilityTheory.cdfQuantile (ProbabilityTheory.chiSquareMeasure k) (1 - (1 - q))`,
that is the infimum of the reals `x` with `q ≤ F_k(x)`, `F_k` being the cumulative
distribution function of `χ²_k`. For `q ∉ (0, 1)` the quantile is `0` by the convention of
`cdfQuantile`; for `k = 0`, `chiSquareMeasure 0` is the zero measure, not a point mass. The
full-likelihood confidence set at level `q` uses `k = p`, the dimension of the parameter, and
the profile confidence set for an interest parameter of dimension `k` uses that `k`.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly identified
mathematical models", Bulletin of Mathematical Biology (2024), Section 2.2 (caption of Fig. 2:
"where Δ_{q,n} refers to the qth quantile of the χ² distribution with n degrees of freedom"),
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983. -/
noncomputable def chiSquareThreshold (q : ℝ) (k : ℕ) : ℝ :=
  likThreshold (ProbabilityTheory.chiSquareCriticalValue k (1 - q))

/-- Full-likelihood confidence set `C_q(y) = {θ : ℓ̂(θ; y) ≥ ℓ*_p}`. -/
noncomputable def confSet {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) : Set (Psi × Om) :=
  {th | lstar ≤ normLogLik logLik y th}

/-- Profile confidence set `C_q^ψ(y) = {ψ : ℓ̂_p(ψ; y) ≥ ℓ*_k}` for one interest
parameter. -/
noncomputable def profileConfSet {Psi Om Y : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) : Set Psi :=
  {psi | lstar ≤ profileLogLik logLik y psi}

/-- Full-likelihood prediction set `P_q(y) = f(C_q(y))`: the image of the confidence
set under the model prediction `f`. -/
noncomputable def predSet {Psi Om Y α : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) (f : (Psi × Om) → α) : Set α :=
  f '' confSet logLik y lstar

/-- Profile-wise prediction set `P_q^ψ(y)` for one partition `(ψ, ω)`: predictions
`f(ψ, ω)` with `ψ` in the profile confidence set and `ω` a tied profile maximizer. -/
noncomputable def profilePredSet {Psi Om Y α : Type*} (logLik : (Psi × Om) → Y → ℝ)
    (y : Y) (lstar : ℝ) (f : (Psi × Om) → α) : Set α :=
  {z : α | ∃ psi om, psi ∈ profileConfSet logLik y lstar ∧
    om ∈ profileAttainers logLik y psi ∧ f (psi, om) = z}

/-- **Profile-wise analysis (PWA) prediction set.** For a family `j ∈ ι` of partitions
`θ = (ψ_j, ω_j)` of the parameter, given by bijections `e j : Θ ≃ Psi j × Om j`, with `k j`
the dimension of the interest parameter `ψ_j`, the PWA prediction set at level `q` is the union
`⋃_j P_q^{ψ_j}(y)` of the profile-wise prediction sets (`profilePredSet`) of the partitions,
each built from the log-likelihood and the prediction read through `e j` and from the
threshold `ℓ*_{k j}` (`chiSquareThreshold q (k j)`). For example, the bivariate PWA set takes
for `ι` the pairs of components of the parameter.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly identified
mathematical models", Bulletin of Mathematical Biology (2024), Section 2.2 (the union of the
three bivariate profile-wise prediction intervals, Fig. 5) and Section 2.3,
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983. -/
noncomputable def pwaPredSet {ι Θ Y α : Type*} {Psi Om : ι → Type*}
    (e : ∀ j, Θ ≃ Psi j × Om j) (k : ι → ℕ) (logLik : Θ → Y → ℝ) (y : Y) (q : ℝ)
    (f : Θ → α) : Set α :=
  ⋃ j, profilePredSet (fun th y' => logLik ((e j).symm th) y') y
    (chiSquareThreshold q (k j)) (fun th => f ((e j).symm th))

/-- **Coverage transfer for the full-likelihood prediction set.** For every
data-generating parameter `th0`, the prediction set covers the true prediction at
least as often as the confidence set covers the true parameter:
`Pr_th0(f(th0) ∈ P_q) ≥ Pr_th0(th0 ∈ C_q)`. This transfers whatever coverage `C_q`
has, with no identifiability hypothesis. The prediction set is nonempty whenever a maximum
likelihood estimate exists and `0 ≤ DeltaP`, since then the estimate lies in `C_q`.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly
identified mathematical models", Bulletin of Mathematical Biology (2024), Section 1
("coverage for predictions is at least as good as coverage for parameters"),
equations (8)–(10) and Sections 2.2–2.3,
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983. -/
public theorem_wanted coverage_transfer {Psi Om Y α : Type*} [MeasurableSpace Y]
    (Prob : Psi × Om → Measure Y)
    (hProb : ∀ th : Psi × Om, IsProbabilityMeasure (Prob th))
    (logLik : (Psi × Om) → Y → ℝ) (f : (Psi × Om) → α) (DeltaP : ℝ)
    (th0 : Psi × Om) :
    Prob th0 {y | f th0 ∈ predSet logLik y (likThreshold DeltaP) f} ≥
      Prob th0 {y | th0 ∈ confSet logLik y (likThreshold DeltaP)} ∧
    ∀ y : Y, BddAbove (Set.range (fun th => logLik th y)) → 0 ≤ DeltaP →
      (∃ thHat, ∀ th, logLik th y ≤ logLik thHat y) →
      (predSet logLik y (likThreshold DeltaP) f).Nonempty

end WantedExt.Biology.ProfileLikelihoodPredictionWanted
