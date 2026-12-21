/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.AlleleAge
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace WantedExt.Biology.PleiotropicScalingWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

/-- The fitness $1 - n s$ of the genotype with $n$ mutant copies, $n = 0, 1, 2$, for a mutation of
scaled strength $S$ in a population of effective size $N_e$, where $s = S / (4 N_e)$ (so
$S = 4 N_e s$ when $N_e \neq 0$; for $N_e = 0$ the definition gives $s = 0$): fitnesses $1$,
$1 - s$, $1 - 2s$, as in Eyre-Walker (2010). -/
noncomputable def genotypeFitness (Nₑ S : ℝ) (n : Fin 3) : ℝ :=
  1 - (n.val : ℝ) * (S / (4 * Nₑ))

/-- The per-copy trait effect $z = \delta S^{\tau} (1 + \varepsilon)$ of a mutation of scaled
strength $S$, with sign $\delta$, noise $\varepsilon$ and scaling exponent $\tau$ (real power
$S^{\tau}$), Eyre-Walker (2010), Eq. 1. -/
noncomputable def traitEffect (τ S δ ε : ℝ) : ℝ :=
  δ * Real.rpow S τ * (1 + ε)

/-- The fitness case has sign `+1`; otherwise the two signs have equal mass. -/
noncomputable def signLaw (fitness : Bool) : Measure ℝ :=
  if fitness then Measure.dirac 1 else
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- For the flag $\mathit{fitness}$ (true in the fitness case) and a noise scale $\sigma$: the
product of $\mathrm{signLaw}(\mathit{fitness})$ (the law of the sign $\delta$) and the centred
Gaussian law of $\varepsilon$ with variance $\sigma^2$ (standard deviation $|\sigma|$; the point
mass at $0$ when $\sigma = 0$): $\delta$ and $\varepsilon$ are independent. -/
noncomputable def effectNoise (fitness : Bool) (σ : ℝ) : Measure (ℝ × ℝ) :=
  (signLaw fitness).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))

/-- Independent selection strength, sign and noise, with density `g` on positive strengths. -/
noncomputable def modelLaw (g : ℝ → ℝ) (fitness : Bool) (σ : ℝ) :
    Measure (ℝ × (ℝ × ℝ)) :=
  ((volume.restrict (Ioi 0)).withDensity (fun S => ENNReal.ofReal (g S))).prod
    (effectNoise fitness σ)

/-- The conditional second moment at strength `S`, computed from the noise law. -/
noncomputable def effectSecondMoment (fitness : Bool) (τ σ S : ℝ) : ℝ :=
  ∫ w, traitEffect τ S w.1 w.2 ^ 2 ∂effectNoise fitness σ

/-- New-mutation entrance density per unit initial frequency, in `2 Nₑ` generations.
The deleterious diffusion parameter is `-S / 2`. The right limit, rather than substitution
at initial frequency zero, preserves the nonzero mutation input. -/
noncomputable def mutationSojourn (S x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun p =>
    MathlibExt.Biology.PopulationGenetics.Diffusion.selectionGreen (-S / 2) p x / p)

/-- The variance weight $\mathrm{mutationSojourn}(S, x) \cdot 2x(1 - x) \cdot S^{2\tau}$ (real
power) of mutations of scaled strength $S$ at frequency $x$, for scaling exponent $\tau$, before
averaging over $S$ and the noise. -/
noncomputable def varianceWeight (τ S x : ℝ) : ℝ :=
  mutationSojourn S x * (2 * x * (1 - x)) * Real.rpow S (2 * τ)

/-- The variance density at frequency $x$ without the noise factor $1 + \sigma^2$ (with $\sigma$ the
noise standard deviation) and the scale:
$\int_{(0, \infty)} g(S)\, \mathrm{varianceWeight}(\tau, S, x)\, dS$, where $g$ is the function
standing for the density of $S$ and $\tau$ is the scaling exponent. -/
noncomputable def baseSpectrum (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ S in Ioi 0, g S * varianceWeight τ S x

noncomputable def baseTotal (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in Ioo 0 1, baseSpectrum g τ x

/-- The variance density in the trait at frequency $x$: $c \int_{(0, \infty)} g(S)\,
\mathrm{mutationSojourn}(S, x)\, 2x(1 - x)\, \mathrm{effectSecondMoment}(\mathit{fitness}, \tau,
\sigma, S)\, dS$, Eyre-Walker (2010), Eq. 3, with the Gamma law of $S$ replaced by a function $g$.
The factor $c$ stands for the mutation input and the time-unit conversion; $\tau$ is the scaling
exponent, $\sigma$ the noise scale and $\mathit{fitness}$ the flag selecting the fitness case. -/
noncomputable def traitSpectrum (g : ℝ → ℝ) (c τ σ x : ℝ)
    (fitness : Bool) : ℝ :=
  c * ∫ S in Ioi 0, g S * mutationSojourn S x * (2 * x * (1 - x)) *
    effectSecondMoment fitness τ σ S

noncomputable def traitTotal (g : ℝ → ℝ) (c τ σ : ℝ) (fitness : Bool) : ℝ :=
  ∫ x in Ioo 0 1, traitSpectrum g c τ σ x fitness

noncomputable def normalizedSpectrum (g : ℝ → ℝ) (c τ σ x : ℝ)
    (fitness : Bool) : ℝ :=
  traitSpectrum g c τ σ x fitness / traitTotal g c τ σ fitness

/-- Gamma shape `β` and mean `m`: the rate is `β / m`. -/
noncomputable def selectionGamma (β m : ℝ) : ℝ → ℝ :=
  gammaPDFReal β (β / m)

/-- Fraction of total variance in frequency region `A` and strength region `B`.
Both regions are intersected with their biological domains. -/
noncomputable def varianceShare (g : ℝ → ℝ) (τ : ℝ) (A B : Set ℝ) : ℝ :=
  (∫ x in A ∩ Ioo 0 1, ∫ S in B ∩ Ioi 0, g S * varianceWeight τ S x) /
    baseTotal g τ

/-- **Shares of trait variance under the pleiotropic scaling model.** The pleiotropic scaling
model of Eyre-Walker, *PNAS* 107 (2010), 1752–1756,
https://doi.org/10.1073/pnas.0906182107, Model equations 1, 3, 6 and 7, Results and Discussion.

For $0 < N_e$, $0 < c$, $0 \le \tau$, $0 \le \sigma$, and a measurable $g$, nonnegative on
$(0, \infty)$ with $\int_{(0, \infty)} g = 1$, such that
$g(S)\, \mathrm{varianceWeight}(\tau, S, x)$ is integrable in $S > 0$ for each $x \in (0, 1)$ and
jointly on $(0, \infty) \times (0, 1)$, and with $0 < \mathrm{baseTotal}(g, \tau)$, the following
hold. For $S > 0$ and $n = 0, 1, 2$ the genotype fitnesses are $1 - n S / (4 N_e)$. For $S > 0$ and
both values of the flag $\mathit{fitness}$, $\mathrm{effectSecondMoment}(\mathit{fitness}, \tau,
\sigma, S) = (1 + \sigma^2) S^{2\tau}$. For $S \ge 0$ and $0 < x < 1$,
$\mathrm{selectionGreen}(-S/2, p, x) / p$ tends to $\mathrm{mutationSojourn}(S, x)$ as $p \to 0^+$,
and $\mathrm{mutationSojourn}(S, x)$ equals $2 (e^{-Sx} - e^{-S}) / ((1 - e^{-S}) x (1 - x))$ for
$S > 0$ and $2 / x$ for $S = 0$. Also, for both values of $\mathit{fitness}$ and $0 < x < 1$,
$\mathrm{traitSpectrum}(g, c, \tau, \sigma, x, \mathit{fitness}) = c (1 + \sigma^2)\,
\mathrm{baseSpectrum}(g, \tau, x)$, and $\mathrm{traitTotal}(g, c, \tau, \sigma, \mathit{fitness}) =
c (1 + \sigma^2)\, \mathrm{baseTotal}(g, \tau)$. So $\mathrm{normalizedSpectrum}(g, c, \tau, \sigma,
x, \mathit{fitness}) = \mathrm{baseSpectrum}(g, \tau, x) / \mathrm{baseTotal}(g, \tau)$ for
$0 < x < 1$ does not depend on $\sigma$, and for $\tau = 1$ it equals the fitness case with
$\tau = 1$, $\sigma = 0$.

A stationary diploid Wright–Fisher population has semidominant deleterious alleles with fitnesses
$1$, $1 - s$, $1 - 2s$ and additive trait effects $0$, $z$, $2z$, where $S = 4 N_e s$, and
$z = \delta S^{\tau} (1 + \varepsilon)$ with a random sign $\delta$, an exponent $\tau$ and Gaussian
noise $\varepsilon$. The trait is not itself selected. The product noise law gives independent
Gaussian noise and an independent fair sign (fixed positive sign for the fitness comparison). The
conditional moment is specified at each positive strength by integrating this law. The entrance
normalization of the existing diffusion Green function specifies mutation input. This is an analytic
diffusion/balance statement, without constructing a stochastic population.

The density and integrability assumptions ensure finite variance; positive noise-free total
variance makes normalization meaningful. They do not assume the claimed moment or spectrum.
At $\tau = 0$ the full effect law is independent of strength. For $\tau = 0$ and Gamma shape $0.20$
with means $30$ and $3000$, at every frequency cutoff $a \in (0, 1)$, nearly-neutral strengths
$S \le 1$ supply more than half the variance above $a$. For $\tau = 0$, each such cutoff and each of
these means, the high-frequency share is antitone in shape on the explicit interval
$[0.20, \infty)$. These Gamma refinements make precise the neutral/nearly-neutral interpretation and
the shape comparison accompanying the source's Figure 3.

For $\tau = 1$ in the Gamma family with shape $0.20$, for every cutoff $a \in (0, 1)$ there is a
positive large-mean threshold $M$, allowed to depend on $a$, such that all $m \ge M$ put more than
half the total variance at frequencies $(0, a)$ and strengths $S > 1$. The variance share at common
frequencies $[a, 1)$ is less than half. Thus the rare-frequency concentration holds for arbitrarily
small positive cutoffs. Strong selection means $S > 1$, the scaled drift/selection boundary, and
'most' means strictly more than half. -/
public theorem_wanted pleiotropicScaling
    (Nₑ c τ σ : ℝ) (g : ℝ → ℝ)
    (hN : 0 < Nₑ) (hc : 0 < c) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hg : Measurable g) (hgNonneg : ∀ S ∈ Ioi (0 : ℝ), 0 ≤ g S)
    (hgMass : ∫ S in Ioi (0 : ℝ), g S = 1)
    (hgIntegrable : IntegrableOn g (Ioi 0))
    (hSlices : ∀ x ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun S => g S * varianceWeight τ S x) (Ioi 0))
    (hJoint : Integrable (fun q : ℝ × ℝ => g q.1 * varianceWeight τ q.1 q.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))))
    (hTotal : 0 < baseTotal g τ) :
    (∀ S > 0, ∀ n : Fin 3,
      genotypeFitness Nₑ S n = 1 - (n.val : ℝ) * (S / (4 * Nₑ))) ∧
    (∀ S > 0, ∀ fitness : Bool,
      effectSecondMoment fitness τ σ S = (1 + σ ^ 2) * Real.rpow S (2 * τ)) ∧
    (∀ S ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun p =>
        MathlibExt.Biology.PopulationGenetics.Diffusion.selectionGreen (-S / 2) p x / p)
        (𝓝[>] (0 : ℝ)) (𝓝 (mutationSojourn S x))) ∧
    (∀ S > 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      mutationSojourn S x =
        2 * (Real.exp (-S * x) - Real.exp (-S)) /
          ((1 - Real.exp (-S)) * x * (1 - x))) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, mutationSojourn 0 x = 2 / x) ∧
    (∀ fitness : Bool, ∀ x ∈ Ioo (0 : ℝ) 1,
      traitSpectrum g c τ σ x fitness = c * (1 + σ ^ 2) * baseSpectrum g τ x) ∧
    (∀ fitness : Bool,
      traitTotal g c τ σ fitness = c * (1 + σ ^ 2) * baseTotal g τ) ∧
    (∀ fitness : Bool, ∀ x ∈ Ioo (0 : ℝ) 1,
      normalizedSpectrum g c τ σ x fitness = baseSpectrum g τ x / baseTotal g τ) ∧
    (τ = 1 → ∀ x ∈ Ioo (0 : ℝ) 1,
      normalizedSpectrum g c τ σ x false = normalizedSpectrum g c 1 0 x true) ∧
    (∀ S > 0, ∀ fitness : Bool,
      Measure.map (fun w : ℝ × ℝ => traitEffect 0 S w.1 w.2) (effectNoise fitness σ) =
        Measure.map (fun w : ℝ × ℝ => w.1 * (1 + w.2)) (effectNoise fitness σ)) ∧
    (∀ fitness : Bool,
      IndepFun (fun w : ℝ × (ℝ × ℝ) => w.1)
        (fun w : ℝ × (ℝ × ℝ) => traitEffect 0 w.1 w.2.1 w.2.2)
        (modelLaw g fitness σ)) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∀ m : ℝ, m = 3000 ∨ m = 30 →
      varianceShare (selectionGamma (1 / 5) m) 0 (Ioi a) (Iic 1) >
        varianceShare (selectionGamma (1 / 5) m) 0 (Ioi a) univ / 2 ∧
      AntitoneOn (fun β => varianceShare (selectionGamma β m) 0 (Ioi a) univ)
        (Ici (1 / 5))) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∃ M > 0, ∀ m ≥ M,
      varianceShare (selectionGamma (1 / 5) m) 1 (Ioo 0 a) (Ioi 1) > 1 / 2 ∧
      varianceShare (selectionGamma (1 / 5) m) 1 (Ici a) univ < 1 / 2)

end WantedExt.Biology.PleiotropicScalingWanted
