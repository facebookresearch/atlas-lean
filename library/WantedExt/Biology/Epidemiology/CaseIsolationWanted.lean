/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Distributions.BinomialThinning

/-!
# Case isolation and contact tracing in a branching process

The target concerns the offspring of one case. It distinguishes the distribution conditional
on the incubation period and isolation time from the mixture over those times.
-/

public section

namespace Domains.Biology.Epidemiology.CaseIsolation

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval
open MathlibExt.Biology.Epidemiology.Superspreading

/-- **Joint law of incubation period and time to isolation.**
The input measure $P$ describes the incubation period $s$, nonnegative delay $d$, whether
this case is clinical and whether its infector is detectable, in that order. An independent
trial succeeds with probability $\rho \in [0,1]$. The output records $s$ and the time $u$ from
infection to isolation. A clinical case has $u=s$ if the infector is detectable and the trial
succeeds, and $u=s+d$ otherwise. For a subclinical case $u=+\infty$.

Source: [J. Hellewell et al., *Feasibility of controlling COVID-19 outbreaks by isolation
of cases and contacts* (Methods, Figures 1–2) (not read; unverified)][hellewell2020feasibility]. -/
noncomputable def isolationTimeLaw (ρ : I) (P : Measure (ℝ × ℝ≥0 × Bool × Bool)) :
    Measure (ℝ × WithTop ℝ) :=
  (P.prod (bernoulliMeasure true false ρ)).map fun ((s, d, clinical, detectable), success) =>
    (s, if clinical then
          if detectable && success then (s : WithTop ℝ) else ↑(s + (d : ℝ))
        else ⊤)

/-- **Offspring count before isolation at a fixed time.**
For an incubation period $s$ and an isolation time $u$ measured from infection, draw a
potential count $n$ from the negative binomial with mean $R_0 \ge 0$ and dispersion $k > 0$.
Draw $n$ independent real intervals with common law $S(s)$ and count those strictly below
$u$. A tie does not count. With $u=+\infty$ all $n$ count, and with $n=0$ the count is zero.

Source: [J. Hellewell et al., *Feasibility of controlling COVID-19 outbreaks by isolation
of cases and contacts* (Methods, Figures 1–2) (not read; unverified)][hellewell2020feasibility];
[J. O. Lloyd-Smith et al., *Superspreading and the effect of individual variation on disease
emergence* (pp. 355–359) (not read; unverified)][lloydsmith2005superspreading]. -/
noncomputable def offspringBeforeIsolation (R₀ k : ℝ) (S : Kernel ℝ ℝ)
    (z : ℝ × WithTop ℝ) : Measure ℕ :=
  (nbOffspring R₀ k).bind fun n =>
    (Measure.pi fun _ : Fin n => S z.1).map fun x =>
      Set.ncard {j | (x j : WithTop ℝ) < z.2}

/-- **Thinned offspring law for case isolation and contact tracing.**
Take $R_0,k > 0$, a tracing probability $\rho \in [0,1]$, a probability law $P$ for the case
marks and a probability kernel $S$ for intervals given incubation. Let $(s,u)$ have the joint
law of incubation and time to isolation. Put $Q(s,u) = S(s)\{x : x < u\}$. For each $(s,u)$,
draw a fresh negative-binomial count of mean $R_0$ and dispersion $k$ and independent intervals
from $S(s)$. The count $M$ strictly before isolation has the binomial thinning law with
retention $Q$ and the negative-binomial law with mean $R_0 Q$ and dispersion $k$, including
both $Q=0$ and $Q=1$.

The marginal law of $M$ is the corresponding mixture. It has finite second moment,
mean $R_{\mathrm{eff}}=R_0\,\mathbb{E}[Q] \le R_0$ and variance
$R_{\mathrm{eff}}+R_0^2\mathbb{E}[Q^2]/k+R_0^2\operatorname{Var}(Q)$.
This variance is at least $R_{\mathrm{eff}}+R_{\mathrm{eff}}^2/k$, with equality only if $Q$ is
almost surely constant. There are choices of the model parameters for which the marginal
law is not negative binomial for any nonnegative mean and positive dispersion.

The target is the ATLAS page's mathematical proposition, not a simulation result.

Source: [J. Hellewell et al., *Feasibility of controlling COVID-19 outbreaks by isolation
of cases and contacts* (Methods, Figures 1–2) (not read; unverified)][hellewell2020feasibility];
[J. O. Lloyd-Smith et al., *Superspreading and the effect of individual variation on disease
emergence* (pp. 355–359) (not read; unverified)][lloydsmith2005superspreading]. -/
theorem_wanted thinnedOffspring_law_and_variance :
    (∀ (R₀ k : ℝ) (ρ : I) (P : Measure (ℝ × ℝ≥0 × Bool × Bool)) (S : Kernel ℝ ℝ)
        [IsMarkovKernel S], 0 < R₀ → 0 < k → IsProbabilityMeasure P →
      let μ := isolationTimeLaw ρ P
      let q : ℝ × WithTop ℝ → I := fun z =>
        ⟨(S z.1).real {x : ℝ | (x : WithTop ℝ) < z.2}, measureReal_nonneg, measureReal_le_one⟩
      let Q := fun z => (q z : ℝ)
      let C := offspringBeforeIsolation R₀ k S
      let M := μ.bind C
      let count := fun n : ℕ => (n : ℝ)
      let R := ∫ n, count n ∂M
      (∀ z, C z = binomialThinning (q z) (nbOffspring R₀ k) ∧
        C z = nbOffspring (R₀ * Q z) k) ∧
      M = μ.bind (fun z => nbOffspring (R₀ * Q z) k) ∧
      IsProbabilityMeasure M ∧ MemLp count 2 M ∧
      R = R₀ * (∫ z, Q z ∂μ) ∧ R ≤ R₀ ∧
      Var[count; M] = R + R₀ ^ 2 * (∫ z, Q z ^ 2 ∂μ) / k + R₀ ^ 2 * Var[Q; μ] ∧
      R + R ^ 2 / k ≤ Var[count; M] ∧
      (Var[count; M] = R + R ^ 2 / k → ∃ c : ℝ, ∀ᵐ z ∂μ, Q z = c)) ∧
    ∃ (R₀ k : ℝ) (ρ : I) (P : Measure (ℝ × ℝ≥0 × Bool × Bool)) (S : Kernel ℝ ℝ),
      0 < R₀ ∧ 0 < k ∧ IsProbabilityMeasure P ∧ IsMarkovKernel S ∧
      ∀ m k' : ℝ, 0 ≤ m → 0 < k' →
        (isolationTimeLaw ρ P).bind (offspringBeforeIsolation R₀ k S) ≠ nbOffspring m k'

end Domains.Biology.Epidemiology.CaseIsolation
