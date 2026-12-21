/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.HoltLawtonParasitoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Extinction and stochastic persistence of a host in the Holt–Lawton model

The repository page states that in the Holt–Lawton model with a single host species, whose
fecundities, attack rates and parasitoid immigrations are independent random variables, each family
identically distributed with values in a compact interval of positive numbers, the host goes
extinct exponentially fast when its mean log fecundity is below its mean attack rate times the
mean immigration, and persists stochastically when it is above, with mean parasitoid density equal
to the mean log fecundity divided by the mean attack rate at every invariant probability measure
with both species present. The model, its trajectories and its
invariant measures are those of the module `Domains.Biology.Ecology.HoltLawtonParasitoid`, where
the dissipativity of the model is proved.
-/

public section

namespace WantedExt.Biology.Ecology.HoltLawtonParasitoidWanted

open MeasureTheory ProbabilityTheory Filter Real
open Domains.Biology.Ecology.HoltLawtonParasitoid (traj IsInvariant)

/-- **Extinction or stochastic persistence of a single host.** Take the Holt–Lawton model with one
host species. Its fecundities $R(t)$, attack rates $a(t)$ and parasitoid immigrations $I(t)$,
$t = 0, 1, \dots$, are random variables on a probability space, all independent, each of the three
families identically distributed, with values in $[\underline R, \bar R]$, $[\underline a, \bar a]$
and $[\underline I, \bar I]$, where $\underline R, \underline a, \underline I > 0$. The host
density $x(t)$ and the parasitoid density $y(t)$ start from $x(0) > 0$ and $y(0) \ge 0$. The
repository page states the following.

1. If $\mathbb E[\ln R(0)] < \mathbb E[a(0)]\,\mathbb E[I(0)]$, then almost surely
$\limsup_{t \to \infty} \frac1t \ln x(t) < 0$, that is, there is $c < 0$ with
$\frac1t \ln x(t) \le c$ for all large $t$: the host goes extinct exponentially fast.
2. If $\mathbb E[\ln R(0)] > \mathbb E[a(0)]\,\mathbb E[I(0)]$, the host persists
stochastically: there are $\alpha, \beta > 0$ such that for every $\delta > 0$,
$\limsup_{t \to \infty} P[x(t) \le \delta] \le \alpha\delta^\beta$ and almost surely
$\limsup_{t \to \infty} \frac1t \#\{1 \le s \le t : x(s) \le \delta\} \le \alpha\delta^\beta$.
Moreover, every invariant probability measure $\mu$ of the model, with parameters drawn from the
law $\nu$ of $(R(0), a(0), I(0))$ in every generation, that gives full mass to the states with
positive host and parasitoid densities has mean parasitoid density
$\int y \, d\mu = \mathbb E[\ln R(0)] / \mathbb E[a(0)]$.

Source: as stated on the repository page
[Stochastic persistence of a host in the Holt–Lawton parasitoid model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/ecological-interactions-harvesting-and-resilience/stochastic-holt-lawton-apparent-competition/stochastic-persistence-of-a-host-in-the-holt-lawton-parasitoid-model.md),
which assumes each family independent and identically distributed in $t$ and uses $a(t)$
independent of $I(t)$ (read here as joint independence of the three families), and credits
[S. J. Schreiber, *The $P^*$ rule in the stochastic Holt–Lawton model of apparent competition*
(Theorem 3.1)][schreiber2020rule] (not read; unverified). -/
theorem_wanted extinction_or_stochastic_persistence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R a I : ℕ → Ω → ℝ} {Rlo Rhi alo ahi Ilo Ihi : ℝ}
    (hRlo : 0 < Rlo) (halo : 0 < alo) (hIlo : 0 < Ilo)
    (hindep : iIndepFun (fun p : Fin 3 × ℕ => ![R, a, I] p.1 p.2) P)
    (hR : ∀ t, IdentDistrib (R t) (R 0) P P) (ha : ∀ t, IdentDistrib (a t) (a 0) P P)
    (hI : ∀ t, IdentDistrib (I t) (I 0) P P) (hRb : ∀ t ω, R t ω ∈ Set.Icc Rlo Rhi)
    (hab : ∀ t ω, a t ω ∈ Set.Icc alo ahi) (hIb : ∀ t ω, I t ω ∈ Set.Icc Ilo Ihi)
    {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) :
    let x : ℕ → Ω → ℝ := fun t ω =>
      (traj (k := 1) (fun s _ => R s ω) (fun s _ => a s ω) (fun s => I s ω) (fun _ => x₀, y₀) t).1 0
    let ν : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) :=
      P.map fun ω => (fun _ => R 0 ω, fun _ => a 0 ω, I 0 ω)
    (∫ ω, log (R 0 ω) ∂P < (∫ ω, a 0 ω ∂P) * ∫ ω, I 0 ω ∂P →
      ∀ᵐ ω ∂P, ∃ c < 0, ∀ᶠ t : ℕ in atTop, log (x t ω) / t ≤ c) ∧
    ((∫ ω, a 0 ω ∂P) * ∫ ω, I 0 ω ∂P < ∫ ω, log (R 0 ω) ∂P →
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ δ : ℝ, 0 < δ →
        limsup (fun t : ℕ => P.real {ω | x t ω ≤ δ}) atTop ≤ α * δ ^ β ∧
        ∀ᵐ ω ∂P, limsup (fun t : ℕ =>
          (((Finset.Icc 1 t).filter fun s => x s ω ≤ δ).card : ℝ) / t) atTop ≤ α * δ ^ β) ∧
      ∀ μ : Measure ((Fin 1 → ℝ) × ℝ), IsProbabilityMeasure μ → IsInvariant ν μ →
        μ {z | ¬ (0 < z.1 0 ∧ 0 < z.2)} = 0 →
          ∫ z, z.2 ∂μ = (∫ ω, log (R 0 ω) ∂P) / ∫ ω, a 0 ω ∂P)

end WantedExt.Biology.Ecology.HoltLawtonParasitoidWanted
