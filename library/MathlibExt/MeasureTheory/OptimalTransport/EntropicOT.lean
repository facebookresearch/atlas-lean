/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.MongeKantorovich
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Entropically regularized optimal transport

* `entropicOTCost μ ν c ε`: the entropically regularized optimal transport cost
  $\mathrm{OT}_\varepsilon(\mu, \nu)$.
* `entropicOTCost_eq`: the cost with the Kantorovich term written as an integral.
* `entropicOTCost_lt_top`: the cost is finite when the cost function is integrable with respect to
  the product measure $\mu \otimes \nu$.
-/

public section

namespace MathlibExt.MeasureTheory.OptimalTransport.EntropicOT

open _root_.MeasureTheory
open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings kantorovichCost)
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Entropically regularized optimal transport cost.** Let $X$ and $Y$ be measurable spaces,
$\mu$ a probability measure on $X$, $\nu$ a probability measure on $Y$,
$c : X \times Y \to [0, \infty)$ a measurable cost function and $\varepsilon > 0$ a real number. A
coupling of $\mu$ and $\nu$ is a probability measure $\pi$ on $X \times Y$ whose marginals are
$\mu$ on $X$ and $\nu$ on $Y$; write $\Pi(\mu, \nu)$ for the set of couplings. The entropically
regularized optimal transport cost is

$$
\mathrm{OT}_\varepsilon(\mu, \nu) = \inf_{\pi \in \Pi(\mu, \nu)} \left( \int_{X \times Y} c\,
d\pi + \varepsilon\, D(\pi \,\|\, \mu \otimes \nu) \right) \in [0, \infty],
$$

where $\mu \otimes \nu$ is the product measure and $D(\pi \,\|\, \mu \otimes \nu)$ is the relative
entropy (Kullback–Leibler divergence) of $\pi$ with respect to $\mu \otimes \nu$: the integral
against $\pi$ of the logarithm of the density of $\pi$ with respect to $\mu \otimes \nu$ when $\pi$
is absolutely continuous with respect to $\mu \otimes \nu$ and this logarithm is
$\pi$-integrable, and $\infty$ otherwise. The integral of $c$ is taken in $[0, \infty]$, and
$\varepsilon \cdot \infty = \infty$.

The page takes $X$ and $Y$ Polish with their Borel $\sigma$-algebras; the formula does not
require that, and is read here on all measurable spaces. The measurability of $c$ and the
positivity of $\varepsilon$ are carried by their types.

Source: as defined on the repository page [Entropically regularized optimal transport
problem](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/MeasureTheory/optimal-transport/computational-and-inverse-optimal-transport/entropic-optimal-transport-problem.md),
which credits [M. Cuturi, *Sinkhorn distances: lightspeed computation of optimal
transport*][cuturi2013sinkhorn] (not read; unverified) and [G. Peyré and M. Cuturi, *Computational
Optimal Transport: With Applications to Data Science* (Section 4.1)][peyre2019computational] (not
read; unverified). -/
noncomputable def entropicOTCost (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : {c : X × Y → ℝ≥0 // Measurable c}) (ε : {ε : ℝ // 0 < ε}) : ℝ≥0∞ :=
  ⨅ π ∈ Couplings (μ : Measure X) (ν : Measure Y),
    kantorovichCost (fun p => (c.1 p : ℝ≥0∞)) π +
      ENNReal.ofReal ε.1 * InformationTheory.klDiv π ((μ : Measure X).prod (ν : Measure Y))

theorem entropicOTCost_eq (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : {c : X × Y → ℝ≥0 // Measurable c}) (ε : {ε : ℝ // 0 < ε}) :
    entropicOTCost μ ν c ε = ⨅ π ∈ Couplings (μ : Measure X) (ν : Measure Y),
      ∫⁻ p, (c.1 p : ℝ≥0∞) ∂π +
        ENNReal.ofReal ε.1 * InformationTheory.klDiv π ((μ : Measure X).prod (ν : Measure Y)) := by
  rw [entropicOTCost]
  rfl

/-- **The entropic optimal transport cost is finite for an integrable cost.** Let $X$ and $Y$ be
measurable spaces, $\mu$ and $\nu$ probability measures on $X$ and $Y$,
$c : X \times Y \to [0, \infty)$ a measurable cost function and $\varepsilon > 0$. If $c$ is
integrable with respect to the product measure $\mu \otimes \nu$, then the entropically
regularized optimal transport cost $\mathrm{OT}_\varepsilon(\mu, \nu)$ is finite. This cost is
the infimum, over all couplings $\pi$ of $\mu$ and $\nu$ (probability measures on
$X \times Y$ with marginals $\mu$ and $\nu$), of
$\int_{X \times Y} c \, d\pi + \varepsilon\, D(\pi \,\|\, \mu \otimes \nu)$, where $D$ is
the relative entropy (Kullback–Leibler divergence).

Source: as stated on the repository page [Entropically regularized optimal transport
problem](https://github.com/facebookresearch/atlas-lean/blob/3ac9fa9606e236cacdaea3768006b8da15ecbd3e/graph/roadmap/MeasureTheory/optimal-transport/computational-and-inverse-optimal-transport/entropic-optimal-transport-problem.md),
which credits [M. Cuturi, *Sinkhorn distances: lightspeed computation of optimal
transport*][cuturi2013sinkhorn] (not read; unverified) and [G. Peyré and M. Cuturi, *Computational
Optimal Transport: With Applications to Data Science* (Section 4.1)][peyre2019computational] (not
read; unverified). -/
theorem entropicOTCost_lt_top (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : {c : X × Y → ℝ≥0 // Measurable c}) (ε : {ε : ℝ // 0 < ε})
    (hc : Integrable (fun p => (c.1 p : ℝ)) ((μ : Measure X).prod (ν : Measure Y))) :
    entropicOTCost μ ν c ε < ∞ := by
  -- The product measure is a coupling of `μ` and `ν`, and its Kullback–Leibler divergence from
  -- itself is `0`, so the infimum is at most the transport cost of the product coupling.
  have hmem : (μ : Measure X).prod (ν : Measure Y) ∈ Couplings (μ : Measure X) (ν : Measure Y) :=
    ⟨inferInstance, Measure.fst_prod, Measure.snd_prod⟩
  refine lt_of_le_of_lt (iInf₂_le _ hmem) ?_
  rw [InformationTheory.klDiv_self, mul_zero, add_zero]
  simpa [kantorovichCost, ENNReal.ofReal_coe_nnreal] using hc.lintegral_lt_top

end MathlibExt.MeasureTheory.OptimalTransport.EntropicOT
