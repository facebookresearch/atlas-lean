/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SelectionScan.CompositeScores
public import Domains.Biology.PopulationGenetics.SelectionScan.SelectiveSweep
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MathlibExt.Probability.Process.PoissonPointProcess

/-! # Linkage during a deterministic selective sweep -/

public section

open Filter MeasureTheory Set Topology
open MathlibExt.Biology.PopulationGenetics.SelectionScan (escapeProb sweepTraj)
open MathlibExt.Probability.PoissonPointProcess (poissonPointProcess)

namespace WantedExt.Biology.PopulationGenetics.SelectionScan.DeterministicSweepLinkageWanted

/-- **Probability of staying linked during a deterministic sweep.** Let $x(t)$ follow the
logistic trajectory $x'=sx(1-x)$ with $s>0$ and $0<x_0=x(0)<x(T)<1$. A neutral lineage on the
favored background at time $T$ stays there back to time zero exactly when the Poisson point
process of exits has no points in $[0,T]$. Its finite intensity measure is $r(1-x(t))\,dt$ on
this interval and zero elsewhere, where $r\ge 0$ is the recombination rate. The probability of
no exit is

$$\exp\left(-r\int_0^T (1-x(t))\,dt\right)=(x_0/x(T))^{r/s}.$$

It is one if $r=0$. For a positive integer $N$ and $x_0=1/(2N)$, the power tends to
$(2N)^{-r/s}$ as the terminal frequency tends to one from below. If $r=\rho|v-u|$ for real
positions $u,v$ and rate per unit distance $\rho\ge 0$, then $\alpha=(\rho/s)\log(2N)$ satisfies
$\alpha|v-u|=(r/s)\log(2N)$ and the complementary limit is $1-\exp(-\alpha|v-u|)$.

Source: The probabilities are derived here for the stated model. For background on hitchhiking,
see [J. Felsenstein, *Theoretical Evolutionary Genetics* (University of Washington, 2019 edition,
Section VIII.8, p. 392) (not read; unverified)][felsenstein2019teg]. -/
theorem_wanted sweep_linkage_probability {s r x₀ T : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hx₀ : 0 < x₀) (hinc : x₀ < sweepTraj s x₀ T) (hxT : sweepTraj s x₀ T < 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ = (volume.restrict (Icc 0 T)).withDensity
      (fun t => ENNReal.ofReal (r * (1 - sweepTraj s x₀ t)))) :
    let p := (poissonPointProcess μ).real {η | η (Icc 0 T) = 0}
    p = Real.exp (-r * ∫ t in (0 : ℝ)..T, 1 - sweepTraj s x₀ t) ∧
    p = (x₀ / sweepTraj s x₀ T) ^ (r / s) ∧
    (r = 0 → p = 1) ∧
    ∀ N : ℕ, 0 < N → x₀ = 1 / (2 * (N : ℝ)) →
      Tendsto (fun b : ℝ => (x₀ / b) ^ (r / s)) (𝓝[<] 1) (𝓝 ((2 * (N : ℝ)) ^ (-(r / s)))) ∧
      ∀ (ρ : NNReal) (u v : ℝ), r = ρ * |v - u| →
        let α := (ρ : ℝ) / s * Real.log (2 * (N : ℝ))
        α * |v - u| = (r / s) * Real.log (2 * (N : ℝ)) ∧
        1 - (2 * (N : ℝ)) ^ (-(r / s)) = escapeProb α u v

end WantedExt.Biology.PopulationGenetics.SelectionScan.DeterministicSweepLinkageWanted
