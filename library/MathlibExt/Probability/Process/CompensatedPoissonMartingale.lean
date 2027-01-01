/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonIncrementPast
public import Mathlib.Probability.Martingale.Basic
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Probability.ConditionalExpectation

/-! # The compensated Poisson martingale -/

public section

open MeasureTheory
open scoped NNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration measurable_naturalFiltration)

namespace ProbabilityTheory.IsPoissonProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}

/-- **Compensated Poisson martingale.** For a Poisson process $N$ of rate $r \ge 0$ with measurable
counts on a probability space, $M_t=N_t-rt$ is a martingale for the natural filtration
$\mathcal F_t=\sigma(N_u:0\le u\le t)$. In particular each $M_t$ is integrable and
$\mathcal F_t$-measurable, and $E[M_t\mid\mathcal F_s]=M_s$ almost surely for $0\le s\le t$.

Sources:
- R. Durrett, *Essentials of Stochastic Processes*, second-edition manuscript,
  [§2.2, Lemmas 2.2 and 2.6 and Theorem 2.7, pp. 81–82](https://services.math.duke.edu/~rtd/EOSP/EOSP2E.pdf#page=85),
  for the Poisson increment law, its mean and independence from the observed past.
- L. Naranjo, *Stochastic Foundations for Finance*, Poisson Processes,
  [Martingales of the Poisson Process, item (i)](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html#martingales-of-the-poisson-process),
  for the natural-filtration martingale statement (the sources assume $r > 0$; the statement for
  all $r \ge 0$ is proved here). -/
theorem compensated_martingale (hN : IsPoissonProcess N r P)
    (hm : ∀ t, Measurable (N t)) :
    Martingale (fun (t : ℝ≥0) ω ↦ (N t ω : ℝ) - (r : ℝ) * t)
      (naturalFiltration (fun t ω ↦ (N t ω : ℝ))
        (fun t ↦ (measurable_of_countable _).comp (hm t))) P := by
  let X (t : ℝ≥0) (ω : Ω) : ℝ := N t ω
  have hmX (u) : Measurable (X u) := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hm u)
  let ℱ := naturalFiltration X hmX
  have had (u) : Measurable[ℱ u] (X u) := measurable_naturalFiltration hmX (le_refl u)
  have hint (u : ℝ≥0) : Integrable (X u) P := by
    have hl := hN.hasLaw_sub (s := 0) (t := u) zero_le
    refine (hl.integrable_comp (integrable_natCast_poissonMeasure _)).congr ?_
    filter_upwards [hN.ae_zero] with ω h0; simp [X, h0]
  refine ⟨fun u ↦ ((had u).sub measurable_const).stronglyMeasurable, ?_⟩
  intro s t hst
  let D := X t - X s
  have ⟨hind, heq⟩ := hN.indep_future_increment_natural_past hm hst
  have hmD : Measurable[MeasurableSpace.comap D inferInstance] D :=
    measurable_iff_comap_le.mpr le_rfl
  have hmean : (∫ ω, D ω ∂P) = (r : ℝ) * ((t : ℝ) - s) := by
    have hl := hN.hasLaw_sub hst
    calc (∫ ω, D ω ∂P) = ∫ ω, ((N t ω - N s ω : ℕ) : ℝ) ∂P := integral_congr_ae heq
      _ = ∫ n, (n : ℝ) ∂poissonMeasure (r * (t - s)) :=
        hl.integral_comp (integrable_natCast_poissonMeasure _).aestronglyMeasurable
      _ = _ := by rw [integral_natCast_poissonMeasure, NNReal.coe_mul, NNReal.coe_sub hst]
  have hd := condExp_indep_eq ((hmX t).sub (hmX s)).comap_le (ℱ.le s) hmD.stronglyMeasurable hind
  rw [hmean] at hd
  have hsub := condExp_sub (hint t) (hint s) (ℱ s)
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (had s).stronglyMeasurable (hint s)] at hsub
  have hcomp := condExp_sub (hint t) (integrable_const ((r : ℝ) * t)) (ℱ s)
  rw [condExp_const (ℱ.le s)] at hcomp
  filter_upwards [hcomp, hsub, hd] with ω hc hs hdω
  change P[X t - (fun _ ↦ (r : ℝ) * t) | ℱ s] ω = X s ω - (r : ℝ) * s
  change P[D | ℱ s] ω = P[X t | ℱ s] ω - X s ω at hs
  rw [hc, Pi.sub_apply]; linarith

end ProbabilityTheory.IsPoissonProcess
