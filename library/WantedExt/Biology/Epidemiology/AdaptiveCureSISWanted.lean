/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AdaptiveCureSIS
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Time averages and local feedback in network SIS

The two controls differ in what they observe. With one cure rate for the whole network the
threshold uses uniform time averages on a fixed graph. With feedback from each vertex's own
infection the graph may change and there is no spectral hypothesis.

The threshold comparisons are written without division. For positive mean transmission these
compare the largest eigenvalue modulus with the ratio of mean cure to mean transmission.
Zero mean transmission and positive mean cure fall on the extinction side; there is no claim
at equality. The adaptive target asks for integrability, not a particular numerical bound.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AdaptiveCureSISWanted

open Domains.Biology.Epidemiology.AdaptiveCureSIS
open MeasureTheory Set Filter
open scoped NNReal Topology

variable {ι : Type*} [Fintype ι]

/-- A forward time average with convergence uniform over **all** starting times `s ≥ 0`.
The rate must be integrable over every bounded forward interval. -/
def HasUniformTimeAverage (f : ℝ → ℝ) (m : ℝ) : Prop :=
  (∀ t ≥ 0, IntervalIntegrable f volume 0 t) ∧
    TendstoUniformlyOn (fun T s => (∫ r in s..s + T, f r) / T) (fun _ => m) atTop (Ici 0)

/-- A measurable stationary ergodic rate process on nonnegative time: the map of sample and
forward time to rate is measurable, and the law of the forward path is invariant and ergodic
under the action of all forward shifts. No individual shift is required to be ergodic. -/
def IsStationaryErgodic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ → ℝ) : Prop :=
  letI : VAdd ℝ≥0 (ℝ≥0 → ℝ) := ⟨SymbolicDynamics.FullShift.shift⟩
  Measurable (fun z : Ω × ℝ≥0 => X z.1 z.2) ∧
    ErgodicVAdd ℝ≥0 (ℝ≥0 → ℝ) (P.map fun ω (t : ℝ≥0) => X ω t)

/-- The strict alternatives for a fixed graph `A`, transmission `γ`, common cure `β` and
mean rates `g,b`. Write `r` for the spectral radius over the complex numbers. If `r g < b`,
all forward solutions die out; if `b < r g`, some solution fails to converge to zero. -/
def SpectralDichotomy (A : Matrix ι ι ℝ) (γ β : ℝ → ℝ) (g b : ℝ) : Prop :=
  let r := (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal
  let Sol := IsSolution (fun _ => A) γ (fun t _ => β t)
  (r * g < b → ∀ i, Sol i → Tendsto i atTop (𝓝 0)) ∧
    (b < r * g → ∃ i, Sol i ∧ ¬ Tendsto i atTop (𝓝 0))

/-- **Common cure rate.** On a finite fixed directed graph, let transmission `γ ∈ [0,1]` and
bounded nonnegative cure `β` have uniform time averages `g,b` on the forward half-line.
If the adjacency spectral radius times `g` is less than `b`, infection converges to zero for
every solution, with no restriction on its initial probabilities. If it is greater than `b`,
there is a solution whose infection does not converge to zero.

Source: ATLAS article `af_ab8a78f20933da143a61d662`, semi-adaptive defense, citing
[Xu et al., *Adaptive Epidemic Dynamics in Networks: Thresholds and Control*
(§2, Theorems 1 and 2 and Corollary 1)][xu2013adaptive] (not read; unverified). -/
theorem_wanted semiAdaptive_threshold (A : Matrix ι ι ℝ)
    (hA : ∀ v u, A v u = 0 ∨ A v u = 1) (γ β : ℝ → ℝ)
    (hγ : ∀ t ≥ 0, γ t ∈ Icc (0 : ℝ) 1) (hβ : ∀ t ≥ 0, 0 ≤ β t)
    (hbdd : BddAbove (β '' Ici 0)) (g b : ℝ)
    (hg : HasUniformTimeAverage γ g) (hb : HasUniformTimeAverage β b) :
    SpectralDichotomy A γ β g b

/-- **Stationary rates.** On a finite fixed directed graph suppose the transmission and common
cure processes are each jointly measurable and stationary ergodic. Assume almost surely that
transmission lies in `[0,1]`, cure is nonnegative and bounded, and both time averages converge
uniformly in the forward starting time, with no prescribed limits. Write `g,b` for the expected
transmission and cure rates at zero and `r` for the adjacency spectral radius. Almost surely,
if `r g < b` all solutions die out, and if `b < r g` some solution fails to die out.
No independence of the processes is assumed.

Source: ATLAS article `af_ab8a78f20933da143a61d662`, semi-adaptive defense, citing
[Xu et al., *Adaptive Epidemic Dynamics in Networks: Thresholds and Control*
(§2, Theorems 1 and 2 and Corollary 1)][xu2013adaptive] (not read; unverified). -/
theorem_wanted semiAdaptive_threshold_ae (A : Matrix ι ι ℝ)
    (hA : ∀ v u, A v u = 0 ∨ A v u = 1) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ β : Ω → ℝ → ℝ)
    (hγ : IsStationaryErgodic P γ) (hβ : IsStationaryErgodic P β)
    (hpaths : ∀ᵐ ω ∂P, (∀ t ≥ 0, γ ω t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≥ 0, 0 ≤ β ω t) ∧
      BddAbove (β ω '' Ici 0) ∧ (∃ g, HasUniformTimeAverage (γ ω) g) ∧
        ∃ b, HasUniformTimeAverage (β ω) b) :
    ∀ᵐ ω ∂P, SpectralDichotomy A (γ ω) (β ω) (∫ w, γ w 0 ∂P) (∫ w, β w 0 ∂P)

/-- **Local cure feedback.** For any finite time-varying directed graph and measurable
transmission in `[0,1]`, start each cure rate at zero and increase it at `ρ > 0` times the
local infection probability. Every forward solution, from arbitrary initial probabilities,
converges to zero and its total infection is integrable on `[0,∞)`.

Source: ATLAS article `af_ab8a78f20933da143a61d662`, fully adaptive defense, citing
[Xu et al., *Adaptive Epidemic Dynamics in Networks: Thresholds and Control*
(§2, Theorem 3 and Proposition 1)][xu2013adaptive] (not read; unverified). -/
theorem_wanted fullyAdaptive_extinction (A : ℝ → Matrix ι ι ℝ)
    (hA : ∀ t ≥ 0, ∀ v u, A t v u = 0 ∨ A t v u = 1) (γ : ℝ → ℝ)
    (hγ : ∀ t ≥ 0, γ t ∈ Icc (0 : ℝ) 1) (hmeas : AEMeasurable γ (volume.restrict (Ici 0)))
    (ρ : ℝ) (hρ : 0 < ρ) (i : ℝ → ι → ℝ) (hi : IsSolution A γ (adaptiveCure ρ i) i) :
    Tendsto i atTop (𝓝 0) ∧ IntegrableOn (fun t => ∑ v, i t v) (Ici 0)

end WantedExt.Biology.Epidemiology.AdaptiveCureSISWanted
