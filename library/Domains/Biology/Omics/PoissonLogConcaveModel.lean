/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.PoissonLogConcave
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Poisson log-concave read counts and quadrature estimation

`WantedExt.Biology.PoissonLogConcaveWanted.concaveSequences`,
`WantedExt.Biology.PoissonLogConcaveWanted.IsMaximumLikelihoodEstimate`,
`WantedExt.Biology.PoissonLogConcaveWanted.IsConcaveProjection`, and
`WantedExt.Biology.PoissonLogConcaveWanted.IsAcceleratedProximalAscent`
express the grid constraint, likelihood maximization, Euclidean projection, and updates.

## Main results

`WantedExt.Biology.PoissonLogConcaveWanted.poisson_log_concave_model` assembles the
compound law, normalization, grid concavity, likelihood and derivative identities,
and the existence of a projection with feasible accelerated updates.

Source: T. B. Hashimoto, M. D. Edwards and D. K. Gifford,
"Universal count correction for high-throughput sequencing", PLoS Computational Biology
10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed"
and Methods "Poisson log-concave distributions",
https://doi.org/10.1371/journal.pcbi.1003494, PMCID PMC3945112.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonLogConcaveWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.PoissonLogConcave
open scoped ENNReal

/-- The concave sequences on a grid of `Q + 1` equally spaced points: the sequences
`ψ : Fin (Q + 1) → ℝ` whose increments `ψ (q + 1) - ψ q` are nonincreasing in `q`. -/
def concaveSequences (Q : ℕ) : Set (Fin (Q + 1) → ℝ) :=
  {ψ | Antitone fun q : Fin Q => ψ q.succ - ψ q.castSucc}

/-- `ψ` is a maximum-likelihood estimate over the concave grid log-densities: a concave sequence
that maximizes the quadrature log-likelihood `gridLogLikelihood η n` of the count histogram `n`
on the grid `η` over `concaveSequences Q`. -/
def IsMaximumLikelihoodEstimate {Q : ℕ} (η : Fin (Q + 1) → ℝ)
    (n : ℕ →₀ ℕ) (ψ : Fin (Q + 1) → ℝ) : Prop :=
  ψ ∈ concaveSequences Q ∧ IsMaxOn (gridLogLikelihood η n) (concaveSequences Q) ψ

/-- Euclidean projection onto concave sequences, expressed as concave regression. -/
def IsConcaveProjection (Q : ℕ)
    (project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ)) : Prop :=
  ∀ v, project v ∈ concaveSequences Q ∧
    IsMinOn (fun u => ∑ q, (u q - v q) ^ 2) (concaveSequences Q) (project v)

/-- Accelerated proximal gradient ascent with input step sizes and momentum coefficients:
`u 0 = y 0 = ψ₀`; `u (k + 1) = project (y k + step k • g)`, where `g q` is the derivative of
`gridLogLikelihood η n` in coordinate `q` at `y k`; and
`y (k + 1) = u (k + 1) + momentum k • (u (k + 1) - u k)`. `u` records the projected iterates and
`y` the extrapolated points; the predicate records the update and its projection step, with no
schedule or convergence guarantee. -/
def IsAcceleratedProximalAscent {Q : ℕ} (η : Fin (Q + 1) → ℝ) (n : ℕ →₀ ℕ)
    (project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ))
    (step momentum : ℕ → ℝ) (ψ₀ : Fin (Q + 1) → ℝ)
    (u y : ℕ → Fin (Q + 1) → ℝ) : Prop :=
  u 0 = ψ₀ ∧ y 0 = ψ₀ ∧ ∀ k : ℕ,
    u (k + 1) = project (fun q => y k q + step k *
      deriv (fun t => gridLogLikelihood η n (Function.update (y k) q t)) (y k q)) ∧
    y (k + 1) = fun q => u (k + 1) q + momentum k * (u (k + 1) q - u k q)

private theorem compound_singleton (φ : ℝ → ℝ)
    (hφ : Integrable fun r => Real.exp (φ r)) (G : ℕ) (x : Fin G → ℕ) :
    ((Measure.pi fun _ : Fin G => volume.tilted φ).bind
      (fun r => Measure.pi fun i : Fin G => poissonMeasure (Real.exp (r i)).toNNReal))
        {x} = ∏ i, ENNReal.ofReal (marginal φ (x i)) := by
  have := isProbabilityMeasure_tilted hφ
  have hm : Measurable fun r : ℝ => poissonMeasure (Real.exp r).toNNReal :=
    measurable_poissonMeasure.comp Real.measurable_exp.real_toNNReal
  have hf (i : Fin G) : Measurable fun r : ℝ =>
      poissonMeasure (Real.exp r).toNNReal {x i} :=
    (Measure.measurable_coe (measurableSet_singleton _)).comp hm
  have hpi : Measurable fun r : Fin G → ℝ =>
      Measure.pi fun i : Fin G => poissonMeasure (Real.exp (r i)).toNNReal :=
    measurable_pi_poissonMeasure.comp (Measurable.of_eval fun i =>
      (Real.measurable_exp.comp (measurable_pi_apply i)).real_toNNReal)
  rw [Measure.bind_apply (measurableSet_singleton _) hpi.aemeasurable]
  simp_rw [Measure.pi_singleton]
  have hind : iIndepFun
      (fun i : Fin G => fun r : Fin G → ℝ => poissonMeasure (Real.exp (r i)).toNNReal {x i})
      (Measure.pi fun _ : Fin G => volume.tilted φ) :=
    iIndepFun_pi (μ := fun _ : Fin G => volume.tilted φ)
      (X := fun i r => poissonMeasure (Real.exp r).toNNReal {x i})
      (fun i => (hf i).aemeasurable)
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i : Fin G => fun r : Fin G → ℝ => poissonMeasure (Real.exp (r i)).toNNReal {x i})
    hind (fun i => (hf i).comp (measurable_pi_apply i))
  rw [hprod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [(measurePreserving_eval (fun _ : Fin G => volume.tilted φ) i).lintegral_comp (hf i)]
  rw [← Measure.bind_apply (measurableSet_singleton _) hm.aemeasurable]
  exact bind_poissonMeasure_singleton φ (x i)

private theorem exists_projection (Q : ℕ) :
    ∃ project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ),
      IsConcaveProjection Q project := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin (Q + 1))) :=
    {u | u.ofLp ∈ concaveSequences Q}
  have hc : IsClosed K := by
    change IsClosed {u : EuclideanSpace ℝ (Fin (Q + 1)) |
      ∀ p q : Fin Q, p ≤ q →
        u.ofLp q.succ - u.ofLp q.castSucc ≤ u.ofLp p.succ - u.ofLp p.castSucc}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun q =>
      isClosed_iInter fun _ => isClosed_le
        ((PiLp.continuous_apply 2 _ q.succ).sub (PiLp.continuous_apply 2 _ q.castSucc))
        ((PiLp.continuous_apply 2 _ p.succ).sub (PiLp.continuous_apply 2 _ p.castSucc))
  have hn : K.Nonempty := ⟨0, by
    intro p q hpq
    simp⟩
  have hex (v : Fin (Q + 1) → ℝ) : ∃ w ∈ concaveSequences Q,
      IsMinOn (fun u => ∑ q, (u q - v q) ^ 2) (concaveSequences Q) w := by
    obtain ⟨w, hw, he⟩ := hc.exists_infDist_eq_dist hn (WithLp.toLp 2 v)
    refine ⟨w.ofLp, hw, ?_⟩
    intro u hu
    have hd : dist (WithLp.toLp 2 v) w ≤
        dist (WithLp.toLp 2 v) (WithLp.toLp 2 u) := by
      rw [← he]
      exact Metric.infDist_le_dist_of_mem hu
    have hs := (sq_le_sq₀ dist_nonneg dist_nonneg).2 hd
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq] at hs
    change ∑ q, (w.ofLp q - v q) ^ 2 ≤ ∑ q, (u q - v q) ^ 2
    simpa only [WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply, sub_sq_comm] using hs
  choose project hp using hex
  exact ⟨project, hp⟩

private theorem exists_updates {Q : ℕ} (η : Fin (Q + 1) → ℝ) (n : ℕ →₀ ℕ)
    (project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ))
    (hp : IsConcaveProjection Q project) (step momentum : ℕ → ℝ)
    (ψ₀ : Fin (Q + 1) → ℝ) (hψ₀ : ψ₀ ∈ concaveSequences Q) :
    ∃ u y : ℕ → Fin (Q + 1) → ℝ,
      IsAcceleratedProximalAscent η n project step momentum ψ₀ u y ∧
      ∀ k, u k ∈ concaveSequences Q := by
  let state : ℕ → (Fin (Q + 1) → ℝ) × (Fin (Q + 1) → ℝ) :=
    Nat.rec (ψ₀, ψ₀) fun k s =>
      let next := project (fun q => s.2 q + step k *
        deriv (fun t => gridLogLikelihood η n (Function.update s.2 q t)) (s.2 q))
      (next, fun q => next q + momentum k * (next q - s.1 q))
  refine ⟨fun k => (state k).1, fun k => (state k).2, ⟨rfl, rfl, fun k => ⟨rfl, rfl⟩⟩, ?_⟩
  intro k
  cases k with
  | zero => exact hψ₀
  | succ k => exact (hp _).1

/-- **Poisson log-concave read-count model and quadrature estimation.**
The independent latent log-rates have law `Measure.pi (fun _ => volume.tilted φ)`,
whose one-base density is `exp (φ λ) / ∫ t, exp (φ t)`. Given the log-rates, counts
are independent Poisson variables with rates `exp λ`. Their compound marginal is
`marginal φ x`, the ratio of Lebesgue integrals
`(∫ λ, exp (x * λ - exp λ) / x! * exp (φ λ)) / ∫ λ, exp (φ λ)`.
Integrability of `exp ∘ φ` supplies the normalizable density assumed by the source.

The `Q + 1` points form a nonempty equally spaced grid with any real step `h` (no `h > 0`
assumption is needed for the concavity and quadrature properties). The finite
histogram `n` includes zero-read bases. Replacing integrals by unweighted sums gives
`gridMarginal` and `gridLogLikelihood`; the estimate maximizes the latter over
`concaveSequences Q`. Samples of a concave `φ` satisfy this constraint.
For every grid log-density `ψ`, the coordinate derivative is posterior expected
occupancy minus prior predicted occupancy, with Poisson weights
`exp (x * η q - exp (η q)) / x!`.

Concave regression supplies the Euclidean projection used in accelerated proximal
ascent. Positive step sizes and nonnegative momentum below one are input parameters;
the statement specifies feasible updates, without an optimality or convergence claim
for the iterates. An estimate is characterized by `IsMaximumLikelihoodEstimate`.

Source: T. B. Hashimoto, M. D. Edwards and D. K. Gifford,
"Universal count correction for high-throughput sequencing", PLoS Computational Biology
10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed"
and Methods "Poisson log-concave distributions",
https://doi.org/10.1371/journal.pcbi.1003494, PMCID PMC3945112. -/
public theorem poisson_log_concave_model (φ : ℝ → ℝ)
    (hconcave : ConcaveOn ℝ Set.univ φ)
    (hintegrable : Integrable fun r => Real.exp (φ r))
    (Q : ℕ) (η : Fin (Q + 1) → ℝ) (a h : ℝ)
    (hgrid : ∀ q, η q = a + (q : ℕ) * h) (n : ℕ →₀ ℕ) :
    IsProbabilityMeasure (volume.tilted φ) ∧
    (∀ G : ℕ, iIndepFun (fun i : Fin G => fun r : Fin G → ℝ => r i)
      (Measure.pi fun _ : Fin G => volume.tilted φ)) ∧
    (∀ G : ℕ, ∀ x : Fin G → ℕ,
      ((Measure.pi fun _ : Fin G => volume.tilted φ).bind
        (fun r => Measure.pi fun i : Fin G => poissonMeasure (Real.exp (r i)).toNNReal))
          {x} = ∏ i, ENNReal.ofReal (marginal φ (x i))) ∧
    HasSum (marginal φ) 1 ∧
    (fun q => φ (η q)) ∈ concaveSequences Q ∧
    (∀ ψ : Fin (Q + 1) → ℝ, HasSum (gridMarginal η ψ) 1 ∧
      gridLogLikelihood η n ψ =
        ∑ x ∈ n.support, (n x : ℝ) * Real.log (gridMarginal η ψ x)) ∧
    (∀ ψ : Fin (Q + 1) → ℝ, IsMaximumLikelihoodEstimate η n ψ ↔
      ψ ∈ concaveSequences Q ∧ ∀ χ ∈ concaveSequences Q,
        (∑ x ∈ n.support, (n x : ℝ) * Real.log (gridMarginal η χ x)) ≤
          ∑ x ∈ n.support, (n x : ℝ) * Real.log (gridMarginal η ψ x)) ∧
    (∀ ψ : Fin (Q + 1) → ℝ, ∀ q : Fin (Q + 1),
      HasDerivAt (fun t => gridLogLikelihood η n (Function.update ψ q t))
        ((∑ x ∈ n.support, (n x : ℝ) *
          (Real.exp (x * η q - Real.exp (η q)) / x.factorial * Real.exp (ψ q) /
            ∑ q', Real.exp (x * η q' - Real.exp (η q')) / x.factorial * Real.exp (ψ q'))) -
          (∑ x ∈ n.support, (n x : ℝ)) *
            (Real.exp (ψ q) / ∑ q', Real.exp (ψ q'))) (ψ q)) ∧
    (∃ project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ),
      IsConcaveProjection Q project ∧
      ∀ (step momentum : ℕ → ℝ), (∀ k, 0 < step k) →
        (∀ k, 0 ≤ momentum k ∧ momentum k < 1) →
        ∀ ψ₀ ∈ concaveSequences Q, ∃ u y : ℕ → Fin (Q + 1) → ℝ,
          IsAcceleratedProximalAscent η n project step momentum ψ₀ u y ∧
          ∀ k, u k ∈ concaveSequences Q)
    := by
  have := isProbabilityMeasure_tilted hintegrable
  refine ⟨inferInstance, ?_, compound_singleton φ hintegrable,
    hasSum_marginal hintegrable, ?_, ?_, ?_, ?_, ?_⟩
  · intro G
    exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · exact antitone_grid_sub_of_concaveOn hconcave hgrid
  · intro ψ
    exact ⟨hasSum_gridMarginal η ψ, gridLogLikelihood_eq_sum_log η n ψ⟩
  · intro ψ
    simp only [IsMaximumLikelihoodEstimate, isMaxOn_iff,
      gridLogLikelihood_eq_sum_log η n]
  · exact hasDerivAt_gridLogLikelihood_update η n
  · obtain ⟨project, hp⟩ := exists_projection Q
    refine ⟨project, hp, ?_⟩
    intro step momentum hstep hmomentum ψ₀ hψ₀
    exact exists_updates η n project hp step momentum ψ₀ hψ₀

end WantedExt.Biology.PoissonLogConcaveWanted
