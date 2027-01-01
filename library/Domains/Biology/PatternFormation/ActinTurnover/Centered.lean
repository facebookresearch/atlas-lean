/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.ActinTurnover.Convergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import MathlibExt.Probability.ClassicalLimitTheorems
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The finite-population limit of one centered position

There are `m + 1` particles. Label zero is the distinguished particle. Its signed distances
to the other `m` particles determine its position relative to the center of mass.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology

namespace Domains.Biology.PatternFormation.ActinTurnover

noncomputable section

variable {m : ℕ}

/-- Subtract the population mean from the first position and divide by `√N`, where `N = m+1`. -/
def centered (x : Fin (m + 1) → ℝ) : ℝ :=
  (x 0 - (∑ i, x i) / (m + 1 : ℝ)) / Real.sqrt (m + 1 : ℕ)

/-- Signed differences of the first particle from all others, in the centered coordinates.
The mean cancels in each difference, leaving just the factor `1/√N`. -/
def distances (x : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m => (x 0 - x j.succ) / Real.sqrt (m + 1 : ℕ)

/-- Summing the distances and dividing by the population size recovers the first
centered position. The missing distance to the first particle itself is zero. -/
theorem centered_eq (x : Fin (m + 1) → ℝ) :
    centered x = (∑ j, distances x j) / (m + 1 : ℝ) := by
  unfold centered distances
  simp only [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [Fin.sum_univ_succ, div_right_comm _ (Real.sqrt _)]
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  congr 1
  field_simp
  ring

/-- Frequencies on the positions giving the Fourier pairing with the distances. -/
def weights (u : EuclideanSpace ℝ (Fin m)) : Fin (m + 1) → ℝ :=
  Fin.cases (∑ i, u i) (fun i => -u i)

/-- Distance frequencies give a zero-sum contrast. -/
theorem sum_weights (u : EuclideanSpace ℝ (Fin m)) : ∑ i, weights u i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [weights, sum_neg_distrib]

/-- Taking the scaled contrast with distance frequencies is the Euclidean inner product
with the distance vector. -/
theorem contrast_weights (x : Fin (m + 1) → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    contrast univ (weights u) id x = inner ℝ (distances x) u := by
  rw [contrast, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [weights, Fin.cases_zero, Fin.cases_succ, id_eq, distances, PiLp.toLp_apply,
    Real.inner_apply, div_mul_eq_mul_div, ← sum_div, neg_mul, sum_neg_distrib, sum_mul,
    ← sub_eq_add_neg, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The vector of signed, rescaled distances depends continuously on the positions. -/
theorem continuous_distances : Continuous (distances (m := m)) := by
  unfold distances
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- The characteristic function of the distance law is an expected phase. -/
theorem charFun_distances (q : ProbabilityMeasure (Fin (m + 1) → ℝ))
    (u : EuclideanSpace ℝ (Fin m)) :
    charFun (q.map distances : Measure _) u = transform q univ (weights u) id := by
  rw [ProbabilityMeasure.toMeasure_map, charFun_apply,
    integral_map continuous_distances.aemeasurable (by fun_prop)]
  simp only [transform, phase, contrast_weights]

/-- The limiting characteristic function of all `m` distances, calculated by mergers. -/
def jointTransform (η : ProbabilityMeasure ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℂ :=
  mergedTransform (m + 1) η univ (weights u)

variable (hN : 2 ≤ m + 1) (η : ProbabilityMeasure ℝ)

/-- From any initial law the distance characteristic functions converge uniformly in
frequency. Neither symmetry of the offset nor exchangeability of the initial law is needed. -/
theorem distance_transform_limit (q : ProbabilityMeasure (Fin (m + 1) → ℝ)) :
    TendstoUniformly (fun t => charFun ((law hN η q t).map distances : Measure _))
      (jointTransform (m := m) η) atTop := by
  simp_rw [funext (charFun_distances _)]
  exact tendstoUniformly_transform η hN q (Set.injOn_id _) (weights (m := m)) sum_weights

/-- A common weak limit for the joint distance law exists for every offset law and `N ≥ 2`.
Its characteristic function is the merger transform. -/
theorem exists_joint_limit :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      charFun (μ : Measure (EuclideanSpace ℝ (Fin m))) = jointTransform η ∧
      ∀ q, Tendsto (fun t => (law hN η q t).map distances) atTop (𝓝 μ) := by
  let q : ProbabilityMeasure (Fin (m + 1) → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  have h := distance_transform_limit hN η q
  have hc : Continuous (jointTransform (m := m) η) :=
    h.continuous (Eventually.of_forall fun _ => continuous_charFun).frequently
  obtain ⟨μ, hμ, _⟩ := CDIS.exists_tendsto_of_tendsto_charFun
    (μ := fun t => (law hN η q t).map distances) hc.continuousAt h.tendsto_at
  refine ⟨μ, hμ, fun p => ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => ?_⟩
  rw [hμ]
  exact (distance_transform_limit hN η p).tendsto_at u

/-- Restricting to the first `k ≤ m` distances also gives weak convergence, with the
corresponding marginal of the joint limit. -/
theorem first_distances_limit {k : ℕ} (hk : k ≤ m)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
    (q : ProbabilityMeasure (Fin (m + 1) → ℝ))
    (h : Tendsto (fun t => (law hN η q t).map distances) atTop (𝓝 μ)) :
    let f := fun d : EuclideanSpace ℝ (Fin m) => fun i : Fin k => d (Fin.castLE hk i)
    Tendsto (fun t => ((law hN η q t).map distances).map f) atTop (𝓝 (μ.map f)) := by
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (by fun_prop)

/-- **Finite-population law of one centered particle.** With `N = m+1 ≥ 2` particles, replace
one position at each step by a uniformly chosen different particle's position plus a fresh
independent symmetric, centered offset with finite positive variance. The ordered distinct
pair is uniform independently of the past. For every initial distribution, both the full
vector of signed distances from the first particle and its position relative to the mean,
all divided by `√N`, converge in law. The latter limit has characteristic function at `s`
equal to the former's at the constant vector `s/N`.

The offset assumptions match the model. The proof of convergence and the diagonal identity
does not use them: both hold for any offset law.

Source: Cecilia González-Tokman and Dietmar B. Oelz, "Asymptotic limits of transient patterns in a
continuous-space interacting particle system", Proceedings of the Royal Society A: Mathematical,
Physical and Engineering Sciences 480 (2024), 20230754, <https://doi.org/10.1098/rspa.2023.0754>;
numbering as in arXiv:2409.19175: Sections 1–2 (process and renormalized process), Corollary 5.2
(not read; unverified). -/
theorem finite_centered_law (_hη : IsOffset η) :
    ∃ (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) (ν : ProbabilityMeasure ℝ),
      (∀ q, Tendsto (fun t => (law hN η q t).map distances) atTop (𝓝 μ) ∧
        Tendsto (fun t => (law hN η q t).map centered) atTop (𝓝 ν)) ∧
      ∀ s : ℝ, charFun (ν : Measure ℝ) s = charFun (μ : Measure _)
        (WithLp.toLp 2 fun _ : Fin m => s / (m + 1 : ℝ)) := by
  obtain ⟨μ, _, hμ⟩ := exists_joint_limit hN η
  let f := fun d : EuclideanSpace ℝ (Fin m) => (∑ i, d i) / (m + 1 : ℝ)
  have hc : Continuous f := by unfold f; fun_prop
  refine ⟨μ, μ.map f, fun q => ⟨hμ q, ?_⟩, fun s => ?_⟩
  · have he (p : ProbabilityMeasure (Fin (m + 1) → ℝ)) :
        p.map centered = (p.map distances).map f := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hc.measurable
        continuous_distances.measurable]
      rw [show centered = f ∘ distances from funext centered_eq]
    simp_rw [he]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hμ q) hc
  · rw [ProbabilityMeasure.toMeasure_map, charFun_apply_real,
      integral_map hc.aemeasurable (by fun_prop), charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun d => ?_)
    have hd : inner ℝ d (WithLp.toLp 2 fun _ : Fin m => s / (m + 1 : ℝ)) = s * f d := by
      simp only [PiLp.inner_apply, Real.inner_apply, ← sum_mul, f]
      ring
    simp only [hd, Complex.ofReal_mul]

end

end Domains.Biology.PatternFormation.ActinTurnover
