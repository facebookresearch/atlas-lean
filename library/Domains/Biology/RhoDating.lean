/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Statistics.EstimationRisk
import MathlibExt.Probability.Distributions.PoissonKernel


/-!
# Rho statistic dating of a lineage and its two-region refinement

The rho statistic averages root-to-tip mutation counts over the samples of a lineage, and
dividing by the mutation rate estimates the lineage age (TMRCA). Typing a second region in
some samples gives a second estimate; pooling both regions' counts gives a combined estimate
that is unbiased and has strictly smaller variance than the first-region estimate when at most
two samples are typed and the age is positive, and the smallest variance among convex
combinations when the phylogeny is star-like.

## Main results

* `WantedExt.Biology.RhoDatingWanted.weightedMutations`: total root-to-tip mutation count.
* `WantedExt.Biology.RhoDatingWanted.rho`: average mutations from the root to the samples.
* `WantedExt.Biology.RhoDatingWanted.estimatedRhoVariance`: observed variance statistic for rho.
* `WantedExt.Biology.RhoDatingWanted.regionTime`: lineage-age estimate at a mutation rate.
* `WantedExt.Biology.RhoDatingWanted.pooledTime`: combined estimate from two regions.
* `WantedExt.Biology.RhoDatingWanted.rho_dating_two_region_refinement`: unbiasedness of the
  three estimates, the convex-combination identity, strict variance improvement, and
  star-phylogeny optimality.

Source: D. M. Behar et al., "Counting the founders: the matrilineal genetic ancestry of the
Jewish Diaspora", PLoS ONE 3 (2008), e2062, Materials and Methods, coalescence estimates
and Theorem 1, https://doi.org/10.1371/journal.pone.0002062.
-/

@[expose] public section

namespace WantedExt.Biology.RhoDatingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.EstimationRisk
open scoped BigOperators NNReal

/-- Total root-to-tip mutation count, with each link counted once per descendant sample. -/
noncomputable def weightedMutations {k : ℕ} (w l : Fin k → ℕ) : ℝ :=
  ∑ i, (w i : ℝ) * (l i : ℝ)

/-- Average number of mutations from the root to the `n` samples. -/
noncomputable def rho {k : ℕ} (n : ℕ) (w l : Fin k → ℕ) : ℝ :=
  weightedMutations w l / (n : ℝ)

/-- Estimated variance of rho from observed link counts, `(∑ i, w i ^ 2 * l i) / n ^ 2`, with
`w i` the descendant-sample count and `l i` the mutation count of link `i`; this is a statistic,
not a variance operator on random variables. -/
noncomputable def estimatedRhoVariance {k : ℕ} (n : ℕ) (w l : Fin k → ℕ) : ℝ :=
  (∑ i, (w i : ℝ) ^ 2 * (l i : ℝ)) / (n : ℝ) ^ 2

/-- Region-specific lineage-age estimate at mutation rate `u` per year: rho divided by the rate,
`rho n w l / u`. -/
noncomputable def regionTime {k : ℕ} (n : ℕ) (u : ℝ≥0) (w l : Fin k → ℕ) : ℝ :=
  rho n w l / (u : ℝ)

/-- Combined lineage-age estimate from two regions typed in `n` and `m` samples at mutation rates
`u` and `v`: `(∑ i, w i * l i + ∑ i, z i * r i) / (n * u + m * v)`, the summed weighted mutation
counts of both regions divided by `n * u + m * v`. -/
noncomputable def pooledTime {k : ℕ} (n m : ℕ) (u v : ℝ≥0)
    (w z l r : Fin k → ℕ) : ℝ :=
  (weightedMutations w l + weightedMutations z r) /
    ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))

/-- A Poisson-process observation has the Poisson law at rate times duration. -/
private theorem hasLaw_poissonObs {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℝ≥0 → Ω → ℕ) (r s : ℝ≥0)
    (hN : IsPoissonProcess N r μ) (hX : X =ᵐ[μ] N s) :
    HasLaw X (poissonMeasure (r * s)) μ := by
  have hsub := hN.hasLaw_sub (s := 0) (t := s) zero_le
  rw [tsub_zero] at hsub
  have hEq : (fun ω => N s ω - N 0 ω) =ᵐ[μ] N s := by
    filter_upwards [hN.ae_zero] with ω hω
    simp [hω]
  exact HasLaw.congr hsub (hX.trans hEq.symm)

/-- A scaled Poisson count is integrable. -/
private theorem integrable_scaledCount {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) (ρ : ℝ≥0) (hX : HasLaw X (poissonMeasure ρ) μ) :
    Integrable (fun ω => c * (X ω : ℝ)) μ := by
  have hcomp : Integrable ((fun n : ℕ => (n : ℝ)) ∘ X) μ :=
    hX.integrable_comp (integrable_natCast_poissonMeasure ρ)
  exact hcomp.const_mul c

/-- Expectation of a scaled Poisson count. -/
private theorem integral_scaledCount {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) (ρ : ℝ≥0) (hX : HasLaw X (poissonMeasure ρ) μ) :
    (∫ ω, c * (X ω : ℝ) ∂μ) = c * (ρ : ℝ) := by
  have hcast : (∫ ω, (X ω : ℝ) ∂μ) = (ρ : ℝ) := by
    have h := hX.integral_comp (f := fun n : ℕ => (n : ℝ))
      (measurable_of_countable _).aestronglyMeasurable
    rw [integral_natCast_poissonMeasure] at h
    exact h
  rw [integral_const_mul, hcast]

/-- A scaled Poisson count has a finite second moment. -/
private theorem memLp_scaledCount {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) (ρ : ℝ≥0) (hX : HasLaw X (poissonMeasure ρ) μ) :
    MemLp (fun ω => c * (X ω : ℝ)) 2 μ := by
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure ρ) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_natCast_sq_poissonMeasure ρ)
  have hcomp : MemLp ((fun n : ℕ => (n : ℝ)) ∘ X) 2 μ := hX.memLp_comp hmem
  exact hcomp.const_mul c

/-- Variance of a scaled Poisson count. -/
private theorem variance_scaledCount {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) (ρ : ℝ≥0) (hX : HasLaw X (poissonMeasure ρ) μ) :
    variance (fun ω => c * (X ω : ℝ)) μ = c ^ 2 * (ρ : ℝ) := by
  rw [variance_const_mul]
  change c ^ 2 * variance ((fun n : ℕ => (n : ℝ)) ∘ X) μ = _
  rw [← variance_map (measurable_of_countable _).aemeasurable hX.aemeasurable,
    hX.map_eq, variance_natCast_poissonMeasure]

/-- Integrability and expectation of a weighted sum of Poisson counts. -/
private theorem est_integral {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (c : ι → ℝ) (Y : ι → Ω → ℕ) (ρ : ι → ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hY : ∀ i, HasLaw (Y i) (poissonMeasure (ρ i)) μ) :
    Integrable (fun ω => ∑ i, c i * (Y i ω : ℝ)) μ ∧
    (∫ ω, ∑ i, c i * (Y i ω : ℝ) ∂μ) = ∑ i, c i * (ρ i : ℝ) := by
  have hInt : ∀ i, Integrable (fun ω => c i * (Y i ω : ℝ)) μ :=
    fun i => integrable_scaledCount (Y i) μ (c i) (ρ i) (hY i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hInt i), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => hInt i)]
  exact Finset.sum_congr rfl
    (fun i _ => integral_scaledCount (Y i) μ (c i) (ρ i) (hY i))

/-- Second moment and variance of a weighted sum of independent Poisson counts. -/
private theorem est_variance {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (c : ι → ℝ) (Y : ι → Ω → ℕ) (ρ : ι → ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hind : iIndepFun Y μ) (hY : ∀ i, HasLaw (Y i) (poissonMeasure (ρ i)) μ) :
    MemLp (fun ω => ∑ i, c i * (Y i ω : ℝ)) 2 μ ∧
    variance (fun ω => ∑ i, c i * (Y i ω : ℝ)) μ = ∑ i, c i ^ 2 * (ρ i : ℝ) := by
  have hMem : ∀ i, MemLp (fun ω => c i * (Y i ω : ℝ)) 2 μ :=
    fun i => memLp_scaledCount (Y i) μ (c i) (ρ i) (hY i)
  have hVar : ∀ i, variance (fun ω => c i * (Y i ω : ℝ)) μ = c i ^ 2 * (ρ i : ℝ) :=
    fun i => variance_scaledCount (Y i) μ (c i) (ρ i) (hY i)
  have hmeas : ∀ (d : ℝ), Measurable (fun n : ℕ => d * (n : ℝ)) :=
    fun d => (measurable_of_countable _).const_mul d
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => hMem i), ?_⟩
  have hind' : Set.Pairwise (↑(Finset.univ : Finset ι))
      (fun i j => (fun ω => c i * (Y i ω : ℝ)) ⟂ᵢ[μ]
        (fun ω => c j * (Y j ω : ℝ))) := by
    intro i _ j _ hij
    exact (hind.indepFun hij).comp (hmeas (c i)) (hmeas (c j))
  have hsum := IndepFun.variance_sum (fun i _ => hMem i) hind'
  have heq : (∑ i, fun ω => c i * (Y i ω : ℝ))
      = (fun ω => ∑ i, c i * (Y i ω : ℝ)) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [heq] at hsum
  simpa only [hVar] using hsum

/-- A root-to-tip path sum, cast to the reals. -/
private theorem path_sum_real {k n : ℕ} (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0)
    (a : Fin n) (h : (∑ i, if a ∈ D i then d i else 0) = 1) :
    (∑ i, (if a ∈ D i then (d i : ℝ) else 0)) = 1 := by
  have hcast := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  push_cast at hcast
  simpa [apply_ite] using hcast

/-- Typed-descendant counts weighted by link durations sum to the typed count. -/
private theorem sum_inter_card_mul {k n : ℕ} (D : Fin k → Finset (Fin n))
    (d : Fin k → ℝ≥0) (typed : Finset (Fin n)) (m : ℕ) (hm : typed.card = m)
    (hPaths : ∀ a : Fin n, (∑ i, if a ∈ D i then d i else 0) = 1) :
    (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) * (d i : ℝ)) = (m : ℝ) := by
  have h1 : ∀ i : Fin k, (∑ a ∈ typed, (if a ∈ D i then (d i : ℝ) else 0))
      = ((((D i ∩ typed).card : ℕ)) : ℝ) * (d i : ℝ) := by
    intro i
    have hfilter : typed.filter (fun a => a ∈ D i) = D i ∩ typed := by
      ext a
      simp [Finset.mem_inter, and_comm]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
  calc (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) * (d i : ℝ))
      = ∑ i, ∑ a ∈ typed, (if a ∈ D i then (d i : ℝ) else 0) :=
        Finset.sum_congr rfl (fun i _ => (h1 i).symm)
    _ = ∑ a ∈ typed, ∑ i, (if a ∈ D i then (d i : ℝ) else 0) := Finset.sum_comm
    _ = ∑ _a ∈ typed, (1 : ℝ) :=
        Finset.sum_congr rfl (fun a _ => path_sum_real D d a (hPaths a))
    _ = (m : ℝ) := by rw [Finset.sum_const, hm, nsmul_eq_mul, mul_one]

/-- If every root-to-tip path has unit duration, weighting descendant counts by the
nonnegative link durations gives the sample count. -/
private theorem sum_card_mul {k n : ℕ} (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0)
    (hPaths : ∀ a : Fin n, (∑ i, if a ∈ D i then d i else 0) = 1) :
    (∑ i, ((D i).card : ℝ) * (d i : ℝ)) = (n : ℝ) := by
  simpa using sum_inter_card_mul D d Finset.univ n (by simp) hPaths

/-- For any sample count, nonnegative rate and real multiplier, distribute the scaled
region estimate over its links. -/
private theorem mul_regionTime_eq_sum {k : ℕ} (a : ℝ) (N : ℕ) (rate : ℝ≥0)
    (w l : Fin k → ℕ) :
    a * regionTime N rate w l =
      ∑ i, (a * (w i : ℝ) / ((N : ℝ) * (rate : ℝ))) * (l i : ℝ) := by
  rw [regionTime, rho, weightedMutations, div_div, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For any sample count and nonnegative rate, the region estimate is a weighted sum of
its link counts. -/
private theorem region_form {k : ℕ} (N : ℕ) (rate : ℝ≥0) (w l : Fin k → ℕ) :
    regionTime N rate w l = ∑ i, ((w i : ℝ) / ((N : ℝ) * (rate : ℝ))) * (l i : ℝ) := by
  simpa only [one_mul] using mul_regionTime_eq_sum 1 N rate w l

/-- Factor the common nonnegative rate and age out of a real-weighted sum of link means
with nonnegative relative durations. -/
private theorem weighted_link_mean {k : ℕ} (c : Fin k → ℝ) (d : Fin k → ℝ≥0)
    (rate t : ℝ≥0) :
    (∑ i, c i * ((rate * (t * d i) : ℝ≥0) : ℝ)) =
      (rate : ℝ) * (t : ℝ) * ∑ i, c i * (d i : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- For nonnegative rate, age and relative durations, factor a real multiplier and divisor
out of the squared weights in a sum of link means. -/
private theorem scaled_sq_link_mean {k : ℕ} (w : Fin k → ℕ) (d : Fin k → ℝ≥0)
    (rate t : ℝ≥0) (a z : ℝ) :
    (∑ i, (a * (w i : ℝ) / z) ^ 2 * ((rate * (t * d i) : ℝ≥0) : ℝ)) =
      a ^ 2 * ((rate : ℝ) * (t : ℝ) * (∑ i, (w i : ℝ) ^ 2 * (d i : ℝ)) / z ^ 2) := by
  rw [weighted_link_mean, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A region estimator is unbiased for the lineage age. -/
private theorem region_unbiased {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (w : Fin k → ℕ) (N : ℕ) (rate : ℝ≥0) (b : Bool)
    (d : Fin k → ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin k × Bool) → Ω → ℕ)
    (hN : 0 < N) (hrate : 0 < rate)
    (hpath : (∑ i, ((w i : ℝ)) * (d i : ℝ)) = (N : ℝ))
    (hLaw : ∀ (t : ℝ≥0) (i : Fin k),
      HasLaw (X (i, b)) (poissonMeasure (rate * (t * d i))) (P t : Measure Ω)) :
    IsUnbiased (fun ω => regionTime N rate w (fun i => X (i, b) ω)) P
      (fun t => (t : ℝ)) := by
  have hNr : (N : ℝ) * (rate : ℝ) ≠ 0 := by positivity
  intro t
  simp_rw [region_form]
  obtain ⟨hInt, hMean⟩ := est_integral (fun i => (w i : ℝ) / ((N : ℝ) * (rate : ℝ)))
    (fun i => X (i, b)) _ _ (hLaw t)
  refine ⟨hInt, ?_⟩
  rw [hMean, weighted_link_mean]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hpath]
  rw [← mul_div_assoc, div_eq_iff hNr]
  ring

/-- Variance of a region estimator, as an explicit sum. -/
private theorem region_variance {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (w : Fin k → ℕ) (N : ℕ) (rate : ℝ≥0) (b : Bool)
    (d : Fin k → ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin k × Bool) → Ω → ℕ)
    (hLaw : ∀ (t : ℝ≥0) (i : Fin k),
      HasLaw (X (i, b)) (poissonMeasure (rate * (t * d i))) (P t : Measure Ω))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) (t : ℝ≥0) :
    variance (fun ω => regionTime N rate w (fun i => X (i, b) ω)) (P t : Measure Ω)
      = ∑ i, (((w i : ℝ) / ((N : ℝ) * (rate : ℝ))) ^ 2
        * ((rate * (t * d i) : ℝ≥0) : ℝ)) := by
  have hpre : iIndepFun (fun i => X (i, b)) (P t : Measure Ω) :=
    iIndepFun.precomp (g := fun i : Fin k => (i, b))
      (fun _ _ h => congrArg Prod.fst h) (hIndep t)
  simp_rw [region_form]
  exact (est_variance _ (fun i => X (i, b)) _ _ hpre (fun i => hLaw t i)).2

/-- Variance of a region estimator, factored through the path-weighted square sum. -/
private theorem region_variance_factored {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (w : Fin k → ℕ) (N : ℕ) (rate : ℝ≥0) (b : Bool)
    (d : Fin k → ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin k × Bool) → Ω → ℕ)
    (hLaw : ∀ (t : ℝ≥0) (i : Fin k),
      HasLaw (X (i, b)) (poissonMeasure (rate * (t * d i))) (P t : Measure Ω))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) (t : ℝ≥0) :
    variance (fun ω => regionTime N rate w (fun i => X (i, b) ω)) (P t : Measure Ω)
      = ((rate : ℝ) * (t : ℝ) * (∑ i, ((w i : ℝ)) ^ 2 * (d i : ℝ)))
        / (((N : ℝ) * (rate : ℝ)) ^ 2) := by
  rw [region_variance w N rate b d P X hLaw hIndep t]
  simpa only [one_mul, one_pow] using
    scaled_sq_link_mean w d rate t 1 ((N : ℝ) * (rate : ℝ))

/-- Variance of a scaled-down estimator. -/
private theorem variance_div_const {Ω : Type*} [MeasurableSpace Ω]
    (S : Ω → ℝ) (μ : Measure Ω) (D : ℝ) :
    variance (fun ω => S ω / D) μ = variance S μ / D ^ 2 := by
  simp only [div_eq_mul_inv, variance_mul_const, inv_pow]

/-- The two-region observation family over a sum index type is independent. -/
private theorem sum_indep {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (X : (Fin k × Bool) → Ω → ℕ) (μ : Measure Ω) (hind : iIndepFun X μ) :
    iIndepFun (fun s : Fin k ⊕ Fin k =>
      X (Sum.elim (fun i : Fin k => (i, false)) (fun i : Fin k => (i, true)) s))
      μ := by
  have ginj : Function.Injective
      (Sum.elim (fun i : Fin k => (i, false)) (fun i : Fin k => (i, true))) := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => simpa using h
      | inr b => simp at h
    | inr a =>
      cases b with
      | inl b => simp at h
      | inr b => simpa using h
  exact iIndepFun.precomp ginj hind

/-- Poisson laws of the two-region family over a sum index type. -/
private theorem sum_hasLaw {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (X : (Fin k × Bool) → Ω → ℕ) (μ : Measure Ω) (u v : ℝ≥0) (t : ℝ≥0)
    (d : Fin k → ℝ≥0)
    (hLaw : ∀ (i : Fin k) (b : Bool),
      HasLaw (X (i, b)) (poissonMeasure ((if b then v else u) * (t * d i))) μ) :
    ∀ s : Fin k ⊕ Fin k, HasLaw
      (X (Sum.elim (fun i : Fin k => (i, false)) (fun i : Fin k => (i, true)) s))
      (poissonMeasure (Sum.elim (fun i => u * (t * d i))
        (fun i => v * (t * d i)) s)) μ := by
  intro s
  cases s with
  | inl i => exact hLaw i false
  | inr i => exact hLaw i true

/-- The pooled estimator as a single weighted sum over both regions. -/
private theorem pooled_form {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (D : Fin k → Finset (Fin n)) (typed : Finset (Fin n))
    (m : ℕ) (u v : ℝ≥0) (X : (Fin k × Bool) → Ω → ℕ) (ω : Ω) :
    pooledTime n m u v (fun i => (D i).card) (fun i => (D i ∩ typed).card)
        (fun i => X (i, false) ω) (fun i => X (i, true) ω)
      = (∑ s : Fin k ⊕ Fin k, (Sum.elim (fun i => ((D i).card : ℝ))
            (fun i => ((((D i ∩ typed).card : ℕ)) : ℝ)) s)
          * ((X (Sum.elim (fun i : Fin k => (i, false))
            (fun i : Fin k => (i, true)) s) ω : ℕ) : ℝ))
        / ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) := by
  simp only [pooledTime, weightedMutations]
  congr 1
  rw [Fintype.sum_sum_type]
  congr 1

/-- The pooled estimator is unbiased for the lineage age. -/
private theorem pooled_unbiased {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0) (typed : Finset (Fin n))
    (m : ℕ) (u v : ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin k × Bool) → Ω → ℕ)
    (hm : typed.card = m) (hm0 : 0 < m) (hmn : m < n) (hu : 0 < u) (hv : 0 < v)
    (hPaths : ∀ a : Fin n, (∑ i, if a ∈ D i then d i else 0) = 1)
    (hLaw : ∀ (t : ℝ≥0) (i : Fin k) (b : Bool),
      HasLaw (X (i, b)) (poissonMeasure ((if b then v else u) * (t * d i)))
        (P t : Measure Ω)) :
    IsUnbiased (fun ω => pooledTime n m u v (fun i => (D i).card)
      (fun i => (D i ∩ typed).card) (fun i => X (i, false) ω)
      (fun i => X (i, true) ω)) P (fun t => (t : ℝ)) := by
  have hn0 : 0 < n := lt_trans hm0 hmn
  have hD : (n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ) ≠ 0 := by positivity
  intro t
  rw [funext (pooled_form D typed m u v X)]
  obtain ⟨hInt, hMean⟩ := est_integral
    (Sum.elim (fun i => ((D i).card : ℝ)) (fun i => ((D i ∩ typed).card : ℝ)))
    _ _ _ (sum_hasLaw X (P t : Measure Ω) u v t d (hLaw t))
  refine ⟨hInt.div_const _, ?_⟩
  rw [integral_div, hMean, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [weighted_link_mean, weighted_link_mean, sum_card_mul D d hPaths,
    sum_inter_card_mul D d typed m hm hPaths, div_eq_iff hD]
  ring

/-- Variance of the pooled estimator, as an explicit sum. -/
private theorem pooled_variance {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0) (typed : Finset (Fin n))
    (m : ℕ) (u v : ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin k × Bool) → Ω → ℕ)
    (hLaw : ∀ (t : ℝ≥0) (i : Fin k) (b : Bool),
      HasLaw (X (i, b)) (poissonMeasure ((if b then v else u) * (t * d i)))
        (P t : Measure Ω))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) (t : ℝ≥0) :
    variance (fun ω => pooledTime n m u v (fun i => (D i).card)
      (fun i => (D i ∩ typed).card) (fun i => X (i, false) ω)
      (fun i => X (i, true) ω)) (P t : Measure Ω)
      = (∑ s : Fin k ⊕ Fin k, (Sum.elim (fun i => ((D i).card : ℝ))
          (fun i => ((((D i ∩ typed).card : ℕ)) : ℝ)) s) ^ 2
          * ((Sum.elim (fun i => u * (t * d i)) (fun i => v * (t * d i)) s : ℝ≥0) : ℝ))
        / ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) ^ 2 := by
  rw [funext (pooled_form D typed m u v X), variance_div_const]
  congr 1
  exact (est_variance _ _ _ _ (sum_indep X _ (hIndep t))
    (sum_hasLaw X _ u v t d (hLaw t))).2

/-- Variance of the pooled estimator, factored through the path-weighted square sums. -/
private theorem pooled_variance_factored {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0) (typed : Finset (Fin n))
    (m : ℕ) (u v : ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin k × Bool) → Ω → ℕ)
    (hLaw : ∀ (t : ℝ≥0) (i : Fin k) (b : Bool),
      HasLaw (X (i, b)) (poissonMeasure ((if b then v else u) * (t * d i)))
        (P t : Measure Ω))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) (t : ℝ≥0) :
    variance (fun ω => pooledTime n m u v (fun i => (D i).card)
      (fun i => (D i ∩ typed).card) (fun i => X (i, false) ω)
      (fun i => X (i, true) ω)) (P t : Measure Ω)
      = ((u : ℝ) * (t : ℝ) * (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ))
          + (v : ℝ) * (t : ℝ)
            * (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ)))
        / ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) ^ 2 := by
  rw [pooled_variance D d typed m u v P X hLaw hIndep t]
  congr 1
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (weighted_link_mean (fun i => ((D i).card : ℝ) ^ 2) d u t)
    (weighted_link_mean (fun i => ((D i ∩ typed).card : ℝ) ^ 2) d v t)

/-- A convex combination of the region estimators as a single weighted sum. -/
private theorem combo_form {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (D : Fin k → Finset (Fin n)) (typed : Finset (Fin n))
    (m : ℕ) (u v : ℝ≥0) (X : (Fin k × Bool) → Ω → ℕ) (a : ℝ) (ω : Ω) :
    a * regionTime n u (fun i => (D i).card) (fun i => X (i, false) ω)
      + (1 - a) * regionTime m v (fun i => (D i ∩ typed).card)
        (fun i => X (i, true) ω)
      = ∑ s : Fin k ⊕ Fin k, (Sum.elim
          (fun i => a * ((D i).card : ℝ) / ((n : ℝ) * (u : ℝ)))
          (fun i => (1 - a) * ((((D i ∩ typed).card : ℕ)) : ℝ)
            / ((m : ℝ) * (v : ℝ))) s)
        * ((X (Sum.elim (fun i : Fin k => (i, false))
          (fun i : Fin k => (i, true)) s) ω : ℕ) : ℝ) := by
  rw [mul_regionTime_eq_sum, mul_regionTime_eq_sum, Fintype.sum_sum_type]
  rfl

/-- Variance of a convex combination, factored through the path-weighted square sums. -/
private theorem combo_variance_factored {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0) (typed : Finset (Fin n))
    (m : ℕ) (u v : ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω) (X : (Fin k × Bool) → Ω → ℕ)
    (a : ℝ)
    (hLaw : ∀ (t : ℝ≥0) (i : Fin k) (b : Bool),
      HasLaw (X (i, b)) (poissonMeasure ((if b then v else u) * (t * d i)))
        (P t : Measure Ω))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) (t : ℝ≥0) :
    variance (fun ω => a * regionTime n u (fun i => (D i).card)
      (fun i => X (i, false) ω)
      + (1 - a) * regionTime m v (fun i => (D i ∩ typed).card)
        (fun i => X (i, true) ω)) (P t : Measure Ω)
      = a ^ 2 * ((u : ℝ) * (t : ℝ) * (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ))
          / ((n : ℝ) * (u : ℝ)) ^ 2)
        + (1 - a) ^ 2 * ((v : ℝ) * (t : ℝ)
          * (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
          / ((m : ℝ) * (v : ℝ)) ^ 2) := by
  rw [funext (combo_form D typed m u v X a)]
  have hV := (est_variance (Sum.elim
      (fun i => a * ((D i).card : ℝ) / ((n : ℝ) * (u : ℝ)))
      (fun i => (1 - a) * ((D i ∩ typed).card : ℝ) / ((m : ℝ) * (v : ℝ))))
    _ _ _ (sum_indep X _ (hIndep t)) (sum_hasLaw X _ u v t d (hLaw t))).2
  rw [hV, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (scaled_sq_link_mean (fun i => (D i).card) d u t a ((n : ℝ) * (u : ℝ)))
    (scaled_sq_link_mean (fun i => (D i ∩ typed).card) d v t (1 - a) ((m : ℝ) * (v : ℝ)))

open scoped Classical in
/-- Under a star phylogeny, squared and plain typed-descendant counts agree per link. -/
private theorem star_sq_inter_card {k n : ℕ} (D : Fin k → Finset (Fin n))
    (d : Fin k → ℝ≥0) (typed : Finset (Fin n))
    (hStar : ∀ i, 0 < d i → (D i).card = 1) (i : Fin k) :
    ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ)
      = ((((D i ∩ typed).card : ℕ)) : ℝ) * (d i : ℝ) := by
  by_cases hd : d i = 0
  · simp [hd]
  · have hpos : 0 < d i := lt_of_le_of_ne zero_le (Ne.symm hd)
    have h1 : (D i).card = 1 := hStar i hpos
    have hle : (D i ∩ typed).card ≤ 1 := by
      rw [← h1]
      exact Finset.card_le_card Finset.inter_subset_left
    have h01 : (D i ∩ typed).card = 0 ∨ (D i ∩ typed).card = 1 := by omega
    rcases h01 with h0 | h1'
    · simp [h0]
    · simp [h1']

open scoped Classical in
/-- If every link of positive duration has one descendant, its squared and plain descendant
counts agree after weighting by duration, including on zero-duration links. -/
private theorem star_sq_card {k n : ℕ} (D : Fin k → Finset (Fin n))
    (d : Fin k → ℝ≥0) (hStar : ∀ i, 0 < d i → (D i).card = 1) (i : Fin k) :
    (((D i).card : ℝ)) ^ 2 * (d i : ℝ) = ((D i).card : ℝ) * (d i : ℝ) := by
  simpa using star_sq_inter_card D d Finset.univ hStar i

-- The phylogeny hypotheses are kept for faithfulness to the source model.
set_option linter.unusedVariables false in
/-- **Rho dating and its two-region refinement.** A finite rooted phylogeny is represented
by its nonempty laminar descendant sets `D i`. No link lies above the most recent common
ancestor (`hRoot`). Link durations are `t * d i` at lineage age `t`; every root-to-tip path
has duration `t` (`hPaths`). Zero-duration links are allowed, including unresolved branches.
The second region is typed in exactly the `m` samples in `typed`, where `0 < m < n`.

The fixed observations `X (i, false)` and `X (i, true)` count mutations in the first and
second regions. Under each age law they are mutually independent and are observations of
Poisson processes of positive rates `u` and `v` at the corresponding link durations.
These hypotheses express the Poisson mutation model conditional on the phylogeny, with
contemporaneous samples and independent mutations across links and disjoint regions.

With `nᵢ = |D i|` and `mᵢ = |D i ∩ typed|`, rho is `∑ nᵢ lᵢ / n`, its estimated variance is
`∑ nᵢ² lᵢ / n²`, and the age estimates are `rho / u` and `∑ mᵢ rᵢ / (m v)`.
Both estimates and their pooled estimate are unbiased. The pooled estimate equals the
rate-weighted convex combination and has strictly smaller variance than the first-region
estimate when `m ≤ 2` and `t > 0`. Positive age excludes the degenerate case in which both
variances vanish. When every positive-duration link has one descendant (a star phylogeny),
the pooled estimate minimizes variance among all convex combinations of the two unbiased
region-specific estimates.

Source: D. M. Behar et al., "Counting the founders: the matrilineal genetic ancestry of the
Jewish Diaspora", PLoS ONE 3 (2008), e2062, Materials and Methods, coalescence estimates
and Theorem 1, https://doi.org/10.1371/journal.pone.0002062. -/
public theorem rho_dating_two_region_refinement
    {Ω : Type*} [MeasurableSpace Ω] (n m k : ℕ)
    (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0) (typed : Finset (Fin n))
    (u v : ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω)
    (X : (Fin k × Bool) → Ω → ℕ)
    (hDesc : ∀ i, (D i).Nonempty)
    (hTree : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i ∨ Disjoint (D i) (D j))
    (hRoot : ∀ i, D i ≠ Finset.univ)
    (hPaths : ∀ a : Fin n, (∑ i, if a ∈ D i then d i else 0) = 1)
    (hm : typed.card = m) (hm0 : 0 < m) (hmn : m < n) (hu : 0 < u) (hv : 0 < v)
    (hPoisson : ∀ (t : ℝ≥0) (i : Fin k) (b : Bool),
      ∃ N : ℝ≥0 → Ω → ℕ,
        IsPoissonProcess N (if b then v else u) (P t : Measure Ω) ∧
          X (i, b) =ᵐ[(P t : Measure Ω)] N (t * d i))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) :
    let ni := fun i => (D i).card
    let mi := fun i => (D i ∩ typed).card
    let l := fun ω i => X (i, false) ω
    let r := fun ω i => X (i, true) ω
    let t₁ := fun ω => regionTime n u ni (l ω)
    let t₂ := fun ω => regionTime m v mi (r ω)
    let tStar := fun ω => pooledTime n m u v ni mi (l ω) (r ω)
    IsUnbiased t₁ P (fun t => (t : ℝ)) ∧
    IsUnbiased t₂ P (fun t => (t : ℝ)) ∧
    IsUnbiased tStar P (fun t => (t : ℝ)) ∧
    (∀ ω, t₂ ω = weightedMutations mi (r ω) / ((m : ℝ) * (v : ℝ)) ∧
      tStar ω = ((n : ℝ) * (u : ℝ) * t₁ ω + (m : ℝ) * (v : ℝ) * t₂ ω) /
        ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))) ∧
    (m ≤ 2 → ∀ t : ℝ≥0, 0 < t →
      variance tStar (P t : Measure Ω) < variance t₁ (P t : Measure Ω)) ∧
    ((∀ i, 0 < d i → (D i).card = 1) →
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        IsUnbiased (fun ω => a * t₁ ω + (1 - a) * t₂ ω) P (fun t => (t : ℝ)) ∧
        ∀ t : ℝ≥0, variance tStar (P t : Measure Ω) ≤
          variance (fun ω => a * t₁ ω + (1 - a) * t₂ ω) (P t : Measure Ω)) := by
  have hLaw : ∀ (t : ℝ≥0) (i : Fin k) (b : Bool),
      HasLaw (X (i, b)) (poissonMeasure ((if b then v else u) * (t * d i)))
        (P t : Measure Ω) := by
    intro t i b
    obtain ⟨Np, hNp, hEq⟩ := hPoisson t i b
    exact hasLaw_poissonObs (X (i, b)) _ Np _ _ hNp hEq
  have hLaw1 : ∀ (t : ℝ≥0) (i : Fin k),
      HasLaw (X (i, false)) (poissonMeasure (u * (t * d i)))
        (P t : Measure Ω) :=
    fun t i => hLaw t i false
  have hLaw2 : ∀ (t : ℝ≥0) (i : Fin k),
      HasLaw (X (i, true)) (poissonMeasure (v * (t * d i)))
        (P t : Measure Ω) :=
    fun t i => hLaw t i true
  have hpath1 : (∑ i, (((D i).card : ℝ)) * (d i : ℝ)) = (n : ℝ) :=
    sum_card_mul D d hPaths
  have hpath2 : (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) * (d i : ℝ)) = (m : ℝ) :=
    sum_inter_card_mul D d typed m hm hPaths
  have hn0 : 0 < n := lt_trans hm0 hmn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn0
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm0
  have hu' : (u : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (ne_of_gt hu)
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (ne_of_gt hv)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hupos : (0 : ℝ) < u := NNReal.coe_pos.mpr hu
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  have hNr : (n : ℝ) * (u : ℝ) ≠ 0 := mul_ne_zero hn' hu'
  have hMr : (m : ℝ) * (v : ℝ) ≠ 0 := mul_ne_zero hm' hv'
  have hDpos : (0 : ℝ) < (n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ) := by positivity
  have hDne : (n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ) ≠ 0 := ne_of_gt hDpos
  have hU1 := region_unbiased (fun i => (D i).card) n u false d P X hn0 hu hpath1 hLaw1
  have hU2 := region_unbiased (fun i => (D i ∩ typed).card) m v true d P X hm0 hv hpath2 hLaw2
  refine ⟨hU1, hU2, ?_, ?_, ?_, ?_⟩
  · exact pooled_unbiased D d typed m u v P X hm hm0 hmn hu hv hPaths hLaw
  · intro ω
    constructor
    · simp only [regionTime, rho]
      rw [div_div]
    · simp only [pooledTime, regionTime, rho, div_div, mul_div_cancel₀ _ hNr,
        mul_div_cancel₀ _ hMr]
  · intro hm2 t ht
    have hV1 := region_variance_factored (fun i => (D i).card) n u false d P X
      hLaw1 hIndep t
    have hVs := pooled_variance_factored D d typed m u v P X hLaw hIndep t
    rw [hV1, hVs]
    have hAge : (n : ℝ) ≤ ∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ) := by
      rw [← hpath1]
      apply Finset.sum_le_sum
      intro i _
      have h1 : (1 : ℝ) ≤ ((D i).card : ℝ) := by
        have hc : 1 ≤ (D i).card := Finset.card_pos.mpr (hDesc i)
        exact_mod_cast hc
      have h2 : ((D i).card : ℝ) ≤ ((D i).card : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (((D i).card : ℝ) - 1), h1]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hBle : (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
        ≤ 2 * (m : ℝ) := by
      have hmi2 : ∀ i : Fin k, ((((D i ∩ typed).card : ℕ)) : ℝ) ≤ 2 := by
        intro i
        have h1 : (D i ∩ typed).card ≤ m := by
          rw [← hm]
          exact Finset.card_le_card Finset.inter_subset_right
        have h2 : (D i ∩ typed).card ≤ 2 := le_trans h1 hm2
        exact_mod_cast h2
      have hterm : ∀ i : Fin k, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ)
          ≤ (2 * ((((D i ∩ typed).card : ℕ)) : ℝ)) * (d i : ℝ) := by
        intro i
        have hnn : (0 : ℝ) ≤ ((((D i ∩ typed).card : ℕ)) : ℝ) :=
          Nat.cast_nonneg _
        have hsq : ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2
            ≤ 2 * ((((D i ∩ typed).card : ℕ)) : ℝ) := by
          have h2 : (0 : ℝ) ≤ 2 - ((((D i ∩ typed).card : ℕ)) : ℝ) := by
            linarith [hmi2 i]
          nlinarith [mul_nonneg hnn h2]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      calc (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
          ≤ ∑ i, (2 * ((((D i ∩ typed).card : ℕ)) : ℝ)) * (d i : ℝ) :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = 2 * (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) * (d i : ℝ)) := by
            trans ∑ i, 2 * (((((D i ∩ typed).card : ℕ)) : ℝ) * (d i : ℝ))
            · exact Finset.sum_congr rfl (fun i _ => by ring)
            · exact (Finset.mul_sum _ _ _).symm
        _ = 2 * (m : ℝ) := by rw [hpath2]
    have hApos : (0 : ℝ) < ∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ) :=
      lt_of_lt_of_le hnpos hAge
    have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
    have hkey : (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
          * (n : ℝ) ^ 2 * (u : ℝ)
        < (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) * (m : ℝ)
          * (2 * (n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) := by
      have hexpand : (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) * (m : ℝ)
            * (2 * (n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))
            - (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
              * (n : ℝ) ^ 2 * (u : ℝ)
          = 2 * (m : ℝ) * (n : ℝ) * (u : ℝ)
              * ((∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) - (n : ℝ))
            + (n : ℝ) ^ 2 * (u : ℝ) * (2 * (m : ℝ)
              - (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ)))
            + (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) * ((m : ℝ) ^ 2 * (v : ℝ)) := by
        ring
      have g1 : (0 : ℝ) ≤ 2 * (m : ℝ) * (n : ℝ) * (u : ℝ)
          * ((∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) - (n : ℝ)) :=
        mul_nonneg (by positivity) (by linarith [hAge])
      have g2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (u : ℝ) * (2 * (m : ℝ)
          - (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))) :=
        mul_nonneg (by positivity) (by linarith [hBle])
      have g3 : (0 : ℝ) < (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ))
          * ((m : ℝ) ^ 2 * (v : ℝ)) :=
        mul_pos hApos (by positivity)
      linarith [hexpand, g1, g2, g3]
    have hD2 : (0 : ℝ) < ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) ^ 2 := by
      positivity
    have hnu2 : (0 : ℝ) < ((n : ℝ) * (u : ℝ)) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hD2 hnu2]
    have hexpand2 : ((u : ℝ) * (t : ℝ) * (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)))
          * (((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) ^ 2)
          - (((u : ℝ) * (t : ℝ) * (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ))
            + (v : ℝ) * (t : ℝ)
              * (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ)))
            * (((n : ℝ) * (u : ℝ)) ^ 2))
        = ((t : ℝ) * (u : ℝ) * (v : ℝ))
          * ((∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) * (m : ℝ)
            * (2 * (n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))
            - (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
              * (n : ℝ) ^ 2 * (u : ℝ)) := by
      ring
    have hpos : (0 : ℝ) < ((t : ℝ) * (u : ℝ) * (v : ℝ))
        * ((∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) * (m : ℝ)
          * (2 * (n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))
          - (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
            * (n : ℝ) ^ 2 * (u : ℝ)) :=
      mul_pos (by positivity) (by linarith [hkey])
    linarith [hexpand2, hpos]
  · intro hStar a ha0 ha1
    constructor
    · intro t
      obtain ⟨hI1, hE1⟩ := hU1 t
      obtain ⟨hI2, hE2⟩ := hU2 t
      constructor
      · exact (hI1.const_mul a).add (hI2.const_mul (1 - a))
      · rw [integral_add (hI1.const_mul a) (hI2.const_mul (1 - a)),
          integral_const_mul, integral_const_mul, hE1, hE2]
        ring
    · intro t
      have hVs := pooled_variance_factored D d typed m u v P X hLaw hIndep t
      have hVc := combo_variance_factored D d typed m u v P X a hLaw hIndep t
      have hAstar : (∑ i, ((D i).card : ℝ) ^ 2 * (d i : ℝ)) = (n : ℝ) := by
        rw [← hpath1]
        exact Finset.sum_congr rfl (fun i _ => star_sq_card D d hStar i)
      have hBstar : (∑ i, ((((D i ∩ typed).card : ℕ)) : ℝ) ^ 2 * (d i : ℝ))
          = (m : ℝ) := by
        rw [← hpath2]
        exact Finset.sum_congr rfl (fun i _ => star_sq_inter_card D d typed hStar i)
      rw [hVs, hVc, hAstar, hBstar]
      have hD2ne : (((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) ^ 2) ≠ 0 :=
        pow_ne_zero 2 hDne
      have eS : ((u : ℝ) * (t : ℝ) * (n : ℝ) + (v : ℝ) * (t : ℝ) * (m : ℝ))
          / (((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) ^ 2)
          = (t : ℝ) / ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ)) := by
        rw [div_eq_div_iff hD2ne hDne]
        ring
      have region_star (N r : ℝ) (h : N * r ≠ 0) :
          r * (t : ℝ) * N / (N * r) ^ 2 = (t : ℝ) / (N * r) := by
        rw [div_eq_div_iff (pow_ne_zero 2 h) h]
        ring
      rw [eS, region_star _ _ hNr, region_star _ _ hMr]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hdiff : a ^ 2 * ((t : ℝ) / ((n : ℝ) * (u : ℝ)))
          + (1 - a) ^ 2 * ((t : ℝ) / ((m : ℝ) * (v : ℝ))) - (t : ℝ)
            / ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))
          = (t : ℝ) * (a * ((m : ℝ) * (v : ℝ))
            - (1 - a) * ((n : ℝ) * (u : ℝ))) ^ 2
            / (((n : ℝ) * (u : ℝ)) * ((m : ℝ) * (v : ℝ))
              * ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))) := by
        field_simp
        ring
      have hnonneg : (0 : ℝ) ≤ (t : ℝ) * (a * ((m : ℝ) * (v : ℝ))
          - (1 - a) * ((n : ℝ) * (u : ℝ))) ^ 2
          / (((n : ℝ) * (u : ℝ)) * ((m : ℝ) * (v : ℝ))
            * ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))) := by
        apply div_nonneg _ (by positivity)
        exact mul_nonneg ht_nn (sq_nonneg _)
      linarith [hdiff, hnonneg]

end WantedExt.Biology.RhoDatingWanted
