/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.IntermutationDistance
public import Mathlib.Probability.Independence.InfinitePi

/-! Tests for intermutation distances and the null models of regional hypermutation.

* ground truth on the positions `3, 4, 10, 1010`: the distances are `1, 6, 1000`, the first pair
  is a double substitution, the first two distances form a run of spacing at most `6` and the
  first three do not;
* rainfall heights: a distance of `1000` bp is plotted at height `3`, and distances of `10²` and
  `10⁵` bp lie three decades apart;
* non-vacuity of `IsBernoulliSiteModel`: the coordinates of a product of Bernoulli laws on
  `ℕ → Bool` form a Bernoulli model for every `q`, and base occupancy of the Poisson process of
  i.i.d. rate-`1` exponential interarrivals (`ProbabilityTheory.PoissonProcess.count`) is one
  with `q = 1 - e^{-1}`;
* ground truth for `q = 1/2`: `P(d = 3) = 1/8`, `P(d ≤ 2) = 3/4`, mean `2`, a run of three
  distances of `1` has probability `1/8`, and the union bound over ten starts is `5/4`;
* for `q = 1` every distance is `1` almost surely;
* for the Poisson process of rate `1`: `P(d ≤ 2) = 1 - e^{-2}` and mean `1`; between occupied
  bases `P(d ≤ 3) = 1 - e^{-3}`; the occupancy probability `1 - e^{-1}` is below the rate `1`, so
  `q = λ` is not exact. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Domains.Biology.CancerGenomics.IntermutationDistance
open scoped NNReal Topology

namespace DomainsTest.Biology.CancerGenomics.IntermutationDistance

/-! ### Distances, runs and rainfall heights -/

/-- Four mutations at bases `3, 4, 10, 1010`. -/
def pos : ℕ → ℕ := fun i => [3, 4, 10, 1010].getD i 0

example : intermutationDistance pos 0 = 1 := rfl

example : intermutationDistance pos 1 = 6 := rfl

example : intermutationDistance pos 2 = 1000 := rfl

/-- The first two mutations are at adjacent bases. -/
example : pos 1 = pos 0 + 1 := rfl

example : IsShortGapRun pos 0 2 6 := by
  unfold IsShortGapRun
  decide

example : ¬ IsShortGapRun pos 0 3 6 := by
  unfold IsShortGapRun
  decide

/-- A run of no distances always holds. -/
example : IsShortGapRun pos 2 0 0 := by
  unfold IsShortGapRun
  decide

/-- The same positions, in `ℝ`. -/
noncomputable def posR : ℕ → ℝ := fun i => (pos i : ℝ)

theorem intermutationDistance_posR_two : intermutationDistance posR 2 = 1000 := by
  simp only [intermutationDistance, posR, pos]
  norm_num

/-- A distance of `1000` bp is plotted at height `log₁₀ 1000 = 3`. -/
example : (rainfallPoint posR 2).2 = 3 := by
  simp only [rainfallPoint, intermutationDistance_posR_two]
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Mutations `10²` bases apart. -/
noncomputable def clusterPos : ℕ → ℝ := fun i => 100 * i

/-- Mutations `10⁵` bases apart. -/
noncomputable def bulkPos : ℕ → ℝ := fun i => 100000 * i

/-- The cluster lies three decades below the bulk. -/
example : (rainfallPoint clusterPos 0).2 - (rainfallPoint bulkPos 0).2 = -3 := by
  have h1 : intermutationDistance clusterPos 0 = 100 := by
    simp [intermutationDistance, clusterPos]
  have h2 : intermutationDistance bulkPos 0 = 100000 := by
    simp [intermutationDistance, bulkPos]
  rw [rainfallPoint_snd_sub _ _ _ _ (by rw [h1]; norm_num) (by rw [h2]; norm_num), h1, h2,
    Real.logb_div (by norm_num) (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
    show (100000 : ℝ) = 10 ^ 5 by norm_num, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-! ### A product of Bernoulli laws -/

/-- The Bernoulli law on `Bool` with success probability `q`. -/
noncomputable def bernoulliLaw (q : unitInterval) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

instance (q : unitInterval) : IsProbabilityMeasure (bernoulliLaw q) := by
  constructor
  simp only [bernoulliLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add q.2.1 (by linarith [q.2.2]), add_sub_cancel, ENNReal.ofReal_one]

/-- The coordinates of the product of Bernoulli laws: independent indicators of the bases. -/
noncomputable def productLaw (q : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => bernoulliLaw q

/-- Non-vacuity: for every `q ∈ [0, 1]` the coordinates of `productLaw q` form a Bernoulli model
of uniform mutation. -/
theorem isBernoulliSiteModel_productLaw (q : unitInterval) :
    IsBernoulliSiteModel (fun s (ω : ℕ → Bool) => ω s) q (productLaw q) where
  isProbabilityMeasure := by
    unfold productLaw
    infer_instance
  aemeasurable s := (measurable_pi_apply s).aemeasurable
  iIndepFun := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  measureReal_true s := by
    rw [measureReal_def, show {ω : ℕ → Bool | ω s = true} = (fun ω => ω s) ⁻¹' {true} from rfl,
      ← Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton _), productLaw,
      Measure.infinitePi_map_eval]
    simp [bernoulliLaw, q.2.1]

/-- The success probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem half_ne_zero : half ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

example (j : ℕ) :
    (productLaw half).real
      {ω | intermutationDistance (mutationSite (fun s (ω : ℕ → Bool) => ω s) · ω) j = 3} =
      1 / 8 := by
  rw [(isBernoulliSiteModel_productLaw half).measureReal_intermutationDistance_eq half_ne_zero j
    (by norm_num)]
  norm_num [half]

example (j : ℕ) :
    (productLaw half).real
      {ω | intermutationDistance (mutationSite (fun s (ω : ℕ → Bool) => ω s) · ω) j ≤ 2} =
      3 / 4 := by
  rw [(isBernoulliSiteModel_productLaw half).measureReal_intermutationDistance_le half_ne_zero j 2]
  norm_num [half]

example (j : ℕ) :
    ∫ ω, ((intermutationDistance (mutationSite (fun s (ω : ℕ → Bool) => ω s) · ω) j : ℕ) : ℝ)
      ∂(productLaw half) = 2 := by
  rw [(isBernoulliSiteModel_productLaw half).integral_intermutationDistance half_ne_zero j]
  norm_num [half]

/-- Three consecutive distances of `1` (four adjacent mutated bases) have probability `1/8`. -/
example (i : ℕ) :
    (productLaw half).real
      {ω | IsShortGapRun (mutationSite (fun s (ω : ℕ → Bool) => ω s) · ω) i 3 1} = 1 / 8 := by
  rw [(isBernoulliSiteModel_productLaw half).measureReal_isShortGapRun half_ne_zero i 3 1]
  norm_num [half]

example :
    (productLaw half).real
      {ω | ∃ i < 10, IsShortGapRun (mutationSite (fun s (ω : ℕ → Bool) => ω s) · ω) i 3 1} ≤
      5 / 4 := by
  refine ((isBernoulliSiteModel_productLaw half).measureReal_exists_isShortGapRun_le
    half_ne_zero 10 3 1).trans (le_of_eq ?_)
  norm_num [half]

example (i x : ℕ) :
    Tendsto (fun k => (productLaw half).real
      {ω | IsShortGapRun (mutationSite (fun s (ω : ℕ → Bool) => ω s) · ω) i k x}) atTop
      (𝓝 0) :=
  (isBernoulliSiteModel_productLaw half).tendsto_measureReal_isShortGapRun half_ne_zero
    (by norm_num [half]) i x

/-- For `q = 1` every base is mutated, and every distance is `1` almost surely. -/
example (j : ℕ) :
    (productLaw 1).real
      {ω | intermutationDistance (mutationSite (fun s (ω : ℕ → Bool) => ω s) · ω) j = 1} = 1 := by
  rw [(isBernoulliSiteModel_productLaw 1).measureReal_intermutationDistance_eq one_ne_zero j
    le_rfl]
  simp

/-! ### The Poisson process of rate `1` -/

/-- Rate-`1` exponential interarrival times, as coordinates of a product measure. -/
noncomputable def expProduct : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => expMeasure 1

/-- The counting process of the coordinates of `expProduct`. -/
noncomputable def expCount : ℝ≥0 → (ℕ → ℝ) → ℕ :=
  PoissonProcess.count fun i ω => ω i

theorem isPoissonProcess_expCount : IsPoissonProcess expCount 1 expProduct := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have hT : ∀ i, HasLaw (fun ω : ℕ → ℝ => ω i) (expMeasure ((1 : ℝ≥0) : ℝ)) expProduct :=
    fun i => ⟨(measurable_pi_apply i).aemeasurable, by
      rw [NNReal.coe_one]
      exact Measure.infinitePi_map_eval _ i⟩
  exact PoissonProcess.isPoissonProcess_count one_pos hT
    (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id)

/-- Non-vacuity with `q = 1 - e^{-1}`: base occupancy of the rate-`1` Poisson process. -/
example : IsBernoulliSiteModel (occupiedSite expCount) (occupancyProb 1) expProduct :=
  isBernoulliSiteModel_occupiedSite isPoissonProcess_expCount

example (j : ℕ) :
    expProduct.real {ω | intermutationDistance (poissonMutationSite expCount · ω) j ≤ 2} =
      1 - Real.exp (-2) := by
  rw [measureReal_intermutationDistance_poissonMutationSite_le isPoissonProcess_expCount one_pos j
    (by norm_num)]
  norm_num

example (j : ℕ) :
    ∫ ω, intermutationDistance (poissonMutationSite expCount · ω) j ∂expProduct = 1 := by
  rw [integral_intermutationDistance_poissonMutationSite isPoissonProcess_expCount one_pos j]
  norm_num

example (j : ℕ) :
    expProduct.real
      {ω | intermutationDistance (mutationSite (occupiedSite expCount) · ω) j ≤ 3} =
      1 - Real.exp (-3) := by
  rw [measureReal_intermutationDistance_occupiedSite_le isPoissonProcess_expCount one_pos j 3]
  norm_num

/-- A run of two distances of at most `1` has probability `(1 - e^{-1})^2`. -/
example (i : ℕ) :
    expProduct.real {ω | IsShortGapRun (poissonMutationSite expCount · ω) i 2 1} =
      (1 - Real.exp (-1)) ^ 2 := by
  rw [measureReal_isShortGapRun_poissonMutationSite isPoissonProcess_expCount one_pos i 2
    (by norm_num)]
  norm_num

/-- The occupancy probability of rate `1` is `1 - e^{-1}`, strictly below the rate. -/
example : (occupancyProb 1 : ℝ) = 1 - Real.exp (-1) := by
  simp [occupancyProb]

example : (occupancyProb 1 : ℝ) ≠ 1 := by
  have h := occupancyProb_lt (r := 1) one_pos
  rw [NNReal.coe_one] at h
  exact h.ne

example : (1 - (occupancyProb 1 : ℝ)) ^ 3 = Real.exp (-3) := by
  rw [one_sub_occupancyProb_pow]
  norm_num

end DomainsTest.Biology.CancerGenomics.IntermutationDistance
