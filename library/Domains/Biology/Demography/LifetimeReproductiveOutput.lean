/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.RewardPathLaw
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.SpectralRadiusSummableReal
import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Moments of lifetime reproductive output

An individual moves among `τ` living and `α` dead states as a Markov chain with the
column-stochastic transition matrix `P = [U 0; M 1]`, and collects a random reward, its
reproduction, on each transition out of a living state. Its lifetime reproductive output `L` is
the total of the rewards it collects. This module gives the model (`RewardPath`,
`IsRewardProcess`, `collectedReward`, `lifetimeOutput`, `lifetimeMoments`, `rewardMoments`) and
proves `lifetime_reproductive_output_moments`. When there is at least one living and at least one
dead state, `ρ(U) < 1`, and every reward law out of a living state has finite moments of every
positive order: almost every path is absorbed, every power of `L` is integrable,
`N = (1 - U)⁻¹` inverts `1 - U`, and the raw moments `ρ_m` of `L` satisfy
`ρ₁ = Nᵀ Z (P ∘ R₁)ᵀ 1` and
`ρ_m = Nᵀ [Z (P ∘ R_m)ᵀ 1 + ∑_{k=1}^{m-1} (m choose k) (U ∘ R̃_{m-k})ᵀ ρ_k]`.

`Domains.Biology.Demography.LifetimeReproductiveOutputStatistics` computes the variance,
coefficient of variation, Crow's index and skewness of the lifetime output, and
`Domains.Biology.Demography.LifetimeReproductiveOutputR0` identifies the mean lifetime output of a
newborn with `R₀`.

## Implementation notes

The law `μ j` of the paths from `j` is given only through its cylinder probabilities. By
`MathlibExt.Probability.MarkovChain.RewardPathLaw.map_pathPrefix_eq_pathLaw`, the first `n` states
and rewards under `μ j` have the finite-horizon law `pathLaw P q n (inl j)`, whose integrals split
over the first transition. Write `L_n` for the output collected over the first `n` transitions.

* The absolute moments `E|L_n|^k` satisfy a first-step recursion. Induction on `k`, then on `n`,
  bounds them by `B_k w`, uniformly in `n`, where `w = ((1 - U)⁻¹)ᵀ 1 ≥ 0`, the expected time to
  absorption, satisfies `w = 1 + Uᵀ w`.
* By monotone convergence the total `Λ` of the absolute values of the collected rewards has
  `E Λ^k ≤ B_k w`. So almost every path has summable collected rewards, and `|L|^k ≤ Λ^k` is
  integrable.
* The moments of `L_{n+1}` from `j` are `∑_{s'} P(s', j) ∑_k (m choose k) R_{m-k}(s', j)` times
  the `k`-th moment of `L_n` from `s'`. Dominated convergence, with the bound `Λ^k`, passes this
  to `n → ∞`; from a dead state the `k`-th moment is `[k = 0]`.
* The probability of being alive at time `n` is a column sum of `Uⁿ`, which tends to `0` since
  `ρ(U) < 1`. So almost every path is absorbed.

Solving the limit recursion for `ρ_m` uses `(1 - U)ᵀ ρ_m = Z (P ∘ R_m)ᵀ 1 + ∑_{k=1}^{m-1} …` and
`Nᵀ (1 - U)ᵀ = 1`.

## References

* H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output",
  PLoS ONE 6(6) (2011), e20809, Proposition 1, Eqs. (10)–(13).
* S. F. van Daalen and H. Caswell, "Lifetime reproductive output: individual stochasticity,
  variance, and sensitivity analysis", Theoretical Ecology 10 (2017), 355–374, Theorem 1,
  Eqs. (16)–(19).
-/

@[expose] public section

namespace Domains.Biology.Demography.LifetimeReproductiveOutput

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A trajectory records the current state and the reward on the next transition.
Living and dead states are indexed by the two summands, respectively. -/
abbrev RewardPath (τ α : ℕ) := ℕ → (Fin τ ⊕ Fin α) × ℝ

/-- `μ` is the law of a Markov reward process with transition matrix `P` (`P i j` the probability
of moving from `j` to `i`) and reward laws `q i j` on the transition from `j` to `i`, started in
each living state `j`. That is: (1) every `q i j` is a probability measure; (2) every `μ j` is a
probability measure; (3) `q i a` is the point mass at `0` for every dead state `a`, so the dead
collect nothing; (4) `r ↦ r^k` is integrable under `q i (inl j)` for every `k ≥ 1` and living `j`;
(5) for every `n`, states `x₀, …, x_n` and measurable `B₀, …, B_{n-1}`, the probability under `μ j`
that the path visits `x₀, …, x_n` and the reward at each step `t < n` lies in `B_t` is
`[x₀ = j] ∏_{t<n} P(x_{t+1}, x_t) q(x_{t+1}, x_t)(B_t)`. The reward at time `t` belongs to the
transition from `x_t` to `x_{t+1}`, including a transition into a dead state. -/
def IsRewardProcess {τ α : ℕ}
    (P : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α)) : Prop :=
  (∀ i j, IsProbabilityMeasure (q i j)) ∧
  (∀ j, IsProbabilityMeasure (μ j)) ∧
  (∀ i a, q i (Sum.inr a) = Measure.dirac 0) ∧
  (∀ k : ℕ, 1 ≤ k → ∀ i j,
    Integrable (fun r : ℝ => r ^ k) (q i (Sum.inl j))) ∧
  (∀ (j : Fin τ) (n : ℕ) (x : Fin (n + 1) → Fin τ ⊕ Fin α)
      (B : Fin n → Set ℝ), (∀ t, MeasurableSet (B t)) →
    μ j {ω | (∀ t : Fin (n + 1), (ω t.val).1 = x t) ∧
      (∀ t : Fin n, (ω t.val).2 ∈ B t)} =
      (if x 0 = Sum.inl j then 1 else 0) *
        ∏ t : Fin n, ENNReal.ofReal (P (x t.succ) (x t.castSucc)) *
          q (x t.succ) (x t.castSucc) (B t))

/-- The reward collected at time `t`: `r_t` if the state `x_t` of `ω t = (x_t, r_t)` is living, and
`0` if it is dead. Rewards stop after death; the reward on the fatal transition is kept. -/
def collectedReward {τ α : ℕ} (ω : RewardPath τ α) (t : ℕ) : ℝ :=
  match (ω t).1 with
  | Sum.inl _ => (ω t).2
  | Sum.inr _ => 0

/-- The lifetime output `∑_t collectedReward ω t` of a trajectory `ω`, the sum read as `0` when
the reward sequence is not summable. -/
noncomputable def lifetimeOutput {τ α : ℕ} (ω : RewardPath τ α) : ℝ :=
  ∑' t, collectedReward ω t

/-- The `k`-th raw moment `ρ_k(j) = ∫ L(ω)^k ∂μ_j` of the lifetime output `L`, for each living
starting state `j`. -/
noncomputable def lifetimeMoments {τ α : ℕ}
    (μ : Fin τ → Measure (RewardPath τ α)) (k : ℕ) : Fin τ → ℝ :=
  fun j => ∫ ω, lifetimeOutput ω ^ k ∂μ j

/-- The `k`-th reward moments `R_k(i, j) = ∫ r^k ∂q_{ij}` of the transition from `j` to `i`
(destination index first). -/
noncomputable def rewardMoments {τ α : ℕ}
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (k : ℕ) : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ :=
  fun i j => ∫ r, r ^ k ∂q i j

open Filter Topology MathlibExt.Probability.MarkovChain.RewardPathLaw

variable {τ α : ℕ}

-- The reward a transition out of `s` contributes to the output: all of `r` out of a living
-- state, nothing out of a dead one.
private def collect (s : Fin τ ⊕ Fin α) (r : ℝ) : ℝ :=
  match s with
  | Sum.inl _ => r
  | Sum.inr _ => 0

private theorem collect_inl (j : Fin τ) (r : ℝ) : collect (α := α) (Sum.inl j) r = r := rfl

private theorem collect_inr (a : Fin α) (r : ℝ) : collect (τ := τ) (Sum.inr a) r = 0 := rfl

private theorem collectedReward_eq (ω : RewardPath τ α) (t : ℕ) :
    collectedReward ω t = collect (ω t).1 (ω t).2 := by
  rcases h : (ω t).1 with j | a <;> simp [collectedReward, collect, h]

private theorem measurable_collect (s : Fin τ ⊕ Fin α) : Measurable (collect s) := by
  cases s with
  | inl j => exact measurable_id
  | inr a => exact measurable_const

private theorem measurable_collect_prod :
    Measurable fun p : (Fin τ ⊕ Fin α) × ℝ => collect p.1 p.2 :=
  measurable_from_prod_countable_right fun s => measurable_collect s

-- The output collected over the first `n` transitions of a path, from its first states and
-- rewards.
private def output (n : ℕ) (z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ)) : ℝ :=
  ∑ t : Fin n, collect (z.1 t.castSucc) (z.2 t)

-- The same total with every collected reward replaced by its absolute value, in `ℝ≥0∞`.
private noncomputable def absOutput (n : ℕ) (z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ)) :
    ℝ≥0∞ :=
  ∑ t : Fin n, ‖collect (z.1 t.castSucc) (z.2 t)‖ₑ

private theorem measurable_term (n : ℕ) (t : Fin n) :
    Measurable fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
      collect (z.1 t.castSucc) (z.2 t) := by
  have h : Measurable fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
      (z.1 t.castSucc, z.2 t) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  exact measurable_collect_prod.comp h

private theorem measurable_output (n : ℕ) : Measurable (output (τ := τ) (α := α) n) := by
  unfold output
  exact Finset.measurable_sum _ fun t _ => measurable_term n t

private theorem measurable_absOutput (n : ℕ) : Measurable (absOutput (τ := τ) (α := α) n) := by
  unfold absOutput
  exact Finset.measurable_sum _ fun t _ => (measurable_term n t).eNorm

private theorem output_consStep (s : Fin τ ⊕ Fin α) (n : ℕ)
    (z : ℝ × ((Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ))) :
    output (n + 1) (consStep s z) = output n z.2 + collect s z.1 := by
  rw [output, Fin.sum_univ_succ, add_comm]
  simp [output, consStep]

private theorem absOutput_consStep (s : Fin τ ⊕ Fin α) (n : ℕ)
    (z : ℝ × ((Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ))) :
    absOutput (n + 1) (consStep s z) = absOutput n z.2 + ‖collect s z.1‖ₑ := by
  rw [absOutput, Fin.sum_univ_succ, add_comm]
  simp [absOutput, consStep]

private theorem output_pathPrefix (n : ℕ) (ω : RewardPath τ α) :
    output n (pathPrefix n ω) = ∑ t ∈ Finset.range n, collectedReward ω t := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [output, pathPrefix, collectedReward_eq]

private theorem absOutput_pathPrefix (n : ℕ) (ω : RewardPath τ α) :
    absOutput n (pathPrefix n ω) = ∑ t ∈ Finset.range n, ‖collectedReward ω t‖ₑ := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => ‖collectedReward ω t‖ₑ)]
  simp [absOutput, pathPrefix, collectedReward_eq]

variable {P : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ} {U : Matrix (Fin τ) (Fin τ) ℝ}
  {M : Matrix (Fin α) (Fin τ) ℝ} {q : Fin τ ⊕ Fin α → Fin τ ⊕ Fin α → Measure ℝ}
  {μ : Fin τ → Measure (RewardPath τ α)}

-- Under `μ j` the first states and rewards have the finite-horizon law from `j`.
private theorem map_pathPrefix (hprocess : IsRewardProcess P q μ) (j : Fin τ) (n : ℕ) :
    (μ j).map (pathPrefix n) = pathLaw P q n (Sum.inl j) := by
  obtain ⟨hq, hμ, -, -, hcyl⟩ := hprocess
  have := hμ j
  exact map_pathPrefix_eq_pathLaw (μ j) (Sum.inl j) (hcyl j) n

private theorem fromBlocks_apply_inr (s : Fin τ ⊕ Fin α) (a : Fin α) :
    Matrix.fromBlocks U 0 M 1 s (Sum.inr a) = if s = Sum.inr a then 1 else 0 := by
  cases s with
  | inl i => simp
  | inr b => simp [Matrix.one_apply]

-- From a dead state the path stays there and collects nothing.
private theorem pathLaw_inr (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (a : Fin α) (n : ℕ) :
    pathLaw (Matrix.fromBlocks U 0 M 1) q n (Sum.inr a) =
      Measure.dirac (fun _ => Sum.inr a, fun _ => 0) :=
  pathLaw_of_absorbing (Sum.inr a) (fun s => fromBlocks_apply_inr s a) (hprocess.2.2.1 _ a) n

private theorem integrable_pow (hprocess : IsRewardProcess P q μ) (p : ℕ) (s : Fin τ ⊕ Fin α)
    (j : Fin τ) : Integrable (fun r : ℝ => r ^ p) (q s (Sum.inl j)) := by
  obtain ⟨hq, -, -, hint, -⟩ := hprocess
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact hint p hp s j

private theorem lintegral_enorm_pow_lt_top (hprocess : IsRewardProcess P q μ) (p : ℕ)
    (s : Fin τ ⊕ Fin α) (j : Fin τ) : ∫⁻ r, ‖r‖ₑ ^ p ∂q s (Sum.inl j) < ∞ := by
  have h := (integrable_pow hprocess p s j).2
  rw [hasFiniteIntegral_iff_eNorm] at h
  simpa [eNorm_pow] using h

private theorem isProbabilityMeasure_pathLaw'
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α)) (n : ℕ)
    (s : Fin τ ⊕ Fin α) : IsProbabilityMeasure (pathLaw (Matrix.fromBlocks U 0 M 1) q n s) := by
  have := hprocess.1
  exact isProbabilityMeasure_pathLaw hP.1 (Matrix.mem_colStochastic_iff_sum.1 hP).2 n s

-- First-step recursion for the absolute moments.
private theorem absMoment_succ (hprocess : IsRewardProcess P q μ) (s : Fin τ ⊕ Fin α)
    (n k : ℕ) :
    ∫⁻ z, absOutput (n + 1) z ^ k ∂pathLaw P q (n + 1) s =
      ∑ s', ENNReal.ofReal (P s' s) * ∑ l ∈ Finset.range (k + 1),
        (∫⁻ r, ‖collect s r‖ₑ ^ (k - l) ∂q s' s) *
          (∫⁻ z, absOutput n z ^ l ∂pathLaw P q n s') * (k.choose l : ℝ≥0∞) := by
  have hq := hprocess.1
  rw [lintegral_pathLaw_succ n s ((measurable_absOutput (n + 1)).pow_const k)]
  refine Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  have hmeas : ∀ l, Measurable fun z : ℝ × ((Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ)) =>
      ‖collect s z.1‖ₑ ^ (k - l) * absOutput n z.2 ^ l := fun l =>
    (((measurable_collect s).eNorm.pow_const _).comp measurable_fst).mul
      (((measurable_absOutput n).pow_const l).comp measurable_snd)
  have hexp : ∀ z : ℝ × ((Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ)),
      absOutput (n + 1) (consStep s z) ^ k = ∑ l ∈ Finset.range (k + 1),
        ‖collect s z.1‖ₑ ^ (k - l) * absOutput n z.2 ^ l * (k.choose l : ℝ≥0∞) := by
    intro z
    rw [absOutput_consStep, add_pow]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]
  rw [lintegral_finsetSum _ fun l _ => (hmeas l).mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lintegral_mul_const _ (hmeas l), lintegral_prod_mul
    ((measurable_collect s).eNorm.pow_const _).aemeasurable
    ((measurable_absOutput n).pow_const l).aemeasurable]

private theorem absMoment_zero (s : Fin τ ⊕ Fin α) {k : ℕ} (hk : k ≠ 0) :
    ∫⁻ z, absOutput 0 z ^ k ∂pathLaw P q 0 s = 0 := by
  simp [absOutput, hk]

private theorem absMoment_inr (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (a : Fin α) (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    ∫⁻ z, absOutput n z ^ k ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n (Sum.inr a) = 0 := by
  rw [pathLaw_inr hprocess a n, lintegral_dirac' _ ((measurable_absOutput n).pow_const k)]
  simp [absOutput, collect_inr, hk]

-- The expected time to absorption `w = (1 - U)⁻¹ᵀ 1` satisfies `w = 1 + Uᵀ w` and `w ≥ 0`.
private theorem exists_lifetime_vector (hU0 : ∀ i j, 0 ≤ U i j)
    (hU : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∃ w : Fin τ → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ j, w j = 1 + ∑ i, U i j * w i := by
  have hdet : IsUnit (1 - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hU)
  have hN : (1 - U)⁻¹ = 1 + (1 - U)⁻¹ * U := by
    calc (1 - U)⁻¹ = (1 - U)⁻¹ * (1 - U) + (1 - U)⁻¹ * U := by
          rw [Matrix.mul_sub, Matrix.mul_one]; abel
      _ = 1 + (1 - U)⁻¹ * U := by rw [Matrix.nonsing_inv_mul _ hdet]
  refine ⟨fun j => ∑ i, (1 - U)⁻¹ i j, fun j => Finset.sum_nonneg fun i _ =>
    Matrix.inv_one_sub_nonneg hU0 hU i j, fun j => ?_⟩
  conv_lhs => rw [hN]
  simp only [Matrix.add_apply, Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.mul_apply]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

-- The transition matrix `[U 0; M 1]`, with its index types fixed.
private abbrev PB (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ) :
    Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ :=
  Matrix.fromBlocks U 0 M 1

-- A bound on the `K`-th absolute moment from bounds on the lower ones: the first-step
-- recursion gives `A (n + 1) K j ≤ b j + ∑ i, U i j A n K i`, and induction on `n` with the
-- expected time to absorption `w` gives `A n K j ≤ B w j`.
private theorem absMoment_le_of_lower
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    {w : Fin τ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw : ∀ j, w j = 1 + ∑ i, U i j * w i)
    {K : ℕ} (hK : K ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hlow : ∀ l < K, ∀ n s,
      ∫⁻ z, absOutput n z ^ l ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n s ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n j, ∫⁻ z, absOutput n z ^ K
      ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n (Sum.inl j) ≤ ENNReal.ofReal (B * w j) := by
  have hq := hprocess.1
  have hU0 : ∀ i j, 0 ≤ U i j := fun i j => by simpa using hP.1 (Sum.inl i) (Sum.inl j)
  let b : Fin τ → ℝ≥0∞ := fun j => ∑ s' : Fin τ ⊕ Fin α,
    ENNReal.ofReal (PB U M s' (Sum.inl j)) *
    ∑ l ∈ Finset.range K, (∫⁻ r, ‖r‖ₑ ^ (K - l) ∂q s' (Sum.inl j)) * C * (K.choose l : ℝ≥0∞)
  have hb : ∀ j, b j ≠ ∞ := fun j =>
    ENNReal.sum_ne_top.2 fun s' _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun l _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (lintegral_enorm_pow_lt_top hprocess _ s' j).ne hC) (ENNReal.natCast_ne_top _))
  have hB : ∑ j, b j ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ => hb j
  have hbB : ∀ j, b j ≤ ∑ j, b j := fun j =>
    Finset.single_le_sum (f := b) (fun j _ => zero_le) (Finset.mem_univ j)
  set B := ∑ j, b j with hBdef
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  induction n with
  | zero => intro j; rw [absMoment_zero _ hK]; exact zero_le
  | succ n ih =>
    intro j
    have hBw : ∀ i, 0 ≤ U i j * (B.toReal * w i) := fun i =>
      mul_nonneg (hU0 i j) (mul_nonneg ENNReal.toReal_nonneg (hw0 i))
    rw [absMoment_succ hprocess (Sum.inl j) n K]
    simp only [collect_inl]
    have hstep : ∀ s', ∑ l ∈ Finset.range (K + 1), (∫⁻ r, ‖r‖ₑ ^ (K - l) ∂q s' (Sum.inl j)) *
        (∫⁻ z, absOutput n z ^ l ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n s') *
          (K.choose l : ℝ≥0∞) ≤
        (∑ l ∈ Finset.range K, (∫⁻ r, ‖r‖ₑ ^ (K - l) ∂q s' (Sum.inl j)) * C *
          (K.choose l : ℝ≥0∞)) +
          ∫⁻ z, absOutput n z ^ K ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n s' := by
      intro s'
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self]
      simp only [pow_zero, lintegral_one, measure_univ, one_mul, Nat.cast_one, mul_one]
      gcongr with l hl
      exact hlow l (Finset.mem_range.1 hl) n s'
    calc _ ≤ ∑ s', ENNReal.ofReal (PB U M s' (Sum.inl j)) *
          ((∑ l ∈ Finset.range K, (∫⁻ r, ‖r‖ₑ ^ (K - l) ∂q s' (Sum.inl j)) * C *
            (K.choose l : ℝ≥0∞)) +
            ∫⁻ z, absOutput n z ^ K ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n s') :=
          Finset.sum_le_sum fun s' _ => by gcongr; exact hstep s'
      _ = b j + ∑ s', ENNReal.ofReal (PB U M s' (Sum.inl j)) *
          ∫⁻ z, absOutput n z ^ K ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n s' := by
          simp only [mul_add, Finset.sum_add_distrib, b]
      _ = b j + ∑ i, ENNReal.ofReal (U i j) *
          ∫⁻ z, absOutput n z ^ K ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n (Sum.inl i) := by
          rw [Fintype.sum_sum_type]
          simp [absMoment_inr hprocess _ n hK]
      _ ≤ B + ∑ i, ENNReal.ofReal (U i j) * ENNReal.ofReal (B.toReal * w i) := by
          gcongr with i
          · exact hbB j
          · exact ih i
      _ = ENNReal.ofReal B.toReal + ENNReal.ofReal (∑ i, U i j * (B.toReal * w i)) := by
          rw [ENNReal.ofReal_toReal hB, ENNReal.ofReal_sum_of_nonneg fun i _ => hBw i]
          congr 1
          exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hU0 i j)).symm
      _ = ENNReal.ofReal (B.toReal * w j) := by
          rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => hBw i),
            hw j, mul_add, mul_one, Finset.mul_sum]
          congr 2
          exact Finset.sum_congr rfl fun i _ => by ring

-- Every absolute moment of the finite-horizon outputs is bounded uniformly in the horizon
-- and the starting state.
private theorem absMoment_bound (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ l ≤ k, ∀ n s,
      ∫⁻ z, absOutput n z ^ l ∂pathLaw (Matrix.fromBlocks U 0 M 1) q n s ≤ C := by
  have hU0 : ∀ i j, 0 ≤ U i j := fun i j => by simpa using hP.1 (Sum.inl i) (Sum.inl j)
  obtain ⟨w, hw0, hw⟩ := exists_lifetime_vector hU0 hU
  induction k with
  | zero =>
    refine ⟨1, ENNReal.one_ne_top, fun l hl n s => ?_⟩
    have := isProbabilityMeasure_pathLaw' hprocess hP n s
    rw [Nat.le_zero.1 hl]
    simp
  | succ k ih =>
    obtain ⟨C, hC, hCk⟩ := ih
    obtain ⟨B, hB0, hB⟩ := absMoment_le_of_lower hprocess hP hw0 hw (Nat.succ_ne_zero k) hC
      fun l hl n s => hCk l (Nat.lt_succ_iff.1 hl) n s
    refine ⟨max C (ENNReal.ofReal (B * ∑ j, w j)),
      (max_lt (lt_top_iff_ne_top.2 hC) ENNReal.ofReal_lt_top).ne, fun l hl n s => ?_⟩
    rcases Nat.lt_or_ge l (k + 1) with hlt | hge
    · exact (hCk l (Nat.lt_succ_iff.1 hlt) n s).trans (le_max_left _ _)
    · obtain rfl : l = k + 1 := le_antisymm hl hge
      refine le_trans ?_ (le_max_right _ _)
      cases s with
      | inl j =>
        exact (hB n j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ j)) hB0))
      | inr a => rw [absMoment_inr hprocess a n (Nat.succ_ne_zero k)]; exact zero_le

-- The total of the absolute values of the collected rewards.
private noncomputable def absTotal (ω : RewardPath τ α) : ℝ≥0∞ := ∑' t, ‖collectedReward ω t‖ₑ

private theorem measurable_collectedReward (t : ℕ) :
    Measurable fun ω : RewardPath τ α => collectedReward ω t := by
  simp_rw [collectedReward_eq]
  exact measurable_collect_prod.comp (measurable_pi_apply t)

private theorem measurable_partialSum (n : ℕ) :
    Measurable fun ω : RewardPath τ α => ∑ t ∈ Finset.range n, collectedReward ω t :=
  Finset.measurable_sum _ fun t _ => measurable_collectedReward t

private theorem measurable_partialAbs (n : ℕ) :
    Measurable fun ω : RewardPath τ α => ∑ t ∈ Finset.range n, ‖collectedReward ω t‖ₑ :=
  Finset.measurable_sum _ fun t _ => (measurable_collectedReward t).eNorm

private theorem measurable_absTotal : Measurable (absTotal (τ := τ) (α := α)) := by
  have h : (absTotal (τ := τ) (α := α)) =
      fun ω => ⨆ n, ∑ t ∈ Finset.range n, ‖collectedReward ω t‖ₑ := by
    funext ω
    exact ENNReal.tsum_eq_iSup_nat
  rw [h]
  exact Measurable.iSup fun n => measurable_partialAbs n

private theorem lintegral_absTotal_pow_le (hprocess : IsRewardProcess P q μ) (j : Fin τ) (k : ℕ)
    {C : ℝ≥0∞} (hC : ∀ n, ∫⁻ z, absOutput n z ^ k ∂pathLaw P q n (Sum.inl j) ≤ C) :
    ∫⁻ ω, absTotal ω ^ k ∂μ j ≤ C := by
  have hmono : Monotone fun n (ω : RewardPath τ α) =>
      (∑ t ∈ Finset.range n, ‖collectedReward ω t‖ₑ) ^ k := fun n m hnm ω =>
    pow_le_pow_left₀ (zero_le) (Finset.sum_le_sum_of_subset (Finset.range_mono hnm)) k
  simp_rw [absTotal, ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_pow]
  rw [lintegral_iSup (fun n => (measurable_partialAbs n).pow_const k) hmono]
  refine iSup_le fun n => ?_
  calc ∫⁻ ω, (∑ t ∈ Finset.range n, ‖collectedReward ω t‖ₑ) ^ k ∂μ j
      = ∫⁻ z, absOutput n z ^ k ∂(μ j).map (pathPrefix n) := by
        rw [lintegral_map ((measurable_absOutput n).pow_const k) (measurable_pathPrefix n)]
        simp_rw [absOutput_pathPrefix]
    _ ≤ C := by rw [map_pathPrefix hprocess j n]; exact hC n

private theorem summable_of_absTotal_lt_top {ω : RewardPath τ α} (h : absTotal ω < ∞) :
    Summable (collectedReward ω) := by
  have h' : ∑' t, ((‖collectedReward ω t‖₊ : NNReal) : ℝ≥0∞) ≠ ∞ := by
    have := h.ne
    unfold absTotal at this
    simpa only [eNorm_eq_nnNorm] using this
  exact Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h')

private theorem norm_partialSum_le {ω : RewardPath τ α} (h : absTotal ω < ∞) (n : ℕ) :
    ‖∑ t ∈ Finset.range n, collectedReward ω t‖ ≤ (absTotal ω).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h.ne ((eNorm_sum_le _ _).trans
    (sum_le_tsum _))

private theorem norm_lifetimeOutput_le {ω : RewardPath τ α} (h : absTotal ω < ∞) :
    ‖lifetimeOutput ω‖ ≤ (absTotal ω).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h.ne eNorm_tsum_le_tsum_eNorm

private theorem integrable_absTotal_pow {j : Fin τ} {k : ℕ}
    (h : ∫⁻ ω, absTotal ω ^ k ∂μ j < ∞) :
    Integrable (fun ω => (absTotal ω).toReal ^ k) (μ j) := by
  have := integrable_toReal_of_lintegral_ne_top
    ((measurable_absTotal (τ := τ) (α := α)).pow_const k).aemeasurable h.ne
  simpa [ENNReal.toReal_pow] using this

private theorem aestronglyMeasurable_lifetimeOutput {j : Fin τ}
    (hfin : ∀ᵐ ω ∂μ j, absTotal ω < ∞) : AEStronglyMeasurable lifetimeOutput (μ j) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (measurable_partialSum n).aestronglyMeasurable)
    (by
      filter_upwards [hfin] with ω hω
      exact (summable_of_absTotal_lt_top hω).hasSum.tendsto_sum_nat)

-- The partial sums of the collected rewards converge almost surely to the lifetime output, and an
-- integrable function with finite moments of every order dominates all of them.
theorem exists_dominating_partialSum_collectedReward
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) (j : Fin τ) :
    ∃ D : RewardPath τ α → ℝ, (∀ k : ℕ, Integrable (fun ω => D ω ^ k) (μ j)) ∧
      ∀ᵐ ω ∂μ j, (∀ n, ‖∑ t ∈ Finset.range n, collectedReward ω t‖ ≤ D ω) ∧
        Tendsto (fun n => ∑ t ∈ Finset.range n, collectedReward ω t) atTop
          (𝓝 (lifetimeOutput ω)) := by
  have hU' : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1 := by
    simpa only [Complex.coe_algebraMap] using hU
  have hΛ : ∀ k, ∫⁻ ω, absTotal ω ^ k ∂μ j < ∞ := by
    intro k
    obtain ⟨C, hC, hCk⟩ := absMoment_bound hprocess hP hU' k
    exact (lintegral_absTotal_pow_le hprocess j k fun n => hCk k le_rfl n (Sum.inl j)).trans_lt
      hC.lt_top
  have hae : ∀ᵐ ω ∂μ j, absTotal ω < ∞ :=
    ae_lt_top measurable_absTotal (by simpa using (hΛ 1).ne)
  refine ⟨fun ω => (absTotal ω).toReal, fun k => integrable_absTotal_pow (hΛ k), ?_⟩
  filter_upwards [hae] with ω hω
  exact ⟨norm_partialSum_le hω, (summable_of_absTotal_lt_top hω).hasSum.tendsto_sum_nat⟩

private theorem fromBlocks_pow (n : ℕ) : ∃ X : Matrix (Fin α) (Fin τ) ℝ,
    PB U M ^ n = Matrix.fromBlocks (U ^ n) 0 X 1 := by
  induction n with
  | zero => exact ⟨0, by simp [PB, Matrix.fromBlocks_one]⟩
  | succ n ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨X * U + M, ?_⟩
    rw [pow_succ, hX, PB, Matrix.fromBlocks_multiply]
    simp [pow_succ]

private theorem measurableSet_state_last (n : ℕ) (s : Fin τ ⊕ Fin α) :
    MeasurableSet {z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) | z.1 (Fin.last n) = s} := by
  change MeasurableSet ((fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
    z.1 (Fin.last n)) ⁻¹' {s})
  exact ((measurable_pi_apply (Fin.last n)).comp measurable_fst) (measurableSet_singleton s)

-- Almost every path reaches a dead state: the probability of being alive at time `n` is the
-- column sum of `Uⁿ`, which tends to `0`.
private theorem ae_absorbed (hprocess : IsRewardProcess (PB U M) q μ)
    (hP : PB U M ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) (j : Fin τ) :
    ∀ᵐ ω ∂μ j, ∃ t a, (ω t).1 = Sum.inr a := by
  have hq := hprocess.1
  have hlim : Tendsto (fun n => ∑ i, ENNReal.ofReal ((U ^ n) i j)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin τ)) fun i _ =>
      ENNReal.tendsto_ofReal
        (summable_pow_apply_of_spectralRadius_map_lt_one U hU i j).tendsto_atTop_zero
    simpa using this
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (zero_le)
  calc μ j {ω | ¬∃ t a, (ω t).1 = Sum.inr a}
      ≤ μ j (⋃ i, {ω | (ω n).1 = Sum.inl i}) := measure_mono fun ω hω => by
        simp only [Set.mem_ofPred_eq, not_exists] at hω
        rcases h : (ω n).1 with i | a
        · exact Set.mem_iUnion.2 ⟨i, h⟩
        · exact absurd h (hω n a)
    _ ≤ ∑ i, μ j {ω | (ω n).1 = Sum.inl i} := measure_iUnion_fintype_le _ _
    _ = ∑ i, ENNReal.ofReal ((U ^ n) i j) := Finset.sum_congr rfl fun i _ => by
        have hpre : {ω : RewardPath τ α | (ω n).1 = Sum.inl i} =
            pathPrefix n ⁻¹' {z | z.1 (Fin.last n) = Sum.inl i} := by
          ext ω
          simp [pathPrefix]
        obtain ⟨X, hX⟩ := fromBlocks_pow (U := U) (M := M) n
        rw [hpre, ← Measure.map_apply (measurable_pathPrefix n) (measurableSet_state_last n _),
          map_pathPrefix hprocess j n, pathLaw_state_last hP.1, hX]
        simp

private theorem integrable_output_pow [∀ i j, IsFiniteMeasure (q i j)] {n k : ℕ}
    {s : Fin τ ⊕ Fin α} (h : ∫⁻ z, absOutput n z ^ k ∂pathLaw P q n s ≠ ∞) :
    Integrable (fun z => output n z ^ k) (pathLaw P q n s) := by
  refine ⟨((measurable_output n).pow_const k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h.lt_top
  rw [eNorm_pow]
  exact pow_le_pow_left₀ zero_le (eNorm_sum_le _ _) k

-- First-step recursion for the moments of the finite-horizon outputs.
private theorem moment_succ (hprocess : IsRewardProcess P q μ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hfin : ∀ n k s, ∫⁻ z, absOutput n z ^ k ∂pathLaw P q n s ≠ ∞) (j : Fin τ) (n m : ℕ) :
    ∫ z, output (n + 1) z ^ m ∂pathLaw P q (n + 1) (Sum.inl j) =
      ∑ s', P s' (Sum.inl j) * ∑ k ∈ Finset.range (m + 1),
        rewardMoments q (m - k) s' (Sum.inl j) * (∫ z, output n z ^ k ∂pathLaw P q n s') *
          (m.choose k : ℝ) := by
  have hq := hprocess.1
  have hterm : ∀ s' k, Integrable
      (fun z : ℝ × ((Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ)) =>
        z.1 ^ (m - k) * output n z.2 ^ k) ((q s' (Sum.inl j)).prod (pathLaw P q n s')) :=
    fun s' k => (integrable_pow hprocess (m - k) s' j).mul_prod
      (integrable_output_pow (hfin n k s'))
  have hexp : ∀ z : ℝ × ((Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ)),
      output (n + 1) (consStep (Sum.inl j) z) ^ m =
        ∑ k ∈ Finset.range (m + 1), z.1 ^ (m - k) * output n z.2 ^ k * (m.choose k : ℝ) := by
    intro z
    rw [output_consStep, collect_inl, add_pow]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ s', Integrable (fun z => output (n + 1) (consStep (Sum.inl j) z) ^ m)
      ((q s' (Sum.inl j)).prod (pathLaw P q n s')) := fun s' => by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun k _ => (hterm s' k).mul_const _
  rw [integral_pathLaw_succ hP0 n (Sum.inl j) ((measurable_output (n + 1)).pow_const m) hint]
  refine Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => (hterm s' k).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const]
  congr 1
  exact integral_prod_mul (fun r : ℝ => r ^ (m - k)) (fun z => output n z ^ k)

private theorem moment_inr (hprocess : IsRewardProcess (PB U M) q μ) (a : Fin α) (n k : ℕ) :
    ∫ z, output n z ^ k ∂pathLaw (PB U M) q n (Sum.inr a) = if k = 0 then 1 else 0 := by
  rw [pathLaw_inr hprocess a n, integral_dirac]
  cases k <;> simp [output, collect_inr]

private theorem tendsto_moment (hprocess : IsRewardProcess P q μ) (j : Fin τ) (k : ℕ)
    (hbound : Integrable (fun ω => (absTotal ω).toReal ^ k) (μ j))
    (hfin : ∀ᵐ ω ∂μ j, absTotal ω < ∞) :
    Tendsto (fun n => ∫ z, output n z ^ k ∂pathLaw P q n (Sum.inl j)) atTop
      (𝓝 (lifetimeMoments μ k j)) := by
  have hrw : ∀ n, ∫ z, output n z ^ k ∂pathLaw P q n (Sum.inl j) =
      ∫ ω, (∑ t ∈ Finset.range n, collectedReward ω t) ^ k ∂μ j := by
    intro n
    rw [← map_pathPrefix hprocess j n, integral_map (measurable_pathPrefix n).aemeasurable
      ((measurable_output n).pow_const k).aestronglyMeasurable]
    simp_rw [output_pathPrefix]
  simp_rw [hrw]
  refine tendsto_integral_of_dominated_convergence (fun ω => (absTotal ω).toReal ^ k)
    (fun n => ((measurable_partialSum n).pow_const k).aestronglyMeasurable) hbound
    (fun n => ?_) ?_
  · filter_upwards [hfin] with ω hω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_partialSum_le hω n) k
  · filter_upwards [hfin] with ω hω
    exact ((summable_of_absTotal_lt_top hω).hasSum.tendsto_sum_nat).pow k

-- The analytic part: absorption, integrability, and the first-step identity for the moments of
-- the lifetime output, `ρ_m j = ∑_{s'} P(s', j) ∑_k C(m, k) R_{m-k}(s', j) ρ_k(s')` with
-- `ρ_k(s') = [k = 0]` for a dead state `s'`.
private theorem moments_analysis (hprocess : IsRewardProcess (PB U M) q μ)
    (hP : PB U M ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) :
    (∀ j, ∀ᵐ ω ∂μ j, ∃ t a, (ω t).1 = Sum.inr a) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ j, Integrable (fun ω => lifetimeOutput ω ^ k) (μ j)) ∧
    (∀ m j, lifetimeMoments μ m j = ∑ s', PB U M s' (Sum.inl j) *
      ∑ k ∈ Finset.range (m + 1), rewardMoments q (m - k) s' (Sum.inl j) *
        Sum.elim (lifetimeMoments μ k) (fun _ => if k = 0 then 1 else 0) s' *
          (m.choose k : ℝ)) := by
  have hq := hprocess.1
  have hU' : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1 := by
    simpa only [Complex.coe_algebraMap] using hU
  have hfin : ∀ n k s, ∫⁻ z, absOutput n z ^ k ∂pathLaw (PB U M) q n s ≠ ∞ := by
    intro n k s
    obtain ⟨C, hC, hCk⟩ := absMoment_bound hprocess hP hU' k
    exact ne_top_of_le_ne_top hC (hCk k le_rfl n s)
  have hΛ : ∀ k j, ∫⁻ ω, absTotal ω ^ k ∂μ j < ∞ := by
    intro k j
    obtain ⟨C, hC, hCk⟩ := absMoment_bound hprocess hP hU' k
    exact (lintegral_absTotal_pow_le hprocess j k fun n => hCk k le_rfl n (Sum.inl j)).trans_lt
      hC.lt_top
  have hae : ∀ j, ∀ᵐ ω ∂μ j, absTotal ω < ∞ := fun j =>
    ae_lt_top measurable_absTotal (by simpa using (hΛ 1 j).ne)
  have hlim : ∀ k s', Tendsto (fun n => ∫ z, output n z ^ k ∂pathLaw (PB U M) q n s') atTop
      (𝓝 (Sum.elim (lifetimeMoments μ k) (fun _ => if k = 0 then 1 else 0) s')) := by
    intro k s'
    cases s' with
    | inl i => exact tendsto_moment hprocess i k (integrable_absTotal_pow (hΛ k i)) (hae i)
    | inr a =>
      simp only [moment_inr hprocess a, Sum.elim_inr]
      exact tendsto_const_nhds
  refine ⟨ae_absorbed hprocess hP hU, fun k _ j => ?_, fun m j => ?_⟩
  · refine (integrable_absTotal_pow (hΛ k j)).mono'
      ((aestronglyMeasurable_lifetimeOutput (hae j)).pow k) ?_
    filter_upwards [hae j] with ω hω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_lifetimeOutput_le hω) k
  · have h1 : Tendsto (fun n => ∫ z, output (n + 1) z ^ m ∂pathLaw (PB U M) q (n + 1) (Sum.inl j))
        atTop (𝓝 (lifetimeMoments μ m j)) :=
      (hlim m (Sum.inl j)).comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique h1 ?_
    simp_rw [moment_succ hprocess hP.1 hfin j]
    exact tendsto_finsetSum _ fun s' _ => (tendsto_finsetSum _ fun k _ =>
      ((hlim k s').const_mul _).mul_const _).const_mul _

-- The moments of the output collected over the first `n` transitions tend to the lifetime moments.
theorem tendsto_integral_sum_collectedReward_pow
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) (k : ℕ) (j : Fin τ) :
    Tendsto (fun n => ∫ ω, (∑ t ∈ Finset.range n, collectedReward ω t) ^ k ∂μ j) atTop
      (𝓝 (lifetimeMoments μ k j)) := by
  have hU' : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1 := by
    simpa only [Complex.coe_algebraMap] using hU
  have hΛ : ∀ k, ∫⁻ ω, absTotal ω ^ k ∂μ j < ∞ := by
    intro k
    obtain ⟨C, hC, hCk⟩ := absMoment_bound hprocess hP hU' k
    exact (lintegral_absTotal_pow_le hprocess j k fun n => hCk k le_rfl n (Sum.inl j)).trans_lt
      hC.lt_top
  have hae : ∀ᵐ ω ∂μ j, absTotal ω < ∞ :=
    ae_lt_top measurable_absTotal (by simpa using (hΛ 1).ne)
  refine (tendsto_moment hprocess j k (integrable_absTotal_pow (hΛ k)) hae).congr fun n => ?_
  rw [← map_pathPrefix hprocess j n, integral_map (measurable_pathPrefix n).aemeasurable
    ((measurable_output n).pow_const k).aestronglyMeasurable]
  simp_rw [output_pathPrefix]

-- The recursion for the moments, entrywise: for `m ≥ 1`,
-- `ρ_m j = ∑_{s'} P(s', j) R_m(s', j) + ∑_{k=1}^{m-1} C(m, k) ∑_i U(i, j) R_{m-k}(i, j) ρ_k(i)
--   + ∑_i U(i, j) ρ_m(i)`.
private theorem moments_recursion (hprocess : IsRewardProcess (PB U M) q μ)
    (hP : PB U M ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) {m : ℕ} (hm : 1 ≤ m) (j : Fin τ) :
    lifetimeMoments μ m j = ∑ s', PB U M s' (Sum.inl j) * rewardMoments q m s' (Sum.inl j) +
      ∑ k ∈ Finset.Icc 1 (m - 1), (m.choose k : ℝ) * ∑ i, U i j *
        rewardMoments q (m - k) (Sum.inl i) (Sum.inl j) * lifetimeMoments μ k i +
      ∑ i, U i j * lifetimeMoments μ m i := by
  have hq := hprocess.1
  have hμ := hprocess.2.1
  obtain ⟨-, -, hlim⟩ := moments_analysis hprocess hP hU
  have hR0 : ∀ s' (j : Fin τ), rewardMoments q 0 s' (Sum.inl j) = 1 := fun s' j => by
    simp [rewardMoments]
  have hρ0 : ∀ i, lifetimeMoments μ 0 i = 1 := fun i => by simp [lifetimeMoments]
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range (m + 1), f k =
      f 0 + ∑ k ∈ Finset.Icc 1 (m - 1), f k + f m := by
    intro f
    have hIcc : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by ext k; simp; omega
    rw [Finset.sum_range_succ, hIcc, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hswap : ∑ i, U i j * ∑ k ∈ Finset.Icc 1 (m - 1),
      rewardMoments q (m - k) (Sum.inl i) (Sum.inl j) * lifetimeMoments μ k i *
        (m.choose k : ℝ) =
      ∑ k ∈ Finset.Icc 1 (m - 1), (m.choose k : ℝ) * ∑ i, U i j *
        rewardMoments q (m - k) (Sum.inl i) (Sum.inl j) * lifetimeMoments μ k i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  calc lifetimeMoments μ m j
      = ∑ s', PB U M s' (Sum.inl j) * (rewardMoments q m s' (Sum.inl j) +
          ∑ k ∈ Finset.Icc 1 (m - 1), rewardMoments q (m - k) s' (Sum.inl j) *
            Sum.elim (lifetimeMoments μ k) (fun _ => if k = 0 then (1 : ℝ) else 0) s' *
              (m.choose k : ℝ) +
          Sum.elim (lifetimeMoments μ m) (fun _ => if m = 0 then (1 : ℝ) else 0) s') := by
        rw [hlim m j]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [hsplit]
        congr 1
        cases s' <;> simp [hR0, hρ0]
    _ = ∑ i, U i j * (rewardMoments q m (Sum.inl i) (Sum.inl j) +
          ∑ k ∈ Finset.Icc 1 (m - 1), rewardMoments q (m - k) (Sum.inl i) (Sum.inl j) *
            lifetimeMoments μ k i * (m.choose k : ℝ) + lifetimeMoments μ m i) +
        ∑ a, M a j * rewardMoments q m (Sum.inr a) (Sum.inl j) := by
        rw [Fintype.sum_sum_type]
        have hm0 : m ≠ 0 := by omega
        simp [PB, hm0]
    _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [PB, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, mul_add,
          Finset.sum_add_distrib]
        rw [hswap]
        ring

-- `hτ` and `hα` belong to the statement; the proof does not use them.
set_option linter.unusedVariables false in
/-- **Moments of lifetime reproductive output.** For a finite absorbing Markov reward process,
almost every trajectory is absorbed, every power of the lifetime output is integrable, the
fundamental matrix `N = (1 − U)⁻¹` inverts `1 − U`, the first moment is
`ρ₁ = Nᵀ Z (P ∘ R₁)ᵀ 1`, and the raw moments satisfy the binomial recurrence
`ρ_m = Nᵀ [Z (P ∘ R_m)ᵀ 1 + ∑_{k=1}^{m-1} (m choose k) (U ∘ R̃_{m-k})ᵀ ρ_k]`, where `R_k` holds the
`k`-th reward moments and `R̃_k` their living block. Rewards on fatal transitions count.
Here the process has at least one living and at least one dead state (`0 < τ`, `0 < α`), the
column-stochastic transition matrix `P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of
a living state has finite moments of every positive order.

Sources: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13),
https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell,
"Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis",
Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24),
https://doi.org/10.1007/s12080-017-0335-2. -/
theorem lifetime_reproductive_output_moments
    (τ α : ℕ) (hτ : 0 < τ) (hα : 0 < α)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let P := Matrix.fromBlocks U 0 M 1
    let Z : Matrix (Fin τ) (Fin τ ⊕ Fin α) ℝ :=
      fun i s => match s with
      | Sum.inl j => if i = j then 1 else 0
      | Sum.inr _ => 0
    let R := rewardMoments q
    let livingR := fun k => Z * R k * Z.transpose
    let N := (1 - U)⁻¹
    let ρ := lifetimeMoments μ
    (∀ j, ∀ᵐ ω ∂μ j, ∃ t a, (ω t).1 = Sum.inr a) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ j, Integrable (fun ω => lifetimeOutput ω ^ k) (μ j)) ∧
    ((1 - U) * N = 1 ∧ N * (1 - U) = 1) ∧
    (ρ 1 = N.transpose.mulVec (Z.mulVec ((P ⊙ R 1).transpose.mulVec 1))) ∧
    (∀ m : ℕ, 1 ≤ m →
      ρ m = N.transpose.mulVec
        (Z.mulVec ((P ⊙ R m).transpose.mulVec 1) +
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (m.choose k : ℝ) • ((U ⊙ livingR (m - k)).transpose.mulVec (ρ k)))) := by
  intro P Z R livingR N ρ
  have hq := hprocess.1
  have hU' : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1 := by
    simpa only [Complex.coe_algebraMap] using hU
  have hdet : IsUnit (1 - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hU')
  have hN1 : (1 - U) * N = 1 := Matrix.mul_nonsing_inv _ hdet
  have hN2 : N * (1 - U) = 1 := Matrix.nonsing_inv_mul _ hdet
  obtain ⟨habs, hint, -⟩ := moments_analysis (q := q) hprocess hP hU
  have hZ : ∀ (v : Fin τ ⊕ Fin α → ℝ) (j : Fin τ), Z.mulVec v j = v (Sum.inl j) := by
    intro v j
    simp [Z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hZmul : ∀ (A : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ) i s,
      (Z * A) i s = A (Sum.inl i) s := by
    intro A i s
    rw [Matrix.mul_apply]
    exact hZ (fun x => A x s) i
  have hmulZT : ∀ (B : Matrix (Fin τ) (Fin τ ⊕ Fin α) ℝ) i j,
      (B * Z.transpose) i j = B i (Sum.inl j) := by
    intro B i j
    rw [Matrix.mul_apply, ← hZ (B i) j]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hliving : ∀ k i j, livingR k i j = R k (Sum.inl i) (Sum.inl j) := by
    intro k i j
    change (Z * R k * Z.transpose) i j = _
    rw [hmulZT, hZmul]
  have hmain : ∀ m : ℕ, 1 ≤ m → ρ m = N.transpose.mulVec
      (Z.mulVec ((P ⊙ R m).transpose.mulVec 1) +
        ∑ k ∈ Finset.Icc 1 (m - 1),
          (m.choose k : ℝ) • ((U ⊙ livingR (m - k)).transpose.mulVec (ρ k))) := by
    intro m hm
    have key : (1 - U).transpose.mulVec (ρ m) = Z.mulVec ((P ⊙ R m).transpose.mulVec 1) +
        ∑ k ∈ Finset.Icc 1 (m - 1),
          (m.choose k : ℝ) • ((U ⊙ livingR (m - k)).transpose.mulVec (ρ k)) := by
      funext j
      have h : ρ m j = ∑ s', P s' (Sum.inl j) * R m s' (Sum.inl j) +
          ∑ k ∈ Finset.Icc 1 (m - 1), (m.choose k : ℝ) * ∑ i, U i j *
            R (m - k) (Sum.inl i) (Sum.inl j) * ρ k i +
          ∑ i, U i j * ρ m i := moments_recursion (q := q) hprocess hP hU hm j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hZ]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.hadamard_apply,
        hliving, Pi.one_apply, mul_one, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul,
        one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      linear_combination h
    rw [← key, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hN1, Matrix.transpose_one,
      Matrix.one_mulVec]
  refine ⟨habs, hint, ⟨hN1, hN2⟩, ?_, hmain⟩
  have h1 := hmain 1 le_rfl
  rw [show Finset.Icc 1 (1 - 1) = ∅ by simp, Finset.sum_empty, add_zero] at h1
  exact h1

end Domains.Biology.Demography.LifetimeReproductiveOutput
