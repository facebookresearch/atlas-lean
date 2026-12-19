/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.RewardPathLaw
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Moment recursions for Markov chains with transition rewards

Let $S$ be a finite set of states, $P$ a real matrix on $S$, whose entry $P(s', s)$ is the weight of
a move from $s$ to $s'$, and $q(s', s)$ measures on $\mathbb R$, the measures of the rewards of the
moves. `pathMoment P q k n s` is the integral of $(r_0 + \dots + r_{n-1})^k$, the $k$-th power of
the total reward of the first $n$ moves, against the finite-horizon path measure `pathLaw P q n s`
of the chain started at $s$. Write $R_k$ for the matrix of reward moments,
$R_k(s', s) = \int r^k \, dq(s', s)(r)$, and $\rho_k(n)$ for the vector of the values
`pathMoment P q k n s`. When $P$ has nonnegative entries and the reward measures are probability
measures under which every power of the reward is integrable, conditioning on the first move gives
the moment recursion (`pathMoment_succ`)

$$\rho_k(n + 1) = \sum_{j=0}^{k} \binom{k}{j} (P \circ R_{k-j})^{\mathsf T} \rho_j(n),$$

where $\circ$ is the entrywise product.

## Main definitions

* `pathMoment`: the moments of the total reward over a finite horizon.

## Main results

* `pathMoment_succ`: the moment recursion.

## Implementation notes

The total reward of `n + 1` transitions is the first reward plus the total of the next `n`, so its
`k`-th power expands by the binomial theorem, and `integral_pathLaw_succ` integrates each term
against the first reward's law and the law of the rest of the path. The integrability this needs
comes from finite absolute moments of every order, proved by induction on the horizon. Supporting
public lemmas: `integrable_pathMoment`, `pathMoment_zero_left`, `pathMoment_zero_right`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace MathlibExt.Probability.MarkovChain.RewardMomentRecursion

open MathlibExt.Probability.MarkovChain.RewardPathLaw

variable {S : Type*} [MeasurableSpace S]

/-- **Moments of the total reward of a Markov chain over a finite horizon.** Let $S$ be a finite
set of states, let $P$ be a real matrix on $S$, whose entry $P(s', s)$ is the weight of a move from
$s$ to $s'$ and is read as $0$ where it is negative, and let $q(s', s)$ be measures on
$\mathbb R$, the measures of the rewards of the moves. For an order $k$, a horizon $n$ and a
starting state $s$, the moment of order $k$ of the total reward over $n$ moves from $s$ is the
integral of $(r_0 + \dots + r_{n-1})^k$, the $k$-th power of the total reward of the first $n$
moves, against the finite-horizon path measure of the chain started at $s$. That measure lives on
the states $x_0, \dots, x_n$ and the rewards $r_0, \dots, r_{n-1}$: for $n = 0$ it is the point
mass at the path that consists of $s$ alone, and for $n + 1$ it is the sum over $s'$ of $P(s', s)$
times the image of the product of $q(s', s)$ (the first reward) and the path measure of horizon $n$
from $s'$ (the rest of the path) under putting $s$ in front of the states and the first reward in
front of the rewards.

Source: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, section "Analysis", Eqs. (4)–(9), the moments of the reward
still to be accumulated with $n$ steps remaining before a terminal time, which are defined there
for an absorbing chain whose absorbing state pays nothing; the form for any real matrix and any
reward measures is introduced here. -/
noncomputable def pathMoment [Fintype S] (P : Matrix S S ℝ) (q : S → S → Measure ℝ) (k n : ℕ)
    (s : S) : ℝ :=
  ∫ z, (∑ t, z.2 t) ^ k ∂pathLaw P q n s

variable {P : Matrix S S ℝ} {q : S → S → Measure ℝ}

private theorem measurable_total (n : ℕ) :
    Measurable fun z : (Fin (n + 1) → S) × (Fin n → ℝ) => ∑ t, z.2 t :=
  Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).comp measurable_snd

omit [MeasurableSpace S] in
private theorem total_consStep (s : S) (n : ℕ) (z : ℝ × ((Fin (n + 1) → S) × (Fin n → ℝ))) :
    ∑ t, (consStep s z).2 t = z.1 + ∑ t, z.2.2 t := by
  simp [consStep, Fin.sum_univ_succ]

omit [MeasurableSpace S] in
private theorem absTotal_consStep (s : S) (n : ℕ) (z : ℝ × ((Fin (n + 1) → S) × (Fin n → ℝ))) :
    ∑ t, ‖(consStep s z).2 t‖ₑ = ‖z.1‖ₑ + ∑ t, ‖z.2.2 t‖ₑ := by
  simp [consStep, Fin.sum_univ_succ]

omit [MeasurableSpace S] in
private theorem lintegral_enorm_pow_lt_top (hq : ∀ k i j, Integrable (fun r : ℝ => r ^ k) (q i j))
    (p : ℕ) (i j : S) : ∫⁻ r, ‖r‖ₑ ^ p ∂q i j < ∞ := by
  have h := (hq p i j).2
  rw [hasFiniteIntegral_iff_eNorm] at h
  simpa [eNorm_pow] using h

variable [Fintype S]

-- Every absolute moment of the total reward over a finite horizon is finite.
private theorem lintegral_absTotal_pow_lt_top [∀ i j, IsFiniteMeasure (q i j)]
    (hq : ∀ k i j, Integrable (fun r : ℝ => r ^ k) (q i j))
    (n k : ℕ) (s : S) : ∫⁻ z, (∑ t, ‖z.2 t‖ₑ) ^ k ∂pathLaw P q n s < ∞ := by
  induction n generalizing k s with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, lintegral_const, pathLaw, measure_univ,
      mul_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp [zero_pow hk.ne']
  | succ n ih =>
    have hmeas : Measurable fun z : (Fin (n + 2) → S) × (Fin (n + 1) → ℝ) =>
        (∑ t, ‖z.2 t‖ₑ) ^ k :=
      (Finset.measurable_sum _ fun t _ =>
        ((measurable_pi_apply t).comp measurable_snd).eNorm).pow_const k
    rw [lintegral_pathLaw_succ n s hmeas]
    refine ENNReal.sum_lt_top.2 fun s' _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hexp : ∀ z : ℝ × ((Fin (n + 1) → S) × (Fin n → ℝ)),
        (∑ t, ‖(consStep s z).2 t‖ₑ) ^ k = ∑ l ∈ range (k + 1),
          ‖z.1‖ₑ ^ (k - l) * (∑ t, ‖z.2.2 t‖ₑ) ^ l * (k.choose l : ℝ≥0∞) := by
      intro z
      rw [absTotal_consStep, add_comm, add_pow]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hm : ∀ l, Measurable fun z : ℝ × ((Fin (n + 1) → S) × (Fin n → ℝ)) =>
        ‖z.1‖ₑ ^ (k - l) * (∑ t, ‖z.2.2 t‖ₑ) ^ l :=
      fun l => ((measurable_fst.eNorm).pow_const _).mul
        (((Finset.measurable_sum _ fun t _ =>
          ((measurable_pi_apply t).comp measurable_snd).eNorm).pow_const l).comp measurable_snd)
    simp_rw [hexp]
    rw [lintegral_finsetSum _ fun l _ => (hm l).mul_const _]
    refine ENNReal.sum_lt_top.2 fun l _ => ?_
    have hf : AEMeasurable (fun r : ℝ => ‖r‖ₑ ^ (k - l)) (q s' s) :=
      (measurable_id.eNorm.pow_const _).aemeasurable
    have hg : AEMeasurable (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) => (∑ t, ‖w.2 t‖ₑ) ^ l)
        (pathLaw P q n s') :=
      ((Finset.measurable_sum _ fun t _ =>
        ((measurable_pi_apply t).comp measurable_snd).eNorm).pow_const l).aemeasurable
    rw [lintegral_mul_const _ (hm l), lintegral_prod_mul hf hg]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (lintegral_enorm_pow_lt_top hq _ _ _) (ih l s'))
      (ENNReal.natCast_lt_top _)

-- The powers of the total reward over a finite horizon are integrable.
theorem integrable_pathMoment [∀ i j, IsFiniteMeasure (q i j)]
    (hq : ∀ k i j, Integrable (fun r : ℝ => r ^ k) (q i j))
    (n k : ℕ) (s : S) :
    Integrable (fun z : (Fin (n + 1) → S) × (Fin n → ℝ) => (∑ t, z.2 t) ^ k) (pathLaw P q n s) := by
  refine ⟨((measurable_total n).pow_const k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (lintegral_absTotal_pow_lt_top hq n k s)
  rw [eNorm_pow]
  exact pow_le_pow_left₀ zero_le (eNorm_sum_le _ _) k

-- Over no transitions the total reward is `0`.
theorem pathMoment_zero_right {k : ℕ} (hk : k ≠ 0) (s : S) : pathMoment P q k 0 s = 0 := by
  simp [pathMoment, pathLaw, hk]

-- The `0`-th moment is the total mass, `1` for a column-stochastic matrix and probability reward
-- laws.
theorem pathMoment_zero_left [∀ i j, IsProbabilityMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    (hcol : ∀ j, ∑ i, P i j = 1)
    (n : ℕ) (s : S) : pathMoment P q 0 n s = 1 := by
  have := isProbabilityMeasure_pathLaw (q := q) hP hcol n s
  simp [pathMoment]

/-- **Moment recursion for a Markov chain with transition rewards.** Let $S$ be a finite set of
states, let $P$ be a real matrix on $S$ with nonnegative entries, whose entry $P(s', s)$ is the
weight of a move from $s$ to $s'$, and let $q(s', s)$ be probability measures on $\mathbb R$, the
laws of the rewards of the moves, under which every power $r^k$ of the reward is integrable. Write
$R_k$ for the matrix of $k$-th reward moments, $R_k(s', s) = \int r^k \, dq(s', s)(r)$, and
$\rho_k(n)$ for the vector whose entry at $s$ is the integral of $(r_0 + \dots + r_{n-1})^k$, the
$k$-th power of the total reward of the first $n$ moves, against the finite-horizon path measure
of the chain started at $s$. That measure lives on the states $x_0, \dots, x_n$ and the rewards
$r_0, \dots, r_{n-1}$: for $n = 0$ it is the point mass at the path that consists of $s$ alone,
and for $n + 1$ it is the sum over $s'$ of $P(s', s)$ times the image of the product of $q(s', s)$
(the first reward) and the path measure of horizon $n$ from $s'$ (the rest of the path) under
putting $s$ in front of the states and the first reward in front of the rewards. Then for every
order $k$ and horizon $n$,

$$\rho_k(n + 1) = \sum_{j=0}^{k} \binom{k}{j} (P \circ R_{k-j})^{\mathsf T} \rho_j(n),$$

where $\circ$ is the entrywise product.

Source: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, section "Analysis", Proposition 1, Eq. (13), which is
stated there for the column-stochastic matrix of an absorbing chain whose absorbing state pays
nothing, with $n = 0, \dots, T - 1$ steps remaining before a terminal time $T$; the statement for
any matrix with nonnegative entries and every horizon is derived here. -/
theorem pathMoment_succ [∀ i j, IsProbabilityMeasure (q i j)] (hP : ∀ i j, 0 ≤ P i j)
    (hq : ∀ k i j, Integrable (fun r : ℝ => r ^ k) (q i j)) (k n : ℕ) :
    let R : ℕ → Matrix S S ℝ := fun m i j => ∫ r, r ^ m ∂q i j
    pathMoment P q k (n + 1) = ∑ j ∈ range (k + 1),
      (k.choose j : ℝ) • (P ⊙ R (k - j))ᵀ *ᵥ pathMoment P q j n := by
  intro R
  funext s
  have hterm : ∀ s' j, Integrable
      (fun z : ℝ × ((Fin (n + 1) → S) × (Fin n → ℝ)) => z.1 ^ (k - j) * (∑ t, z.2.2 t) ^ j)
      ((q s' s).prod (pathLaw P q n s')) :=
    fun s' j => (hq (k - j) s' s).mul_prod (integrable_pathMoment hq n j s')
  have hexp : ∀ z : ℝ × ((Fin (n + 1) → S) × (Fin n → ℝ)),
      (∑ t, (consStep s z).2 t) ^ k =
        ∑ j ∈ range (k + 1), z.1 ^ (k - j) * (∑ t, z.2.2 t) ^ j * (k.choose j : ℝ) := by
    intro z
    rw [total_consStep, add_comm, add_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ s', Integrable (fun z => (∑ t, (consStep s z).2 t) ^ k)
      ((q s' s).prod (pathLaw P q n s')) := fun s' => by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun j _ => (hterm s' j).mul_const _
  rw [pathMoment, integral_pathLaw_succ hP n s ((measurable_total (n + 1)).pow_const k) hint]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.hadamard_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ => (hterm s' j).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_prod_mul (fun r : ℝ => r ^ (k - j))
    (fun w : (Fin (n + 1) → S) × (Fin n → ℝ) => (∑ t, w.2 t) ^ j)]
  simp only [R, pathMoment]
  ring

end MathlibExt.Probability.MarkovChain.RewardMomentRecursion
