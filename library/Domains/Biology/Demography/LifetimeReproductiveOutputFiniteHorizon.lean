/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Demography.LifetimeReproductiveOutput
public import MathlibExt.Probability.MarkovChain.RewardMomentRecursion

/-!
# Finite-horizon moment recursions for reproductive output

An individual moves among $\tau$ living and $\alpha$ dead states of a Markov chain with rewards,
the model of `Domains.Biology.Demography.LifetimeReproductiveOutput`, with column-stochastic
transition matrix $P = \begin{pmatrix} U & 0 \\ M & I_\alpha \end{pmatrix}$. For $t$ transitions to
go, `finiteHorizonMoments μ k t` is the vector $\rho_k(t)$, by current state, of $k$-th moments of
the reward still to be collected. `finite_horizon_moment_recursions` states Caswell's moment
recursions $\rho_k(t + 1) = \sum_{j=0}^{k} \binom{k}{j} (P \circ R_{k-j})^{\mathsf T} \rho_j(t)$,
with $\rho_0 = \mathbf 1$ and $\rho_k(0) = 0$ for $k \ge 1$, their cases $k = 1, 2, 3$, and, when
the spectral radius of $U$ is less than $1$, the convergence of $\rho_k(t)$ as $t \to \infty$ to
the vector of lifetime moments, whose living part is the closed form of
`lifetime_reproductive_output_moments`.

## Implementation notes

Under `μ j` the first `t` states and rewards have the finite-horizon law `pathLaw P q t (inl j)`
(`map_pathPrefix_eq_pathLaw`), and a dead state collects nothing, so `ρ_k(t)` is
`RewardMomentRecursion.pathMoment P q k t`, the moment of the total reward of `t` transitions:
from a living state, rewards out of dead states are `0` almost surely, by the cylinder formula, as
their laws are point masses at `0`; from a dead state, the path stays there and pays nothing
(`pathLaw_of_absorbing`). The recursion is then `pathMoment_succ`. The limit is
`tendsto_integral_sum_collectedReward_pow`, by dominated convergence, and the closed form is
`lifetime_reproductive_output_moments`.

## References

* H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output",
  PLoS ONE 6(6) (2011), e20809, section "Analysis", Proposition 1 and Eqs. (9)–(13).
-/

@[expose] public section

namespace Domains.Biology.Demography.LifetimeReproductiveOutputFiniteHorizon

open MeasureTheory Filter Topology Domains.Biology.Demography.LifetimeReproductiveOutput
open scoped BigOperators ENNReal Matrix
open MathlibExt.Probability.MarkovChain.RewardPathLaw
open MathlibExt.Probability.MarkovChain.RewardMomentRecursion

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- The vector `ρ_k(t)` of `k`-th moments of the reward still to be collected over the next `t`
-- transitions, by current state: at a living state `j`, the integral of
-- `(collectedReward ω 0 + ⋯ + collectedReward ω (t - 1))^k` against `μ j`; at a dead state, `1`
-- for `k = 0` and `0` otherwise.
@[nolint docBlame]
noncomputable def finiteHorizonMoments {τ α : ℕ} (μ : Fin τ → Measure (RewardPath τ α))
    (k t : ℕ) : Fin τ ⊕ Fin α → ℝ :=
  Sum.elim (fun j => ∫ ω, (∑ u ∈ Finset.range t, collectedReward ω u) ^ k ∂μ j)
    fun _ => if k = 0 then 1 else 0

variable {τ α : ℕ} {U : Matrix (Fin τ) (Fin τ) ℝ} {M : Matrix (Fin α) (Fin τ) ℝ}
  {q : Fin τ ⊕ Fin α → Fin τ ⊕ Fin α → Measure ℝ} {μ : Fin τ → Measure (RewardPath τ α)}

private theorem fromBlocks_apply_inr' (s : Fin τ ⊕ Fin α) (a : Fin α) :
    Matrix.fromBlocks U 0 M 1 s (Sum.inr a) = if s = Sum.inr a then 1 else 0 := by
  cases s with
  | inl i => simp
  | inr b => simp [Matrix.one_apply]

-- From a living state, the reward of a transition out of a dead state is `0` almost surely, so
-- the raw rewards are the collected ones.
private theorem ae_reward_eq_collectedReward
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) (j : Fin τ) :
    ∀ᵐ ω ∂μ j, ∀ u, (ω u).2 = collectedReward ω u := by
  obtain ⟨-, -, hdead, -, hcyl⟩ := hprocess
  rw [ae_all_iff]
  intro u
  have hnull : ∀ a : Fin α, μ j {ω | (ω u).1 = Sum.inr a ∧ (ω u).2 ≠ 0} = 0 := by
    intro a
    let B : Fin (u + 1) → Set ℝ := fun v => if v = Fin.last u then {0}ᶜ else Set.univ
    have hB : ∀ v, MeasurableSet (B v) := fun v => by
      by_cases hv : v = Fin.last u <;> simp [B, hv]
    refine measure_mono_null (t := ⋃ x : Fin (u + 2) → Fin τ ⊕ Fin α,
        ⋃ (_ : x (Fin.last u).castSucc = Sum.inr a),
          {ω | (∀ v : Fin (u + 1 + 1), (ω v.val).1 = x v) ∧
            (∀ v : Fin (u + 1), (ω v.val).2 ∈ B v)}) ?_ ?_
    · rintro ω ⟨h1, h2⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun v => (ω v.val).1, by simpa using h1, fun v => rfl, fun v => ?_⟩
      by_cases hv : v = Fin.last u
      · subst hv
        simpa [B] using h2
      · simp [B, hv]
    · refine measure_iUnion_null fun x => measure_iUnion_null fun hx => ?_
      rw [hcyl j (u + 1) x B hB]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (Fin.last u)) ?_)
      simp [B, hx, hdead]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hnull)
  simp only [Set.mem_ofPred_eq] at hω
  rcases h : (ω u).1 with i | a
  · exact absurd (by simp [collectedReward, h]) hω
  · refine Set.mem_iUnion.2 ⟨a, h, fun h0 => hω ?_⟩
    simp [collectedReward, h, h0]

-- The finite-horizon moments are the moments of the total reward under the finite-horizon laws.
private theorem finiteHorizonMoments_eq_pathMoment
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) (k t : ℕ) :
    finiteHorizonMoments μ k t = pathMoment (Matrix.fromBlocks U 0 M 1) q k t := by
  have hq := hprocess.1
  funext s
  cases s with
  | inl j =>
    have hμ := hprocess.2.1 j
    have hmap := map_pathPrefix_eq_pathLaw (μ j) (Sum.inl j) (hprocess.2.2.2.2 j) t
    have hmeas : Measurable fun z : (Fin (t + 1) → Fin τ ⊕ Fin α) × (Fin t → ℝ) =>
        (∑ v, z.2 v) ^ k :=
      (Finset.measurable_sum _ fun v _ => (measurable_pi_apply v).comp measurable_snd).pow_const k
    simp only [finiteHorizonMoments, Sum.elim_inl, pathMoment]
    rw [← hmap, integral_map (measurable_pathPrefix t).aemeasurable hmeas.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_reward_eq_collectedReward hprocess j] with ω hω
    simp only [pathPrefix]
    rw [Fin.sum_univ_eq_sum_range (fun u => (ω u).2)]
    simp_rw [hω]
  | inr a =>
    rw [pathMoment, pathLaw_of_absorbing (Sum.inr a) (fun s => fromBlocks_apply_inr' s a)
      (hprocess.2.2.1 _ a) t, integral_dirac]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [finiteHorizonMoments]
    · simp [finiteHorizonMoments, hk.ne', zero_pow hk.ne']

/-- **Finite-horizon moment recursions for reproductive output.** An individual moves among
$\tau \ge 1$ living and $\alpha \ge 1$ dead states, with transition matrix

$$P = \begin{pmatrix} U & 0 \\ M & I_\alpha \end{pmatrix},$$

whose entry $P(i, j)$ is the probability of moving from state $j$ to state $i$: $U$ is the real
$\tau \times \tau$ block among the living states, $M$ the real $\alpha \times \tau$ block from the
living to the dead states and $I_\alpha$ the identity on the dead states, and $P$ is
column-stochastic (nonnegative entries, each column summing to $1$). Let the spectral radius of
$U$ be less than $1$. The transition from $j$ to $i$ pays a reward with law $q(i, j)$, a
probability measure on $\mathbb R$: the point mass at $0$ when $j$ is dead, and one with finite
moments of every positive order when $j$ is living. For each living state $j$, let $\mu_j$ be a
probability measure on the paths $(x_0, r_0), (x_1, r_1), \dots$ of states and rewards under
which, for every $n$, all states $y_0, \dots, y_n$ and all measurable sets $B_0, \dots, B_{n-1}$,
the paths with $x_u = y_u$ for $u \le n$ and $r_u \in B_u$ for $u < n$ have measure
$[y_0 = j] \prod_{u<n} P(y_{u+1}, y_u)\, q(y_{u+1}, y_u)(B_u)$, where $[y_0 = j]$ is $1$ if
$y_0 = j$ and $0$ otherwise. The reward collected at time $u$ is $r_u$ if $x_u$ is living and $0$
if it is dead. Let $R_k$ be the matrix of $k$-th reward moments,
$R_k(i, j) = \int r^k \, dq(i, j)(r)$, let $\mathbf 1$ be the vector of ones, and let $\rho_k(t)$
be the vector, by current state, of $k$-th moments of the reward still to be collected over the
next $t$ transitions: at a living state $j$, the integral against $\mu_j$ of the $k$-th power of
the sum of the rewards collected at times $0, \dots, t - 1$; at a dead state, $1$ for $k = 0$ and
$0$ for $k \ge 1$. Then $\rho_0(t) = \mathbf 1$ for every $t$, $\rho_k(0) = 0$ for $k \ge 1$, and
for all $k$ and $t$

$$\rho_k(t + 1) = \sum_{j=0}^{k} \binom{k}{j} (P \circ R_{k-j})^{\mathsf T} \rho_j(t),$$

where $\circ$ is the entrywise product; in particular

$$\rho_1(t + 1) = (P \circ R_1)^{\mathsf T} \mathbf 1 + P^{\mathsf T} \rho_1(t),$$

$$\rho_2(t + 1) = (P \circ R_2)^{\mathsf T} \mathbf 1 + 2 (P \circ R_1)^{\mathsf T} \rho_1(t)
  + P^{\mathsf T} \rho_2(t),$$

$$\rho_3(t + 1) = (P \circ R_3)^{\mathsf T} \mathbf 1 + 3 (P \circ R_2)^{\mathsf T} \rho_1(t)
  + 3 (P \circ R_1)^{\mathsf T} \rho_2(t) + P^{\mathsf T} \rho_3(t).$$

Let the lifetime output $L$ of a path be the sum of all the rewards it collects, read as $0$ when
they are not summable, and let $\rho_k$ be the vector, by living state $j$, of the integrals of
$L^k$ against $\mu_j$, the $k$-th moments of lifetime reward. As $t \to \infty$, $\rho_k(t)$
converges to the vector equal to $\rho_k$ at the living states and, at the dead states, to $1$
for $k = 0$ and $0$ for $k \ge 1$. For every $m \ge 1$,

$$\rho_m = N^{\mathsf T} \Big[ Z (P \circ R_m)^{\mathsf T} \mathbf 1
  + \sum_{k=1}^{m-1} \binom{m}{k} (U \circ \widetilde R_{m-k})^{\mathsf T} \rho_k \Big],$$

where $N = (I_\tau - U)^{-1}$ with $I_\tau$ the identity on the living states, $Z$ is the
restriction of vectors to the living states and $\widetilde R_k = Z R_k Z^{\mathsf T}$ is the
block of $R_k$ among the living states. By `lifetime_reproductive_output_moments`, $L^k$ is
integrable against each $\mu_j$ for $k \ge 1$, and $I_\tau - U$ is invertible.

Source: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, section "Analysis", Proposition 1 and Eqs. (9)–(13), which
are stated there for a life cycle with one absorbing state (death) and $t = 0, \dots, T - 1$ steps
remaining before a terminal time $T$; the paper notes after Eq. (9) that the mean converges, and
in the section "Discussion" that all the moments converge, as $t \to \infty$, to those of lifetime
reward.
S. F. van Daalen and H. Caswell, "Lifetime reproductive output: individual stochasticity,
variance, and sensitivity analysis", Theoretical Ecology 10 (2017), 355–374, Theorem 1, the closed
form, which is stated there for $\tau$ transient and $\alpha$ absorbing states. The recursions for
arbitrary
$\tau, \alpha \in \mathbb N$ (including the degenerate cases $\tau = 0$ or $\alpha = 0$) and for
$k = 0$ are derived here. -/
theorem finite_horizon_moment_recursions (τ α : ℕ)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let P := Matrix.fromBlocks U 0 M 1
    let R := rewardMoments q
    let ρ := finiteHorizonMoments μ
    let Z : Matrix (Fin τ) (Fin τ ⊕ Fin α) ℝ :=
      fun i s => match s with
      | Sum.inl j => if i = j then 1 else 0
      | Sum.inr _ => 0
    let livingR := fun k => Z * R k * Z.transpose
    let N := (1 - U)⁻¹
    (∀ t, ρ 0 t = 1) ∧
    (∀ k : ℕ, 1 ≤ k → ρ k 0 = 0) ∧
    (∀ k t, ρ k (t + 1) = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) • (P ⊙ R (k - j)).transpose.mulVec (ρ j t)) ∧
    (∀ t, ρ 1 (t + 1) = (P ⊙ R 1).transpose.mulVec 1 + P.transpose.mulVec (ρ 1 t)) ∧
    (∀ t, ρ 2 (t + 1) = (P ⊙ R 2).transpose.mulVec 1 +
      (2 : ℝ) • (P ⊙ R 1).transpose.mulVec (ρ 1 t) + P.transpose.mulVec (ρ 2 t)) ∧
    (∀ t, ρ 3 (t + 1) = (P ⊙ R 3).transpose.mulVec 1 +
      (3 : ℝ) • (P ⊙ R 2).transpose.mulVec (ρ 1 t) +
      (3 : ℝ) • (P ⊙ R 1).transpose.mulVec (ρ 2 t) + P.transpose.mulVec (ρ 3 t)) ∧
    (∀ k, Tendsto (fun t => ρ k t) atTop
      (𝓝 (Sum.elim (lifetimeMoments μ k) fun _ => if k = 0 then 1 else 0))) ∧
    (∀ m : ℕ, 1 ≤ m →
      lifetimeMoments μ m = N.transpose.mulVec
        (Z.mulVec ((P ⊙ R m).transpose.mulVec 1) +
          ∑ k ∈ Finset.Icc 1 (m - 1), (m.choose k : ℝ) •
            ((U ⊙ livingR (m - k)).transpose.mulVec (lifetimeMoments μ k)))) := by
  intro P R ρ Z livingR N
  have hq := hprocess.1
  have hP0 : ∀ i j, 0 ≤ P i j := hP.1
  have hcol : ∀ j, ∑ i, P i j = 1 := (Matrix.mem_colStochastic_iff_sum.1 hP).2
  have hint : ∀ k i s, Integrable (fun r : ℝ => r ^ k) (q i s) := by
    intro k i s
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · cases s with
      | inl j => exact hprocess.2.2.2.1 k hk i j
      | inr a => rw [hprocess.2.2.1 i a]; exact integrable_dirac (by simp)
  have heq : ∀ k t, ρ k t = pathMoment P q k t := finiteHorizonMoments_eq_pathMoment hprocess
  have hrec : ∀ k t, ρ k (t + 1) = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) • (P ⊙ R (k - j)).transpose.mulVec (ρ j t) := by
    intro k t
    simp only [heq]
    exact pathMoment_succ hP0 hint k t
  have hρ0 : ∀ t, ρ 0 t = 1 := fun t => by
    rw [heq]
    funext s
    exact pathMoment_zero_left hP0 hcol t s
  have hPR0 : P ⊙ R 0 = P := by
    ext i j
    simp [Matrix.hadamard_apply, R, rewardMoments]
  refine ⟨hρ0, fun k hk => ?_, hrec, fun t => ?_, fun t => ?_, fun t => ?_, fun k => ?_, ?_⟩
  · rw [heq]
    funext s
    exact pathMoment_zero_right (by omega) s
  · rw [hrec]
    simp [Finset.sum_range_succ, hρ0, hPR0]
  · rw [hrec]
    simp [Finset.sum_range_succ, hρ0, hPR0, Nat.choose]
  · rw [hrec]
    simp [Finset.sum_range_succ, hρ0, hPR0, Nat.choose, add_assoc]
  · refine tendsto_pi_nhds.2 fun s => ?_
    cases s with
    | inl j => exact tendsto_integral_sum_collectedReward_pow hprocess hP hU k j
    | inr a => exact tendsto_const_nhds
  · have h := lifetime_reproductive_output_moments τ α U M hP hU q μ hprocess
    exact h.2.2.2.2

end Domains.Biology.Demography.LifetimeReproductiveOutputFiniteHorizon
