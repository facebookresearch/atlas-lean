/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Bayesian.StochasticAcceptance

/-!
# Tempered, importance-weighted acceptance in sequential ABC

A sequential ABC iteration draws parameters from a proposal, simulates, accepts with a tempered
probability capped at one, and weights each accepted particle by the tempered likelihood over the
acceptance probability times the prior over the proposal. When the proposal covers the prior, the
weighted accepted parameters follow the tempered posterior for every positive acceptance constant.
A temperature schedule that decays at least geometrically and stops at one reaches one after
finitely many iterations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-- **Importance-weighted acceptance targets the tempered posterior.** Let $c_t > 0$ be arbitrary
and $T_t \ge 1$ (the page's temperatures). Draw $\theta \sim g_t$, simulate
$y \sim p(y \mid \theta)$, accept with probability
$a_t(y, \theta) = \min[(\pi(D \mid y, \theta)/c_t)^{1/T_t}, 1]$, and give an accepted particle
the weight $w_t(y, \theta) \propto \pi(D \mid y, \theta)^{1/T_t} / a_t(y, \theta)$ times
$\pi(\theta)/g_t(\theta)$. Then the weighted accepted particles target the tempered distribution
with density proportional to $\int \pi(D \mid y, \theta)^{1/T_t} p(y \mid \theta) \pi(\theta) dy$.
In particular $c_t$ need not bound the noise density.

Conventions, as in `exact_noisy_abc`: parameters and outputs live in measurable spaces, the
simulator $p(y \mid \theta)$ is an s-finite kernel `κ`, and `L (θ, y)` is the jointly measurable
measurement density $\pi(D \mid y, \theta)$ at the observed data. The prior and the proposal have
measurable densities `prior` and `proposal` with respect to an s-finite measure `ν`. Acceptance is
an independent uniform draw `u ≤ a_t`. The left side is the law of the accepted parameters
weighted by $w_t$; the right side is the tempered target, unnormalized, which fixes the weights'
constant of proportionality. The page leaves implicit that the proposal covers the prior: where
$g_t(\theta) = 0$ the weight's ratio $\pi(\theta)/g_t(\theta)$ is undefined, and the statement
assumes $\pi(\theta) = 0$ there (`hsupp`).

Source: as stated on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-reaction-networks/stochastic-and-inverse-systems-biology/`
`exact-abc-with-measurement-noise/`
`tempered-importance-weighted-acceptance-in-sequential-abc.md`, which credits
[Y. Schälte and J. Hasenauer, *Efficient exact inference for dynamical systems with noisy
measurements using sequential approximate Bayesian computation* (Section 2.5, Eq. (1); Section 2.6,
Theorem 2, Eq. (2))][schalte2020efficient] (not read; unverified). -/
theorem tempered_importance_weighted_abc {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (ν : Measure Θ) [SFinite ν] (prior proposal : Θ → ℝ≥0) (hprior : Measurable prior)
    (hproposal : Measurable proposal) (hsupp : ∀ θ, proposal θ = 0 → prior θ = 0)
    (κ : Kernel Θ Y) [IsSFiniteKernel κ] (L : Θ × Y → ℝ≥0) (hL : Measurable L)
    {c : ℝ≥0} (hc : 0 < c) {T : ℝ} (hT : 1 ≤ T) :
    let a : Θ × Y → I := fun z ↦ ⟨(min ((L z / c) ^ (1 / T)) 1 : ℝ≥0), NNReal.coe_nonneg _,
      by exact_mod_cast min_le_right _ _⟩
    let w : Θ × Y → ℝ≥0∞ := fun z ↦
      ((L z ^ (1 / T) : ℝ≥0) : ℝ≥0∞) / ENNReal.ofReal (a z : ℝ) * (prior z.1 / proposal z.1)
    let P := ((ν.withDensity (fun θ ↦ proposal θ)) ⊗ₘ κ).prod (volume : Measure I)
    let A := {z : (Θ × Y) × I | z.2 ≤ a z.1}
    ((P.restrict A).fst.withDensity w).fst =
      ν.withDensity (fun θ ↦ (∫⁻ y, ((L (θ, y) ^ (1 / T) : ℝ≥0) : ℝ≥0∞) ∂κ θ) * prior θ) := by
  intro a w P A
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hw : Measurable w := by dsimp [w, a]; fun_prop
  have hpair := Measure.fst_restrict_uniform_threshold
    ((ν.withDensity (fun θ ↦ proposal θ)) ⊗ₘ κ) ha
  have hofa : Measurable (fun z ↦ ENNReal.ofReal (a z : ℝ)) := by fun_prop
  rw [hpair, ← withDensity_mul _ hofa hw]
  have hprod : Measurable ((fun z ↦ ENNReal.ofReal (a z : ℝ)) * w) := hofa.mul hw
  rw [Measure.fst_withDensity_compProd _ κ hprod]
  have hint : Measurable (fun θ ↦ ∫⁻ y, ((fun z ↦ ENNReal.ofReal (a z : ℝ)) * w) (θ, y) ∂κ θ) :=
    hprod.lintegral_kernel_prod_right'
  have hprop : Measurable (fun θ ↦ (proposal θ : ℝ≥0∞)) := by fun_prop
  rw [← withDensity_mul _ hprop hint]
  congr 1
  funext θ
  have hpt : ∀ y, ENNReal.ofReal (a (θ, y) : ℝ) * w (θ, y) =
      ((L (θ, y) ^ (1 / T) : ℝ≥0) : ℝ≥0∞) * (prior θ / proposal θ) := by
    intro y
    simp only [w]
    by_cases h0 : ENNReal.ofReal (a (θ, y) : ℝ) = 0
    · have hmin : min ((L (θ, y) / c) ^ (1 / T)) 1 = 0 := by
        have h1 : ENNReal.ofReal (a (θ, y) : ℝ) =
            ((min ((L (θ, y) / c) ^ (1 / T)) 1 : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.ofReal_coe_nnreal
        rw [h1] at h0
        exact_mod_cast h0
      have hpow : (L (θ, y) / c) ^ (1 / T) = 0 := by
        rcases min_eq_iff.mp hmin with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h one_ne_zero
      have hL0 : L (θ, y) = 0 := by
        have := (NNReal.rpow_eq_zero_iff.mp hpow).1
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h hc.ne'
      have hT0 : 0 < T := zero_lt_one.trans_le hT
      have hT' : (1 / T) ≠ 0 := by positivity
      rw [h0, zero_mul, hL0, NNReal.zero_rpow hT']
      simp
    · have htop : ENNReal.ofReal (a (θ, y) : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [← mul_assoc, ENNReal.mul_div_cancel h0 htop]
  have hk : prior θ / (proposal θ : ℝ≥0∞) ≠ ⊤ := by
    by_cases hp : proposal θ = 0
    · simp [hsupp θ hp]
    · exact ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast hp)
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt, lintegral_mul_const' _ _ hk]
  by_cases hp : proposal θ = 0
  · simp [hp, hsupp θ hp]
  · rw [mul_comm, mul_assoc, ENNReal.div_mul_cancel (by exact_mod_cast hp) ENNReal.coe_ne_top]

/-- **A geometric decay guarantees that the temperature reaches one.** The next temperature of the
sequential ABC scheme is the minimum of (i) a temperature matched to a target acceptance rate and
(ii) a geometric decay $T_{t+1} = \alpha T_t$ with $\alpha \in (0, 1)$, which guarantees $T \to 1$.

Conventions: the schedule ends at $T = 1$ (the setting's $T_{n_t} = 1$), so each new temperature is
the page's minimum clipped below at $1$:
$T_{t+1} = \max(1, \min(S_t, \alpha T_t))$, where $S_t$ is the rate-matched temperature, an
arbitrary real number here. The temperatures then equal $1$ from some iteration on, so they reach
$1$ after finitely many iterations and $T_t \to 1$. The page states the minimum without a clip at
$1$.

Source: as stated on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-reaction-networks/stochastic-and-inverse-systems-biology/`
`exact-abc-with-measurement-noise/`
`tempered-importance-weighted-acceptance-in-sequential-abc.md`, which credits
[Y. Schälte and J. Hasenauer, *Efficient exact inference for dynamical systems with noisy
measurements using sequential approximate Bayesian computation* (Section 2.7, Eq. (3),
temperature schemes)][schalte2020efficient] (not read; unverified). -/
theorem eventually_abcTemperature_eq_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (S T : ℕ → ℝ)
    (hstep : ∀ t, T (t + 1) = max 1 (min (S t) (α * T t))) : ∃ t, ∀ s ≥ t, T s = 1 := by
  set M := max 1 (T 0) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have key : ∀ t, T (t + 1) ≤ max 1 (α ^ (t + 1) * M) := by
    intro t
    induction t with
    | zero =>
      rw [hstep 0, zero_add, pow_one]
      exact max_le_max le_rfl ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hα₀.le))
    | succ t ih =>
      rw [hstep (t + 1)]
      refine max_le (le_max_left _ _) ((min_le_right _ _).trans ?_)
      calc α * T (t + 1) ≤ α * max 1 (α ^ (t + 1) * M) := mul_le_mul_of_nonneg_left ih hα₀.le
        _ = max α (α ^ (t + 1 + 1) * M) := by
          rw [mul_max_of_nonneg _ _ hα₀.le, mul_one, pow_succ']; ring_nf
        _ ≤ max 1 (α ^ (t + 1 + 1) * M) := max_le_max hα₁.le le_rfl
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (zero_lt_one.trans_le hM1)) hα₁
  have hn' : α ^ (n + 1) * M < 1 := by
    have h1 : α ^ (n + 1) ≤ α ^ n := pow_le_pow_of_le_one hα₀.le hα₁.le (Nat.le_succ n)
    have h2 : α ^ n * M < 1 := by
      rwa [lt_div_iff₀ (zero_lt_one.trans_le hM1)] at hn
    exact (mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hM1)).trans_lt h2
  have hreach : T (n + 1) = 1 := by
    refine le_antisymm ((key n).trans (max_le le_rfl hn'.le)) ?_
    rw [hstep n]
    exact le_max_left _ _
  refine ⟨n + 1, fun s hs ↦ ?_⟩
  induction s, hs using Nat.le_induction with
  | base => exact hreach
  | succ s _ ih =>
    rw [hstep s, ih, mul_one]
    exact le_antisymm (max_le le_rfl ((min_le_right _ _).trans hα₁.le)) (le_max_left _ _)

end ProbabilityTheory
