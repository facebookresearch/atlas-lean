/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Vaccination and the infected outputs of the age-structured SIRD system

The open-loop targets concern nonnegative, locally integrable vaccination rates. In contrast,
the quotient feedback is defined for control purposes only until an infectious contact pressure
or a susceptible count vanishes. We ask for local existence there, and a decay estimate uniform
in both the initial state and the length of the regular interval. The estimate uses the initial
slope as well as the initial count, including for a class with no initial infections.
No global continuation of the singular law is presumed.

Relative degree refers to the `2n` interacting variables, not the cumulative recoveries and
deaths. Contacts may vanish. For saturation the roadmap does not specify an interpolation.
We use a family of Lipschitz tapers with a clipping bound that goes to zero at either cutoff
or at zero infection pressure.

For the signed quotient law, `sird_compartment_limits` assumes positive within-class contact
in every class.

The death-only observer result has its own roadmap entry,
*High-gain observer from death counts for the age-structured SIRD model*, and is not stated here.

The attributions and section numbers below come from the ATLAS roadmap, not from an
independent reading of the paper (not read; unverified).
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

variable {n : ℕ} (m : Parameters n)

/-- Sonveaux, Prieur, Besançon and Winkin state that nonnegative vaccination allows forward
evolution in the population box. The existence target asks for a solution on the whole half-line
from each state in the box for nonnegative rates integrable on every finite initial interval.
The rates need not be continuous.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates positive invariance in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_input_exists (u : ℝ → Fin n → ℝ) (hu : ∀ t ≥ 0, ∀ k, 0 ≤ u t k)
    (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T) (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn u x (Ici 0)

/-- Sonveaux, Prieur, Besançon and Winkin state that nonnegative vaccination preserves the
population box. On any `[0,T]` with `T ≥ 0` and nonnegative integrable input, every solution
starting in the box stays there throughout the interval. No solution beyond `T` is assumed.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates positive invariance in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_input_invariance (T : ℝ) (hT : 0 ≤ T) (u : ℝ → Fin n → ℝ)
    (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k) (hint : IntervalIntegrable u volume 0 T)
    (x : ℝ → State n) (h₀ : x 0 ∈ m.box) (hx : m.IsSolutionOn u x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, x t ∈ m.box

/-- Sonveaux, Prieur, Besançon and Winkin state that locally Lipschitz feedback nonnegative
on the population box makes the disease-free equilibria pointwise attractive. From each state
in the box there is a global forward trajectory. Every such trajectory converges to a single
point of the box at which all infected counts and all products of vaccination rate and
susceptible count vanish. The point may depend on the trajectory.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates attractivity in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_feedback_attraction (θ : State n → Fin n → ℝ) (hθ : LocallyLipschitz θ)
    (hpos : ∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    (∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (θ ∘ x) x (Ici 0)) ∧
    ∀ x : ℝ → State n, x 0 = x₀ → m.IsSolutionOn (θ ∘ x) x (Ici 0) → m.TendsToDiseaseFree θ x

/-- Sonveaux, Prieur, Besançon and Winkin state that vaccination strictly lowers the peak
infected count in one class under the following conditions. Start both trajectories at the
same admissible state with at least one infection and `λ M S(0) > N γ`, where `γ` is the
removal rate. Compare a locally integrable nonnegative input positive throughout some `[0,δ]`
with `δ > 0` to no vaccination. Both maxima on the half-line are attained.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates peak reduction in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_peak_reduction (p : Parameters 1) (u : ℝ → Fin 1 → ℝ)
    (hu : ∀ t ≥ 0, 0 ≤ u t 0) (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T)
    (hstart : ∃ δ > 0, ∀ t ∈ Icc 0 δ, 0 < u t 0)
    (x y : ℝ → State 1) (h₀ : x 0 ∈ p.box) (heq : y 0 = x 0) (hi : 1 ≤ (x 0).1.2 0)
    (hs : p.size 0 * p.removal 0 < p.transmission * p.contact 0 0 * (x 0).1.1 0)
    (hx : p.IsSolutionOn u x (Ici 0)) (hy : p.IsSolutionOn 0 y (Ici 0)) :
    ∃ a b : ℝ, IsGreatest ((fun t => (x t).1.2 0) '' Ici 0) a ∧
      IsGreatest ((fun t => (y t).1.2 0) '' Ici 0) b ∧ a < b

/-- Sonveaux, Prieur, Besançon and Winkin state that each infected output has relative degree
two on `𝒟`. At every state its directional derivative along the controlled field is independent
of the input. The directional derivative of its slope is affine in the corresponding input
alone. All diagonal coefficients are nonzero precisely on `𝒟`, where the infected counts and
slopes recover the susceptible counts.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_relative_degree_two (x : State n) :
    (∀ (u : Fin n → ℝ) (k : Fin n),
      HasDerivAt (fun t : ℝ => (x + t • m.field x u).1.2 k) (m.slope x k) 0 ∧
      HasDerivAt (fun t : ℝ => m.slope (x + t • m.field x u) k)
        (m.drift x k + m.coefficient x k * u k) 0) ∧
    ((∀ k, m.coefficient x k ≠ 0) ↔ x ∈ m.domain) ∧
    (x ∈ m.domain → ∀ k, x.1.1 k = (m.slope x k + m.removal k * x.1.2 k) / m.force x.1.2 k)

variable (a : Gains n)

/-- Sonveaux, Prieur, Besançon and Winkin state that the quotient feedback linearizes the
infected dynamics on `𝒟`. The local existence target for this law with positive gains asks for
a solution from every regular admissible state that stays in `𝒟` for some positive time.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_linearizing_local_solution (x₀ : State n) (h₀ : x₀ ∈ m.box ∩ m.domain) :
    ∃ T > 0, ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t ∈ m.domain

/-- Sonveaux, Prieur, Besançon and Winkin state that the quotient feedback gives linear
infected dynamics. Along any solution staying in `𝒟` on `[0,T]` with `T > 0`, each infected
count has derivative `z₂` and `z₂` has derivative `-α₂ z₂ - α₁ I` in that class, with positive
gains. Derivatives at the endpoints are taken from within the interval.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_linearized_infections (T : ℝ) (hT : 0 < T) (x : ℝ → State n)
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T)) (hd : ∀ t ∈ Icc 0 T, x t ∈ m.domain) :
    ∀ k t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => (x s).1.2 k) (m.slope (x t) k) (Icc 0 T) t ∧
      HasDerivWithinAt (fun s => m.slope (x s) k)
        (-(a.α₂ k * m.slope (x t) k) - a.α₁ k * (x t).1.2 k) (Icc 0 T) t

/-- Corrected estimate, derived here. For positive gains and each class `k` there are positive
`C, μ` independent of the initial state and duration. For every `T ≥ 0` and every solution from
the box under the quotient feedback staying in `𝒟` on `[0,T]`, the infected count satisfies
`Iₖ(T) ≤ C (Iₖ(0) + |Iₖ'(0)|) exp(-μ T)`, with the initial slope given by the field.

Source: For the feedback, not the corrected bound, the ATLAS roadmap, *Feedback-linearizing
vaccination law for the age-structured SIRD model*, locates exponential stability in Section 4 of
[C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin, arXiv:2410.19481 (2024)
(not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_exponential_decay (k : Fin n) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → State n, x 0 ∈ m.box →
      m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) → (∀ t ∈ Icc 0 T, x t ∈ m.domain) →
      (x T).1.2 k ≤ C * ((x 0).1.2 k + |m.slope (x 0) k|) * Real.exp (-μ * T)

-- Self-contact matters for this target: a signed input need not preserve the box.
-- For example, with both removal rates γₖ = 2 and both forces equal to I₂, the modes
-- I₁ = exp(-t/2), I₂ = exp(-t) have positive gains (1/4, 1) and (1, 2), respectively.
-- The susceptible counts reconstructed from them are (3/2) exp(t/2) and 1.
/-- Sonveaux, Prieur, Besançon and Winkin state that the susceptible, recovered and deceased
counts converge under the linearizing feedback. The narrower version derived here assumes
positive within-class contact in every class. For positive gains and a solution from the box
under the quotient law staying in `𝒟` for all nonnegative times, all three vectors have
finite limits.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_compartment_limits (hself : ∀ k, 0 < m.contact k k)
    (x : ℝ → State n) (h₀ : x 0 ∈ m.box)
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Ici 0)) (hd : ∀ t ≥ 0, x t ∈ m.domain) :
    ∃ s r d : Fin n → ℝ, Tendsto (fun t => (x t).1.1) atTop (𝓝 s) ∧
      Tendsto (fun t => (x t).2.1) atTop (𝓝 r) ∧ Tendsto (fun t => (x t).2.2) atTop (𝓝 d)

/-- Sonveaux, Prieur, Besançon and Winkin state that the following gains ensure nonnegative
vaccination at every regular state in the box. In each class put `b = maxⱼ γⱼ + ∑ⱼ Mₖⱼ`,
where `γ` is the total removal rate, and take `α₁ > γₖ b` and `α₂ = γₖ + b`. Each solution
under the quotient law from the box stays in the box for as long as it stays in `𝒟`.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates nonnegativity in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_gain_invariance (ha : m.GainCondition a) :
    (∀ y ∈ m.box ∩ m.domain, ∀ k, 0 ≤ m.law a y k) ∧
    ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → State n, x 0 ∈ m.box →
      m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) → (∀ t ∈ Icc 0 T, x t ∈ m.domain) →
      ∀ t ∈ Icc 0 T, x t ∈ m.box

/-- Sonveaux, Prieur, Besançon and Winkin state that a smaller box is forward invariant.
For positive thresholds satisfying `λ (∑ⱼ Mₖⱼ) sₖ ≤ γₖ iₖ` in each class, including zero
contact rows, the initial bounds `S ≤ s`, `I ≤ i` on an admissible state persist throughout
`[0,T]` for any `T ≥ 0` and any integrable nonnegative input on that interval.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates the invariance lemma in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_threshold_invariance (s i : Fin n → ℝ) (hs : ∀ k, 0 < s k)
    (hi : ∀ k, 0 < i k)
    (hb : ∀ k, m.transmission * (∑ j, m.contact k j) * s k ≤ m.removal k * i k)
    (T : ℝ) (hT : 0 ≤ T) (u : ℝ → Fin n → ℝ) (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k)
    (hint : IntervalIntegrable u volume 0 T) (x : ℝ → State n) (h₀ : x 0 ∈ m.box)
    (hsub : (x 0).1.1 ≤ s ∧ (x 0).1.2 ≤ i) (hx : m.IsSolutionOn u x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, (x t).1.1 ≤ s ∧ (x t).1.2 ≤ i

/-- Sonveaux, Prieur, Besançon and Winkin state that saturated feedback with the prescribed
gains keeps the disease-free set pointwise attractive. Here the feedback is Lipschitz, the
gains satisfy the nonnegativity prescription and each class has positive cutoffs whose sum
is below its size. On the box clip the raw law symmetrically at the minimum of a positive cap,
a positive multiple of the smaller cutoff excess (positive part), and a positive multiple of
infection pressure, with fixed multipliers per class. The rates are nonnegative on the box.
From each admissible initial state there is a global solution, and every such solution
converges in all four compartments to one disease-free equilibrium with no continuing
vaccination flow.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates saturated feedback in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem_wanted sird_saturated_attraction (ha : m.GainCondition a) (s i : Fin n → ℝ)
    (cap : ℝ) (θ : State n → Fin n → ℝ) (hsat : m.IsSaturation a s i cap θ)
    (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    (∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) ∧
    (∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (θ ∘ x) x (Ici 0)) ∧
    ∀ x : ℝ → State n, x 0 = x₀ → m.IsSolutionOn (θ ∘ x) x (Ici 0) → m.TendsToDiseaseFree θ x

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
