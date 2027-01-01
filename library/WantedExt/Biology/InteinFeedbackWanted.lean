/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.InteinFeedback

/-!
# Robust perfect adaptation from intein-charge conservation

The deterministic and stochastic statements concern the same charge and rate coefficients.
`Biology.InteinFeedback.deterministic_adaptation` proves the deterministic conjunct.
-/

public section

namespace Biology.InteinFeedback

open Filter Topology MeasureTheory
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNLLN
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

/-- **Ergodicity of a stochastic reaction network on a closed state space.** For a network
with finitely many species and reactions, $\Lambda$ is a set of molecule count vectors closed
under reactions of positive propensity. The probability mass function $\pi$ is supported on
$\Lambda$ and invariant under the jump–hold evolution at every nonnegative time. From every
state in $\Lambda$, jump times tend to infinity almost surely and each state probability
converges to its mass under $\pi$. -/
structure IsErgodicOn {S R : Type*} [Finite S] [Fintype R] (C : StochasticCRN S R)
    (Λ : Set (S → ℕ)) (π : PMF (S → ℕ)) : Prop where
  closed : ∀ x ∈ Λ, ∀ j, 0 < C.propensity j x → C.jump j x ∈ Λ
  supported : π.support ⊆ Λ
  stationary : ∀ t : ℝ, 0 ≤ t → ∀ y,
    ∑' x, π x * C.inputMeasure {ω | C.path x ω t = y} = π y
  nonexplosive : ∀ x ∈ Λ, ∀ᵐ ω ∂C.inputMeasure, Tendsto (C.jumpTime x ω) atTop atTop
  convergence : ∀ x ∈ Λ, ∀ y,
    Tendsto (fun t => C.inputMeasure {ω | C.path x ω t = y}) atTop (𝓝 (π y))

/-- **Robust perfect adaptation from intein-charge conservation.** In an intein feedback
network, $q$ counts active C-terminal minus N-terminal segments, and $\mu,\theta$ are the
nonnegative reference and sensing coefficients with $q^\top\mu$ and $q^\top\theta$ of opposite
strict signs. Each other reaction conserves charge. For any plant parameters and constant
disturbance consistent with these conditions, the following hold.

* In a nonnegative deterministic solution, $q^\top z$ changes by the time integral of
  $q^\top\mu+(q^\top\theta)x_L$ from time zero. If the whole state converges, the plant output
  $x_L$ tends to $-q^\top\mu/(q^\top\theta)>0$.
* For the stochastic reaction network, if the chain is ergodic on a closed state space with
  stationary law $\pi$, the stationary mean of the output exists and equals the same setpoint.

Source: S. Anastassov, M. Filo, C. H. Chang and M. Khammash, *A cybergenetic framework for
engineering intein-mediated integral feedback control systems*, Nat Commun (2023),
Theorem 1, Eqs. (1)–(3), Remarks 1.1–1.2 and Fig. 2 (not read; unverified). -/
theorem_wanted robust_perfect_adaptation (l m r : ℕ) (c n : Fin m → ℕ) (q μ θ : Fin m → ℝ) :
    (∀ (G : ReactionNetwork (Fin (l + 1) ⊕ Fin m) (Fin m ⊕ Fin r))
        (v : Fin m ⊕ Fin r → (Fin (l + 1) ⊕ Fin m → ℝ) → ℝ)
        (x : ℝ → Fin (l + 1) ⊕ Fin m → ℝ),
      IsInteinFeedback id G v c n q μ θ → IsSolution G v x → (∀ t, 0 ≤ t → 0 ≤ x t) →
      (∀ t : ℝ, 0 ≤ t → q ⬝ᵥ (fun i => x t (.inr i)) = q ⬝ᵥ (fun i => x 0 (.inr i)) +
        ∫ s in (0 : ℝ)..t, q ⬝ᵥ μ + (q ⬝ᵥ θ) * x s (.inl (Fin.last l))) ∧
      (∀ y, Tendsto x atTop (𝓝 y) →
        Tendsto (fun t => x t (.inl (Fin.last l))) atTop (𝓝 (-(q ⬝ᵥ μ) / (q ⬝ᵥ θ))) ∧
        0 < -(q ⬝ᵥ μ) / (q ⬝ᵥ θ))) ∧
    (∀ (C : StochasticCRN (Fin (l + 1) ⊕ Fin m) (Fin m ⊕ Fin r))
        (Λ : Set (Fin (l + 1) ⊕ Fin m → ℕ)) (π : PMF (Fin (l + 1) ⊕ Fin m → ℕ)),
      IsInteinFeedback Nat.cast C.network C.propensity c n q μ θ → IsErgodicOn C Λ π →
      HasSum (fun x => (π x).toReal * x (.inl (Fin.last l))) (-(q ⬝ᵥ μ) / (q ⬝ᵥ θ)))

end Biology.InteinFeedback
