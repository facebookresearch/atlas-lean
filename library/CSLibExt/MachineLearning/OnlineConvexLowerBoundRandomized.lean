/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineConvexLowerBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Lower bound for online convex optimization against randomized algorithms

`CSLibExt.MachineLearning.OnlineConvexLowerBound` proves that every deterministic online
algorithm with plays in `[-D / 2, D / 2]` has regret at least `(D * G / 2) * √(T / 3)` on some
sign sequence `σ`, against the linear losses `x ↦ σ_t * G * x` (`oco_lower_bound`). This file
proves the same bound for randomized algorithms against an oblivious adversary: a randomized
algorithm is a finite family `A ω` of deterministic algorithms, the seed `ω` being drawn with
probability `w ω` independently of the signs, and some sign sequence forces expected regret
`∑ ω, w ω * regret T (A ω) D G σ` at least `(D * G / 2) * √(T / 3)`
(`oco_lower_bound_randomized`).

## Implementation notes

The losses are linear and the comparator does not depend on the seed, so the expected regret on
`σ` is the regret of the mean algorithm, which plays `∑ ω, w ω * A ω t s` at round `t` after the
signs `s`. The mean algorithm is deterministic and sees only the earlier signs, so
`oco_lower_bound`, applied to it, gives the bound.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineConvexLowerBound

variable {Ω : Type*} [Fintype Ω]

-- The expected regret of a randomized algorithm is the regret of its mean algorithm.
private theorem sum_mul_regret_eq (T : ℕ) (A : Ω → ∀ t : ℕ, (Fin t → Bool) → ℝ) (w : Ω → ℝ)
    (D G : ℝ) (hw1 : ∑ ω, w ω = 1) (σ : Fin T → Bool) :
    ∑ ω, w ω * regret T (A ω) D G σ =
      regret T (fun t s => ∑ ω, w ω * A ω t s) D G σ := by
  have hplay : ∀ t, playAt T (fun t s => ∑ ω, w ω * A ω t s) σ t =
      ∑ ω, w ω * playAt T (A ω) σ t := fun _ => rfl
  simp only [regret, hplay, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω _ => by ring
  · rw [← Finset.sum_mul, hw1, one_mul]

/-- **Lower bound for online convex optimization against randomized algorithms.** Let $T > 0$,
$D > 0$ and $G > 0$. A deterministic online algorithm $A$ chooses its play $x_t \in \mathbb{R}$ at
each round $t = 1, \dots, T$ as a function of the signs of the earlier rounds. Its regret on a sign
sequence $\sigma \in \{\pm 1\}^T$ is its total loss on the linear losses $x \mapsto \sigma_t G x$
minus that of the best fixed point of $[-D/2, D/2]$, namely

$$\mathrm{regret}_A(\sigma) = \sum_{t=1}^{T} \sigma_t G x_t +
  \frac{DG}{2} \left| \sum_{t=1}^{T} \sigma_t \right|.$$

A randomized algorithm runs one of finitely many deterministic online algorithms $A_\omega$, all
with plays in $[-D/2, D/2]$, the index $\omega$ being drawn with probability $w_\omega$
($w_\omega \ge 0$, $\sum_\omega w_\omega = 1$) independently of the signs. Then there is a sign
sequence $\sigma \in \{\pm 1\}^T$ on which its expected regret satisfies

$$\sum_\omega w_\omega \, \mathrm{regret}_{A_\omega}(\sigma) \ge \frac{DG}{2} \sqrt{\frac{T}{3}}.$$

The hypotheses $T > 0$, $|x_t| \le D/2$ and $w_\omega \ge 0$ describe the setting; the bound holds
without them.

Source: derived here. -/
theorem oco_lower_bound_randomized (T : ℕ) (A : Ω → ∀ t : ℕ, (Fin t → Bool) → ℝ)
    (w : Ω → ℝ) (D G : ℝ) (_hT : 0 < T) (hD : 0 < D) (hG : 0 < G)
    (_hA : ∀ ω (t : ℕ) (s : Fin t → Bool), |A ω t s| ≤ D / 2) (_hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) :
    ∃ σ : Fin T → Bool,
      (D * G / 2) * Real.sqrt ((T : ℝ) / 3) ≤ ∑ ω, w ω * regret T (A ω) D G σ := by
  obtain ⟨σ, hσ⟩ := oco_lower_bound T (fun t s => ∑ ω, w ω * A ω t s) D G hD hG
  exact ⟨σ, (sum_mul_regret_eq T A w D G hw1 σ).symm ▸ hσ⟩

end Cslib.MachineLearning.OnlineConvexLowerBound
