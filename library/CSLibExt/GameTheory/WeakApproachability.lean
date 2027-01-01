/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.GameTheory.BlackwellApproachability

/-!
# Weak approachability

In an `n`-stage repeated game with finite action sets $A$ and $B$ and vector payoff
$g : A \times B \to \mathbb{R}^k$, both players observe all earlier actions, and a strategy of a
player gives, for each stage and each history of the earlier stages, a probability distribution on
the player's actions. A closed set $D \subseteq \mathbb{R}^k$ is weakly approachable by player 1
when, for every $\varepsilon > 0$ and every long enough horizon `n`, player 1 has an `n`-stage
strategy that keeps the expected distance from the average payoff of the `n` stages to $D$ at
most $\varepsilon$ against every strategy of player 2; symmetrically for player 2.

## Main definitions

* `Cslib.GameTheory.WeakApproachability.Strategy`: strategies in the `n`-stage game.
* `Cslib.GameTheory.WeakApproachability.playLaw`: the probability distribution of the actions
  of the `n` stages.
* `Cslib.GameTheory.WeakApproachability.averagePayoff`: the average payoff of the `n` stages.
* `Cslib.GameTheory.WeakApproachability.expectedDistance`: the expected distance from the
  average payoff to a set.
* `Cslib.GameTheory.WeakApproachability.IsWeaklyApproachableByPlayerOne` and
  `Cslib.GameTheory.WeakApproachability.IsWeaklyApproachableByPlayerTwo`: weak approachability.

## Main results

* `Cslib.GameTheory.WeakApproachability.not_isWeaklyApproachableByPlayerOne_empty` and
  `Cslib.GameTheory.WeakApproachability.not_isWeaklyApproachableByPlayerTwo_empty`: the empty set
  is not weakly approachable by player 1 when player 2 has an action, nor by player 2 when player 1
  has one; in particular, for nonempty action sets it is weakly approachable by neither player.

## Implementation notes

Stages are counted from $0$, so stage `m : Fin n` is stage $m + 1$ of the source, and its history
lists the actions of the `m` earlier stages. The payoff space $\mathbb{R}^k$ is
`EuclideanSpace ℝ (Fin k)`, and the distance to a set is `Metric.infEDist`, with values in
`ℝ≥0∞`, which is `∞` for the empty set. The page takes the action sets nonempty; the definitions
allow empty ones, and a player without actions has no strategy in a game with at least one stage.

## References

* V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal
  of Dynamics and Games 1(2) (2014), 181–254 (not read; unverified); read in arXiv:1301.2663v1,
  whose numbering and pages are used: §1.1, p. 5; Definition 1.6, p. 28.
-/

public section

open scoped ENNReal

namespace Cslib.GameTheory.WeakApproachability

/-- **Strategy in the `n`-stage game.** A strategy with action set `C` in the `n`-stage repeated
game with action sets `A` and `B` gives, for each stage `m < n` and each history
$h = ((a_0, b_0), \ldots, (a_{m-1}, b_{m-1}))$ of the actions of the earlier stages, a probability
distribution on `C`: `C = A` for player 1 and `C = B` for player 2. Stages are counted from $0$.

Source: V. Perchet, *Approachability, regret and calibration: implications and equivalences*,
Journal of Dynamics and Games 1(2) (2014), 181–254 (not read; unverified); read in
arXiv:1301.2663v1, §1.1, p. 5, where strategies are defined on the histories of all lengths; the
strategies of the `n`-stage game are as on the ATLAS roadmap page *Weak approachability*. -/
abbrev Strategy (A B C : Type*) (n : ℕ) : Type _ :=
  (m : Fin n) → (Fin m → A × B) → PMF C

variable {A B : Type*} {k n : ℕ}

-- The law of the actions of the first `m` stages, for `m ≤ n`.
private noncomputable def playLawUpTo (σ : Strategy A B A n) (τ : Strategy A B B n) :
    (m : ℕ) → m ≤ n → PMF (Fin m → A × B)
  | 0, _ => PMF.pure finZeroElim
  | m + 1, hm => (playLawUpTo σ τ m (Nat.le_of_succ_le hm)).bind fun h =>
      (σ ⟨m, hm⟩ h).bind fun a => (τ ⟨m, hm⟩ h).map fun b => Fin.snoc h (a, b)

/-- **Law of the play.** The probability distribution $\mathbb{P}_{\sigma, \tau}$ on the
sequences $((a_0, b_0), \ldots, (a_{n-1}, b_{n-1})) \in (A \times B)^n$ of the actions of the `n`
stages, when player 1 plays `σ` and player 2 plays `τ`: at each stage `m`, given the history `h` of
the earlier stages, the actions $a_m$ and $b_m$ are drawn independently from `σ m h` and
`τ m h`.

Source: V. Perchet, *Approachability, regret and calibration: implications and equivalences*,
Journal of Dynamics and Games 1(2) (2014), 181–254 (not read; unverified); read in
arXiv:1301.2663v1, §1.1, p. 5, where the pair of strategies induces a distribution on the infinite
histories; the distribution on the plays of the `n`-stage game is as on the ATLAS roadmap page
*Weak approachability*. -/
noncomputable def playLaw (σ : Strategy A B A n) (τ : Strategy A B B n) :
    PMF (Fin n → A × B) :=
  playLawUpTo σ τ n le_rfl

/-- **Average payoff.** For a vector payoff $g : A \times B \to \mathbb{R}^k$, the average payoff
$\bar g_n = \frac{1}{n} \sum_{m} g(a_m, b_m)$ of a sequence of the actions of the `n` stages;
it is the zero vector when `n = 0`. It agrees with
`MathlibExt.GameTheory.BlackwellApproachability.average` on every sequence that extends the
payoffs of the `n` stages (`averagePayoff_eq_average`).

Source: V. Perchet, *Approachability, regret and calibration: implications and equivalences*,
Journal of Dynamics and Games 1(2) (2014), 181–254 (not read; unverified); read in
arXiv:1301.2663v1, §1.1, p. 5. -/
noncomputable def averagePayoff (g : A × B → EuclideanSpace ℝ (Fin k)) (h : Fin n → A × B) :
    EuclideanSpace ℝ (Fin k) :=
  (n : ℝ)⁻¹ • ∑ m, g (h m)

/-- **Expected distance to a set.** For finite action sets `A` and `B`, a vector payoff `g`, a set
$D \subseteq \mathbb{R}^k$ and strategies `σ` and `τ` of the `n`-stage game, the expectation
$\mathbb{E}_{\sigma, \tau}[d(\bar g_n, D)]$ of the Euclidean distance from the average payoff to
$D$, where $d(z, D) = \inf_{w \in D} \lVert z - w \rVert$, with $d(z, \emptyset) = \infty$.

Source: V. Perchet, *Approachability, regret and calibration: implications and equivalences*,
Journal of Dynamics and Games 1(2) (2014), 181–254 (not read; unverified); read in
arXiv:1301.2663v1, §1.1, p. 5, for the distance to a closed set, and Definition 1.6, p. 28; the
Euclidean norm and the value for the empty set are as on the ATLAS roadmap page
*Weak approachability*. -/
noncomputable def expectedDistance [Fintype A] [Fintype B] (g : A × B → EuclideanSpace ℝ (Fin k))
    (D : Set (EuclideanSpace ℝ (Fin k))) (σ : Strategy A B A n) (τ : Strategy A B B n) : ℝ≥0∞ :=
  ∑ h, playLaw σ τ h * Metric.infEDist (averagePayoff g h) D

/-- **Weak approachability by player 1.** For finite action sets `A` and `B` and a vector payoff
$g : A \times B \to \mathbb{R}^k$, a set $D \subseteq \mathbb{R}^k$ is weakly approachable by
player 1 when it is closed and, for every $\varepsilon > 0$, there is `N` such that for every
`n ≥ N` player 1 has a strategy `σ` in the `n`-stage game with
$\mathbb{E}_{\sigma, \tau}[d(\bar g_n, D)] \le \varepsilon$ for every strategy `τ` of player 2 in
the `n`-stage game. The strategy may depend on `n`. The page takes `A` and `B` nonempty, and the
predicate is meant for that case; with an empty action set it degenerates: when `A` is nonempty and
`B` is empty, player 2 has no strategy in a game with at least one stage, and every closed set, the
empty set included, is weakly approachable by player 1. When `A` is empty, player 1 has no strategy
in a game with at least one stage, and no set is weakly approachable by player 1.

Source: V. Perchet, *Approachability, regret and calibration: implications and equivalences*,
Journal of Dynamics and Games 1(2) (2014), 181–254 (not read; unverified); read in
arXiv:1301.2663v1, Definition 1.6, p. 28, and the remark after it. -/
def IsWeaklyApproachableByPlayerOne [Fintype A] [Fintype B]
    (g : A × B → EuclideanSpace ℝ (Fin k)) (D : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  IsClosed D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ σ : Strategy A B A n,
    ∀ τ : Strategy A B B n, expectedDistance g D σ τ ≤ ENNReal.ofReal ε

/-- **Weak approachability by player 2.** For finite action sets `A` and `B` and a vector payoff
$g : A \times B \to \mathbb{R}^k$, a set $D \subseteq \mathbb{R}^k$ is weakly approachable by
player 2 when it is closed and, for every $\varepsilon > 0$, there is `N` such that for every
`n ≥ N` player 2 has a strategy `τ` in the `n`-stage game with
$\mathbb{E}_{\sigma, \tau}[d(\bar g_n, D)] \le \varepsilon$ for every strategy `σ` of player 1 in
the `n`-stage game. The strategy may depend on `n`. The page takes `A` and `B` nonempty, and the
predicate is meant for that case; with an empty action set it degenerates: when `B` is nonempty and
`A` is empty, player 1 has no strategy in a game with at least one stage, and every closed set, the
empty set included, is weakly approachable by player 2. When `B` is empty, player 2 has no strategy
in a game with at least one stage, and no set is weakly approachable by player 2.

Source: V. Perchet, *Approachability, regret and calibration: implications and equivalences*,
Journal of Dynamics and Games 1(2) (2014), 181–254 (not read; unverified); read in
arXiv:1301.2663v1, Definition 1.6, p. 28, where Nature weakly approaches a set in the definition
of weak excludability. -/
def IsWeaklyApproachableByPlayerTwo [Fintype A] [Fintype B]
    (g : A × B → EuclideanSpace ℝ (Fin k)) (D : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  IsClosed D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ τ : Strategy A B B n,
    ∀ σ : Strategy A B A n, expectedDistance g D σ τ ≤ ENNReal.ofReal ε

/-- The average payoff is $\frac{1}{n}$ times the sum of the payoffs of the `n` stages. -/
theorem averagePayoff_eq (g : A × B → EuclideanSpace ℝ (Fin k)) (h : Fin n → A × B) :
    averagePayoff g h = (n : ℝ)⁻¹ • ∑ m, g (h m) := by
  rw [averagePayoff]

/-- The expected distance is the sum, over the sequences of actions of the `n` stages, of their
probability times the distance from their average payoff to the set. -/
theorem expectedDistance_eq [Fintype A] [Fintype B] (g : A × B → EuclideanSpace ℝ (Fin k))
    (D : Set (EuclideanSpace ℝ (Fin k))) (σ : Strategy A B A n) (τ : Strategy A B B n) :
    expectedDistance g D σ τ = ∑ h, playLaw σ τ h * Metric.infEDist (averagePayoff g h) D := by
  rw [expectedDistance]

/-- Weak approachability by player 1, unfolded. -/
theorem isWeaklyApproachableByPlayerOne_iff [Fintype A] [Fintype B]
    (g : A × B → EuclideanSpace ℝ (Fin k)) (D : Set (EuclideanSpace ℝ (Fin k))) :
    IsWeaklyApproachableByPlayerOne g D ↔ IsClosed D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ σ : Strategy A B A n, ∀ τ : Strategy A B B n,
        expectedDistance g D σ τ ≤ ENNReal.ofReal ε := by
  rw [IsWeaklyApproachableByPlayerOne]

/-- Weak approachability by player 2, unfolded. -/
theorem isWeaklyApproachableByPlayerTwo_iff [Fintype A] [Fintype B]
    (g : A × B → EuclideanSpace ℝ (Fin k)) (D : Set (EuclideanSpace ℝ (Fin k))) :
    IsWeaklyApproachableByPlayerTwo g D ↔ IsClosed D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ τ : Strategy A B B n, ∀ σ : Strategy A B A n,
        expectedDistance g D σ τ ≤ ENNReal.ofReal ε := by
  rw [IsWeaklyApproachableByPlayerTwo]

/-- The average payoff of the `n` stages is the average
`MathlibExt.GameTheory.BlackwellApproachability.average y n` of the first `n` terms of every
sequence `y` that extends the payoffs of the stages. -/
theorem averagePayoff_eq_average (g : A × B → EuclideanSpace ℝ (Fin k)) (h : Fin n → A × B)
    (y : ℕ → EuclideanSpace ℝ (Fin k)) (hy : ∀ m : Fin n, y m = g (h m)) :
    averagePayoff g h = MathlibExt.GameTheory.BlackwellApproachability.average y n := by
  rw [averagePayoff_eq, MathlibExt.GameTheory.BlackwellApproachability.average,
    ← Fin.sum_univ_eq_sum_range]
  simp only [hy]

/-- Every expected distance to the empty set is infinite. -/
theorem expectedDistance_empty [Fintype A] [Fintype B] (g : A × B → EuclideanSpace ℝ (Fin k))
    (σ : Strategy A B A n) (τ : Strategy A B B n) : expectedDistance g ∅ σ τ = ⊤ := by
  rw [expectedDistance_eq]
  simp only [Metric.infEDist_empty]
  have h1 : ∑ h, playLaw σ τ h = 1 := by
    simpa [tsum_fintype] using (playLaw σ τ).tsum_coe
  rw [← Finset.sum_mul, h1, one_mul]

/-- **The empty set is not weakly approachable by player 1.** For finite action sets `A` and `B`
with `B` nonempty, in particular for finite nonempty action sets, and for every vector payoff `g`,
the empty set is not weakly approachable by player 1.

Source: as on the ATLAS roadmap page *Weak approachability*, for finite nonempty action sets; the
one-sided hypothesis is derived here. -/
theorem not_isWeaklyApproachableByPlayerOne_empty [Fintype A] [Fintype B] [Nonempty B]
    (g : A × B → EuclideanSpace ℝ (Fin k)) : ¬ IsWeaklyApproachableByPlayerOne g ∅ := by
  rw [isWeaklyApproachableByPlayerOne_iff]
  rintro ⟨-, h⟩
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨σ, hσ⟩ := hN N le_rfl
  have hle := hσ fun _ _ => PMF.pure (Classical.arbitrary B)
  rw [expectedDistance_empty] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- **The empty set is not weakly approachable by player 2.** For finite action sets `A` and `B`
with `A` nonempty, in particular for finite nonempty action sets, and for every vector payoff `g`,
the empty set is not weakly approachable by player 2.

Source: as on the ATLAS roadmap page *Weak approachability*, for finite nonempty action sets; the
one-sided hypothesis is derived here. -/
theorem not_isWeaklyApproachableByPlayerTwo_empty [Fintype A] [Fintype B] [Nonempty A]
    (g : A × B → EuclideanSpace ℝ (Fin k)) : ¬ IsWeaklyApproachableByPlayerTwo g ∅ := by
  rw [isWeaklyApproachableByPlayerTwo_iff]
  rintro ⟨-, h⟩
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨τ, hτ⟩ := hN N le_rfl
  have hle := hτ fun _ _ => PMF.pure (Classical.arbitrary A)
  rw [expectedDistance_empty] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

end Cslib.GameTheory.WeakApproachability
