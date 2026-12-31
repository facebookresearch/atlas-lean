/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.WeakApproachability

/-!
# Weak excludability

In the $n$-stage repeated games with finite nonempty action sets $A$ and $B$ and a vector payoff
$g : A \times B \to \mathbb{R}^k$ of `WeakApproachability`, a closed set $C \subseteq \mathbb{R}^k$
is weakly excludable by player 2 when, for some $\delta > 0$, player 2 can weakly approach the set
$C^\delta = \{z : d(z, C) \ge \delta\}$ of the points at distance at least $\delta$ from $C$. Here
$d(z, C) = \inf_{w \in C} \lVert z - w \rVert$ is the extended distance, which is $\infty$ to the
empty set, so that $\emptyset^\delta$ is the whole space; $C^\delta$ is the complement of the open
$\delta$-neighbourhood of $C$, and it is closed.

* `farSet`, `mem_farSet`, `isClosed_farSet`, `farSet_empty`: the set $C^\delta$, as the complement
  of `Metric.thickening`.
* `IsWeaklyExcludableByPlayerTwo`, `isWeaklyExcludableByPlayerTwo_iff`: weak excludability by player
  2.

## References

* V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal of
  Dynamics and Games 1(2) (2014), 181–254; Definition 1.6 in arXiv:1301.2663v1.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.GameTheory.WeakApproachability

variable {A B : Type*} {k : ℕ}

/-- **The points at distance at least $\delta$ from a set.** For a set $C \subseteq \mathbb{R}^k$
and a real $\delta$, the set $C^\delta = \{z : d(z, C) \ge \delta\}$, the complement of the open
$\delta$-neighbourhood $\{z : d(z, C) < \delta\}$ of $C$, where
$d(z, C) = \inf_{w \in C} \lVert z - w \rVert$ and $d(z, \emptyset) = \infty$. For $\delta \le 0$ it
is the whole space.

Source: in substance, V. Perchet, *Approachability, regret and calibration: implications and
equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254; §1.1 and Definition 1.6 in
arXiv:1301.2663v1. -/
noncomputable def farSet (C : Set (EuclideanSpace ℝ (Fin k))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  (Metric.thickening δ C)ᶜ

/-- **A point $z$ lies in $C^\delta$ exactly when $\delta \le d(z, C)$**, with the extended
distance, which is $\infty$ to the empty set.

Source: derived here. -/
theorem mem_farSet {C : Set (EuclideanSpace ℝ (Fin k))} {δ : ℝ} {z : EuclideanSpace ℝ (Fin k)} :
    z ∈ farSet C δ ↔ ENNReal.ofReal δ ≤ Metric.infEDist z C := by
  simp [farSet, Metric.mem_thickening_iff_infEDist_lt]

/-- **For every set $C \subseteq \mathbb{R}^k$ and every real $\delta$, the set $C^\delta$ is
closed.**

Source: derived here. -/
theorem isClosed_farSet (C : Set (EuclideanSpace ℝ (Fin k))) (δ : ℝ) : IsClosed (farSet C δ) :=
  Metric.isOpen_thickening.isClosed_compl

/-- **For every real $\delta$, the set $\emptyset^\delta$ is the whole space**, since every point is
at distance $\infty$ from the empty set.

Source: derived here. -/
theorem farSet_empty (δ : ℝ) : farSet (∅ : Set (EuclideanSpace ℝ (Fin k))) δ = Set.univ := by
  simp [farSet]

/-- **Weak excludability of a set of payoffs by player 2.** For finite action sets $A$ and $B$ and a
vector payoff $g : A \times B \to \mathbb{R}^k$, a set $C \subseteq \mathbb{R}^k$ is weakly
excludable by player 2 when it is closed and some $\delta > 0$ makes $C^\delta$ weakly approachable
by player 2: for every $\varepsilon > 0$ there is $N$ such that for every $n \ge N$ player 2 has a
strategy $\tau_n$ in the $n$-stage game with
$\mathbb{E}_{\sigma, \tau_n}[d(\bar g_n, C^\delta)] \le \varepsilon$ for every strategy $\sigma$ of
player 1. The predicate is meant for nonempty $A$ and $B$; with an empty action set it degenerates
as weak approachability by player 2 does.

Source: in substance, V. Perchet, *Approachability, regret and calibration: implications and
equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254; Definition 1.6 in
arXiv:1301.2663v1. -/
def IsWeaklyExcludableByPlayerTwo [Fintype A] [Fintype B]
    (g : A × B → EuclideanSpace ℝ (Fin k)) (C : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  IsClosed C ∧ ∃ δ : ℝ, 0 < δ ∧ IsWeaklyApproachableByPlayerTwo g (farSet C δ)

/-- **Weak excludability by player 2, unfolded.** For finite action sets $A$ and $B$ and a vector
payoff $g$, the set $C$ is weakly excludable by player 2 exactly when it is closed and some
$\delta > 0$ satisfies the condition of weak approachability of $C^\delta$ by player 2.

Source: derived here. -/
theorem isWeaklyExcludableByPlayerTwo_iff [Fintype A] [Fintype B]
    (g : A × B → EuclideanSpace ℝ (Fin k)) (C : Set (EuclideanSpace ℝ (Fin k))) :
    IsWeaklyExcludableByPlayerTwo g C ↔ IsClosed C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ τ : Strategy A B B n,
        ∀ σ : Strategy A B A n, expectedDistance g (farSet C δ) σ τ ≤ ENNReal.ofReal ε := by
  rw [IsWeaklyExcludableByPlayerTwo]
  simp only [isWeaklyApproachableByPlayerTwo_iff, isClosed_farSet, true_and]

end Cslib.GameTheory.WeakApproachability
