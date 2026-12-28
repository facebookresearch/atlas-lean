/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyRandomOrder
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination

/-!
# The Weber set of a cooperative game

For a cooperative game `v` with transferable utility on a finite player type, the Weber set is the
convex hull, in the space `Player → ℝ` of payoff vectors, of the marginal vectors of all orders of
arrival of the players. The player type may be empty: there is then a single order, its marginal
vector is the empty payoff vector, and the Weber set is the whole one-point space.

## Main definitions

* `weberSet v`: the convex hull of the marginal vectors `marginalVector v e` of all orders `e`.

## Main results

* `mem_weberSet_iff`: the Weber set consists of the convex combinations of the marginal vectors,
  with one weight for each order of arrival.
* `isLeast_weberSet`: the Weber set is the smallest convex set of payoff vectors that contains
  every marginal vector.

## References

* ATLAS roadmap, *Weber set*: the definition and its two descriptions, stated there for a
  nonempty set of players.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ShapleyValue

variable {Player : Type*} [Fintype Player] [DecidableEq Player]

/-- **Weber set.** Let $N$ be a finite set of players, possibly empty, with $n = |N|$, let
$\mathbb{R}^N$ be the space of payoff vectors $x \colon N \to \mathbb{R}$, and let $v$ be a
cooperative game on $N$: a real worth $v(S)$ for every coalition $S \subseteq N$, with
$v(\emptyset) = 0$. An order of arrival is a bijection $\sigma$ from $\{0, \dots, n - 1\}$ onto
$N$; player $\sigma(k)$ arrives in position $k$, and $P_\sigma(i)$ is the coalition of the
players that arrive before player $i$. The marginal vector of $\sigma$ is the payoff vector
$m^\sigma(v)$ with $m^\sigma_i(v) = v(P_\sigma(i) \cup \{i\}) - v(P_\sigma(i))$ for every player
$i$. The Weber set $W(v) \subseteq \mathbb{R}^N$ is the convex hull of the marginal vectors of all
orders of arrival: the intersection of all convex subsets of $\mathbb{R}^N$ that contain every
marginal vector.

Source: introduced here, for the Weber set of the ATLAS roadmap page of the same title, which
defines it for a nonempty finite set of players. -/
noncomputable def weberSet (v : CoopGame Player) : Set (Player → ℝ) :=
  convexHull ℝ (Set.range (marginalVector v))

/-- **The Weber set consists of the convex combinations of the marginal vectors.** Let $N$ be a
finite set of players, possibly empty, with $n = |N|$, let $\mathbb{R}^N$ be the space of payoff
vectors $x \colon N \to \mathbb{R}$, and let $v$ be a cooperative game on $N$: a real worth $v(S)$
for every coalition $S \subseteq N$, with $v(\emptyset) = 0$. For an order of arrival $\sigma$, a
bijection from $\{0, \dots, n - 1\}$ onto $N$, the marginal vector $m^\sigma(v) \in \mathbb{R}^N$
pays each player $i$ the worth $v(P \cup \{i\}) - v(P)$ that $i$ adds to the coalition $P$ of the
players arriving before it. A payoff vector $x$ lies in the Weber set $W(v)$, the convex hull of
all the marginal vectors, if and only if $x = \sum_\sigma \lambda_\sigma m^\sigma(v)$ for some
real weights $\lambda_\sigma \ge 0$ with $\sum_\sigma \lambda_\sigma = 1$, where both sums run over
all orders of arrival $\sigma$.

Source: derived here. -/
theorem mem_weberSet_iff (v : CoopGame Player) (x : Player → ℝ) :
    x ∈ weberSet v ↔ ∃ w : (Fin (Fintype.card Player) ≃ Player) → ℝ,
      (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∑ e, w e • marginalVector v e = x := by
  constructor
  · intro hx
    rw [weberSet, convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw₀, hw₁, rfl⟩ := hx
    refine ⟨Set.indicator (↑s) w, fun e => ?_, ?_, ?_⟩
    · by_cases he : e ∈ s
      · simpa [Set.indicator_of_mem (Finset.mem_coe.2 he)] using hw₀ e he
      · simp [he]
    · rw [Finset.sum_indicator_subset _ (Finset.subset_univ s), hw₁]
    · rw [Finset.affineCombination_eq_linear_combination s _ w hw₁,
        ← Finset.sum_indicator_subset (fun e => w e • marginalVector v e) (Finset.subset_univ s)]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ s <;> simp [he]
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    exact mem_convexHull_of_exists_fintype w (marginalVector v) hw₀ hw₁ (fun e => ⟨e, rfl⟩) rfl

/-- **The Weber set is the least convex set containing the marginal vectors.** Let $N$ be a
finite set of players, possibly empty, with $n = |N|$, let $\mathbb{R}^N$ be the space of payoff
vectors $x \colon N \to \mathbb{R}$, and let $v$ be a cooperative game on $N$: a real worth $v(S)$
for every coalition $S \subseteq N$, with $v(\emptyset) = 0$. For an order of arrival $\sigma$, a
bijection from $\{0, \dots, n - 1\}$ onto $N$, the marginal vector $m^\sigma(v) \in \mathbb{R}^N$
pays each player $i$ the worth $v(P \cup \{i\}) - v(P)$ that $i$ adds to the coalition $P$ of the
players arriving before it. The Weber set $W(v)$, the convex hull of all the marginal vectors, is
a convex subset of $\mathbb{R}^N$ that contains every marginal vector, and it is contained in
every convex subset of $\mathbb{R}^N$ that contains every marginal vector.

Source: derived here. -/
theorem isLeast_weberSet (v : CoopGame Player) :
    IsLeast {C : Set (Player → ℝ) | Convex ℝ C ∧ ∀ e, marginalVector v e ∈ C} (weberSet v) :=
  ⟨⟨convex_convexHull ℝ _, fun e => subset_convexHull ℝ _ ⟨e, rfl⟩⟩,
    fun _ hC => convexHull_min (Set.range_subset_iff.2 hC.2) hC.1⟩

end MathlibExt.GameTheory.ShapleyValue
