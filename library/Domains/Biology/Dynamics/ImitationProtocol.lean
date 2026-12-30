/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EvolutionaryDynamicsModel
public import Domains.Biology.Dynamics.ReplicatorField
import Mathlib.Tactic

/-!
# Imitation of better strategies: the replicator dynamic and its rest points

Why does imitating more successful players give the replicator dynamic, and can imitation rest at
a state that is not an equilibrium?

* `proportionalImitation`, `imitateIfBetter`: the revision protocols $x_j \max(p_j - p_i, 0)$ and
  $x_j [p_i < p_j]$ of a player of $i$ meeting a player of $j$.
* `meanDynamic_proportionalImitation`: at every state whose shares sum to $1$, the mean dynamic of
  pairwise proportional imitation is the replicator field $x_i (p_i - \sum_j x_j p_j)$.
* `meanDynamic_imitateIfBetter`: the mean dynamic of imitate-if-better is
  $x_i (\sum_{p_j < p_i} x_j - \sum_{p_j > p_i} x_j)$, which depends only on the order of payoffs.
* `not_isNashStationary`: for $n \ge 2$ strategies neither protocol is Nash stationary.
* `meanDynamic_eq_zero_iff`: at a state of the simplex in which every strategy is played, both
  protocols rest exactly when all strategies earn the same.

**Reading.** Imitating a better strategy with a probability proportional to the payoff gain
gives, at every state whose shares sum to $1$, exactly the replicator dynamic. For $n \ge 2$
strategies, neither imitation rule is Nash stationary: a strategy that nobody plays cannot be
imitated, so imitation can rest where the best reply is a strategy that is absent, as at a pure
state whose strategy earns less than another one. By contrast, impartial pairwise comparison
protocols with admissible switching rates are Nash stationary (`isNashStationary_ipcProtocol`):
there the rate of switching to a strategy depends on the payoffs only, not on how many players
use it, so an absent strategy can be adopted. At states of the simplex in which every strategy is
played, the two imitation rules rest exactly where all strategies earn the same.

Nothing is claimed for solutions of the mean dynamic over time, for their limits, or for protocols
that use only a player's own payoff.

## References

* K. H. Schlag, *Why imitate, and if so, how? A boundedly rational approach to multi-armed bandits*,
  Journal of Economic Theory 78 (1998).
* W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press (2010).
* J. Björnerstedt and J. W. Weibull, *Nash equilibrium and evolution by imitation*, in *The Rational
  Foundations of Economic Behaviour*, Macmillan (1996).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ImitationProtocol

open Finset MathlibExt.GameTheory.EvolutionaryDynamicsModel
open MathlibExt.Analysis.Convex.ConstrainedOptimization MathlibExt.Biology.Dynamics.Replicator

variable {n : ℕ}

/-- **Pairwise proportional imitation: a player of strategy $i$ meets a player of $j$ with
probability $x_j$ and switches to $j$ at the rate $\max(p_j - p_i, 0)$.** For a population state
$x$, a payoff vector $p$ and strategies $i$ and $j$, the rate is $x_j \max(p_j - p_i, 0)$. For $x$
in the simplex it stands for the rate at which players of $i$ switch to $j$ when each meets a
randomly drawn player and imitates its strategy with a probability proportional to the payoff gain.

Source: in substance, the proportional imitation rule of K. H. Schlag, *Why imitate, and if so, how?
A boundedly rational approach to multi-armed bandits*, Journal of Economic Theory 78 (1998), and the
pairwise proportional imitation protocol of W. H. Sandholm, *Population Games and Evolutionary
Dynamics*, MIT Press (2010). Written here as a revision protocol. -/
noncomputable def proportionalImitation : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ :=
  fun x p i j => x j * max (p j - p i) 0

/-- **Imitate if better: a player of strategy $i$ meets a player of $j$ with probability $x_j$ and
switches to $j$ when $j$ earns strictly more.** For a population state $x$, a payoff vector $p$ and
strategies $i$ and $j$, the rate is $x_j$ if $p_i < p_j$ and $0$ otherwise. For $x$ in the simplex
it stands for the rate at which players of $i$ switch to $j$ when each meets a randomly drawn player
and imitates its strategy exactly when it earns more.

Source: in substance, the imitation of better strategies of W. H. Sandholm, *Population Games and
Evolutionary Dynamics*, MIT Press (2010). Written here as a revision protocol. -/
noncomputable def imitateIfBetter : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ :=
  fun x p i j => if p i < p j then x j else 0

/-! ### The two mean dynamics -/

/-- **The mean dynamic of pairwise proportional imitation is the replicator dynamic
$x_i (p_i - \sum_j x_j p_j)$ at every state $x$ whose shares sum to $1$.** A revision protocol
gives, at a population state $x$ (the shares of the $n$ strategies) and a payoff vector $p$, the
rate $T_{ij}$ at which players of strategy $i$ switch to strategy $j$; its mean dynamic is
$V_i = \sum_{j \ne i} x_j T_{ji} - x_i \sum_{j \ne i} T_{ij}$. Under proportional imitation a player
of $i$ meets a player of $j$ with probability $x_j$ and switches to $j$ at the rate
$\max(p_j - p_i, 0)$, the payoff gain: $T_{ij} = x_j \max(p_j - p_i, 0)$. Let $\sum_j x_j = 1$. Then
$V_i = x_i (p_i - \sum_j x_j p_j)$ for every $i$: the mean dynamic is the replicator field for the
constant payoff vector $p$.

Source: in substance, that proportional imitation gives the replicator dynamic is in K. H. Schlag,
*Why imitate, and if so, how? A boundedly rational approach to multi-armed bandits*, Journal of
Economic Theory 78 (1998); related: J. Björnerstedt and J. W. Weibull, *Nash equilibrium and
evolution by imitation*, in *The Rational Foundations of Economic Behaviour*, Macmillan (1996).
Derived here: the form with the mean dynamic of a revision protocol and the replicator field, with
its proof. -/
theorem meanDynamic_proportionalImitation {x : Fin n → ℝ} (hx : ∑ i, x i = 1)
    (p : Fin n → ℝ) :
    meanDynamic proportionalImitation x p = ReplicatorField.field (fun _ => p) x := by
  ext i
  rw [meanDynamic_eq]
  simp only [proportionalImitation, ReplicatorField.field, meanFitness]
  have h : ∀ j, x j * (x i * max (p i - p j) 0) - x i * (x j * max (p j - p i) 0) =
      x i * (x j * (p i - p j)) := by
    intro j
    rcases le_total (p i) (p j) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [mul_sum, ← sum_sub_distrib, sum_congr rfl fun j _ => h j, ← mul_sum]
  congr 1
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hx, one_mul]

/-- **The mean dynamic of imitate-if-better is $x_i$ times the share of strategies that earn less
than $i$ minus the share of those that earn more.** A revision protocol gives, at a population state
$x$ (the shares of the $n$ strategies) and a payoff vector $p$, the rate $T_{ij}$ at which players
of strategy $i$ switch to strategy $j$; its mean dynamic is
$V_i = \sum_{j \ne i} x_j T_{ji} - x_i \sum_{j \ne i} T_{ij}$. Under imitate-if-better a player of
$i$ meets a player of $j$ with probability $x_j$ and switches when $j$ earns strictly more:
$T_{ij} = x_j$ if $p_i < p_j$ and $T_{ij} = 0$ otherwise. Then
$V_i = x_i (\sum_{p_j < p_i} x_j - \sum_{p_j > p_i} x_j)$ for every state $x$, payoff vector $p$ and
strategy $i$: it depends on the payoffs only through their order.

Source: in substance, the imitation of better strategies of W. H. Sandholm, *Population Games and
Evolutionary Dynamics*, MIT Press (2010). Derived here: the form of its mean dynamic, with its
proof. -/
theorem meanDynamic_imitateIfBetter (x p : Fin n → ℝ) (i : Fin n) :
    meanDynamic imitateIfBetter x p i =
      x i * (∑ j ∈ univ.filter (fun j => p j < p i), x j -
        ∑ j ∈ univ.filter (fun j => p i < p j), x j) := by
  rw [meanDynamic_eq]
  simp only [imitateIfBetter, mul_ite, mul_zero, sum_ite, sum_const_zero, add_zero]
  rw [mul_sub, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm (x j) (x i)

/-! ### Rest points -/

-- At a pure state both protocols have a rest point, whatever the payoffs are.
private lemma meanDynamic_single_eq_zero {T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hT : ∀ x p i j, x j = 0 → T x p i j = 0) (k : Fin n) (p : Fin n → ℝ) :
    meanDynamic T (Pi.single k 1) p = 0 := by
  ext i
  rw [meanDynamic_eq, Pi.zero_apply]
  by_cases hi : i = k
  · subst hi
    have h1 : ∑ j, (Pi.single i (1 : ℝ) : Fin n → ℝ) j * T (Pi.single i 1) p j i =
        T (Pi.single i 1) p i i := by
      rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have h2 : ∑ j, T (Pi.single i (1 : ℝ)) p i j = T (Pi.single i 1) p i i := by
      rw [sum_eq_single i (fun j _ hj => hT _ _ _ _ (by simp [hj])) (by simp)]
    rw [h1, h2]
    simp
  · have h1 : ∀ j, T (Pi.single k (1 : ℝ)) p j i = 0 :=
      fun j => hT _ _ _ _ (by simp [hi])
    simp [h1, Pi.single_apply, hi]

-- A pure state is not a best response to a payoff vector that is higher elsewhere.
private lemma single_not_mem_bestResponses {k l : Fin n} (hkl : k ≠ l) :
    Pi.single k (1 : ℝ) ∉ bestResponses (Pi.single l 1) := by
  rintro ⟨-, h⟩
  have hy : (Pi.single l (1 : ℝ) : Fin n → ℝ) ∈ simplex n := by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = l <;> simp [hj]
    · simp
  have := h _ hy
  simp [dotProduct, Pi.single_apply, Ne.symm hkl] at this
  linarith

-- A pure state lies in the simplex.
private lemma single_mem_simplex (k : Fin n) : (Pi.single k (1 : ℝ) : Fin n → ℝ) ∈ simplex n := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = k <;> simp [hj]
  · simp

/-- **With $n \ge 2$ strategies, neither pairwise proportional imitation nor imitate-if-better is
Nash stationary: at a pure state nobody can imitate a strategy that nobody plays.** A revision
protocol gives, at a population state $x$ (the shares of the $n$ strategies) and a payoff vector
$p$, the rate $T_{ij}$ at which players of strategy $i$ switch to strategy $j$; its mean dynamic is
$V_i = \sum_{j \ne i} x_j T_{ji} - x_i \sum_{j \ne i} T_{ij}$. Under proportional imitation a player
of $i$ meets a player of $j$ with probability $x_j$ and switches to $j$ at the rate
$\max(p_j - p_i, 0)$, the payoff gain: $T_{ij} = x_j \max(p_j - p_i, 0)$. Under imitate-if-better a
player of $i$ meets a player of $j$ with probability $x_j$ and switches when $j$ earns strictly
more: $T_{ij} = x_j$ if $p_i < p_j$ and $T_{ij} = 0$ otherwise. A protocol is Nash stationary when,
at every state of the simplex and for every payoff vector, the mean dynamic vanishes exactly when
the state is a best response. Let $n \ge 2$. Then neither protocol is Nash stationary: at the state
in which everybody plays the first strategy, with the payoff vector that pays $1$ to the second
strategy and $0$ to the others, the mean dynamic of both protocols vanishes, although the state is
not a best response.

Source: in substance, that imitative dynamics rest at every pure state is in W. H. Sandholm,
*Population Games and Evolutionary Dynamics*, MIT Press (2010). Derived here: the statement with
Nash stationarity, with its proof. -/
theorem not_isNashStationary (hn : 2 ≤ n) :
    ¬ IsNashStationary (proportionalImitation (n := n)) ∧
      ¬ IsNashStationary (imitateIfBetter (n := n)) := by
  have hkl : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h _ (single_mem_simplex ⟨0, by omega⟩) (Pi.single ⟨1, by omega⟩ 1)).1
      (meanDynamic_single_eq_zero (fun x p i j hj => by simp [proportionalImitation, hj]) _ _)
    exact single_not_mem_bestResponses hkl this
  · have := (h _ (single_mem_simplex ⟨0, by omega⟩) (Pi.single ⟨1, by omega⟩ 1)).1
      (meanDynamic_single_eq_zero (fun x p i j hj => by simp [imitateIfBetter, hj]) _ _)
    exact single_not_mem_bestResponses hkl this

/-- **At a state of the simplex in which every strategy is played, pairwise proportional imitation
and imitate-if-better rest exactly when all strategies earn the same.** A revision protocol gives,
at a population state $x$ (the shares of the $n$ strategies) and a payoff vector $p$, the rate
$T_{ij}$ at which players of strategy $i$ switch to strategy $j$; its mean dynamic is
$V_i = \sum_{j \ne i} x_j T_{ji} - x_i \sum_{j \ne i} T_{ij}$. Under proportional imitation a player
of $i$ meets a player of $j$ with probability $x_j$ and switches to $j$ at the rate
$\max(p_j - p_i, 0)$, the payoff gain: $T_{ij} = x_j \max(p_j - p_i, 0)$. Under imitate-if-better a
player of $i$ meets a player of $j$ with probability $x_j$ and switches when $j$ earns strictly
more: $T_{ij} = x_j$ if $p_i < p_j$ and $T_{ij} = 0$ otherwise. Let $x$ lie in the simplex with
$x_i > 0$ for every $i$. Then the mean dynamic of each protocol vanishes if and only if $p_i = p_j$
for all strategies $i$ and $j$.

Source: in substance, the rest points of imitative dynamics are in W. H. Sandholm, *Population Games
and Evolutionary Dynamics*, MIT Press (2010). Derived here: the statement for both protocols, with
its proof. -/
theorem meanDynamic_eq_zero_iff {x : Fin n → ℝ} (hx : x ∈ simplex n) (hpos : ∀ i, 0 < x i)
    (p : Fin n → ℝ) :
    (meanDynamic proportionalImitation x p = 0 ↔ ∀ i j, p i = p j) ∧
      (meanDynamic imitateIfBetter x p = 0 ↔ ∀ i j, p i = p j) := by
  have hsum := hx.2
  -- equal payoffs give the mean payoff
  have hmean : (∀ i j, p i = p j) → ∀ i, p i = ∑ j, x j * p j := by
    intro h i
    rw [sum_congr rfl fun j _ => by rw [h j i], ← sum_mul, hsum, one_mul]
  constructor
  · rw [meanDynamic_proportionalImitation hsum]
    constructor
    · intro h0
      have hr : IsRestPoint (fun _ => p) x := fun i => congrFun h0 i
      rw [isRestPoint_iff hpos] at hr
      intro i j
      rw [hr i, hr j]
    · intro h
      ext i
      simp only [ReplicatorField.field, meanFitness, Pi.zero_apply]
      rw [← hmean h i, sub_self, mul_zero]
  · constructor
    · intro h0
      -- a strategy of largest payoff
      obtain ⟨m, -, hm⟩ := exists_max_image univ p ⟨⟨0, by
        rcases n with _ | n
        · exact absurd hsum (by simp)
        · omega⟩, mem_univ _⟩
      have hzero := congrFun h0 m
      rw [meanDynamic_imitateIfBetter, Pi.zero_apply] at hzero
      have hhigh : univ.filter (fun j => p m < p j) = ∅ :=
        filter_eq_empty_iff.2 fun j _ => not_lt.2 (hm j (mem_univ j))
      rw [hhigh, sum_empty, sub_zero] at hzero
      have hlow : ∑ j ∈ univ.filter (fun j => p j < p m), x j = 0 := by
        rcases mul_eq_zero.1 hzero with h | h
        · exact absurd h (hpos m).ne'
        · exact h
      have hnone : ∀ j, ¬ p j < p m := by
        intro j hj
        have := (sum_eq_zero_iff_of_nonneg fun l _ => (hpos l).le).1 hlow j
          (mem_filter.2 ⟨mem_univ j, hj⟩)
        exact (hpos j).ne' this
      intro i j
      have hi := le_antisymm (hm i (mem_univ i)) (not_lt.1 (hnone i))
      have hj := le_antisymm (hm j (mem_univ j)) (not_lt.1 (hnone j))
      rw [hi, hj]
    · intro h
      ext i
      rw [meanDynamic_imitateIfBetter, Pi.zero_apply]
      have e1 : univ.filter (fun j => p j < p i) = ∅ :=
        filter_eq_empty_iff.2 fun j _ => by rw [h j i]; exact lt_irrefl _
      have e2 : univ.filter (fun j => p i < p j) = ∅ :=
        filter_eq_empty_iff.2 fun j _ => by rw [h i j]; exact lt_irrefl _
      simp [e1, e2]

end Domains.Biology.Dynamics.ImitationProtocol

end
