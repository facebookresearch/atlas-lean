/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EmpiricalDeviationsMixed
public import MathlibExt.GameTheory.MixedStrategyDominance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Swap regret bounds the weight on ε-strictly dominated actions

Fix a positive margin `ε > 0` and a positive number of rounds `T > 0`.
A player of a finite game who plays mixed strategies for `T` rounds with swap regret at most `R`,
against the expected costs that the other players' mixed strategies give each of its actions,
puts on actions that are `ε`-strictly dominated by mixed strategies a time-averaged weight of at
most `R / (ε T)`.

## Main results

* `averageWeight_dominated_le_of_swapRegret_le`: the bound.
* `averageWeight_strictlyDominated_le_of_swapRegret_le`: the same bound, with each dominated action
  strictly dominated by a mixed strategy (`StrategicGame.IsStrictlyDominatedByMixed`) with
  margin `ε`.

The other declarations are helpers, each with a `--` comment: `sum_weights_mul_mixedLoss_add_le`
(domination by a mixture survives averaging over the other players' mixed strategies) and
`mul_sum_sum_weights_le_swapRegret` (`ε` times the total weight on the dominated actions is at
most the swap regret).

## Implementation notes

The costs are the negated payoffs of a `StrategicGame`, as in
`StrategicGame.IsEpsilonStrictlyDominatedByMixed`; the expected costs of a round are
`EmpiricalDeviations.mixedLoss`, and swap regret is `Regret.swapRegret`, which compares the play
with every remapping of the player's actions. A dominated action `a` with dominating mixture `q`
is remapped to an action `b` that minimizes `∑ₜ pᵗᵢ(a) ℓᵗ(b)`; as a minimum is at most an average,
`∑ₜ pᵗᵢ(a) ℓᵗ(b) ≤ ∑ₜ pᵗᵢ(a) ∑_c q(c) ℓᵗ(c) ≤ ∑ₜ pᵗᵢ(a) (ℓᵗ(a) - ε)`. Remapping every dominated
action this way, and leaving the others, lowers the total cost by at least `ε` times the total
weight on the dominated actions.

## References

* Avrim Blum and Yishay Mansour, *Learning, Regret Minimization, and Equilibria*, Chapter 4 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007 (not read); numbering of the authors' version posted on
  A. Blum's page at Carnegie Mellon University (the version read): §4.4, the definition of
  ε-dominated actions and Theorem 4.13.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SwapRegretDominance

open Finset Convexity
open MathlibExt.GameTheory.Regret (expectedLoss swapRegret)
open MathlibExt.GameTheory.EmpiricalDeviations (mixedLoss sum_productDist_mul_update)
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist isDistribution_productDist)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ j, Fintype (S j)]
  [∀ j, DecidableEq (S j)] {T : ℕ}

-- Against the other players' mixed strategies in round `t`, the expected cost of a mixture that
-- `ε`-strictly dominates `a`, plus `ε`, is at most the expected cost of `a`.
theorem sum_weights_mul_mixedLoss_add_le (G : StrategicGame ι S)
    (p : Fin T → ∀ j, StdSimplex ℝ (S j)) (i : ι) {a : S i} {q : StdSimplex ℝ (S i)} {ε : ℝ}
    (h : G.IsEpsilonStrictlyDominatedByMixed i a q ε) (t : Fin T) :
    ∑ b, q.weights b * mixedLoss (fun j s => -G.payoff j s) (fun t j => (p t j).weights) i t b +
      ε ≤ mixedLoss (fun j s => -G.payoff j s) (fun t j => (p t j).weights) i t a := by
  set σ : ∀ j, S j → ℝ := fun j => (p t j).weights with hσ
  have hσ0 : ∀ j b, 0 ≤ σ j b := fun j b => (p t j).weights_nonneg b
  have hσ1 : ∀ j, ∑ b, σ j b = 1 := fun j => by simp [σ]
  have hP := isDistribution_productDist hσ0 hσ1
  have hl : ∀ b, mixedLoss (fun j s => -G.payoff j s) (fun t j => (p t j).weights) i t b =
      ∑ s, productDist σ s * -G.payoff i (Function.update s i b) := fun b =>
    (sum_productDist_mul_update (fun j s => -G.payoff j s) σ i (hσ1 i) b).symm
  simp only [hl]
  have hswap : ∑ b, q.weights b * ∑ s, productDist σ s * -G.payoff i (Function.update s i b) =
      ∑ s, productDist σ s * ∑ b, q.weights b * -G.payoff i (Function.update s i b) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hε : ε = ∑ s, productDist σ s * ε := by rw [← sum_mul, hP.2, one_mul]
  rw [hswap, hε, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h s fun _ _ => Set.mem_univ _) (hP.1 s)

-- If every action of `D` is `ε`-strictly dominated by a mixture, `ε` times the total weight that
-- player `i` puts on `D` is at most its swap regret against its expected costs.
theorem mul_sum_sum_weights_le_swapRegret (G : StrategicGame ι S)
    (p : Fin T → ∀ j, StdSimplex ℝ (S j)) (i : ι) {ε : ℝ} (D : Finset (S i))
    (hD : ∀ a ∈ D, ∃ q : StdSimplex ℝ (S i), G.IsEpsilonStrictlyDominatedByMixed i a q ε) :
    letI := G.strategy_nonempty i
    ε * ∑ t, ∑ a ∈ D, (p t i).weights a ≤
      swapRegret (fun t => (p t i).weights)
        (mixedLoss (fun j s => -G.payoff j s) (fun t j => (p t j).weights) i) := by
  have := G.strategy_nonempty i
  set w : Fin T → S i → ℝ := fun t => (p t i).weights with hw
  set ℓ := mixedLoss (fun j s => -G.payoff j s) (fun t j => (p t j).weights) i with hℓ
  have hw0 : ∀ t a, 0 ≤ w t a := fun t a => (p t i).weights_nonneg a
  -- for each action, a best fixed replacement against the weights put on it
  have hmin : ∀ a : S i, ∃ b, ∀ c, ∑ t, w t a * ℓ t b ≤ ∑ t, w t a * ℓ t c := fun a => by
    obtain ⟨b, -, hb⟩ :=
      exists_min_image univ (fun c => ∑ t, w t a * ℓ t c) univ_nonempty
    exact ⟨b, fun c => hb c (mem_univ c)⟩
  choose β hβ using hmin
  -- replacing a dominated action saves at least `ε` per unit of weight
  have hgain : ∀ a ∈ D, ∑ t, w t a * ℓ t (β a) ≤ ∑ t, w t a * ℓ t a - ε * ∑ t, w t a := by
    intro a ha
    obtain ⟨q, hq⟩ := hD a ha
    have hq1 : ∑ b, q.weights b = 1 := by simp
    calc ∑ t, w t a * ℓ t (β a) = ∑ b, q.weights b * ∑ t, w t a * ℓ t (β a) := by
          rw [← sum_mul, hq1, one_mul]
      _ ≤ ∑ b, q.weights b * ∑ t, w t a * ℓ t b :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hβ a b) (q.weights_nonneg b)
      _ = ∑ t, w t a * ∑ b, q.weights b * ℓ t b := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ t, w t a * (ℓ t a - ε) := by
          refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw0 t a)
          have := sum_weights_mul_mixedLoss_add_le G p i hq t
          linarith
      _ = ∑ t, w t a * ℓ t a - ε * ∑ t, w t a := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
  classical
  let δ : S i → S i := fun a => if a ∈ D then β a else a
  have e1 : ∑ t, ∑ a, w t a * ℓ t (δ a) =
      ∑ a ∈ D, ∑ t, w t a * ℓ t (β a) + ∑ a ∈ Dᶜ, ∑ t, w t a * ℓ t a := by
    rw [sum_comm, ← sum_add_sum_compl D]
    congr 1
    · exact sum_congr rfl fun a ha => by simp only [δ, ite_eq_left ha]
    · exact sum_congr rfl fun a ha => by simp only [δ, ite_eq_right (mem_compl.mp ha)]
  have e2 : expectedLoss w ℓ = ∑ a ∈ D, ∑ t, w t a * ℓ t a + ∑ a ∈ Dᶜ, ∑ t, w t a * ℓ t a := by
    rw [expectedLoss, sum_comm, sum_add_sum_compl]
  have e3 : ∑ t, ∑ a ∈ D, w t a = ∑ a ∈ D, ∑ t, w t a := sum_comm
  have h4 := sum_le_sum hgain
  rw [sum_sub_distrib, ← mul_sum] at h4
  have hle := inf'_le (fun δ' : S i → S i => ∑ t, ∑ a, w t a * ℓ t (δ' a)) (mem_univ δ)
  rw [swapRegret, e3]
  linarith

/-- **Swap regret bounds the time-averaged weight on ε-strictly dominated actions.** Let $G$ be a
finite cost-minimization game played for $T > 0$ rounds with mixed profiles $p^1, \dots, p^T$,
and suppose player $i$ has swap regret at most $R$ against its realized expected-cost vectors. If
every action in a set $D \subseteq S_i$ is $\varepsilon$-strictly dominated by a mixed strategy,
with $\varepsilon > 0$, then

$$\frac{1}{T} \sum_{t=1}^{T} \sum_{a \in D} p^t_i(a) \le \frac{R}{\varepsilon T}.$$

Here the costs are the negated payoffs of $G$. The expected-cost vector of player $i$ in round $t$
gives each action $a$ its expected cost $\ell^t(a)$ against the other players' mixed strategies
$p^t_j$, and the swap regret is $\sum_t \sum_a p^t_i(a)\, \ell^t(a)$ minus the least value of
$\sum_t \sum_a p^t_i(a)\, \ell^t(\delta(a))$ over the maps $\delta : S_i \to S_i$. An action $a$ is
$\varepsilon$-strictly dominated by a mixed strategy $q$ when, against every profile of the other
players, the expected cost of $q$ plus $\varepsilon$ is at most the cost of $a$.

Source's version: the source's losses take values in $[0, 1]$, and the other players may play any
joint distribution in each round; Theorem 4.13 states the bound for the set of all
$\varepsilon$-dominated actions, by actions or by mixed actions, and its proof replaces each
dominated action by an action that dominates it. The bound for every set of such actions and for
real costs, and its proof for domination by mixed strategies, through a best fixed replacement of
each dominated action, are derived here.

Source: Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press, 2007, Chapter 4 (not read); numbering of the authors' version posted
on A. Blum's page at Carnegie Mellon University (the version read): §4.4, the definition of
ε-dominated actions and Theorem 4.13. -/
theorem averageWeight_dominated_le_of_swapRegret_le (G : StrategicGame ι S)
    (p : Fin T → ∀ j, StdSimplex ℝ (S j)) (i : ι) {R ε : ℝ} (D : Finset (S i)) (hT : 0 < T)
    (hR : letI := G.strategy_nonempty i
      swapRegret (fun t => (p t i).weights)
        (mixedLoss (fun j s => -G.payoff j s) (fun t j => (p t j).weights) i) ≤ R)
    (hε : 0 < ε)
    (hD : ∀ a ∈ D, ∃ q : StdSimplex ℝ (S i), G.IsEpsilonStrictlyDominatedByMixed i a q ε) :
    1 / (T : ℝ) * ∑ t, ∑ a ∈ D, (p t i).weights a ≤ R / (ε * T) := by
  have h := (mul_sum_sum_weights_le_swapRegret G p i D hD).trans hR
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [one_div_mul_eq_div, div_le_div_iff₀ hT' (mul_pos hε hT')]
  calc (∑ t, ∑ a ∈ D, (p t i).weights a) * (ε * T)
      = (ε * ∑ t, ∑ a ∈ D, (p t i).weights a) * T := by ring
    _ ≤ R * T := mul_le_mul_of_nonneg_right h hT'.le

/-- **Swap regret bounds the time-averaged weight on ε-strictly dominated actions.** Let $G$ be a
finite cost-minimization game played for $T > 0$ rounds with mixed profiles $p^1, \dots, p^T$,
and suppose player $i$ has swap regret at most $R$ against its realized expected-cost vectors. If
every action in a set $D \subseteq S_i$ is $\varepsilon$-strictly dominated by a mixed strategy,
with $\varepsilon > 0$, then

$$\frac{1}{T} \sum_{t=1}^{T} \sum_{a \in D} p^t_i(a) \le \frac{R}{\varepsilon T}.$$

Here an action $a$ is $\varepsilon$-strictly dominated by a mixed strategy $q$ when $q$ strictly
dominates $a$ (`StrategicGame.IsStrictlyDominatedByMixed`) with margin $\varepsilon$: against
every profile of the other players, the expected cost of $q$ plus $\varepsilon$ is at most the
cost of $a$ (`StrategicGame.IsEpsilonStrictlyDominatedByMixed`). For $\varepsilon > 0$ the margin
already gives the strict domination. The costs are the negated payoffs of $G$, and the
expected-cost vector of player $i$ in round $t$ gives each action $a$ its expected cost
$\ell^t(a)$ against the other players' mixed strategies $p^t_j$. The swap regret is
$\sum_t \sum_a p^t_i(a)\, \ell^t(a)$ minus the least value of
$\sum_t \sum_a p^t_i(a)\, \ell^t(\delta(a))$ over the maps $\delta : S_i \to S_i$.

This is `averageWeight_dominated_le_of_swapRegret_le`, whose domination hypothesis is the margin
alone.

Source: as stated on the repository page
[Swap regret bounds the time-averaged weight on ε-strictly dominated actions](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/GameTheory/noncooperative-games/nash-s-theorem/dominance-and-iterated-deletion/swap-regret-bounds-the-time-averaged-weight-on-strictly-dominated-actions.md),
which credits Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and
Equilibria", *Algorithmic Game Theory*, Cambridge University Press, 2007 (not read; unverified). -/
theorem averageWeight_strictlyDominated_le_of_swapRegret_le (G : StrategicGame ι S)
    (p : Fin T → ∀ j, StdSimplex ℝ (S j)) (i : ι) {R ε : ℝ} (D : Finset (S i)) (hT : 0 < T)
    (hR : letI := G.strategy_nonempty i
      swapRegret (fun t => (p t i).weights)
        (mixedLoss (fun j s => -G.payoff j s) (fun t j => (p t j).weights) i) ≤ R)
    (hε : 0 < ε)
    (hD : ∀ a ∈ D, ∃ q : StdSimplex ℝ (S i),
      G.IsStrictlyDominatedByMixed i a q ∧ G.IsEpsilonStrictlyDominatedByMixed i a q ε) :
    1 / (T : ℝ) * ∑ t, ∑ a ∈ D, (p t i).weights a ≤ R / (ε * T) :=
  averageWeight_dominated_le_of_swapRegret_le G p i D hT hR hε fun a ha =>
    (hD a ha).imp fun _ hq => hq.2

end MathlibExt.GameTheory.SwapRegretDominance
