/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.BlumMansourHedge
public import MathlibExt.GameTheory.CorrelatedEquilibrium

/-!
# Coupled Blum–Mansour swap-regret dynamics in a finite game

This module states when the mixed strategies of the players of a finite cost game form a run of
the coupled Blum–Mansour swap-regret dynamics (`IsGameDynamics`, with the player-by-player form
`isGameDynamics_iff`), and proves that runs exist for every game with nonempty strategy sets and
every horizon (`exists_isGameDynamics`).

## Conventions

The players are a finite type `ι`, the strategies of player `i` a finite type `S i`, the costs
`cost i s ∈ ℝ`, and the plays `p t i : S i → ℝ` for the rounds `t : Fin T`, counted from `0`.
The expected costs are `CorrelatedEquilibrium.pureCost`, and the Hedge copies and stationary plays
are `copiesPlay` and `Regret.IsStationaryPlay`, with the rate `√(|S i| log |S i| / T)`.
-/

public section

set_option autoImplicit false

namespace Cslib.MachineLearning.BlumMansourHedge

open Finset Real MathlibExt.GameTheory.Regret
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)] {T : ℕ}

/-- **Coupled Blum–Mansour swap-regret dynamics.** Consider a finite cost game: finitely many
players $i$, each with a finite set $S_i$ of $m_i = |S_i|$ strategies, and a real cost $c_i(s)$ to
each player $i$ at each strategy profile $s = (s_j)_j$. Fix a horizon $T \ge 0$ and, for each round
$t \in \{0, \dots, T - 1\}$ and each player $i$, a real vector $p^t_i = (p^t_i(b))_{b \in S_i}$.
For a strategy $b \in S_i$, let
$C_i(p^t; b) = \sum_{s \,:\, s_i = b} c_i(s) \prod_{j \ne i} p^t_j(s_j)$ be the expected cost of
$b$ to player $i$ against the other players' vectors of round $t$. Player $i$ has the learning rate
$\eta_i = \sqrt{m_i \ln m_i / T}$ and runs one copy of Hedge for each strategy $a \in S_i$, from
equal weights: in each round $u$ copy $a$ is charged the cost vector $C_i(p^u; \cdot)$ scaled by
$p^u_i(a)$, and in round $t$ it plays the distribution

$$
q^t_{i,a}(b) = \frac{\exp\bigl(-\eta_i \sum_{u < t} p^u_i(a)\, C_i(p^u; b)\bigr)}
  {\sum_{b' \in S_i} \exp\bigl(-\eta_i \sum_{u < t} p^u_i(a)\, C_i(p^u; b')\bigr)}
$$

on $S_i$. The vectors $p^t_i$ form a run of the dynamics when, for every player $i$ and every round
$t$, $p^t_i$ is a probability distribution on $S_i$ (nonnegative entries with sum $1$) that is
stationary for the row-stochastic matrix $Q^t_i = (q^t_{i,a}(b))_{a, b \in S_i}$, that is,
$p^t_i(b) = \sum_{a \in S_i} p^t_i(a)\, q^t_{i,a}(b)$ for every $b \in S_i$. All players are thus
coupled through the same profile $p^t$ in every round. For $m_i = 1$ the rate is $\eta_i = 0$. For
$T = 0$ there is no round, so the condition holds vacuously; if $T \ge 1$ and some $S_i$ is empty,
no family of vectors is a run.

The encoding of the dynamics as a condition on the vectors of every round is introduced here.

Source: as defined on the repository page [Coupled Blum–Mansour swap-regret dynamics](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GameTheory/noncooperative-games/no-regret-dynamics/learning-dynamics-in-games/coupled-blum-mansour-swap-regret-dynamics.md),
which credits Avrim Blum and Yishay Mansour, "From External to Internal Regret", Journal of
Machine Learning Research, 2007 (not read; unverified). -/
def IsGameDynamics (cost : ι → (∀ i, S i) → ℝ) (p : Fin T → ∀ i, S i → ℝ) : Prop :=
  ∀ i, IsStationaryPlay
    (copiesPlay (√(Fintype.card (S i) * log (Fintype.card (S i)) / T))
      (fun t ↦ pureCost cost (p t) i) (fun t ↦ p t i))
    (fun t ↦ p t i)

/-- **Runs of the coupled Blum–Mansour dynamics, player by player.** In a finite cost game, with
finitely many players $i$, finite strategy sets $S_i$ of sizes $m_i = |S_i|$ and real costs
$c_i(s)$ at the strategy profiles $s$, real vectors $p^t_i$ on $S_i$, for the rounds
$t \in \{0, \dots, T - 1\}$ and the players $i$, form a run of the coupled Blum–Mansour
swap-regret dynamics exactly when, for every player $i$ separately, the sequence
$(p^t_i)_{t < T}$ is a stationary play of player $i$'s Hedge copies. That is: in every round $t$,
the distribution $q^t_{i,a}$ of every copy $a \in S_i$ is a probability distribution on $S_i$, the
vector $p^t_i$ is a probability distribution on $S_i$, and
$p^t_i(b) = \sum_{a \in S_i} p^t_i(a)\, q^t_{i,a}(b)$ for every $b \in S_i$. Here $q^t_{i,a}$ is
proportional to $b \mapsto \exp\bigl(-\eta_i \sum_{u < t} p^u_i(a)\, C_i(p^u; b)\bigr)$ with the
rate $\eta_i = \sqrt{m_i \ln m_i / T}$, which is $0$ for $m_i = 1$, and
$C_i(p^u; b) = \sum_{s \,:\, s_i = b} c_i(s) \prod_{j \ne i} p^u_j(s_j)$ is the expected cost of
$b$ to player $i$ against the other players' vectors of round $u$. For $T = 0$ both sides hold.

Source: derived here. -/
theorem isGameDynamics_iff (cost : ι → (∀ i, S i) → ℝ) (p : Fin T → ∀ i, S i → ℝ) :
    IsGameDynamics cost p ↔ ∀ i, IsStationaryPlay
      (copiesPlay (√(Fintype.card (S i) * log (Fintype.card (S i)) / T))
        (fun t ↦ pureCost cost (p t) i) (fun t ↦ p t i))
      (fun t ↦ p t i) :=
  Iff.rfl

/- The distributions of player `i`'s Hedge copies in round `t` depend only on the plays of the
rounds before `t`. -/
private theorem copiesPlay_pureCost_congr (cost : ι → (∀ i, S i) → ℝ) (η : ℝ) (i : ι)
    {p p' : Fin T → ∀ i, S i → ℝ} (t : Fin T) (h : ∀ s : Fin T, (s : ℕ) < t → p s = p' s) :
    copiesPlay η (fun s ↦ pureCost cost (p s) i) (fun s ↦ p s i) t =
      copiesPlay η (fun s ↦ pureCost cost (p' s) i) (fun s ↦ p' s i) t := by
  have hc : ∀ a b, cumLoss (scaledLoss (fun s ↦ p s i) (fun s ↦ pureCost cost (p s) i) a) t b =
      cumLoss (scaledLoss (fun s ↦ p' s i) (fun s ↦ pureCost cost (p' s) i) a) t b := by
    intro a b
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [scaledLoss, h s (Finset.mem_filter.1 hs).2]
  funext a b
  simp only [copiesPlay, hedgePlay, hedgeWeight, hc]

/-- **Coupled Blum–Mansour swap-regret dynamics have runs.** For every finite cost game, with
finitely many players $i$, finite nonempty strategy sets $S_i$ and real costs $c_i(s)$ at the
strategy profiles $s$, and for every horizon $T \ge 0$, there are real vectors $p^t_i$ on $S_i$,
for the rounds $t \in \{0, \dots, T - 1\}$ and the players $i$, that form a run of the coupled
Blum–Mansour swap-regret dynamics with the learning rates $\eta_i = \sqrt{|S_i| \ln |S_i| / T}$.
That is: in every round $t$ and for every player $i$, the vector $p^t_i$ is a probability
distribution on $S_i$ that is stationary for the row-stochastic matrix whose row $a \in S_i$ is
the distribution played by player $i$'s Hedge copy for $a$, proportional on $S_i$ to
$b \mapsto \exp\bigl(-\eta_i \sum_{u < t} p^u_i(a)\, C_i(p^u; b)\bigr)$. Here
$C_i(p^u; b) = \sum_{s \,:\, s_i = b} c_i(s) \prod_{j \ne i} p^u_j(s_j)$ is the expected cost of
$b$ to player $i$ against the other players' vectors of round $u$. For $T = 0$ the empty family
is a run.

Source: derived here. -/
theorem exists_isGameDynamics [∀ i, Nonempty (S i)] (cost : ι → (∀ i, S i) → ℝ) (T : ℕ) :
    ∃ p : Fin T → ∀ i, S i → ℝ, IsGameDynamics cost p := by
  classical
  set η : ι → ℝ := fun i ↦ √(Fintype.card (S i) * log (Fintype.card (S i)) / T) with hη
  -- The copies' distributions in a round depend only on the earlier rounds, so stationary
  -- distributions can be chosen for all players at once, round after round.
  have key : ∀ m ≤ T, ∃ p : Fin T → ∀ i, S i → ℝ, ∀ t : Fin T, (t : ℕ) < m → ∀ i,
      IsSimplex (p t i) ∧ ∀ b, p t i b =
        ∑ a, p t i a * copiesPlay (η i) (fun s ↦ pureCost cost (p s) i) (fun s ↦ p s i) t a b := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨fun _ _ _ ↦ 0, fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hm)
      set tm : Fin T := ⟨m, hm⟩ with htm
      have hr : ∀ i, ∃ r : S i → ℝ, IsSimplex r ∧ ∀ b, r b =
          ∑ a, r a * copiesPlay (η i) (fun s ↦ pureCost cost (p s) i) (fun s ↦ p s i) tm a b := by
        intro i
        obtain ⟨q, hq⟩ := exists_isStationaryPlay
          (copiesPlay (η i) (fun s ↦ pureCost cost (p s) i) (fun s ↦ p s i))
          (isSimplex_copiesPlay _ _ _)
        exact ⟨q tm, hq.2.1 tm, hq.2.2 tm⟩
      choose r hr using hr
      set p' := Function.update p tm r with hp'
      have hagree : ∀ s : Fin T, (s : ℕ) < m → p' s = p s := by
        intro s hs
        rw [hp', Function.update_of_ne]
        exact fun h ↦ by rw [h] at hs; exact lt_irrefl _ hs
      refine ⟨p', fun t ht i ↦ ?_⟩
      have hq := copiesPlay_pureCost_congr cost (η i) i t fun s hs ↦ hagree s (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
      · rw [hq, hagree t ht]
        exact hp t ht i
      · have htt : t = tm := Fin.ext ht
        subst htt
        rw [hq, hp', Function.update_self]
        exact hr i
  obtain ⟨p, hp⟩ := key T le_rfl
  exact ⟨p, fun i ↦ ⟨isSimplex_copiesPlay _ _ _, fun t ↦ (hp t t.isLt i).1,
    fun t b ↦ (hp t t.isLt i).2 b⟩⟩

end Cslib.MachineLearning.BlumMansourHedge
