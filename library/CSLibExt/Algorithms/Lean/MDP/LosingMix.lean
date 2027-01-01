/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Probability.MarkovChain.CesaroLimit

/-!
# Two losing policies whose random mixture wins

Two stationary policies each lose on average. Can choosing between them by a fair coin at every step
win? A player bets one unit on a coin at every step; the probability of winning depends on the game
played and on the capital modulo $3$. This is a decision process with three states (the capital
modulo $3$), one action per game, and reward $2p - 1$ for a win probability $p$, the expected gain
of the capital. Stationary policies are compared by their average reward per step, the limit of the
expected mean reward over the first $N$ steps. The definitions take real numbers $p(a, s)$ and read
a quotient by $0$ as $0$; in the theorems the $p(a, s)$ lie in $[0, 1]$ and are win probabilities.

* `coinGame`: the decision process with three states for real numbers $p(a, s)$, the win
  probabilities when they lie in $[0, 1]$.
* `winProb`: the average $w(s) = \sum_a \pi(a \mid s)\, p(a, s)$; when the $p(a, s)$ are win
  probabilities, it is the probability that the stationary stochastic policy $\pi$ wins a step at
  the residue $s$.
* `stepMean`: the expected mean reward over the first $N$ steps of a stationary stochastic policy.
* `cycleLaw`: the weights proportional to $1 - w(s + 1)(1 - w(s + 2))$, the stationary law when $0
  \le w(s) \le 1$.
* `cycleDrift`: the average reward per step when $0 \le w(s) \le 1$, the number $3 (w_0 w_1 w_2 -
  q_0 q_1 q_2) / (2 + w_0 w_1 w_2 + q_0 q_1 q_2)$, with $q_s = 1 - w_s$.
* `coinGame_stochastic`: for win probabilities in $[0, 1]$, the transition probabilities are
  nonnegative and sum to $1$.
* `average_reward_coinGame`: for win probabilities in $[0, 1]$ and every stationary stochastic
  policy, the residue moves up with probability $w(s)$ and down otherwise, `cycleLaw w` is the
  only stationary law, and from every state the expected mean reward over $N$ steps tends to
  `cycleDrift w`.
* `games`: for $-1/4 \le \varepsilon \le 1/10$, game A wins with probability $1/2 - \varepsilon$,
  and game B with probability $1/10 - \varepsilon$ at the residue $0$ and $3/4 - \varepsilon$ at the
  residues $1$ and $2$.
* `losing_mix`: for $0 < \varepsilon \le 1/100$, the policies that always play A and always play B
  have negative average rewards, $-2\varepsilon$ and `cycleDrift` of the win probabilities of B,
  and the policy that plays A or B with probability $1/2$ each at every step has a positive one.

**Reading.** For $\varepsilon = 1/200$ the average rewards are $-1/100$ for A,
$-73443/8446300 \approx -0.0087$ for B and $223/14200 \approx 0.0157$ for the mixture (tests). The
deterministic stationary policy that plays A at the residue $0$ and B at the residues $1$ and $2$
has average reward $2902797/9230300 \approx 0.314$ (a test), more than the mixture.

No aperiodicity is assumed: for win probabilities $0$ or $1$ the chain may be periodic, and
`average_reward_coinGame` still gives the limit of the expected mean reward.

## References

* G. P. Harmer and D. Abbott, *Losing strategies can win by Parrondo's paradox*, Nature 402 (1999).
* G. P. Harmer and D. Abbott, *Parrondo's paradox*, Statistical Science 14 (1999).
* T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), §38.2.
-/

@[expose] public section

open Filter Topology Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision.LosingMix

open Simplex Simplex.StochasticPolicy

variable {A : Type*}

/-- **The coin games as a decision process with three states.** For a type $A$ of games and real
numbers $p(a, s)$ for the game $a$ at the residue $s \in \{0, 1, 2\}$, the decision process has the
residues of the capital modulo $3$ as states and the games as actions. Playing $a$ at $s$ has the
transition weight $p(a, s)$ to $s + 1$ and $1 - p(a, s)$ to $s - 1$, addition modulo $3$, and the
reward $2 p(a, s) - 1$. For $0 \le p(a, s) \le 1$ these weights are probabilities, $p(a, s)$ is the
probability of winning, and the reward is the expected gain of a bet of one unit.

Source: the capital-dependent coin games of G. P. Harmer and D. Abbott, *Losing strategies can win
by Parrondo's paradox*, Nature 402 (1999); written here as a decision process whose states are the
residues of the capital modulo $3$ and whose actions are the games. -/
noncomputable def coinGame (p : A → Fin 3 → ℝ) : MDP (Fin 3) A ℝ where
  reward s a := 2 * p a s - 1
  prob s a s' := if s' = s + 1 then p a s else if s' = s - 1 then 1 - p a s else 0

/-- **For win probabilities in $[0, 1]$, the decision process with three states is stochastic.** For
a type $A$ of games and win probabilities $p(a, s) \in [0, 1]$, the transition probabilities of this
process (to $s + 1$ with probability $p(a, s)$, to $s - 1$ with probability $1 - p(a, s)$) are
nonnegative and sum to $1$ over the next residue, for every residue and every game.

Source: derived here, with its proof. -/
theorem coinGame_stochastic {p : A → Fin 3 → ℝ} (hp : ∀ a s, 0 ≤ p a s ∧ p a s ≤ 1) :
    (coinGame p).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [coinGame]
    split_ifs <;> linarith [hp a s]
  · simp only [coinGame, Fin.sum_univ_three]
    fin_cases s <;> simp +decide

variable [Fintype A]

/-- **Average of the win probabilities under a stationary stochastic policy.** For real numbers
$p(a, s)$ and a stationary stochastic policy $\pi$, which takes the game $a$ at the residue $s$ with
probability $\pi(a \mid s)$, the number $w(s) = \sum_a \pi(a \mid s)\, p(a, s)$. When the $p(a, s)$
are win probabilities, it is the probability of winning a step at the residue $s$.

Source: introduced here as notation. -/
noncomputable def winProb (p : A → Fin 3 → ℝ) (π : StochasticPolicy (Fin 3) A) (s : Fin 3) : ℝ :=
  ∑ a, π.prob s a * p a s

/-- **Expected mean reward of a stationary stochastic policy over $N$ steps.** For a decision
process with finitely many states, transition matrix $P_\pi$ and expected reward $r_\pi$ of a
stationary stochastic policy $\pi$, a state $s$ and $N \in \mathbb{N}$, it is $N^{-1} \sum_{t < N}
(P_\pi^t r_\pi)(s)$, and $0$ for $N = 0$. For a stochastic decision process it stands for the
expected mean reward over the first $N$ steps from $s$.

Source: the expected mean reward over $N$ steps of T. Lattimore and C. Szepesvári, *Bandit
Algorithms*, Cambridge University Press (2020), §38.2; written here for stationary stochastic
policies with the powers of the transition matrix. -/
noncomputable def stepMean {S : Type*} [Fintype S] [DecidableEq S] (M : MDP S A ℝ)
    (π : StochasticPolicy S A) (s : S) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((policyKernel M π ^ t) *ᵥ policyReward M π) s

/-- **Formula for the stationary law of the residue.** For real numbers $w(s)$ at the residues $s
\in \{0, 1, 2\}$ and $q(s) = 1 - w(s)$, it gives the residue $s$ the weight

$$\frac{1 - w(s + 1)\, q(s + 2)}{2 + w(0) w(1) w(2) + q(0) q(1) q(2)},$$

with addition modulo $3$, and $0$ when the denominator is $0$. For $0 \le w(s) \le 1$ this is the
stationary law of the walk that moves from $s$ to $s + 1$ with probability $w(s)$ and to $s - 1$
otherwise.

Source: in substance, for equal win probabilities at the residues $1$ and $2$, the stationary law of
the capital modulo $3$ is in G. P. Harmer and D. Abbott, *Parrondo's paradox*, Statistical Science
14 (1999); written here in closed form for three win probabilities. -/
noncomputable def cycleLaw (w : Fin 3 → ℝ) (s : Fin 3) : ℝ :=
  (1 - w (s + 1) * (1 - w (s + 2))) /
    (2 + w 0 * w 1 * w 2 + (1 - w 0) * (1 - w 1) * (1 - w 2))

/-- **Formula for the average reward of the walk on the residues.** For real numbers $w(s)$ at the
residues $s \in \{0, 1, 2\}$ and $q(s) = 1 - w(s)$, it is

$$\frac{3 \bigl(w(0) w(1) w(2) - q(0) q(1) q(2)\bigr)}{2 + w(0) w(1) w(2) + q(0) q(1) q(2)},$$

and $0$ when the denominator is $0$. For $0 \le w(s) \le 1$ this is the average reward per step of
the walk that wins at $s$ with probability $w(s)$.

Source: in substance, for equal win probabilities at the residues $1$ and $2$, that the sign of $w_0
w_1^2 - q_0 q_1^2$ decides whether the game wins or loses is in G. P. Harmer and D. Abbott,
*Parrondo's paradox*, Statistical Science 14 (1999); written here in closed form for three win
probabilities. -/
noncomputable def cycleDrift (w : Fin 3 → ℝ) : ℝ :=
  3 * (w 0 * w 1 * w 2 - (1 - w 0) * (1 - w 1) * (1 - w 2)) /
    (2 + w 0 * w 1 * w 2 + (1 - w 0) * (1 - w 1) * (1 - w 2))


/-! ### The walk on the residues modulo `3` -/

section Cycle

variable {w : Fin 3 → ℝ}

private theorem fin3_add : (0 : Fin 3) + 1 = 1 ∧ (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 1 = 2 ∧
    (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 := by decide

-- The normalizing constant is at least `2`.
private theorem two_le_norm (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) :
    2 ≤ 2 + w 0 * w 1 * w 2 + (1 - w 0) * (1 - w 1) * (1 - w 2) := by
  obtain ⟨h0, h0'⟩ := hw 0
  obtain ⟨h1, h1'⟩ := hw 1
  obtain ⟨h2, h2'⟩ := hw 2
  have a := mul_nonneg (mul_nonneg h0 h1) h2
  have b := mul_nonneg (mul_nonneg (sub_nonneg.2 h0') (sub_nonneg.2 h1')) (sub_nonneg.2 h2')
  linarith

-- The row vector times the kernel of the walk, coordinate by coordinate.
private theorem vecMul_cycle {K : Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ s s', K s s' = if s' = s + 1 then w s else if s' = s - 1 then 1 - w s else 0)
    (v : Fin 3 → ℝ) :
    (v ᵥ* K) 0 = v 2 * w 2 + v 1 * (1 - w 1) ∧ (v ᵥ* K) 1 = v 0 * w 0 + v 2 * (1 - w 2) ∧
      (v ᵥ* K) 2 = v 1 * w 1 + v 0 * (1 - w 0) := by
  simp only [vecMul, dotProduct, Fin.sum_univ_three, hK]
  refine ⟨?_, ?_, ?_⟩ <;> simp +decide <;> ring

end Cycle

-- The kernel of a stationary stochastic policy in the coin game.
private theorem policyKernel_coinGame (p : A → Fin 3 → ℝ) (π : StochasticPolicy (Fin 3) A)
    (s s' : Fin 3) : policyKernel (coinGame p) π s s' =
      if s' = s + 1 then winProb p π s else if s' = s - 1 then 1 - winProb p π s else 0 := by
  simp only [policyKernel, coinGame, winProb]
  split_ifs
  · rfl
  · simp only [mul_sub, mul_one, Finset.sum_sub_distrib, π.sum_prob]
  · simp

-- The expected reward of a stationary stochastic policy in the coin game.
private theorem policyReward_coinGame (p : A → Fin 3 → ℝ) (π : StochasticPolicy (Fin 3) A)
    (s : Fin 3) : policyReward (coinGame p) π s = 2 * winProb p π s - 1 := by
  simp only [policyReward, coinGame, winProb, mul_sub, mul_one, Finset.sum_sub_distrib,
    π.sum_prob, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

-- The probability of winning under a policy lies in `[0, 1]`.
private theorem winProb_mem {p : A → Fin 3 → ℝ} (hp : ∀ a s, 0 ≤ p a s ∧ p a s ≤ 1)
    (π : StochasticPolicy (Fin 3) A) (s : Fin 3) : 0 ≤ winProb p π s ∧ winProb p π s ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (π.prob_nonneg s a) (hp a s).1, ?_⟩
  calc winProb p π s ≤ ∑ a, π.prob s a :=
        Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (π.prob_nonneg s a) (hp a s).2
    _ = 1 := π.sum_prob s

/-- **For win probabilities in $[0, 1]$ and every stationary stochastic policy, the walk on the
residues modulo $3$ has exactly one stationary law, and the average reward per step from every state
is $3 (w_0 w_1 w_2 - q_0 q_1 q_2) / (2 + w_0 w_1 w_2 + q_0 q_1 q_2)$.** Let $A$ be a finite type of
games with win probabilities $p(a, s) \in [0, 1]$ at the residues $s \in \{0, 1, 2\}$, and $\pi$ a
stationary stochastic policy, which takes the game $a$ at the residue $s$ with probability $\pi(a
\mid s)$. Let $w(s) = \sum_a \pi(a \mid s)\, p(a, s)$, $q(s) = 1 - w(s)$, $P_\pi$ the transition
matrix and $r_\pi$ the expected reward of $\pi$ in the decision process with three states. Then:

1. for every residue $s$, $P_\pi(s, s + 1) = w(s)$, $P_\pi(s, s - 1) = q(s)$ and
   $r_\pi(s) = 2 w(s) - 1$;
2. the law $L$ with $L(s) = (1 - w(s + 1) q(s + 2)) / (2 + w_0 w_1 w_2 + q_0 q_1 q_2)$ is
   nonnegative, sums to $1$ and satisfies $L P_\pi = L$;
3. every real vector $v \ge 0$ with $\sum_s v(s) = 1$ and $v P_\pi = v$ equals $L$;
4. from every state $s_0$, $N^{-1} \sum_{t < N} (P_\pi^t r_\pi)(s_0)$ tends to
   $3 (w_0 w_1 w_2 - q_0 q_1 q_2) / (2 + w_0 w_1 w_2 + q_0 q_1 q_2)$ as $N \to \infty$.

Source: in substance, for $w_1 = w_2$, the condition for such a game to be fair, losing or winning,
by the sign of $w_0 w_1^2 - q_0 q_1^2$, is in G. P. Harmer and D. Abbott, *Parrondo's paradox*,
Statistical Science 14 (1999). Derived here: the closed forms of the stationary law and of the
average reward for all win probabilities in $[0, 1]$, the uniqueness of the stationary law without
positivity, and the form for stationary stochastic policies, with their proofs. -/
theorem average_reward_coinGame {p : A → Fin 3 → ℝ} (hp : ∀ a s, 0 ≤ p a s ∧ p a s ≤ 1)
    (π : StochasticPolicy (Fin 3) A) :
    (∀ s, policyKernel (coinGame p) π s (s + 1) = winProb p π s ∧
      policyKernel (coinGame p) π s (s - 1) = 1 - winProb p π s ∧
      policyReward (coinGame p) π s = 2 * winProb p π s - 1) ∧
    ((∀ s, 0 ≤ cycleLaw (winProb p π) s) ∧ ∑ s, cycleLaw (winProb p π) s = 1 ∧
      cycleLaw (winProb p π) ᵥ* policyKernel (coinGame p) π = cycleLaw (winProb p π)) ∧
    (∀ w : Fin 3 → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 →
      w ᵥ* policyKernel (coinGame p) π = w → w = cycleLaw (winProb p π)) ∧
    ∀ s₀, Tendsto (stepMean (coinGame p) π s₀) atTop (𝓝 (cycleDrift (winProb p π))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fin3_add
  have hw := winProb_mem hp π
  have hK := policyKernel_coinGame p π
  have hR := policyReward_coinGame p π
  have hD := two_le_norm hw
  set w := winProb p π with hw_def
  set K := policyKernel (coinGame p) π with hK_def
  set L := cycleLaw w with hL_def
  have hDpos : 0 < 2 + w 0 * w 1 * w 2 + (1 - w 0) * (1 - w 1) * (1 - w 2) := by linarith
  have hDne := hDpos.ne'
  have hL0 : L 0 = (1 - w 1 * (1 - w 2)) /
      (2 + w 0 * w 1 * w 2 + (1 - w 0) * (1 - w 1) * (1 - w 2)) := by
    simp only [hL_def, cycleLaw, a1, a2]
  have hL1 : L 1 = (1 - w 2 * (1 - w 0)) /
      (2 + w 0 * w 1 * w 2 + (1 - w 0) * (1 - w 1) * (1 - w 2)) := by
    simp only [hL_def, cycleLaw, a3, a4]
  have hL2 : L 2 = (1 - w 0 * (1 - w 1)) /
      (2 + w 0 * w 1 * w 2 + (1 - w 0) * (1 - w 1) * (1 - w 2)) := by
    simp only [hL_def, cycleLaw, a5, a6]
  have hLsum : L 0 + L 1 + L 2 = 1 := by
    rw [hL0, hL1, hL2, ← add_div, ← add_div, div_eq_one_iff_eq hDne]
    ring
  have hLfix : L ᵥ* K = L := by
    obtain ⟨f0, f1, f2⟩ := vecMul_cycle hK L
    funext s
    fin_cases s
    · rw [Fin.zero_eta, f0, hL0, hL1, hL2]
      field_simp
      ring
    · rw [Fin.mk_one, f1, hL0, hL1, hL2]
      field_simp
      ring
    · change (L ᵥ* K) 2 = L 2
      rw [f2, hL0, hL1, hL2]
      field_simp
      ring
  have huniq : ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 → v ᵥ* K = v → v = L := by
    intro v _ hv hfix
    obtain ⟨e0, e1, e2⟩ := vecMul_cycle hK v
    obtain ⟨f0, f1, f2⟩ := vecMul_cycle hK L
    rw [hfix] at e0 e1 e2
    rw [hLfix] at f0 f1 f2
    rw [Fin.sum_univ_three] at hv
    have E0 : (v 0 - L 0) * (1 + w 2) - (v 1 - L 1) * ((1 - w 1) - w 2) = 0 := by
      linear_combination e0 - f0 + w 2 * (hv - hLsum)
    have E1 : (v 1 - L 1) * (1 + (1 - w 2)) - (v 0 - L 0) * (w 0 - (1 - w 2)) = 0 := by
      linear_combination e1 - f1 + (1 - w 2) * (hv - hLsum)
    have hB : (v 0 - L 0) * ((1 + w 2) * (1 + (1 - w 2)) - (w 0 - (1 - w 2)) *
        ((1 - w 1) - w 2)) = 0 := by
      linear_combination (1 + (1 - w 2)) * E0 + ((1 - w 1) - w 2) * E1
    obtain ⟨h0, h0'⟩ := hw 0
    obtain ⟨h1, h1'⟩ := hw 1
    obtain ⟨h2, h2'⟩ := hw 2
    have hBpos : 0 < (1 + w 2) * (1 + (1 - w 2)) - (w 0 - (1 - w 2)) * ((1 - w 1) - w 2) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (w 0 - (1 - w 2)))
          (by linarith : (0 : ℝ) ≤ 1 + ((1 - w 1) - w 2)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (w 0 - (1 - w 2)))
          (by linarith : (0 : ℝ) ≤ 1 - ((1 - w 1) - w 2)),
        mul_nonneg h2 (by linarith : (0 : ℝ) ≤ 1 - w 2)]
    have u0 : v 0 - L 0 = 0 := (mul_eq_zero.1 hB).resolve_right hBpos.ne'
    have u1 : v 1 - L 1 = 0 := by
      rw [u0, zero_mul, sub_zero] at E1
      exact (mul_eq_zero.1 E1).resolve_right (by linarith)
    funext s
    fin_cases s
    · exact sub_eq_zero.1 u0
    · exact sub_eq_zero.1 u1
    · change v 2 = L 2
      linarith
  refine ⟨fun s => ⟨?_, ?_, hR s⟩, ⟨fun s => ?_, ?_, hLfix⟩, ?_, ?_⟩
  · simp [hK]
  · have hne : s - 1 ≠ s + 1 := by fin_cases s <;> decide
    simp [hK, hne]
  · obtain ⟨h1, h1'⟩ := hw (s + 1)
    obtain ⟨h2, h2'⟩ := hw (s + 2)
    exact div_nonneg (by nlinarith) hDpos.le
  · rw [Fin.sum_univ_three, hLsum]
  · exact huniq
  · intro s₀
    have hKmem : K ∈ rowStochastic ℝ (Fin 3) := policyKernel_mem (coinGame_stochastic hp) π
    have h := MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow
      hKmem huniq (v₀ := Pi.single s₀ 1) (by simp) (policyReward (coinGame p) π)
    have hlim : policyReward (coinGame p) π ⬝ᵥ L = cycleDrift w := by
      simp only [dotProduct, Fin.sum_univ_three, hR, hL0, hL1, hL2, cycleDrift]
      field_simp
      ring
    rw [hlim] at h
    refine h.congr fun n => ?_
    simp only [stepMean]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_comm, ← dotProduct_mulVec]
    simp
    rfl


/-- **Games A and B.** For $\varepsilon \in \mathbb{R}$, the numbers $1/2 - \varepsilon$ at every
residue for game A, and $1/10 - \varepsilon$ at the residue $0$ and $3/4 - \varepsilon$ at the
residues $1$ and $2$ for game B. For $-1/4 \le \varepsilon \le 1/10$ they lie in $[0, 1]$ and are
win probabilities.

Source: the games A and B of G. P. Harmer and D. Abbott, *Losing strategies can win by Parrondo's
paradox*, Nature 402 (1999), with $\varepsilon = 0.005$ there; written here as win probabilities on
the residues modulo $3$. -/
noncomputable def games (ε : ℝ) : Bool → Fin 3 → ℝ
  | false, _ => 1 / 2 - ε
  | true, s => if s = 0 then 1 / 10 - ε else 3 / 4 - ε

/-- **For $0 < \varepsilon \le 1/100$, always playing game A and always playing game B have negative
average rewards per step, and choosing A or B by a fair coin at every step has a positive one.**
Let $0 < \varepsilon \le 1/100$. In the decision process with three states (the capital modulo
$3$) whose game A wins with probability $1/2 - \varepsilon$ and whose game B wins with probability
$1/10 - \varepsilon$ at the residue $0$ and $3/4 - \varepsilon$ at the residues $1$ and $2$, let
$D(w) = 3 (w_0 w_1 w_2 - q_0 q_1 q_2) / (2 + w_0 w_1 w_2 + q_0 q_1 q_2)$ with $q_s = 1 - w_s$. From
every state, the expected mean reward over $N$ steps tends, as $N \to \infty$:

1. to $-2\varepsilon < 0$ for the stationary policy that always plays A;
2. to $D(1/10 - \varepsilon, 3/4 - \varepsilon, 3/4 - \varepsilon) < 0$ for the stationary policy
   that always plays B;
3. to $D(3/10 - \varepsilon, 5/8 - \varepsilon, 5/8 - \varepsilon) > 0$ for the stationary policy
   that plays A or B with probability $1/2$ each at every step.

Source: in substance, that A and B lose and their random mixture wins, for $\varepsilon = 0.005$, is
in G. P. Harmer and D. Abbott, *Losing strategies can win by Parrondo's paradox*, Nature 402 (1999),
known as Parrondo's paradox. Derived here: the range $0 < \varepsilon \le 1/100$ and the form for
stationary policies of a decision process, with its proof. -/
theorem losing_mix {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (s₀ : Fin 3) :
    Tendsto (stepMean (coinGame (games ε)) (ofDet fun _ => false) s₀) atTop (𝓝 (-2 * ε)) ∧
    -2 * ε < 0 ∧
    Tendsto (stepMean (coinGame (games ε)) (ofDet fun _ => true) s₀) atTop
      (𝓝 (cycleDrift fun s => if s = 0 then 1 / 10 - ε else 3 / 4 - ε)) ∧
    cycleDrift (fun s => if s = 0 then 1 / 10 - ε else 3 / 4 - ε) < 0 ∧
    Tendsto (stepMean (coinGame (games ε))
      (mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true)) s₀)
      atTop (𝓝 (cycleDrift fun s => if s = 0 then 3 / 10 - ε else 5 / 8 - ε)) ∧
    0 < cycleDrift (fun s => if s = 0 then 3 / 10 - ε else 5 / 8 - ε) := by
  have hp : ∀ a s, 0 ≤ games ε a s ∧ games ε a s ≤ 1 := by
    intro a s
    cases a
    · exact ⟨by simp only [games]; linarith, by simp only [games]; linarith⟩
    · simp only [games]
      split_ifs <;> constructor <;> linarith
  have hA : winProb (games ε) (ofDet fun _ => false) = fun _ => 1 / 2 - ε := by
    funext s
    simp [winProb, ofDet_prob, games]
  have hB : winProb (games ε) (ofDet fun _ => true) =
      fun s => if s = 0 then 1 / 10 - ε else 3 / 4 - ε := by
    funext s
    simp [winProb, ofDet_prob, games]
  have hC : winProb (games ε)
      (mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true)) =
      fun s => if s = 0 then 3 / 10 - ε else 5 / 8 - ε := by
    funext s
    rw [winProb, Fintype.sum_bool, mix_prob, mix_prob, ofDet_prob, ofDet_prob, ofDet_prob,
      ofDet_prob]
    by_cases h : s = 0 <;> simp [games, h] <;> ring
  have tA := (average_reward_coinGame hp (ofDet fun _ => false)).2.2.2 s₀
  have tB := (average_reward_coinGame hp (ofDet fun _ => true)).2.2.2 s₀
  have tC := (average_reward_coinGame hp
    (mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => false) (ofDet fun _ => true))).2.2.2 s₀
  rw [hA] at tA
  rw [hB] at tB
  rw [hC] at tC
  have dA : cycleDrift (fun _ => 1 / 2 - ε) = -2 * ε := by
    simp only [cycleDrift]
    have : 0 < 2 + (1 / 2 - ε) * (1 / 2 - ε) * (1 / 2 - ε) +
        (1 - (1 / 2 - ε)) * (1 - (1 / 2 - ε)) * (1 - (1 / 2 - ε)) := by nlinarith
    rw [div_eq_iff this.ne']
    ring
  rw [dA] at tA
  refine ⟨tA, by linarith, tB, ?_, tC, ?_⟩
  · have e2 : ε * ε ≤ ε / 100 := by nlinarith
    have e3 : 0 < ε * ε * ε := by positivity
    simp only [cycleDrift, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      ↓reduceIte]
    apply div_neg_of_neg_of_pos
    · nlinarith
    · have a : 0 ≤ (1 / 10 - ε) * (3 / 4 - ε) * (3 / 4 - ε) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have b : 0 ≤ (1 - (1 / 10 - ε)) * (1 - (3 / 4 - ε)) * (1 - (3 / 4 - ε)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
  · have e2 : ε * ε ≤ ε / 100 := by nlinarith
    have e3 : ε * ε * ε ≤ ε / 10000 := by nlinarith
    simp only [cycleDrift, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      ↓reduceIte]
    apply div_pos
    · nlinarith
    · have a : 0 ≤ (3 / 10 - ε) * (5 / 8 - ε) * (5 / 8 - ε) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have b : 0 ≤ (1 - (3 / 10 - ε)) * (1 - (5 / 8 - ε)) * (1 - (5 / 8 - ε)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith

end Cslib.Algorithms.Lean.MarkovDecision.LosingMix
