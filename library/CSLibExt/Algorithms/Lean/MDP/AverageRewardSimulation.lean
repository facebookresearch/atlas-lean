/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AverageReward
public import MathlibExt.Data.Fintype.Oscillation
public import MathlibExt.LinearAlgebra.Matrix.SymmetricSwitch
public import MathlibExt.Probability.MarkovChain.CesaroLimit
public import MathlibExt.Probability.StationaryDistributionDerivative

/-!
# The simulation lemma for the average reward

When a Markov chain or a decision process is replaced by a nearby model, how far can its long-run
average reward move? Not by an amount proportional to the change of the transition probabilities
alone: in a chain with two states that switches with probability $a$, making one state absorbing
changes one row by $a$ in total variation and moves the average reward from $1/2$ to $1$, for every
$a \in (0, 1]$. The span of the bias explains this: a solution $h$ of the Poisson equation
$g + h = r + P h$ has span $1/(2a)$ here, and the change of the average reward is at most the
change of the rewards plus half this span times the change of the rows.

* `span`: the span $\max h - \min h$ of a function on a finite set.
* `rowGap`: the largest $\ell^1$ distance $\max_s \sum_{s'} |P'(s, s') - P(s, s')|$ between
  corresponding rows of two matrices.
* `rewardGap`: the largest change $\max_s |r'(s) - r(s)|$ of a reward.
* `chainMean`: the mean $n^{-1} \sum_{k < n} (P^k r)(s)$ of the expected rewards over $n$ steps.
* `switchChain`, `stopChain`: the chain with two states that switches with probability $a$, and the
  chain whose state $0$ is absorbing and whose other row is unchanged.
* `switch_stop_example`: for $0 < a \le 1$, from every start, the mean reward of the reward
  $(1, 0)$ tends to $1/2$ for `switchChain a` and to $1$ for `stopChain a`, `rowGap` between them
  is $2a$, and half the span of a solution of the Poisson equation times $2a$ is $1/2$.
* `gain_sub_eq`: for a solution $(g, h)$ of the Poisson equation of $(P, r)$ and a real vector
  $\pi'$ with (i) $\sum_s \pi'(s) = 1$ and (ii) $\pi' P' = \pi'$,
  $\pi' \cdot r' - g = \pi' \cdot (r' - r) + \pi' \cdot ((P' - P) h)$.
* `abs_gain_sub_le`: for row-stochastic $P$, $P'$ and, in addition, (iii) $\pi' \ge 0$,
  $|\pi' \cdot r' - g| \le$ `rewardGap r r'` $+$ `span h` $/ 2 \cdot$ `rowGap P P'`.
* `span_le_of_rows`: if, after $k$ steps, the law of the state depends on the start by at most
  $\beta < 1$ in total variation, every solution $h$ has span at most $k\,$`span r`$/(1 - \beta)$.
* `abs_stationary_sub_le`: when $\pi$ is the only stationary law of $P$, the bound of
  `abs_gain_sub_le` for $|\pi' \cdot r' - \pi \cdot r|$ with a solution $h$ given by
  `MathlibExt.Probability.exists_sub_mulVec_eq`, and the same bound with $k\,$`span r`$/(1 - \beta)$
  in place of `span h`.
* `mdpRewardGap`, `mdpProbGap`: the largest changes of the rewards and of the transition laws
  between two decision processes.
* `optimalGain_sub_le`: for two stochastic decision processes with solutions $(\rho, v)$ and
  $(\rho', v')$ of their average-reward Bellman optimality equations (`IsACOE`),
  $\rho' - \rho \le$ `mdpRewardGap` $+$ `span v` $/ 2 \cdot$ `mdpProbGap`, and the same with the
  roles exchanged and `span v'`.

**Reading.** Since the mean rewards in the example differ by $1/2$ for every $a > 0$ while `rowGap`
is $2a$, no bound of the form $C \cdot$ `rowGap` with $C$ independent of the chain holds; the bound
of `abs_gain_sub_le` is attained there, with the span $1/(2a)$ of the bias, which grows as the chain
switches more slowly. By `abs_stationary_sub_le`, when after $k$ steps the law of the state depends
on the start by at most $\beta < 1$ in total variation, a change of the transition probabilities
alone moves the stationary mean by at most $k\,$`span r`$/(1 - \beta) \cdot$ `rowGap`$/2$.



## References

* P. J. Schweitzer, *Perturbation theory and finite Markov chains*, Journal of Applied Probability 5
  (1968).
* E. Seneta, *Perturbation of the stationary distribution measured by ergodicity coefficients*,
  Advances in Applied Probability 20 (1988).
* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Theorem
  38.2.
-/

@[expose] public section

open Filter Topology Matrix Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.AverageRewardSimulation

universe u

variable {S : Type u} [Fintype S]

section Notation

variable [Nonempty S]

/-- **Span of a function.** For a function $h$ on a nonempty finite set, the span is
$\max h - \min h$.

Source: the span of T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement
learning*, Journal of Machine Learning Research 11 (2010). -/
noncomputable abbrev span (h : S → ℝ) : ℝ := Fintype.oscillation h

/-- **Largest distance between corresponding rows.** For two real square matrices $P$ and $P'$
indexed by a nonempty finite set, it is $\max_s \sum_{s'} |P'(s, s') - P(s, s')|$, the largest
$\ell^1$ distance between the rows of $P$ and $P'$ at the same state, twice their total variation
for probability rows.

Source: introduced here as notation. -/
noncomputable def rowGap (P P' : Matrix S S ℝ) : ℝ :=
  univ.sup' univ_nonempty fun s => ∑ s', |P' s s' - P s s'|

/-- **Largest change of a reward.** For two real functions $r$ and $r'$ on a nonempty finite set,
it is $\max_s |r'(s) - r(s)|$.

Source: introduced here as notation. -/
noncomputable def rewardGap (r r' : S → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun s => |r' s - r s|

-- The values of a function lie between its minimum and its maximum.
private theorem le_sup'_univ (h : S → ℝ) (s : S) : h s ≤ univ.sup' univ_nonempty h :=
  le_sup' h (mem_univ s)

private theorem inf'_le_univ (h : S → ℝ) (s : S) : univ.inf' univ_nonempty h ≤ h s :=
  inf'_le h (mem_univ s)

-- The span is nonnegative.
private theorem span_nonneg (h : S → ℝ) : 0 ≤ span h := by
  have := (inf'_le_univ h (Classical.arbitrary S)).trans (le_sup'_univ h (Classical.arbitrary S))
  simp only [span, Fintype.oscillation]
  linarith

-- A vector with zero sum, paired with `h`, gives at most its `ℓ¹` norm times half the span of `h`.
private theorem abs_sum_mul_le_span {u h : S → ℝ} (hu : ∑ y, u y = 0) :
    |∑ y, u y * h y| ≤ (∑ y, |u y|) * (span h / 2) := by
  set c := (univ.sup' univ_nonempty h + univ.inf' univ_nonempty h) / 2 with hc
  have e : ∑ y, u y * h y = ∑ y, u y * (h y - c) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu, zero_mul, sub_zero]
  rw [e, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  have h1 := le_sup'_univ h y
  have h2 := inf'_le_univ h y
  simp only [span, Fintype.oscillation, hc]
  constructor <;> linarith

-- The span of a sum is at most the sum of the spans.
private theorem span_add_le (u w : S → ℝ) : span (u + w) ≤ span u + span w := by
  have hs : univ.sup' univ_nonempty (u + w) ≤
      univ.sup' univ_nonempty u + univ.sup' univ_nonempty w :=
    sup'_le _ _ fun y _ => add_le_add (le_sup'_univ u y) (le_sup'_univ w y)
  have hi : univ.inf' univ_nonempty u + univ.inf' univ_nonempty w ≤
      univ.inf' univ_nonempty (u + w) :=
    le_inf' _ _ fun y _ => add_le_add (inf'_le_univ u y) (inf'_le_univ w y)
  simp only [span, Fintype.oscillation]
  linarith

-- Subtracting a constant does not change the span.
private theorem span_sub_const (r : S → ℝ) (g : ℝ) : span (fun s => r s - g) = span r := by
  have hs : univ.sup' univ_nonempty (fun s => r s - g) = univ.sup' univ_nonempty r - g := by
    refine le_antisymm (sup'_le _ _ fun y _ => by linarith [le_sup'_univ r y]) ?_
    obtain ⟨y, -, hy⟩ := univ.exists_mem_eq_sup' univ_nonempty r
    rw [hy]
    exact le_sup' (fun s => r s - g) (mem_univ y)
  have hi : univ.inf' univ_nonempty (fun s => r s - g) = univ.inf' univ_nonempty r - g := by
    refine le_antisymm ?_ (le_inf' _ _ fun y _ => by linarith [inf'_le_univ r y])
    obtain ⟨y, -, hy⟩ := univ.exists_mem_eq_inf' univ_nonempty r
    rw [hy]
    exact inf'_le (fun s => r s - g) (mem_univ y)
  simp only [span, Fintype.oscillation, hs, hi]
  ring

-- A matrix whose rows sum to `1` and are pairwise within `c` (half the `ℓ¹` distance) shrinks the
-- span by the factor `c`.
private theorem span_mulVec_le {Q : Matrix S S ℝ} (hQ : ∀ s, ∑ y, Q s y = 1) {c : ℝ}
    (hc : ∀ s s', (∑ y, |Q s y - Q s' y|) / 2 ≤ c) (u : S → ℝ) :
    span (Q *ᵥ u) ≤ c * span u := by
  obtain ⟨s₁, -, h₁⟩ := univ.exists_mem_eq_sup' univ_nonempty (Q *ᵥ u)
  obtain ⟨s₂, -, h₂⟩ := univ.exists_mem_eq_inf' univ_nonempty (Q *ᵥ u)
  have hu : ∑ y, (Q s₁ y - Q s₂ y) = 0 := by rw [sum_sub_distrib, hQ, hQ, sub_self]
  have key := abs_sum_mul_le_span (h := u) hu
  have e : span (Q *ᵥ u) = ∑ y, (Q s₁ y - Q s₂ y) * u y := by
    simp only [span, Fintype.oscillation, h₁, h₂, mulVec, dotProduct, sub_mul, sum_sub_distrib]
  rw [e]
  have hsp := span_nonneg u
  calc ∑ y, (Q s₁ y - Q s₂ y) * u y ≤ (∑ y, |Q s₁ y - Q s₂ y|) * (span u / 2) :=
        (le_abs_self _).trans key
    _ = (∑ y, |Q s₁ y - Q s₂ y|) / 2 * span u := by ring
    _ ≤ c * span u := mul_le_mul_of_nonneg_right (hc s₁ s₂) hsp

end Notation

variable [DecidableEq S] in
/-- **Mean of the expected rewards over $n$ steps.** For a real square matrix $P$ on a finite set
$S$, a reward $r : S \to \mathbb{R}$, a state $s$ and $n \in \mathbb{N}$, it is
$n^{-1} \sum_{k < n} (P^k r)(s)$, and $0$ for $n = 0$. For a row-stochastic $P$, $(P^k r)(s)$ is
the expected reward at step $k$ of the chain started at $s$.

Source: introduced here as notation. -/
noncomputable def chainMean (P : Matrix S S ℝ) (r : S → ℝ) (s : S) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, (P ^ k *ᵥ r) s

/-- **Chain with two states that switches with probability $a$.** The matrix with rows
$(1 - a, a)$ and $(a, 1 - a)$.

Source: introduced here as notation. -/
abbrev switchChain (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := symmetricSwitch a

/-- **Chain with two states whose state $0$ is absorbing.** The matrix with rows $(1, 0)$ and
$(a, 1 - a)$: the second row of `switchChain a`, and a first row that stays at $0$.

Source: introduced here as notation. -/
def stopChain (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; a, 1 - a]


variable [DecidableEq S] in
-- The mean reward of a chain with only one stationary law tends to its stationary mean.
private theorem tendsto_chainMean {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (huniq : ∀ w : S → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 → w ᵥ* P = w → w = π) (r : S → ℝ)
    (s₀ : S) : Tendsto (chainMean P r s₀) atTop (𝓝 (r ⬝ᵥ π)) := by
  have h := MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow
    hP huniq (v₀ := Pi.single s₀ 1) (by simp) r
  refine h.congr fun n => ?_
  simp only [chainMean]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm, ← dotProduct_mulVec]
  simp

/-- **A change of size $a$ in one row moves the average reward from $1/2$ to $1$, for every
$a \in (0, 1]$.** With $a$ small, a tiny change of one probability makes state $0$ absorbing: the
rows change by $a$ in total variation, the average reward by $1/2$; $a > 0$ is arbitrary. Let
$0 < a \le 1$, let $P$ be the chain with two states that switches with
probability $a$ (rows $(1 - a, a)$ and $(a, 1 - a)$), $P'$ the chain with rows $(1, 0)$ and
$(a, 1 - a)$, whose state $0$ is absorbing, and $r = (1, 0)$. Then, for every start $s_0$:

1. $n^{-1} \sum_{k < n} (P^k r)(s_0) \to 1/2$ as $n \to \infty$;
2. $n^{-1} \sum_{k < n} (P'^k r)(s_0) \to 1$ as $n \to \infty$;
3. $\max_s \sum_{s'} |P'(s, s') - P(s, s')| = 2a$;
4. $h = (1/(4a), -1/(4a))$ satisfies $1/2 + h(s) = r(s) + (P h)(s)$ for both states $s$;
5. $(\max h - \min h)/2 \cdot 2a = 1/2$.

Source: derived here, with its proof. -/
theorem switch_stop_example {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (s₀ : Fin 2) :
    Tendsto (chainMean (switchChain a) ![1, 0] s₀) atTop (𝓝 (1 / 2)) ∧
    Tendsto (chainMean (stopChain a) ![1, 0] s₀) atTop (𝓝 1) ∧
    rowGap (switchChain a) (stopChain a) = 2 * a ∧
    (∀ s, 1 / 2 + ![1 / (4 * a), -(1 / (4 * a))] s =
      ![1, 0] s + (switchChain a *ᵥ ![1 / (4 * a), -(1 / (4 * a))]) s) ∧
    span ![1 / (4 * a), -(1 / (4 * a))] / 2 * rowGap (switchChain a) (stopChain a) = 1 / 2 := by
  have hsw : switchChain a ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [switchChain, symmetricSwitch] <;> linarith
    · fin_cases i <;> simp [switchChain, symmetricSwitch, Fin.sum_univ_two]
  have hst : stopChain a ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [stopChain] <;> linarith
    · fin_cases i <;> simp [stopChain, Fin.sum_univ_two]
  have usw : ∀ w : Fin 2 → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 → w ᵥ* switchChain a = w →
      w = ![1 / 2, 1 / 2] := by
    intro w _ hw hfix
    have e : w 0 * (1 - a) + w 1 * a = w 0 := by
      simpa [vecMul, dotProduct, Fin.sum_univ_two, switchChain, symmetricSwitch] using
        congrFun hfix 0
    rw [Fin.sum_univ_two] at hw
    have : w 0 = w 1 := by
      have : a * (w 1 - w 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    funext i
    fin_cases i <;> simp <;> linarith
  have ust : ∀ w : Fin 2 → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 → w ᵥ* stopChain a = w →
      w = ![1, 0] := by
    intro w _ hw hfix
    have e : w 1 * (1 - a) = w 1 := by
      simpa [vecMul, dotProduct, Fin.sum_univ_two, stopChain] using congrFun hfix 1
    rw [Fin.sum_univ_two] at hw
    have : w 1 = 0 := by
      have : a * w 1 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    funext i
    fin_cases i <;> simp <;> linarith
  have hgap : rowGap (switchChain a) (stopChain a) = 2 * a := by
    refine le_antisymm (sup'_le _ _ fun s _ => ?_) ?_
    · fin_cases s <;>
        simp [stopChain, switchChain, symmetricSwitch, Fin.sum_univ_two, abs_of_pos ha] <;>
        linarith
    · refine le_sup'_of_le _ (mem_univ 0) (le_of_eq ?_)
      simp [stopChain, switchChain, symmetricSwitch, Fin.sum_univ_two, abs_of_pos ha]
      ring
  have hx : 0 < 1 / (4 * a) := by positivity
  have hspan : span ![1 / (4 * a), -(1 / (4 * a))] = 1 / (2 * a) := by
    have hs : univ.sup' univ_nonempty ![1 / (4 * a), -(1 / (4 * a))] = 1 / (4 * a) := by
      refine le_antisymm (sup'_le _ _ fun s _ => ?_) (le_sup'_of_le _ (mem_univ 0) (by simp))
      fin_cases s
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    have hi : univ.inf' univ_nonempty ![1 / (4 * a), -(1 / (4 * a))] = -(1 / (4 * a)) := by
      refine le_antisymm (inf'_le_of_le _ (mem_univ 1) (by simp)) (le_inf' _ _ fun s _ => ?_)
      fin_cases s
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        linarith
      · simp
    rw [span, Fintype.oscillation, hs, hi]
    field_simp
    ring
  refine ⟨?_, ?_, hgap, fun s => ?_, ?_⟩
  · have := tendsto_chainMean hsw usw ![1, 0] s₀
    convert this using 2
    simp [dotProduct, Fin.sum_univ_two]
  · have := tendsto_chainMean hst ust ![1, 0] s₀
    convert this using 2
    simp [dotProduct, Fin.sum_univ_two]
  · fin_cases s <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, switchChain, symmetricSwitch] <;> field_simp <;>
      ring
  · rw [hspan, hgap]
    field_simp

/-- **The change of the average reward is the change of the rewards plus the change of the rows
applied to a solution of the Poisson equation.** Let $S$ be a finite set, $P$ and $P'$ real square
matrices on $S$, $r$ and $r'$ real functions on $S$, and let $g \in \mathbb{R}$ and
$h : S \to \mathbb{R}$ satisfy the Poisson equation $g + h(s) = r(s) + (P h)(s)$ for every state
$s$. Let $\pi'$ be a real vector with (i) $\sum_s \pi'(s) = 1$ and (ii) $\pi' P' = \pi'$; it need
not be nonnegative. Then

$$\pi' \cdot r' - g = \pi' \cdot (r' - r) + \pi' \cdot ((P' - P) h).$$

Source: in substance, this identity is in P. J. Schweitzer, *Perturbation theory and finite Markov
chains*, Journal of Applied Probability 5 (1968), written there with the fundamental matrix. Derived
here: the form for every solution $h$ of the Poisson equation and every such vector $\pi'$, with its
proof. -/
theorem gain_sub_eq {P P' : Matrix S S ℝ} {r r' h : S → ℝ} {g : ℝ}
    (hpois : ∀ s, g + h s = r s + (P *ᵥ h) s) {π' : S → ℝ} (hsum : ∑ s, π' s = 1)
    (hfix : π' ᵥ* P' = π') :
    π' ⬝ᵥ r' - g = π' ⬝ᵥ (r' - r) + π' ⬝ᵥ ((P' - P) *ᵥ h) := by
  have h1 : π' ⬝ᵥ h = π' ⬝ᵥ (P' *ᵥ h) := by rw [dotProduct_mulVec, hfix]
  have h2 : π' ⬝ᵥ r = g + π' ⬝ᵥ h - π' ⬝ᵥ (P *ᵥ h) := by
    have e : π' ⬝ᵥ r = ∑ s, π' s * (g + h s - (P *ᵥ h) s) :=
      sum_congr rfl fun s _ => by rw [show r s = g + h s - (P *ᵥ h) s by linarith [hpois s]]
    rw [e]
    simp only [dotProduct, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hsum,
      one_mul]
  rw [dotProduct_sub, sub_mulVec, dotProduct_sub, h2, h1]
  ring

section Poisson

variable [DecidableEq S]

/-- **The change of the average reward is at most the change of the rewards plus half the span of
the bias times the change of the rows.** Let $S$ be a nonempty finite set, $P$ and $P'$
row-stochastic matrices on $S$ and $r$, $r'$ real functions on $S$. Let $g \in \mathbb{R}$ and $h :
S \to \mathbb{R}$ satisfy the Poisson equation $g + h(s) = r(s) + (P h)(s)$ for every state $s$. Let
$\pi'$ be a stationary law of $P'$: (i) $\pi'(s) \ge 0$ for every state $s$, (ii) $\sum_s \pi'(s) =
1$ and (iii) $\pi' P' = \pi'$. Then

$$|\pi' \cdot r' - g| \le \max_s |r'(s) - r(s)| + \frac{\max h - \min h}{2} \max_s \sum_{s'}
|P'(s, s') - P(s, s')|.$$

Source: in substance, the step
$|((P' - P) h)(s)| \le \sum_{s'} |P'(s, s') - P(s, s')| \cdot (\max h - \min h)/2$ is in T. Jaksch,
R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal of Machine
Learning Research 11 (2010), and a bound of the change of the stationary law through a contraction
coefficient is in E. Seneta, *Perturbation of the stationary distribution measured by ergodicity
coefficients*, Advances in Applied Probability 20 (1988). Derived here: the form for every solution
$h$ of the Poisson equation, with its proof. -/
theorem abs_gain_sub_le [Nonempty S] {P P' : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (hP' : P' ∈ rowStochastic ℝ S) {r r' h : S → ℝ} {g : ℝ}
    (hpois : ∀ s, g + h s = r s + (P *ᵥ h) s) {π' : S → ℝ} (hnn : ∀ s, 0 ≤ π' s)
    (hsum : ∑ s, π' s = 1) (hfix : π' ᵥ* P' = π') :
    |π' ⬝ᵥ r' - g| ≤ rewardGap r r' + span h / 2 * rowGap P P' := by
  rw [gain_sub_eq hpois hsum hfix]
  have hrowP := (mem_rowStochastic_iff_sum.1 hP).2
  have hrowP' := (mem_rowStochastic_iff_sum.1 hP').2
  have t1 : |π' ⬝ᵥ (r' - r)| ≤ rewardGap r r' := by
    calc |π' ⬝ᵥ (r' - r)| ≤ ∑ s, π' s * |r' s - r s| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun s _ => ?_))
          rw [abs_mul, abs_of_nonneg (hnn s)]
          rfl
      _ ≤ ∑ s, π' s * rewardGap r r' := sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (le_sup' (fun s => |r' s - r s|) (mem_univ s)) (hnn s)
      _ = rewardGap r r' := by rw [← sum_mul, hsum, one_mul]
  have t2 : |π' ⬝ᵥ ((P' - P) *ᵥ h)| ≤ span h / 2 * rowGap P P' := by
    have hsp := span_nonneg h
    calc |π' ⬝ᵥ ((P' - P) *ᵥ h)| ≤ ∑ s, π' s * |((P' - P) *ᵥ h) s| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun s _ => ?_))
          rw [abs_mul, abs_of_nonneg (hnn s)]
      _ ≤ ∑ s, π' s * (rowGap P P' * (span h / 2)) := by
          refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hnn s)
          have hu : ∑ y, (P' s y - P s y) = 0 := by rw [sum_sub_distrib, hrowP', hrowP, sub_self]
          calc |((P' - P) *ᵥ h) s| = |∑ y, (P' s y - P s y) * h y| := rfl
            _ ≤ (∑ y, |P' s y - P s y|) * (span h / 2) := abs_sum_mul_le_span hu
            _ ≤ rowGap P P' * (span h / 2) := mul_le_mul_of_nonneg_right
                (le_sup' (fun s => ∑ s', |P' s s' - P s s'|) (mem_univ s)) (by linarith)
      _ = span h / 2 * rowGap P P' := by rw [← sum_mul, hsum, one_mul, mul_comm]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- **If any two rows of $P^k$ are within $\beta < 1$ in total variation, every solution of the
Poisson equation has span at most $k \cdot \mathrm{span}(r)/(1 - \beta)$.** Let $S$ be a nonempty
finite set, $P$ a row-stochastic matrix on $S$, $k \in \mathbb{N}$ and $\beta < 1$ such that
$\frac12 \sum_y |P^k(s, y) - P^k(s', y)| \le \beta$ for all states $s$, $s'$: after $k$ steps, the
law of the state depends on the start by at most $\beta$ in total variation. Let $r$, $h$ be real
functions on $S$ and $g \in \mathbb{R}$ with $g + h(s) = r(s) + (P h)(s)$ for every state $s$. Then

$$\max h - \min h \le \frac{k\,(\max r - \min r)}{1 - \beta}.$$

Source: in substance, bounds through a contraction coefficient are in E. Seneta, *Perturbation of
the stationary distribution measured by ergodicity coefficients*, Advances in Applied Probability 20
(1988). Derived here: this bound for every solution $h$ and every $k$, with its proof. -/
theorem span_le_of_rows [Nonempty S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {k : ℕ}
    {β : ℝ} (hβ : β < 1) (hrows : ∀ s s', (∑ y, |(P ^ k) s y - (P ^ k) s' y|) / 2 ≤ β)
    {r h : S → ℝ} {g : ℝ} (hpois : ∀ s, g + h s = r s + (P *ᵥ h) s) :
    span h ≤ k * span r / (1 - β) := by
  have hrow := (mem_rowStochastic_iff_sum.1 hP).2
  set f : S → ℝ := fun s => r s - g with hf
  -- The equation iterated `m` times.
  have iter : ∀ m : ℕ, h = (∑ t ∈ range m, P ^ t *ᵥ f) + P ^ m *ᵥ h := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hh : h = f + P *ᵥ h :=
        funext fun s => by simp only [Pi.add_apply, hf]; linarith [hpois s]
      conv_lhs => rw [ih]
      conv_lhs => rw [show P ^ m *ᵥ h = P ^ m *ᵥ (f + P *ᵥ h) from by rw [← hh]]
      rw [mulVec_add, mulVec_mulVec, ← pow_succ, sum_range_succ, add_assoc]
  -- Each power of `P` does not increase the span.
  have hpow : ∀ t : ℕ, span (P ^ t *ᵥ f) ≤ span f := by
    intro t
    have hPt := (mem_rowStochastic_iff_sum.1 (pow_mem hP t))
    refine (span_mulVec_le hPt.2 (c := 1) (fun s s' => ?_) f).trans (by rw [one_mul])
    have : ∑ y, |(P ^ t) s y - (P ^ t) s' y| ≤ ∑ y, ((P ^ t) s y + (P ^ t) s' y) :=
      sum_le_sum fun y _ => (abs_sub _ _).trans (by rw [abs_of_nonneg (hPt.1 s y),
        abs_of_nonneg (hPt.1 s' y)])
    rw [sum_add_distrib, hPt.2, hPt.2] at this
    linarith
  have hsum : ∀ m : ℕ, span (∑ t ∈ range m, P ^ t *ᵥ f) ≤ m * span f := by
    intro m
    induction m with
    | zero =>
      simp only [range_zero, sum_empty, CharP.cast_eq_zero, zero_mul]
      simp [span, Fintype.oscillation]
    | succ m ih =>
      rw [sum_range_succ]
      refine (span_add_le _ _).trans ?_
      push_cast
      linarith [hpow m]
  have hk := span_mulVec_le (mem_rowStochastic_iff_sum.1 (pow_mem hP k)).2 hrows h
  have hmain : span h ≤ k * span r + β * span h := by
    have := iter k
    calc span h = span ((∑ t ∈ range k, P ^ t *ᵥ f) + P ^ k *ᵥ h) := by rw [← this]
      _ ≤ span (∑ t ∈ range k, P ^ t *ᵥ f) + span (P ^ k *ᵥ h) := span_add_le _ _
      _ ≤ k * span f + β * span h := add_le_add (hsum k) hk
      _ = k * span r + β * span h := by rw [hf, span_sub_const]
  rw [le_div_iff₀ (sub_pos.2 hβ)]
  linarith


/-- **If $\pi$ is the only stationary law of $P$, the stationary means of $(P, r)$ and $(P', r')$
differ by at most the change of the rewards plus half the span of a solution of the Poisson
equation times the change of the rows; and by at most the change of the rewards plus
$k\,\mathrm{span}(r)/(1 - \beta)$ times half the change of the rows when, after $k$ steps, the law
of the state depends on the start by at most $\beta < 1$ in total variation.** Let $S$ be a
nonempty finite set, $P$ and $P'$ row-stochastic matrices on $S$, and $r$, $r'$ real functions on
$S$. Let $\pi$ be a real vector with $\sum_s \pi(s) = 1$ and $\pi P = \pi$ such that every
$w \ge 0$ with $\sum_s w(s) = 1$ and $w P = w$ equals $\pi$. Let $\pi'$ be a real vector with
(i) $\pi'(s) \ge 0$ for every state $s$, (ii) $\sum_s \pi'(s) = 1$ and (iii) $\pi' P' = \pi'$.
Then:

1. there is $h : S \to \mathbb{R}$ with $\pi \cdot r + h(s) = r(s) + (P h)(s)$ for every state $s$
   and $|\pi' \cdot r' - \pi \cdot r| \le \max_s |r'(s) - r(s)| + (\max h - \min h)/2 \cdot
   \max_s \sum_{s'} |P'(s, s') - P(s, s')|$;
2. for every $k \in \mathbb{N}$ and $\beta < 1$ with
   $\frac12 \sum_y |P^k(s, y) - P^k(s', y)| \le \beta$ for all states $s$, $s'$,
   $|\pi' \cdot r' - \pi \cdot r| \le \max_s |r'(s) - r(s)| + \frac{k\,(\max r - \min r)}{1 - \beta}
   \cdot \frac12 \max_s \sum_{s'} |P'(s, s') - P(s, s')|$.

Source: in substance, bounds of the change of the stationary law through a contraction coefficient,
which give item 2 for $k = 1$ and $r' = r$, are in E. Seneta, *Perturbation of the stationary
distribution measured by ergodicity coefficients*, Advances in Applied Probability 20 (1988).
Derived here: the forms with a change of the rewards, with a solution $h$ of the Poisson equation
and with $k$ steps, with their proofs. -/
theorem abs_stationary_sub_le [Nonempty S] {P P' : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (hP' : P' ∈ rowStochastic ℝ S) {π : S → ℝ} (hπ : ∑ s, π s = 1 ∧ π ᵥ* P = π)
    (huniq : ∀ w : S → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 → w ᵥ* P = w → w = π) (r r' : S → ℝ)
    {π' : S → ℝ} (hnn : ∀ s, 0 ≤ π' s) (hsum : ∑ s, π' s = 1) (hfix : π' ᵥ* P' = π') :
    (∃ h : S → ℝ, (∀ s, π ⬝ᵥ r + h s = r s + (P *ᵥ h) s) ∧
      |π' ⬝ᵥ r' - π ⬝ᵥ r| ≤ rewardGap r r' + span h / 2 * rowGap P P') ∧
    ∀ (k : ℕ) (β : ℝ), β < 1 → (∀ s s', (∑ y, |(P ^ k) s y - (P ^ k) s' y|) / 2 ≤ β) →
      |π' ⬝ᵥ r' - π ⬝ᵥ r| ≤ rewardGap r r' + k * span r / (1 - β) * (rowGap P P' / 2) := by
  obtain ⟨h, hh⟩ := MathlibExt.Probability.exists_sub_mulVec_eq hP hπ huniq
    (f := fun s => r s - π ⬝ᵥ r) (by simp [dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, hπ.1])
  have hpois : ∀ s, π ⬝ᵥ r + h s = r s + (P *ᵥ h) s := by
    intro s
    have := congrFun hh s
    simp only [Pi.sub_apply] at this
    linarith
  have hb := abs_gain_sub_le hP hP' (r' := r') hpois hnn hsum hfix
  refine ⟨⟨h, hpois, hb⟩, fun k β hβ hrows => ?_⟩
  have hsp := span_le_of_rows hP hβ hrows hpois
  have hgap : 0 ≤ rowGap P P' :=
    (sum_nonneg fun s' _ => abs_nonneg _).trans
      (le_sup' (fun s => ∑ s', |P' s s' - P s s'|) (mem_univ (Classical.arbitrary S)))
  calc |π' ⬝ᵥ r' - π ⬝ᵥ r| ≤ rewardGap r r' + span h / 2 * rowGap P P' := hb
    _ ≤ rewardGap r r' + k * span r / (1 - β) * (rowGap P P' / 2) := by
      have := mul_le_mul_of_nonneg_right hsp hgap
      linarith

end Poisson

section TwoProcesses

variable [Nonempty S] {A : Type u} [Fintype A] [Nonempty A]

/-- **Largest change of the rewards of two decision processes.** For two Markov decision
processes $M$ and $M'$ with the same nonempty finite sets of states and actions, it is
$\max_{s, a} |r'(s, a) - r(s, a)|$.

Source: introduced here as notation. -/
noncomputable def mdpRewardGap (M M' : MDP S A ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : S × A => |M'.reward p.1 p.2 - M.reward p.1 p.2|

/-- **Largest change of the transition laws of two decision processes.** For two Markov decision
processes $M$ and $M'$ with the same nonempty finite sets of states and actions, it is
$\max_{s, a} \sum_{s'} |P'(s, a, s') - P(s, a, s')|$.

Source: introduced here as notation. -/
noncomputable def mdpProbGap (M M' : MDP S A ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : S × A => ∑ s', |M'.prob p.1 p.2 s' - M.prob p.1 p.2 s'|


-- One side of the comparison of optimal gains.
private theorem gain_sub_le_of_acoe {M M' : MDP S A ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic)
    {ρ ρ' : ℝ} {v v' : S → ℝ} (hv : IsACOE M ρ v) (hv' : IsACOE M' ρ' v') :
    ρ' - ρ ≤ mdpRewardGap M M' + span v / 2 * mdpProbGap M M' := by
  obtain ⟨s₀, -, hs₀⟩ := univ.exists_min_image (fun s => v s - v' s) univ_nonempty
  obtain ⟨a, -, ha⟩ := univ.exists_mem_eq_sup' univ_nonempty (qValue M' 1 v' s₀)
  have h1 := hv' s₀
  have h2 : qValue M 1 v s₀ a ≤ ρ + v s₀ := by
    rw [hv s₀]
    exact le_sup' (qValue M 1 v s₀) (mem_univ a)
  rw [bellman, ha] at h1
  simp only [qValue, one_mul] at h1 h2
  have hr : M'.reward s₀ a - M.reward s₀ a ≤ mdpRewardGap M M' :=
    (le_abs_self _).trans
      (le_sup' (fun p : S × A => |M'.reward p.1 p.2 - M.reward p.1 p.2|) (mem_univ (s₀, a)))
  have hsp := span_nonneg v
  have hP : ∑ s', (M'.prob s₀ a s' - M.prob s₀ a s') * v s' ≤ span v / 2 * mdpProbGap M M' := by
    have hu : ∑ s', (M'.prob s₀ a s' - M.prob s₀ a s') = 0 := by
      rw [sum_sub_distrib, hM'.2, hM.2, sub_self]
    calc ∑ s', (M'.prob s₀ a s' - M.prob s₀ a s') * v s'
        ≤ (∑ s', |M'.prob s₀ a s' - M.prob s₀ a s'|) * (span v / 2) :=
          (le_abs_self _).trans (abs_sum_mul_le_span hu)
      _ ≤ mdpProbGap M M' * (span v / 2) := mul_le_mul_of_nonneg_right
          (le_sup' (fun p : S × A => ∑ s', |M'.prob p.1 p.2 s' - M.prob p.1 p.2 s'|)
            (mem_univ (s₀, a))) (by linarith)
      _ = span v / 2 * mdpProbGap M M' := mul_comm _ _
  have hw : ∑ s', M'.prob s₀ a s' * (v s₀ - v' s₀) ≤ ∑ s', M'.prob s₀ a s' * (v s' - v' s') :=
    sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hs₀ s' (mem_univ _)) (hM'.1 _ _ _)
  rw [← sum_mul, hM'.2, one_mul] at hw
  have e1 : ∑ s', M'.prob s₀ a s' * (v s' - v' s') =
      ∑ s', M'.prob s₀ a s' * v s' - ∑ s', M'.prob s₀ a s' * v' s' := by
    simp only [mul_sub, sum_sub_distrib]
  have e2 : ∑ s', (M'.prob s₀ a s' - M.prob s₀ a s') * v s' =
      ∑ s', M'.prob s₀ a s' * v s' - ∑ s', M.prob s₀ a s' * v s' := by
    simp only [sub_mul, sum_sub_distrib]
  linarith

/-- **For two decision processes, the optimal average rewards differ by at most the change of the
rewards plus half the span of a solution of the Bellman optimality equation times the change of the
transition laws.** Let $M$ and $M'$ be Markov decision processes with the same nonempty finite sets
of states and actions, with transition probabilities that are nonnegative and sum to $1$ over the
next state. Let $(\rho, v)$ and $(\rho', v')$ solve their average-reward Bellman optimality
equations: $\rho + v(s) = \max_a \bigl(r(s, a) + \sum_{s'} P(s, a, s') v(s')\bigr)$ for every state
$s$, and the same for $M'$; then $\rho$ and $\rho'$ are the optimal average rewards of $M$ and $M'$,
by the verification theorem of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Theorem 38.2, stated there for strongly connected processes with rewards in
$[0, 1]$; its proof uses only the equation. With $\Delta_r = \max_{s, a} |r'(s, a) - r(s, a)|$ and
$\Delta_P = \max_{s, a} \sum_{s'} |P'(s, a, s') - P(s, a, s')|$:

1. $\rho' - \rho \le \Delta_r + (\max v - \min v)\,\Delta_P/2$;
2. $\rho - \rho' \le \Delta_r + (\max v' - \min v')\,\Delta_P/2$.

Source: in substance, the step $|\sum_{s'} (P'(s, a, s') - P(s, a, s'))\, v(s')| \le \sum_{s'}
|P'(s, a, s') - P(s, a, s')| \cdot (\max v - \min v)/2$ is in T. Jaksch, R. Ortner and P. Auer,
*Near-optimal regret bounds for reinforcement learning*, Journal of Machine Learning Research 11
(2010). Derived here: the comparison, with its proof. -/
theorem optimalGain_sub_le {M M' : MDP S A ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic)
    {ρ ρ' : ℝ} {v v' : S → ℝ} (hv : IsACOE M ρ v) (hv' : IsACOE M' ρ' v') :
    ρ' - ρ ≤ mdpRewardGap M M' + span v / 2 * mdpProbGap M M' ∧
    ρ - ρ' ≤ mdpRewardGap M M' + span v' / 2 * mdpProbGap M M' := by
  refine ⟨gain_sub_le_of_acoe hM hM' hv hv', ?_⟩
  have h := gain_sub_le_of_acoe hM' hM hv' hv
  have e1 : mdpRewardGap M' M = mdpRewardGap M M' := by
    simp only [mdpRewardGap]
    congr 1
    funext p
    exact abs_sub_comm _ _
  have e2 : mdpProbGap M' M = mdpProbGap M M' := by
    simp only [mdpProbGap]
    congr 1
    funext p
    exact sum_congr rfl fun s' _ => abs_sub_comm _ _
  rwa [e1, e2] at h

end TwoProcesses

end Cslib.Algorithms.Lean.MarkovDecision.AverageRewardSimulation
