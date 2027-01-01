/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.AverageReward
public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import CSLibExt.Algorithms.Lean.MDP.ReturnMixingTime

/-!
# Discounted values and the average reward

Let `M` be a finite stochastic Markov decision process and let `(g, h)` solve the average-reward
optimality equation `g + h s = max_a (r s a + ∑ s', P s a s' * h s')` (`IsACOE`). Write
`sp h = (⨆ s, h s) - ⨅ s, h s` for the span of `h`. For every discount factor `0 ≤ γ < 1`
(`optimalValue_comparison`):

1. `g / (1 - γ) + h s - ⨆ h ≤ V*_γ s ≤ g / (1 - γ) + h s - ⨅ h`, so `|V*_γ s - g / (1 - γ)| ≤ sp h`
   and `|(1 - γ) V*_γ s - g| ≤ (1 - γ) sp h`; moreover `sp V*_γ ≤ 2 sp h`;
2. a policy `σ` greedy for `h` (`IsGreedySelector`) satisfies the same lower bound,
   `g / (1 - γ) + h s - ⨆ h ≤ V^σ_γ s`, so it loses at most `sp h` in discounted value:
   `V^σ_γ s ≤ V*_γ s ≤ V^σ_γ s + sp h`, although the values themselves may grow like
   `1 / (1 - γ)` when `g ≠ 0`;
3. a deterministic stationary policy `π` optimal for the discount `γ` has expected mean rewards
   `meanReward` of at least `g - (1 - γ) sp h - 2 γ sp h / N` over the first `N ≥ 1` stages
   from every state, so `g - (1 - γ) sp h ≤ liminf ≤ limsup ≤ g`, the last inequality by
   `average_reward_verification` (Lattimore and Szepesvári, Theorem 38.2(b)).

Consequently there is `γ₀ < 1` such that, for `γ₀ < γ < 1`, every deterministic stationary policy
optimal for the discount `γ` has mean rewards converging to `g` from every state
(`exists_tendsto_meanReward_of_isACOE`). This follows from Theorem 4(e) of Blackwell (1962) and its
proof, with his Lemma 1(a), since there are finitely many stationary policies and `g` is the
largest gain.

## Implementation notes

For item 1, `W = g / (1 - γ) + h - ⨅ h` satisfies `T W ≤ W` for the Bellman operator `T`, so
value iteration from `W` stays below `W` and its limit `V*_γ` too; the lower bound is the same
computation for the Bellman operator of a greedy `σ` with `⨆ h`
(`le_policyValue_of_le_policyBellman`). For item 3, the mean reward of `π` over `N` stages is
`N⁻¹ ∑_{k < N} (P_π^k r_π)(s)` (`tStepReturn_eq_inv_mul_sum` and
`tStepReturn_eq_truncatedDiscountedValue_div`), and `r_π = V*_γ - γ P_π V*_γ` makes the sum
telescope; `sp V*_γ ≤ 2 sp h` turns the boundary term into `2 γ sp h / N`. For the last
statement, finitely many deterministic stationary policies and states give a smallest positive gap
between `g` and a lim inf of mean rewards below `g`, and the lim sup of every policy is at most `g`
(`average_reward_verification`).

## References

* D. Blackwell, *Discrete Dynamic Programming*, The Annals of Mathematical Statistics 33(2),
  719–726, 1962, Lemma 1(a), p. 721, and Theorem 4(e) with its proof, pp. 723–725 (not read;
  unverified).
* Lattimore and Szepesvári, *Bandit Algorithms*, §38.2, Theorem 38.2(b), p. 518 (not read;
  unverified).
-/

@[expose] public section

open Filter Topology Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A]
  {M : MDP S A ℝ} {g : ℝ} {h : S → ℝ} {γ : ℝ}

omit [DecidableEq S] in
/-- A weighted average with weights summing to one is at least the minimum. -/
private theorem iInf_le_sum_mul {w : S → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (f : S → ℝ) : ⨅ j, f j ≤ ∑ j, w j * f j :=
  calc ⨅ j, f j = ∑ j, w j * ⨅ j, f j := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ j, w j * f j := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range f) j) (hw0 j)

omit [DecidableEq S] in
/-- A weighted average with weights summing to one is at most the maximum. -/
private theorem sum_mul_le_iSup {w : S → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (f : S → ℝ) : ∑ j, w j * f j ≤ ⨆ j, f j :=
  calc ∑ j, w j * f j ≤ ∑ j, w j * ⨆ j, f j := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range f) j) (hw0 j)
    _ = ⨆ j, f j := by rw [← Finset.sum_mul, hw1, one_mul]

omit [DecidableEq S] in
/-- A function that the Bellman operator maps below itself lies above the optimal value. -/
private theorem optimalValue_le_of_bellman_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {W : S → ℝ} (hW : bellman M γ W ≤ W) : optimalValue M γ hM hγ0 hγ1 ≤ W := by
  have hle : ∀ n, valueIteration M γ n W ≤ W := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
        rw [valueIteration, Function.iterate_succ_apply']
        exact (bellman_mono hM hγ0 ih).trans hW
  intro s
  exact le_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp
    (tendsto_valueIteration hM hγ0 hγ1 W)) fun n => hle n s

omit [DecidableEq S] in
/-- Item 1's upper bound, and the lower bound for the value of a greedy policy. -/
private theorem optimalValue_le_and_le_policyValue (hM : M.Stochastic) (hgh : IsACOE M g h)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ s, optimalValue M γ hM hγ0 hγ1 s ≤ g / (1 - γ) + h s - ⨅ s', h s') ∧
    ∀ σ : S → A, IsGreedySelector M h σ → ∀ s,
      g / (1 - γ) + h s - ⨆ s', h s' ≤ policyValue M γ hM hγ0 hγ1 σ s := by
  have h1γ : 0 < 1 - γ := by linarith
  have hc : γ * (g / (1 - γ)) = g / (1 - γ) - g := by field_simp; ring
  -- Sums against a transition law.
  have hsum : ∀ s a (k : ℝ), ∑ s', M.prob s a s' * (g / (1 - γ) + h s' - k) =
      g / (1 - γ) - k + ∑ s', M.prob s a s' * h s' := fun s a k => by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hM.2, one_mul]
    ring
  constructor
  · intro s
    refine optimalValue_le_of_bellman_le hM hγ0 hγ1
      (W := fun s => g / (1 - γ) + h s - ⨅ x, h x) (fun s => ?_) s
    refine Finset.sup'_le _ _ fun a _ => ?_
    have hq := iInf_le_sum_mul (hM.1 s a) (hM.2 s a) h
    have hle : qValue M 1 h s a ≤ g + h s := (hgh s).symm ▸ Finset.le_sup' _ (Finset.mem_univ a)
    simp only [qValue, one_mul] at hle
    change M.reward s a + γ * ∑ s', M.prob s a s' * (g / (1 - γ) + h s' - ⨅ x, h x) ≤
      g / (1 - γ) + h s - ⨅ x, h x
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left hq h1γ.le]
  · intro σ hσ s
    refine le_policyValue_of_le_policyBellman hM hγ0 hγ1 σ
      (V := fun s => g / (1 - γ) + h s - ⨆ x, h x) (fun s => ?_) s
    have hq := sum_mul_le_iSup (hM.1 s (σ s)) (hM.2 s (σ s)) h
    have heq : qValue M 1 h s (σ s) = g + h s := (hσ s).trans (hgh s).symm
    simp only [qValue, one_mul] at heq
    change g / (1 - γ) + h s - ⨆ x, h x ≤
      M.reward s (σ s) + γ * ∑ s', M.prob s (σ s) s' * (g / (1 - γ) + h s' - ⨆ x, h x)
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left hq h1γ.le]

/-- **Discounted values and the average reward.** Let $M$ be a Markov decision process with a
finite set of states $S$, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$. Let $g$ be a real
number and $h : S \to \mathbb{R}$ a function solving the average-reward optimality equation

$$g + h(s) = \max_a \Big(r(s, a) + \sum_{s'} P(s' \mid s, a) \, h(s')\Big) \qquad (s \in S),$$

and write $\overline h$ and $\underline h$ for the largest and smallest values of $h$. Let
$0 \le \gamma < 1$, let $V^*$ be the optimal value of $M$ with discount $\gamma$, with largest
and smallest values $\overline V$ and $\underline V$, and let $V^\pi$ be the value of a
deterministic stationary policy $\pi$ with discount $\gamma$. Then:

1. $g / (1 - \gamma) + h(s) - \overline h \le V^*(s) \le g / (1 - \gamma) + h(s) - \underline h$
   for every state $s$, and $\overline V - \underline V \le 2 (\overline h - \underline h)$;
2. if a deterministic stationary policy $\sigma$ chooses in every state $s$ an action that
   attains the maximum in the equation above, then for every state $s$,
   $g / (1 - \gamma) + h(s) - \overline h \le V^\sigma(s) \le V^*(s) \le
   V^\sigma(s) + \overline h - \underline h$;
3. if a deterministic stationary policy $\pi$ satisfies $V^\pi = V^*$, write $m_N(s)$ for the
   expected mean reward of the first $N$ stages under $\pi$ from the initial state $s$,
   $m_N(s) = \frac{1}{N} \mathbb{E}\big[\sum_{t < N} r(S_t, \pi(S_t))\big]$; then
   $m_N(s) \ge g - (1 - \gamma)(\overline h - \underline h) -
   2 \gamma (\overline h - \underline h) / N$ for every state $s$ and every $N \ge 1$, and
   $g - (1 - \gamma)(\overline h - \underline h) \le \liminf_{N \to \infty} m_N(s) \le
   \limsup_{N \to \infty} m_N(s) \le g$ for every state $s$.

Source: derived here, except that the bound $\limsup_{N \to \infty} m_N(s) \le g$ of item 3 is a
case of the average-reward verification theorem, Lattimore and Szepesvári, *Bandit Algorithms*,
§38.2, Theorem 38.2(b), p. 518 (not read; unverified); the book assumes strong connectivity and
rewards in $[0, 1]$, and neither is assumed here, a solution of the equation above being given. -/
theorem optimalValue_comparison (hM : M.Stochastic) (hgh : IsACOE M g h) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    ((∀ s, g / (1 - γ) + h s - ⨆ s', h s' ≤ optimalValue M γ hM hγ0 hγ1 s ∧
      optimalValue M γ hM hγ0 hγ1 s ≤ g / (1 - γ) + h s - ⨅ s', h s') ∧
      (⨆ s, optimalValue M γ hM hγ0 hγ1 s) - ⨅ s, optimalValue M γ hM hγ0 hγ1 s ≤
        2 * ((⨆ s, h s) - ⨅ s, h s)) ∧
    (∀ σ : S → A, IsGreedySelector M h σ → ∀ s,
      g / (1 - γ) + h s - ⨆ s', h s' ≤ policyValue M γ hM hγ0 hγ1 σ s ∧
      policyValue M γ hM hγ0 hγ1 σ s ≤ optimalValue M γ hM hγ0 hγ1 s ∧
      optimalValue M γ hM hγ0 hγ1 s ≤
        policyValue M γ hM hγ0 hγ1 σ s + ((⨆ s', h s') - ⨅ s', h s')) ∧
    ∀ π : S → A, policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 → ∀ s,
      (∀ N : ℕ, 1 ≤ N → g - (1 - γ) * ((⨆ s', h s') - ⨅ s', h s') -
          2 * γ * ((⨆ s', h s') - ⨅ s', h s') / N ≤
            meanReward M hM (HistoryPolicy.ofStationary π) s N) ∧
      g - (1 - γ) * ((⨆ s', h s') - ⨅ s', h s') ≤
        liminf (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary π) s N) atTop ∧
      liminf (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary π) s N) atTop ≤
        limsup (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary π) s N) atTop ∧
      limsup (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary π) s N) atTop ≤ g := by
  obtain ⟨hup, hlow⟩ := optimalValue_le_and_le_policyValue hM hgh hγ0 hγ1
  have hgr : IsGreedySelector M h (greedy M 1 h) := fun s => qValue_greedy h s
  have hV : ∀ s, g / (1 - γ) + h s - ⨆ s', h s' ≤ optimalValue M γ hM hγ0 hγ1 s := fun s =>
    (hlow _ hgr s).trans (policyValue_le_optimalValue hM hγ0 hγ1 _ s)
  -- `sp V* ≤ 2 sp h`.
  have hspan : (⨆ s, optimalValue M γ hM hγ0 hγ1 s) - ⨅ s, optimalValue M γ hM hγ0 hγ1 s ≤
      2 * ((⨆ s, h s) - ⨅ s, h s) := by
    rcases isEmpty_or_nonempty S with hS | hS
    · simp
    · have h1 : (⨆ s, optimalValue M γ hM hγ0 hγ1 s) ≤ g / (1 - γ) + (⨆ s, h s) - ⨅ s, h s :=
        ciSup_le fun s => (hup s).trans (by linarith [le_ciSup (Finite.bddAbove_range h) s])
      have h2 : g / (1 - γ) + (⨅ s, h s) - ⨆ s, h s ≤ ⨅ s, optimalValue M γ hM hγ0 hγ1 s :=
        le_ciInf fun s => le_trans (by linarith [ciInf_le (Finite.bddBelow_range h) s]) (hV s)
      linarith
  refine ⟨⟨fun s => ⟨hV s, hup s⟩, hspan⟩, fun σ hσ s => ⟨hlow σ hσ s,
    policyValue_le_optimalValue hM hγ0 hγ1 σ s, by linarith [hup s, hlow σ hσ s]⟩,
    fun π hπ s => ?_⟩
  set V := optimalValue M γ hM hγ0 hγ1
  set P := transitionMatrix M π
  have h1γ : 0 < 1 - γ := by linarith
  -- `r_π = V - γ P_π V`.
  have hr : (fun s => M.reward s (π s)) = V - γ • (P *ᵥ V) := by
    funext s
    have := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
    rw [hπ] at this
    simp only [policyBellman, qValue] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, P,
      transitionMatrix, of_apply]
    linarith
  -- The powers of `P_π` average.
  have hP : P ∈ rowStochastic ℝ S :=
    mem_rowStochastic_iff_sum.2 ⟨fun i j => hM.1 i (π i) j, fun i => hM.2 i (π i)⟩
  set a : ℕ → ℝ := fun k => (P ^ k *ᵥ V) s
  have ha : ∀ k, (⨅ s', V s') ≤ a k ∧ a k ≤ ⨆ s', V s' := fun k =>
    ⟨iInf_le_sum_mul (fun j => nonneg_of_mem_rowStochastic (pow_mem hP k))
      (sum_row_of_mem_rowStochastic (pow_mem hP k) s) V,
    sum_mul_le_iSup (fun j => nonneg_of_mem_rowStochastic (pow_mem hP k))
      (sum_row_of_mem_rowStochastic (pow_mem hP k) s) V⟩
  have ha0 : a 0 = V s := by simp [a]
  -- The mean reward telescopes.
  have hmean : ∀ N : ℕ, meanReward M hM (HistoryPolicy.ofStationary π) s N =
      (N : ℝ)⁻¹ * ((1 - γ) * ∑ k ∈ Finset.range N, a k + γ * (a 0 - a N)) := by
    intro N
    have h1 := Finset.sum_range_succ' a N
    have h2 := Finset.sum_range_succ a N
    have e1 : meanReward M hM (HistoryPolicy.ofStationary π) s N = M.tStepReturn π s N := by
      rw [MDP.tStepReturn_eq_truncatedDiscountedValue_div hM,
        HistoryPolicy.truncatedDiscountedValue_eq_sum]
      simp only [meanReward, one_pow, one_mul]
    rw [e1, MDP.tStepReturn_eq_inv_mul_sum hM, hr]
    congr 1
    simp only [mulVec_sub, mulVec_smul, mulVec_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ∑ k ∈ Finset.range N, a k - γ * ∑ k ∈ Finset.range N, a (k + 1) = _
    linear_combination γ * (h1 - h2)
  -- `(1 - γ) min V ≥ g - (1 - γ) sp h`.
  have hS : Nonempty S := ⟨s⟩
  have hmin : g / (1 - γ) + (⨅ s', h s') - ⨆ s', h s' ≤ ⨅ s', V s' :=
    le_ciInf fun s' => le_trans (by linarith [ciInf_le (Finite.bddBelow_range h) s']) (hV s')
  have hminV : g - (1 - γ) * ((⨆ s', h s') - ⨅ s', h s') ≤ (1 - γ) * ⨅ s', V s' := by
    have := mul_le_mul_of_nonneg_left hmin h1γ.le
    rw [mul_sub, mul_add, mul_div_cancel₀ _ h1γ.ne'] at this
    linarith
  have hγspan := mul_le_mul_of_nonneg_left hspan hγ0
  have hbound : ∀ N : ℕ, 1 ≤ N → g - (1 - γ) * ((⨆ s', h s') - ⨅ s', h s') -
      2 * γ * ((⨆ s', h s') - ⨅ s', h s') / N ≤
        meanReward M hM (HistoryPolicy.ofStationary π) s N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hsum : (N : ℝ) * ⨅ s', V s' ≤ ∑ k ∈ Finset.range N, a k := by
      have := Finset.card_nsmul_le_sum (Finset.range N) a (⨅ s', V s') fun k _ => (ha k).1
      simpa using this
    rw [hmean, le_inv_mul_iff₀ hNpos, mul_sub, mul_div_cancel₀ _ hNpos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hsum h1γ.le, mul_le_mul_of_nonneg_left hminV hNpos.le,
      ha N, ha 0, ha0]
  -- The lim inf and the lim sup.
  have hb := meanReward_bounded hM (HistoryPolicy.ofStationary π) s
  obtain ⟨C, hC⟩ := hb.bddAbove
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary π) s N) :=
    isCoboundedUnder_ge_of_le atTop (x := C) fun N => hC ⟨N, rfl⟩
  have ht : Tendsto (fun N : ℕ => 2 * γ * ((⨆ s', h s') - ⨅ s', h s') / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine ⟨hbound, le_of_forall_sub_le fun ε hε => le_liminf_of_le hcob ?_,
    liminf_le_limsup hb.bddAbove.isBoundedUnder_of_range hb.bddBelow.isBoundedUnder_of_range,
    (average_reward_verification hM hgh).1 _ s⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 ht).2 ε hε] with N hN hε'
  linarith [hbound N hN]

/-- **For discount factors close to $1$, discounted-optimal policies are average-optimal.** Let
$M$ be a Markov decision process with a finite set of states $S$, a nonempty finite set of
actions, real rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$ that are
nonnegative and sum to $1$ over $s'$. Let $g$ be a real number and $h : S \to \mathbb{R}$ a
function solving the average-reward optimality equation

$$g + h(s) = \max_a \Big(r(s, a) + \sum_{s'} P(s' \mid s, a) \, h(s')\Big) \qquad (s \in S).$$

There is $\gamma_0 < 1$ such that for every discount factor $\gamma$ with $0 \le \gamma < 1$ and
$\gamma_0 < \gamma$, every deterministic stationary policy $\pi$ whose value with discount
$\gamma$ is the optimal value with discount $\gamma$ satisfies, for every initial state $s$,
$\frac{1}{N} \mathbb{E}\big[\sum_{t < N} r(S_t, \pi(S_t))\big] \to g$ as $N \to \infty$, where
$S_t$ is the state at stage $t$ under $\pi$ from $s$.

Source: D. Blackwell, *Discrete Dynamic Programming*, The Annals of Mathematical Statistics 33(2),
719–726, 1962, Theorem 4(e) and its proof, pp. 723–725, with Lemma 1(a), p. 721 (not read;
unverified): every stationary policy that is optimal for discount factors accumulating at $1$ has
the largest gain, and the mean rewards of a stationary policy converge to its gain. With finitely
many deterministic stationary policies this gives the statement, $g$ being the largest gain by the
average-reward verification theorem, Lattimore and Szepesvári, *Bandit Algorithms*, §38.2, Theorem
38.2(b), p. 518 (not read; unverified). The proof here goes through the bounds on the mean rewards.
-/
theorem exists_tendsto_meanReward_of_isACOE (hM : M.Stochastic)
    (hgh : IsACOE M g h) :
    ∃ γ₀ < 1, ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ → ∀ π : S → A,
      policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 → ∀ s,
        Tendsto (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary π) s N) atTop
          (𝓝 g) := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, zero_lt_one, fun _ _ _ _ _ _ s => isEmptyElim s⟩
  set G : (S → A) → S → ℝ := fun π s =>
    liminf (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary π) s N) atTop
  set D := Finset.univ.filter fun p : (S → A) × S => G p.1 p.2 < g
  -- The smallest gap below `g`.
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ p ∈ D, δ ≤ g - G p.1 p.2 := by
    rcases D.eq_empty_or_nonempty with hD | hD
    · exact ⟨1, one_pos, by simp [hD]⟩
    · refine ⟨D.inf' hD fun p => g - G p.1 p.2, (Finset.lt_inf'_iff hD).2 fun p hp => ?_,
        fun p hp => Finset.inf'_le _ hp⟩
      linarith [(Finset.mem_filter.1 hp).2]
  set sp := (⨆ s, h s) - ⨅ s, h s
  obtain ⟨s₀⟩ := id hS
  have hsp : 0 ≤ sp := sub_nonneg.2 ((ciInf_le (Finite.bddBelow_range h) s₀).trans
    (le_ciSup (Finite.bddAbove_range h) s₀))
  have hd : 0 < δ / (sp + 1) := div_pos hδ (by linarith)
  refine ⟨1 - δ / (sp + 1), by linarith, fun γ hγ0 hγ1 hγ π hπ s => ?_⟩
  have hcomp := (optimalValue_comparison hM hgh hγ0 hγ1).2.2 π hπ s
  have hlim := hcomp.2.1
  have hgap : (1 - γ) * sp < δ :=
    calc (1 - γ) * sp ≤ (1 - γ) * (sp + 1) := by nlinarith
      _ < δ / (sp + 1) * (sp + 1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      _ = δ := div_mul_cancel₀ _ (by linarith)
  have hGg : g ≤ G π s := by
    by_contra hlt
    have := hδD (π, s) (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩)
    linarith
  have hb := meanReward_bounded hM (HistoryPolicy.ofStationary π) s
  exact tendsto_of_le_liminf_of_limsup_le hGg hcomp.2.2.2
    hb.bddAbove.isBoundedUnder_of_range hb.bddBelow.isBoundedUnder_of_range

end Cslib.Algorithms.Lean.MarkovDecision
