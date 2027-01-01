/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# KL-regularized value iteration averages its errors

Let $M$ be a finite Markov decision process with stochastic transition probabilities
$P(s' \mid s, a)$, rewards $r(s, a)$ and a nonempty finite set $A$ of actions, and let
$0 \le \gamma < 1$ and $\lambda > 0$. KL-regularized value iteration starts from any action
values $q_0$ and any policy $\pi_0$ with positive probabilities, and for $k \ge 0$ sets
$\pi_{k+1}(a \mid s) \propto \pi_k(a \mid s) e^{q_k(s, a)/\lambda}$ and

$$q_{k+1}(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \Bigl[\sum_b \pi_{k+1}(b \mid s')
q_k(s', b) - \lambda \operatorname{KL}\bigl(\pi_{k+1}(\cdot \mid s') \,\|\,
\pi_k(\cdot \mid s')\bigr)\Bigr] + \varepsilon_{k+1}(s, a),$$

where the errors $\varepsilon_{k+1}$ are arbitrary.

## Main statements

With $E_k = \varepsilon_1 + \dots + \varepsilon_k$, $V^*$ the optimal values, $V^\pi$ the values
of a policy $\pi$, $\operatorname{sp}(f) = \max f - \min f$ the span, and $C$ such that
$\pi_0(a \mid s) \ge e^{-C}$ for one optimal action $a$ of each state $s$, for every $k \ge 1$,

$$0 \le V^* - V^{\pi_{k+1}} \le \frac{\operatorname{sp}(q_0) + \operatorname{sp}(E_k) + \gamma
\operatorname{sp}(q_k) + \lambda C}{(1 - \gamma) k}.$$

If $\operatorname{sp}(E_k)/k \to 0$, then $V^{\pi_k} \to V^*$: only the average of the errors
matters, not their size, and constant errors cost nothing. When the spans of the errors are at
most $B$, the spans of the $q_k$ stay below $\max(\operatorname{sp}(q_0),
(\operatorname{sp}(r) + B)/(1 - \gamma))$.

## Implementation notes

With $T_k = q_0 + \dots + q_{k-1}$ and $L_k(s) = \lambda \ln \sum_a \pi_0(a \mid s)
e^{T_k(s, a)/\lambda}$, the policy $\pi_k(\cdot \mid s)$ is the softmax of
$T_k(s, \cdot)/\lambda + \ln \pi_0(\cdot \mid s)$, and the bracket above is
$L_{k+1}(s') - L_k(s')$, which lies between the minimum and the maximum of $q_k$. Summing the
updates gives $T_{k+1} = k r + \gamma P L_{k+1} + D_k$ with
$\operatorname{sp}(D_k) \le \operatorname{sp}(q_0) + \operatorname{sp}(E_k) + \gamma
\operatorname{sp}(q_k)$. Then $L_{k+1} \le \langle \pi_{k+1}, T_{k+1} \rangle$ and
$L_{k+1} \ge T_{k+1} - \lambda C$ at those optimal actions, compared with the Bellman equations of
$V^{\pi_{k+1}}$ and $V^*$, bound $L_{k+1} - k V^{\pi_{k+1}}$ and $k V^* - L_{k+1}$ from above.

## References

* N. Vieillard, T. Kozuno, B. Scherrer, O. Pietquin, R. Munos and M. Geist, *Leverage the
  Average: an Analysis of KL Regularization in Reinforcement Learning*, Advances in Neural
  Information Processing Systems 33, 2020 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Filter Topology Metric

-- Differences of values of a function are at most the diameter of its range, which is its span.
private theorem sub_le_diam_range {ι : Type*} [Finite ι] (f : ι → ℝ) (i j : ι) :
    f i - f j ≤ diam (Set.range f) :=
  (le_abs_self _).trans ((Real.dist_eq _ _).ge.trans
    (dist_le_diam_of_mem (Set.finite_range f).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))

private theorem diam_range_le {ι : Type*} {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, f i - f j ≤ c) : diam (Set.range f) ≤ c := by
  refine diam_le_of_forall_dist_le hc ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [Real.dist_eq]
  exact abs_sub_le_iff.2 ⟨h i j, h j i⟩

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

-- Shifting the logits by `v / τ` with `m ≤ v ≤ M` moves `τ logSumExp` by between `m` and `M`.
private theorem logSumExp_add_mem {τ : ℝ} (hτ : 0 < τ) (z v : A → ℝ) {m M : ℝ}
    (hv : ∀ b, m ≤ v b ∧ v b ≤ M) :
    m ≤ τ * Real.logSumExp (fun b => z b + v b / τ) - τ * Real.logSumExp z ∧
      τ * Real.logSumExp (fun b => z b + v b / τ) - τ * Real.logSumExp z ≤ M := by
  have mono : ∀ w w' : A → ℝ, (∀ b, w b ≤ w' b) → Real.logSumExp w ≤ Real.logSumExp w' :=
    fun w w' h => Real.log_le_log (Real.sum_exp_pos w)
      (Finset.sum_le_sum fun b _ => Real.exp_le_exp.2 (h b))
  have h1 := mono (fun b => z b + m / τ) (fun b => z b + v b / τ)
    fun b => by gcongr; exact (hv b).1
  have h2 := mono (fun b => z b + v b / τ) (fun b => z b + M / τ)
    fun b => by gcongr; exact (hv b).2
  rw [Real.logSumExp_add_const] at h1 h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hτ.le, mul_div_cancel₀ m hτ.ne']
  · nlinarith [mul_le_mul_of_nonneg_left h2 hτ.le, mul_div_cancel₀ M hτ.ne']

-- The bound for one softmax policy whose scores solve the scaled Bellman equation up to `D`.
private theorem gibbs_bound {M : MDP S A ℝ} {γ τ κ C c : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hτ : 0 < τ) (hκ : 0 < κ) {π₀ π' : Simplex.StochasticPolicy S A}
    (hpos : ∀ s a, 0 < π₀.prob s a)
    (hπ0 : ∀ s, ∃ a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a = optimalValue M γ hM hγ0 hγ1 s ∧
      Real.exp (-C) ≤ π₀.prob s a) {u D : S × A → ℝ}
    (hπ' : ∀ s a, π'.prob s a =
      Real.softmax (fun b => u (s, b) / τ + Real.log (π₀.prob s b)) a)
    (hD : ∀ s a, u (s, a) = κ * M.reward s a + γ * ∑ s', M.prob s a s' *
      (τ * Real.logSumExp (fun b => u (s', b) / τ + Real.log (π₀.prob s' b))) + D (s, a))
    (hc : ∀ p p', D p - D p' ≤ c) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s - Simplex.stochValue M γ hM hγ0 hγ1 π' s ∧
      optimalValue M γ hM hγ0 hγ1 s - Simplex.stochValue M γ hM hγ0 hγ1 π' s ≤
        (c + τ * C) / ((1 - γ) * κ) := by
  set V := Simplex.stochValue M γ hM hγ0 hγ1 π' with hV
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set L : S → ℝ := fun s => τ * Real.logSumExp (fun b => u (s, b) / τ + Real.log (π₀.prob s b))
    with hL
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hP : ∀ s a {f : S → ℝ} {m : ℝ}, (∀ s', f s' ≤ m) → ∑ s', M.prob s a s' * f s' ≤ m :=
    fun s a f m h => (Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s')
      (hM.1 s a s')).trans_eq (by rw [← Finset.sum_mul, hM.2 s a, one_mul])
  have hπsum : ∀ s {f : A → ℝ} {m : ℝ}, (∀ b, f b ≤ m) → ∑ b, π'.prob s b * f b ≤ m :=
    fun s f m h => (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b)
      (π'.prob_nonneg s b)).trans_eq (by rw [← Finset.sum_mul, π'.sum_prob, one_mul])
  -- `L ≤ ⟨π', u⟩`: the divergence of `π'` from `π₀` is nonnegative.
  have hG1 : ∀ s, L s ≤ ∑ a, π'.prob s a * u (s, a) := by
    intro s
    set z := fun b => u (s, b) / τ + Real.log (π₀.prob s b) with hz
    have hlog : ∀ a, u (s, a) = τ * (Real.log (π'.prob s a) + Real.logSumExp z -
        Real.log (π₀.prob s a)) := fun a => by
      rw [hπ', Real.log_softmax, hz]
      field_simp
      ring
    have hkl : ∀ a, π'.prob s a - π₀.prob s a ≤
        π'.prob s a * (Real.log (π'.prob s a) - Real.log (π₀.prob s a)) := by
      intro a
      have hp : 0 < π'.prob s a := by rw [hπ']; exact Real.softmax_pos _ _
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hp (hpos s a))
      rw [Real.log_div hp.ne' (hpos s a).ne', inv_div] at h
      have e : π'.prob s a * (1 - π₀.prob s a / π'.prob s a) = π'.prob s a - π₀.prob s a := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left h hp.le]
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hkl a
    rw [Finset.sum_sub_distrib, π'.sum_prob, π₀.sum_prob, sub_self] at hsum
    have e : ∑ a, π'.prob s a * u (s, a) = L s + τ * ∑ a, π'.prob s a *
        (Real.log (π'.prob s a) - Real.log (π₀.prob s a)) := by
      have hLs : L s = τ * Real.logSumExp z := rfl
      calc ∑ a, π'.prob s a * u (s, a) = ∑ a, (π'.prob s a * (τ * Real.logSumExp z) +
            τ * (π'.prob s a * (Real.log (π'.prob s a) - Real.log (π₀.prob s a)))) :=
            Finset.sum_congr rfl fun a _ => by rw [hlog a]; ring
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, π'.sum_prob, one_mul, ← Finset.mul_sum,
              hLs]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hsum hτ.le]
  -- `u - τ C ≤ L` at every action to which `π₀` gives probability at least `e^{-C}`.
  have hG2 : ∀ s a, Real.exp (-C) ≤ π₀.prob s a → u (s, a) - τ * C ≤ L s := by
    intro s a ha
    have h1 := Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum
      (fun b _ => (Real.exp_pos (u (s, b) / τ + Real.log (π₀.prob s b))).le) (Finset.mem_univ a))
    rw [Real.log_exp] at h1
    have h2 : -C ≤ Real.log (π₀.prob s a) := by
      simpa using Real.log_le_log (Real.exp_pos _) ha
    have h3 := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at h3
    change u (s, a) - τ * C ≤ τ * Real.log _
    nlinarith
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ _⟩
  have hneD : (Finset.univ : Finset (S × A)).Nonempty := ⟨(s, Classical.arbitrary A), by simp⟩
  obtain ⟨p₁, -, hp₁⟩ := Finset.exists_max_image Finset.univ D hneD
  obtain ⟨p₂, -, hp₂⟩ := Finset.exists_min_image Finset.univ D hneD
  obtain ⟨s₁, -, hs₁⟩ := Finset.exists_max_image Finset.univ (fun s => L s - κ * V s) hne
  obtain ⟨s₂, -, hs₂⟩ := Finset.exists_max_image Finset.univ (fun s => κ * Vs s - L s) hne
  have hD' : ∀ s a, u (s, a) = κ * M.reward s a + γ * ∑ s', M.prob s a s' * L s' + D (s, a) :=
    hD
  -- `L - κ V ≤ D p₁ / (1 - γ)`.
  have hΔ : ∀ s, L s - κ * V s ≤ γ * (L s₁ - κ * V s₁) + D p₁ := by
    intro s
    have hVs : V s = ∑ a, π'.prob s a * qValue M γ V s a := Simplex.stochValue_eq hM hγ0 hγ1 π' s
    have h1 : ∑ a, π'.prob s a * u (s, a) - κ * V s =
        ∑ a, π'.prob s a * (γ * ∑ s', M.prob s a s' * (L s' - κ * V s') + D (s, a)) := by
      rw [hVs, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsplit : ∑ s', M.prob s a s' * (L s' - κ * V s') =
          ∑ s', M.prob s a s' * L s' - κ * ∑ s', M.prob s a s' * V s' := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hD' s a, qValue, hsplit]
      ring
    have h2 := hπsum s fun a => show γ * ∑ s', M.prob s a s' * (L s' - κ * V s') + D (s, a) ≤
        γ * (L s₁ - κ * V s₁) + D p₁ from add_le_add
      (mul_le_mul_of_nonneg_left (hP s a fun s' => hs₁ s' (Finset.mem_univ _)) hγ0)
      (hp₁ _ (Finset.mem_univ _))
    linarith [hG1 s]
  -- `κ V* - L ≤ (τ C - D p₂) / (1 - γ)`.
  have hΓ : ∀ s, κ * Vs s - L s ≤ γ * (κ * Vs s₂ - L s₂) + τ * C - D p₂ := by
    intro s
    obtain ⟨a, ha, haC⟩ := hπ0 s
    have hVsa : Vs s = qValue M γ Vs s a := ha.symm
    have h1 := hG2 s a haC
    have h2 := hP s a fun s' => hs₂ s' (Finset.mem_univ _)
    have h3 := hp₂ (s, a) (Finset.mem_univ _)
    rw [hVsa, qValue]
    rw [hD' s a] at h1
    have e : κ * ∑ s', M.prob s a s' * Vs s' - ∑ s', M.prob s a s' * L s' =
        ∑ s', M.prob s a s' * (κ * Vs s' - L s') := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ => by ring
    have h4 := mul_le_mul_of_nonneg_left h2 hγ0
    nlinarith
  have hm₁ : (1 - γ) * (L s₁ - κ * V s₁) ≤ D p₁ := by nlinarith [hΔ s₁]
  have hm₂ : (1 - γ) * (κ * Vs s₂ - L s₂) ≤ τ * C - D p₂ := by nlinarith [hΓ s₂]
  refine ⟨sub_nonneg.2 (Simplex.stochValue_le_optimalValue hM hγ0 hγ1 π' s), ?_⟩
  rw [le_div_iff₀ (mul_pos h1γ hκ)]
  have h1 := hs₁ s (Finset.mem_univ _)
  have h2 := hs₂ s (Finset.mem_univ _)
  have h3 := hc p₁ p₂
  nlinarith

-- A sequence bounded by `η k + c` for every `η > 0`, from `f k / k → 0`.
private theorem le_mul_add_of_tendsto {f : ℕ → ℝ} (hf : Tendsto (fun k : ℕ => f k / k) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ c, ∀ k, f k ≤ η * k + c := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (eventually_lt_nhds hη))
  refine ⟨∑ j ∈ range (N + 1), |f j|, fun k => ?_⟩
  have hc0 : 0 ≤ ∑ j ∈ range (N + 1), |f j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  by_cases hk : k ≤ N
  · have := (le_abs_self (f k)).trans (Finset.single_le_sum (fun j _ => abs_nonneg (f j))
      (Finset.mem_range.2 (by omega : k < N + 1)))
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have := hN k (by omega)
    rw [div_lt_iff₀ hkpos] at this
    linarith

-- If `a (k + 1) ≤ γ a k + b k` with `0 ≤ γ < 1`, `a ≥ 0`, and `b` grows slower than any
-- `η k`, then `a k / k → 0`.
private theorem tendsto_div_of_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, a (k + 1) ≤ γ * a k + b k)
    (hb : ∀ η > 0, ∃ c, ∀ k, b k ≤ η * k + c) : Tendsto (fun k : ℕ => a k / k) atTop (𝓝 0) := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨c, hc⟩ := hb (δ * (1 - γ) / 2) (by positivity)
  set c' := max c 0
  set η := δ * (1 - γ) / 2
  have key : ∀ k : ℕ, a k ≤ a 0 + (c' + η * k) / (1 - γ) := by
    intro k
    induction k with
    | zero =>
      have : 0 ≤ (c' + η * ((0 : ℕ) : ℝ)) / (1 - γ) := by
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact div_nonneg (le_max_right _ _) h1γ.le
      linarith
    | succ k ih =>
      have h1 := hab k
      have h2 := hc k
      have h3 : (1 - γ) * ((c' + η * k) / (1 - γ)) = c' + η * k := mul_div_cancel₀ _ h1γ.ne'
      have h4 : (c' + η * ((k + 1 : ℕ) : ℝ)) / (1 - γ) =
          (c' + η * k) / (1 - γ) + η / (1 - γ) := by push_cast; ring
      have h5 : 0 ≤ η / (1 - γ) := by positivity
      have h6 := le_max_left c 0
      rw [h4]
      nlinarith [ha 0, mul_le_mul_of_nonneg_left ih hγ0]
  set K := a 0 + c' / (1 - γ)
  refine ⟨⌈2 * K / δ⌉₊ + 1, fun k hk => ?_⟩
  have hk' : 2 * K / δ < k := by
    have := Nat.le_ceil (2 * K / δ)
    have : (⌈2 * K / δ⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast hk
    linarith
  have hkpos : (0 : ℝ) < k := by
    have : 0 ≤ K := by
      have := ha 0
      have : 0 ≤ c' / (1 - γ) := div_nonneg (le_max_right _ _) h1γ.le
      linarith
    have : 0 ≤ 2 * K / δ := by positivity
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (ha k) hkpos.le), div_lt_iff₀ hkpos]
  have h1 := key k
  have h2 : (c' + η * k) / (1 - γ) = c' / (1 - γ) + δ * k / 2 := by
    simp only [η]
    field_simp
  rw [div_lt_iff₀ hδ] at hk'
  linarith

/-- **KL-regularized value iteration averages its errors.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set $A$ of actions, real rewards
$r(s, a)$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$
over $s'$, and let $0 \le \gamma < 1$ and $\lambda > 0$. Let $q_0, q_1, \dots$ and
$\varepsilon_1, \varepsilon_2, \dots$ be real functions on state-action pairs and
$\pi_0, \pi_1, \dots$ stochastic policies such that $\pi_0(a \mid s) > 0$ for all $s$ and $a$
and, for every $k \ge 0$,
$$\pi_{k+1}(a \mid s) = \frac{\pi_k(a \mid s) e^{q_k(s, a)/\lambda}}
{\sum_b \pi_k(b \mid s) e^{q_k(s, b)/\lambda}},$$
$$q_{k+1}(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \Bigl[\sum_b \pi_{k+1}(b \mid s')
q_k(s', b) - \lambda \sum_b \pi_{k+1}(b \mid s') \ln \frac{\pi_{k+1}(b \mid s')}
{\pi_k(b \mid s')}\Bigr] + \varepsilon_{k+1}(s, a).$$
Let $V^*$ be the optimal values and $V^\pi$ the values of a policy $\pi$. Let $C$ be a number such
that every state $s$ has an optimal action $a$, that is, one with
$r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^*(s') = V^*(s)$, for which
$\pi_0(a \mid s) \ge e^{-C}$; for the uniform policy one can take $C = \ln |A|$. Let
$E_k = \varepsilon_1 + \dots + \varepsilon_k$, and let $\operatorname{sp}(f)$ be the span of a
function $f$ on state-action pairs, its maximum minus its minimum ($0$ when there are no states).
Then:

1. for every $k \ge 1$ and every state $s$,
   $$0 \le V^*(s) - V^{\pi_{k+1}}(s) \le \frac{\operatorname{sp}(q_0) + \operatorname{sp}(E_k)
   + \gamma \operatorname{sp}(q_k) + \lambda C}{(1 - \gamma) k};$$
2. if $\operatorname{sp}(E_k)/k \to 0$, then $V^{\pi_k}(s) \to V^*(s)$ for every state $s$;
3. if $\operatorname{sp}(\varepsilon_k) \le B$ for every $k \ge 1$, then
   $\operatorname{sp}(q_k) \le \max\bigl(\operatorname{sp}(q_0), (\operatorname{sp}(r) + B)/(1 -
   \gamma)\bigr)$ for every $k$.

Source: derived here. Background: N. Vieillard, T. Kozuno, B. Scherrer, O. Pietquin, R. Munos
and M. Geist, *Leverage the Average: an Analysis of KL Regularization in Reinforcement
Learning*, Advances in Neural Information Processing Systems 33, 2020 (not read; unverified). -/
theorem klRegularizedValueIteration_spec {M : MDP S A ℝ} {γ τ C : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) {q ε : ℕ → S × A → ℝ}
    {π : ℕ → Simplex.StochasticPolicy S A} (hpos : ∀ s a, 0 < (π 0).prob s a)
    (hπ0 : ∀ s, ∃ a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a = optimalValue M γ hM hγ0 hγ1 s ∧
      Real.exp (-C) ≤ (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / τ) /
      ∑ b, (π k).prob s b * Real.exp (q k (s, b) / τ))
    (hq : ∀ k s a, q (k + 1) (s, a) = M.reward s a + γ * ∑ s', M.prob s a s' *
      (∑ b, (π (k + 1)).prob s' b * q k (s', b) - τ * ∑ b, (π (k + 1)).prob s' b *
        Real.log ((π (k + 1)).prob s' b / (π k).prob s' b)) + ε (k + 1) (s, a)) :
    (∀ k, 1 ≤ k → ∀ s,
      0 ≤ optimalValue M γ hM hγ0 hγ1 s - Simplex.stochValue M γ hM hγ0 hγ1 (π (k + 1)) s ∧
        optimalValue M γ hM hγ0 hγ1 s - Simplex.stochValue M γ hM hγ0 hγ1 (π (k + 1)) s ≤
          (diam (Set.range (q 0)) + diam (Set.range (∑ i ∈ range k, ε (i + 1))) +
            γ * diam (Set.range (q k)) + τ * C) / ((1 - γ) * k)) ∧
      (Tendsto (fun k : ℕ => diam (Set.range (∑ i ∈ range k, ε (i + 1))) / k) atTop (𝓝 0) →
        ∀ s, Tendsto (fun k => Simplex.stochValue M γ hM hγ0 hγ1 (π k) s) atTop
          (𝓝 (optimalValue M γ hM hγ0 hγ1 s))) ∧
      ∀ B, (∀ k, diam (Set.range (ε (k + 1))) ≤ B) → ∀ k, diam (Set.range (q k)) ≤
        max (diam (Set.range (q 0)))
          ((diam (Set.range fun p : S × A => M.reward p.1 p.2) + B) / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  obtain ⟨T, hT0, hTs⟩ : ∃ T : ℕ → S × A → ℝ,
      (∀ p, T 0 p = 0) ∧ ∀ k p, T (k + 1) p = T k p + q k p :=
    ⟨fun k p => ∑ i ∈ range k, q i p, fun p => by simp, fun k p => Finset.sum_range_succ _ _⟩
  -- The logits of the policies.
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → S → A → ℝ,
      ∀ k s, Z k s = fun b => T k (s, b) / τ + Real.log ((π 0).prob s b) := ⟨_, fun _ _ => rfl⟩
  have hZs : ∀ k s b, Z (k + 1) s b = Z k s b + q k (s, b) / τ := by
    intro k s b
    simp only [hZ, hTs, add_div]
    ring
  have hgibbs : ∀ k s a, (π k).prob s a = Real.softmax (Z k s) a := by
    intro k
    induction k with
    | zero =>
      intro s a
      simp [Real.softmax, hZ, hT0, Real.exp_log (hpos s _), (π 0).sum_prob]
    | succ k ih =>
      intro s a
      rw [hπ k s a]
      simp only [ih, Real.softmax, hZs, Real.exp_add]
      have h1 := Real.sum_exp_pos (Z k s)
      simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
      field_simp
  -- The regularized backups are differences of the log-normalizers.
  have hbr : ∀ k s', ∑ b, (π (k + 1)).prob s' b * q k (s', b) - τ * ∑ b, (π (k + 1)).prob s' b *
      Real.log ((π (k + 1)).prob s' b / (π k).prob s' b) =
        τ * Real.logSumExp (Z (k + 1) s') - τ * Real.logSumExp (Z k s') := by
    intro k s'
    simp only [hgibbs]
    have hlog : ∀ b, Real.softmax (Z (k + 1) s') b *
        Real.log (Real.softmax (Z (k + 1) s') b / Real.softmax (Z k s') b) =
          Real.softmax (Z (k + 1) s') b * q k (s', b) / τ + Real.softmax (Z (k + 1) s') b *
            (Real.logSumExp (Z k s') - Real.logSumExp (Z (k + 1) s')) := by
      intro b
      rw [Real.log_div (Real.softmax_pos _ _).ne' (Real.softmax_pos _ _).ne', Real.log_softmax,
        Real.log_softmax, hZs]
      ring
    simp_rw [hlog]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, Real.sum_softmax]
    field_simp
    ring
  -- They lie between the minimum and the maximum of `q k`.
  have hbrmem : ∀ k s', (⨅ p, q k p) ≤ τ * Real.logSumExp (Z (k + 1) s') -
      τ * Real.logSumExp (Z k s') ∧
        τ * Real.logSumExp (Z (k + 1) s') - τ * Real.logSumExp (Z k s') ≤ ⨆ p, q k p := by
    intro k s'
    have : Z (k + 1) s' = fun b => Z k s' b + q k (s', b) / τ := funext (hZs k s')
    rw [this]
    exact logSumExp_add_mem hτ _ _ fun b => ⟨ciInf_le (Set.finite_range _).bddBelow _,
      le_ciSup (Set.finite_range _).bddAbove _⟩
  have hPmem : ∀ k s a, (⨅ p, q k p) ≤ ∑ s', M.prob s a s' *
      (τ * Real.logSumExp (Z (k + 1) s') - τ * Real.logSumExp (Z k s')) ∧
        ∑ s', M.prob s a s' * (τ * Real.logSumExp (Z (k + 1) s') -
          τ * Real.logSumExp (Z k s')) ≤ ⨆ p, q k p := by
    intro k s a
    constructor
    · calc (⨅ p, q k p) = ∑ s', M.prob s a s' * ⨅ p, q k p := by
            rw [← Finset.sum_mul, hM.2 s a, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hbrmem k s').1 (hM.1 s a s')
    · calc _ ≤ ∑ s', M.prob s a s' * ⨆ p, q k p := Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hbrmem k s').2 (hM.1 s a s')
        _ = _ := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
  have hL0 : ∀ s, Real.logSumExp (Z 0 s) = 0 := by
    intro s
    simp [Real.logSumExp, hZ, hT0, Real.exp_log (hpos s _), (π 0).sum_prob]
  -- Summing the updates.
  have hrec : ∀ k s a, T (k + 1) (s, a) = q 0 (s, a) + k * M.reward s a +
      γ * ∑ s', M.prob s a s' * (τ * Real.logSumExp (Z k s')) +
        (∑ i ∈ range k, ε (i + 1)) (s, a) := by
    intro k
    induction k with
    | zero => intro s a; simp [hTs, hT0, hL0]
    | succ k ih =>
      intro s a
      rw [hTs, ih, hq]
      simp_rw [hbr]
      simp only [Finset.sum_range_succ, Finset.sum_apply]
      have hs : ∑ s', M.prob s a s' * (τ * Real.logSumExp (Z (k + 1) s')) =
          ∑ s', M.prob s a s' * (τ * Real.logSumExp (Z k s')) + ∑ s', M.prob s a s' *
            (τ * Real.logSumExp (Z (k + 1) s') - τ * Real.logSumExp (Z k s')) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s' _ => by ring
      rw [hs]
      push_cast
      ring
  -- Item 1.
  have item1 : ∀ k, 1 ≤ k → ∀ s,
      0 ≤ optimalValue M γ hM hγ0 hγ1 s - Simplex.stochValue M γ hM hγ0 hγ1 (π (k + 1)) s ∧
        optimalValue M γ hM hγ0 hγ1 s - Simplex.stochValue M γ hM hγ0 hγ1 (π (k + 1)) s ≤
          (diam (Set.range (q 0)) + diam (Set.range (∑ i ∈ range k, ε (i + 1))) +
            γ * diam (Set.range (q k)) + τ * C) / ((1 - γ) * k) := by
    intro k hk s
    have hκ : (0 : ℝ) < k := by exact_mod_cast hk
    set D : S × A → ℝ := fun p => q 0 p + (∑ i ∈ range k, ε (i + 1)) p - γ *
      ∑ s', M.prob p.1 p.2 s' *
        (τ * Real.logSumExp (Z (k + 1) s') - τ * Real.logSumExp (Z k s')) with hDdef
    have hD : ∀ s a, T (k + 1) (s, a) = k * M.reward s a + γ * ∑ s', M.prob s a s' *
        (τ * Real.logSumExp (fun b => T (k + 1) (s', b) / τ + Real.log ((π 0).prob s' b))) +
          D (s, a) := by
      intro s a
      rw [hrec]
      simp only [← hZ, hDdef]
      have : ∑ s', M.prob s a s' * (τ * Real.logSumExp (Z (k + 1) s')) =
          ∑ s', M.prob s a s' * (τ * Real.logSumExp (Z k s')) + ∑ s', M.prob s a s' *
            (τ * Real.logSumExp (Z (k + 1) s') - τ * Real.logSumExp (Z k s')) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s' _ => by ring
      rw [this]
      ring
    have hc : ∀ p p', D p - D p' ≤ diam (Set.range (q 0)) +
        diam (Set.range (∑ i ∈ range k, ε (i + 1))) + γ * diam (Set.range (q k)) := by
      intro p p'
      have h1 := sub_le_diam_range (q 0) p p'
      have h2 := sub_le_diam_range (∑ i ∈ range k, ε (i + 1)) p p'
      have h3 := (hPmem k p.1 p.2).1
      have h4 := (hPmem k p'.1 p'.2).2
      have h5 : γ * ((⨆ p, q k p) - ⨅ p, q k p) = γ * diam (Set.range (q k)) := by
        rw [Real.diam_eq (Set.finite_range (q k)).isBounded]; rfl
      simp only [hDdef]
      nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub h4 h3) hγ0]
    have hπ' : ∀ s a, (π (k + 1)).prob s a =
        Real.softmax (fun b => T (k + 1) (s, b) / τ + Real.log ((π 0).prob s b)) a := by
      intro s a
      rw [hgibbs, hZ]
    exact gibbs_bound hM hγ0 hγ1 hτ hκ hpos hπ0 hπ' hD hc s
  -- The spans of the `q k` grow at most like the spans of the errors.
  have hsq : ∀ k, diam (Set.range (q (k + 1))) ≤
      diam (Set.range fun p : S × A => M.reward p.1 p.2) + γ * diam (Set.range (q k)) +
        diam (Set.range (ε (k + 1))) := by
    intro k
    refine diam_range_le (by positivity) fun p p' => ?_
    obtain ⟨s, a⟩ := p
    obtain ⟨s', a'⟩ := p'
    rw [hq, hq]
    simp only [hbr]
    have h1 := sub_le_diam_range (fun p : S × A => M.reward p.1 p.2) (s, a) (s', a')
    have h2 := sub_le_diam_range (ε (k + 1)) (s, a) (s', a')
    have h3 := (hPmem k s a).2
    have h4 := (hPmem k s' a').1
    have h5 : γ * ((⨆ p, q k p) - ⨅ p, q k p) = γ * diam (Set.range (q k)) := by
        rw [Real.diam_eq (Set.finite_range (q k)).isBounded]; rfl
    simp only at h1
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub h3 h4) hγ0]
  refine ⟨item1, fun havg s => ?_, fun B hB k => ?_⟩
  · -- Item 2.
    have hε : ∀ k, diam (Set.range (ε (k + 1))) ≤
        diam (Set.range (∑ i ∈ range (k + 1), ε (i + 1))) +
          diam (Set.range (∑ i ∈ range k, ε (i + 1))) := by
      intro k
      refine diam_range_le (add_nonneg diam_nonneg diam_nonneg)
        fun p p' => ?_
      have h1 := sub_le_diam_range (∑ i ∈ range (k + 1), ε (i + 1)) p p'
      have h2 := sub_le_diam_range (∑ i ∈ range k, ε (i + 1)) p' p
      have he : ∀ p, ε (k + 1) p = (∑ i ∈ range (k + 1), ε (i + 1)) p -
          (∑ i ∈ range k, ε (i + 1)) p := fun p => by
        rw [Finset.sum_range_succ, Pi.add_apply]
        ring
      rw [he p, he p']
      linarith
    have hqk : Tendsto (fun k : ℕ => diam (Set.range (q k)) / k) atTop (𝓝 0) := by
      refine tendsto_div_of_le hγ0 hγ1 (fun k => diam_nonneg)
        (b := fun k => diam (Set.range fun p : S × A => M.reward p.1 p.2) +
          diam (Set.range (∑ i ∈ range (k + 1), ε (i + 1))) +
            diam (Set.range (∑ i ∈ range k, ε (i + 1))))
        (fun k => (hsq k).trans ?_) fun η hη => ?_
      · have := hε k
        linarith
      · obtain ⟨c, hc⟩ := le_mul_add_of_tendsto havg (half_pos hη)
        refine ⟨diam (Set.range fun p : S × A => M.reward p.1 p.2) + η / 2 + 2 * c,
          fun k => ?_⟩
        have h1 := hc (k + 1)
        have h2 := hc k
        push_cast at h1
        linarith
    have hlim : Tendsto (fun k : ℕ => ((diam (Set.range (q 0)) + τ * C) / k +
        diam (Set.range (∑ i ∈ range k, ε (i + 1))) / k + γ * (diam (Set.range (q k)) / k)) /
          (1 - γ)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_div_atTop_nhds_zero_nat (diam (Set.range (q 0)) + τ * C)).add
        havg).add (hqk.const_mul γ)).div_const (1 - γ)
    have hgap : Tendsto (fun k : ℕ => optimalValue M γ hM hγ0 hγ1 s -
        Simplex.stochValue M γ hM hγ0 hγ1 (π (k + 1)) s) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (eventually_atTop.2 ⟨1, fun k hk => (item1 k hk s).1⟩)
        (eventually_atTop.2 ⟨1, fun k hk => (item1 k hk s).2.trans_eq ?_⟩)
      have hκ : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp
      ring
    have := (tendsto_const_nhds (x := optimalValue M γ hM hγ0 hγ1 s)).sub hgap
    simp only [sub_sub_cancel, sub_zero] at this
    exact (tendsto_add_atTop_iff_nat 1).1 this
  · -- Item 3.
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      refine (hsq k).trans ?_
      have h1 : diam (Set.range fun p : S × A => M.reward p.1 p.2) + B ≤ (1 - γ) *
          max (diam (Set.range (q 0)))
            ((diam (Set.range fun p : S × A => M.reward p.1 p.2) + B) / (1 - γ)) :=
        (div_le_iff₀' h1γ).1 (le_max_right _ _)
      nlinarith [hB k, mul_le_mul_of_nonneg_left ih hγ0]

end Cslib.Algorithms.Lean.MarkovDecision
