/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# λ-policy iteration

For a finite discounted Markov decision process with `0 ≤ γ < 1` and a parameter `λ ∈ [0, 1]`,
λ-policy iteration takes, from a value estimate `V k`, a policy `σ k` greedy for it
(`T_{σ k} (V k) = T (V k)`) and the next estimate `V (k + 1)` solving
`V (k + 1) = (1 - λ) T_{σ k} (V k) + λ T_{σ k} (V (k + 1))`. With `λ = 0` this is value
iteration, with `λ = 1` policy iteration. Write `β = γ (1 - λ) / (1 - λ γ) ≤ γ`.

* `lambdaPolicyIteration_bounds`: the equation for the next estimate has exactly one solution;
  if `V 0 ≤ T (V 0)`, the estimates increase from above the value iterates to below the optimal
  value `V*`, each below the value of the policy that produced it; and from any start, for every
  `c ≥ 0` with `V 0 - T (V 0) ≤ (1 - γ) c`, `V k ≤ V* + β ^ k c` and
  `‖V k - V*‖∞ ≤ γ ^ k (‖V 0 - V*‖∞ + c)`.
* `lambdaPolicyIteration_eventually`: from some index on, every policy `σ k` is optimal and
  `‖V (k + 1) - V*‖∞ ≤ β ‖V k - V*‖∞`.

The run is given by the two equations, so no infinite sum is needed.
-/

@[expose] public section

open Filter Topology Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- Adding a constant to the argument of a policy's Bellman operator adds `γ` times it.
omit [Fintype A] [Nonempty A] in
private lemma policyBellman_add_const (hM : M.Stochastic) (π : S → A) (V : S → ℝ) (c : ℝ) :
    policyBellman M γ π (fun s ↦ V s + c) = fun s ↦ policyBellman M γ π V s + γ * c := by
  funext s
  simp only [policyBellman, qValue, mul_add, sum_add_distrib, ← sum_mul, hM.2 s (π s), one_mul]
  ring

-- Adding a constant to the argument of the Bellman operator adds `γ` times it.
private lemma bellman_add_const (hM : M.Stochastic) (V : S → ℝ) (c : ℝ) :
    bellman M γ (fun s ↦ V s + c) = fun s ↦ bellman M γ V s + γ * c := by
  funext s
  have hq : ∀ a, qValue M γ (fun s ↦ V s + c) s a = qValue M γ V s a + γ * c := fun a ↦ by
    simp only [qValue, mul_add, sum_add_distrib, ← sum_mul, hM.2 s a, one_mul]
    ring
  simp only [bellman, hq]
  apply le_antisymm
  · exact sup'_le _ _ fun a ha ↦ add_le_add_left (le_sup' (qValue M γ V s) ha) _
  · have : univ.sup' univ_nonempty (qValue M γ V s) ≤
        univ.sup' univ_nonempty (fun a ↦ qValue M γ V s a + γ * c) - γ * c :=
      sup'_le _ _ fun a ha ↦ le_sub_iff_add_le.2 (le_sup' (fun a ↦ qValue M γ V s a + γ * c) ha)
    linarith

-- The difference of two values of a policy's Bellman operator.
omit [Fintype A] [Nonempty A] in
private lemma policyBellman_sub (π : S → A) (U U' : S → ℝ) (s : S) :
    policyBellman M γ π U s - policyBellman M γ π U' s =
      γ * ∑ y, M.prob s (π s) y * (U y - U' y) := by
  simp only [policyBellman, qValue, mul_sub, sum_sub_distrib]
  ring

-- A function with `κ P f ≤ f` for `0 ≤ κ < 1` and a stochastic `P` is nonnegative.
omit [Fintype A] [Nonempty A] in
private lemma nonneg_of_le_mul (hM : M.Stochastic) (π : S → A) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) {f : S → ℝ} (hf : ∀ s, κ * ∑ y, M.prob s (π s) y * f y ≤ f s) : 0 ≤ f := by
  intro s
  obtain ⟨s₀, -, hs₀⟩ := exists_min_image univ f ⟨s, mem_univ s⟩
  have h1 : f s₀ ≤ ∑ y, M.prob s₀ (π s₀) y * f y := by
    calc f s₀ = ∑ y, M.prob s₀ (π s₀) y * f s₀ := by rw [← sum_mul, hM.2, one_mul]
      _ ≤ _ := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hs₀ y (mem_univ y)) (hM.1 _ _ _)
  have h2 : 0 ≤ (1 - κ) * f s₀ := by nlinarith [hf s₀, mul_le_mul_of_nonneg_left h1 hκ0]
  exact ((mul_nonneg_iff_of_pos_left (by linarith)).1 h2).trans (hs₀ s (mem_univ s))

-- One step from an estimate below its image under the policy's Bellman operator.
omit [Fintype A] [Nonempty A] in
private lemma step_mono (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (π : S → A) {V W : S → ℝ}
    (hW : ∀ s, W s = (1 - lam) * policyBellman M γ π V s + lam * policyBellman M γ π W s)
    (hV : V ≤ policyBellman M γ π V) :
    policyBellman M γ π V ≤ W ∧ W ≤ policyBellman M γ π W := by
  have hD : 0 ≤ fun s ↦ W s - policyBellman M γ π V s := by
    refine nonneg_of_le_mul hM π (κ := lam * γ) (mul_nonneg hl0 hγ0) (by nlinarith) fun s ↦ ?_
    show lam * γ * ∑ y, M.prob s (π s) y * (W y - policyBellman M γ π V y) ≤
      W s - policyBellman M γ π V s
    have e1 : W s - policyBellman M γ π V s =
        lam * (policyBellman M γ π W s - policyBellman M γ π V s) := by
      rw [hW s]
      ring
    rw [e1, policyBellman_sub, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
      (hM.1 _ _ _)) (mul_nonneg hl0 hγ0)
    linarith [hV y]
  have hD' : ∀ y, 0 ≤ W y - policyBellman M γ π V y := fun y ↦ hD y
  have hVW : ∀ y, 0 ≤ W y - V y := fun y ↦ by linarith [hV y, hD' y]
  refine ⟨fun s ↦ by linarith [hD' s], fun s ↦ ?_⟩
  have e2 : policyBellman M γ π W s - W s =
      (1 - lam) * (policyBellman M γ π W s - policyBellman M γ π V s) := by
    rw [hW s]
    ring
  rw [policyBellman_sub] at e2
  have : 0 ≤ (1 - lam) * (γ * ∑ y, M.prob s (π s) y * (W y - V y)) :=
    mul_nonneg (by linarith) (mul_nonneg hγ0 (sum_nonneg fun y _ ↦
      mul_nonneg (hM.1 _ _ _) (hVW y)))
  linarith

-- The step moves toward a fixed point of the policy's Bellman operator by the factor `β`.
omit [Fintype A] [Nonempty A] in
private lemma dist_step_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (π : S → A) {V W Vs : S → ℝ}
    (hW : ∀ s, W s = (1 - lam) * policyBellman M γ π V s + lam * policyBellman M γ π W s)
    (hVs : policyBellman M γ π Vs = Vs) :
    dist W Vs ≤ γ * (1 - lam) / (1 - lam * γ) * dist V Vs := by
  have hd : ∀ (U : S → ℝ) s, |U s - Vs s| ≤ dist U Vs := fun U s ↦ by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist U Vs s
  have hlg : lam * γ < 1 := by nlinarith
  have hpt : ∀ s, |W s - Vs s| ≤ (1 - lam) * (γ * dist V Vs) + lam * (γ * dist W Vs) := by
    intro s
    have e : W s - Vs s = (1 - lam) * (policyBellman M γ π V s - policyBellman M γ π Vs s) +
        lam * (policyBellman M γ π W s - policyBellman M γ π Vs s) := by
      rw [hW s, congrFun hVs s]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam)]
      exact mul_le_mul_of_nonneg_left (abs_policyBellman_sub_le hM hγ0 π (hd V) s)
        (by linarith)
    · rw [abs_mul, abs_of_nonneg hl0]
      exact mul_le_mul_of_nonneg_left (abs_policyBellman_sub_le hM hγ0 π (hd W) s) hl0
  have hle : dist W Vs ≤ (1 - lam) * (γ * dist V Vs) + lam * (γ * dist W Vs) :=
    (dist_pi_le_iff (add_nonneg (mul_nonneg (by linarith) (mul_nonneg hγ0 dist_nonneg))
      (mul_nonneg hl0 (mul_nonneg hγ0 dist_nonneg)))).2 fun s ↦ by
        rw [Real.dist_eq]
        exact hpt s
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

-- A policy greedy for an estimate close enough to the optimal value is optimal.
private lemma exists_optimal_of_near (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ δ > 0, ∀ (V : S → ℝ) (π : S → A), 2 * γ * dist V (optimalValue M γ hM hγ0 hγ1) < δ →
      policyBellman M γ π V = bellman M γ V →
      policyBellman M γ π (optimalValue M γ hM hγ0 hγ1) = optimalValue M γ hM hγ0 hγ1 := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hfix : ∀ s, bellman M γ Vs s = Vs s := fun s ↦ congrFun (bellman_optimalValue hM hγ0 hγ1) s
  set g : S × A → ℝ := fun p ↦ Vs p.1 - qValue M γ Vs p.1 p.2 with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p ↦ by
    have h1 : qValue M γ Vs p.1 p.2 ≤ bellman M γ Vs p.1 := le_sup' _ (mem_univ p.2)
    simp only [hg]
    linarith [hfix p.1]
  set ε : S × A → ℝ := fun p ↦ if 0 < g p then g p else 1 with hε
  have hεpos : ∀ p, 0 < ε p := fun p ↦ by
    simp only [hε]
    split_ifs with h
    exacts [h, one_pos]
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ p, δ ≤ ε p := by
    rcases isEmpty_or_nonempty (S × A) with h | h
    · exact ⟨1, one_pos, fun p ↦ isEmptyElim p⟩
    · obtain ⟨p₀, -, hp₀⟩ := exists_min_image univ ε univ_nonempty
      exact ⟨ε p₀, hεpos p₀, fun p ↦ hp₀ p (mem_univ p)⟩
  refine ⟨δ, hδ, fun V π hV hπ ↦ funext fun s ↦ ?_⟩
  have hd : ∀ s, |V s - Vs s| ≤ dist V Vs := fun s ↦ by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist V Vs s
  set a := greedy M γ Vs s
  have ha : qValue M γ Vs s a = Vs s := (qValue_greedy Vs s).trans (hfix s)
  have hπs : qValue M γ V s (π s) = bellman M γ V s := congrFun hπ s
  have hle : qValue M γ V s a ≤ bellman M γ V s := le_sup' _ (mem_univ a)
  have h1 := abs_le.1 (abs_qValue_sub_le hM hγ0 hd s (π s))
  have h2 := abs_le.1 (abs_qValue_sub_le hM hγ0 hd s a)
  have hgap : g (s, π s) < δ := by
    simp only [hg]
    linarith
  have hgz : g (s, π s) = 0 := by
    by_contra hne
    have hpos : 0 < g (s, π s) := lt_of_le_of_ne (hg0 _) (Ne.symm hne)
    have h3 := hδε (s, π s)
    simp only [hε, hpos, ↓reduceIte] at h3
    linarith
  simp only [hg] at hgz
  change qValue M γ Vs s (π s) = Vs s
  linarith

-- The monotone case, for any run.
private lemma mono_run (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {V : ℕ → S → ℝ} {σ : ℕ → S → A}
    (hgreedy : ∀ k, policyBellman M γ (σ k) (V k) = bellman M γ (V k))
    (hstep : ∀ k s, V (k + 1) s =
      (1 - lam) * policyBellman M γ (σ k) (V k) s + lam * policyBellman M γ (σ k) (V (k + 1)) s)
    (h0 : V 0 ≤ bellman M γ (V 0)) :
    ∀ k, valueIteration M γ k (V 0) ≤ V k ∧ V k ≤ V (k + 1) ∧
      V (k + 1) ≤ policyValue M γ hM hγ0 hγ1 (σ k) ∧ V k ≤ optimalValue M γ hM hγ0 hγ1 := by
  have hinv : ∀ k, V k ≤ bellman M γ (V k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk : V k ≤ policyBellman M γ (σ k) (V k) := by
        rw [hgreedy k]
        exact ih
      exact (step_mono hM hγ0 hγ1 hl0 hl1 (σ k) (hstep k) hk).2.trans
        (policyBellman_le_bellman (σ k) (V (k + 1)))
  have hs : ∀ k, policyBellman M γ (σ k) (V k) ≤ V (k + 1) ∧
      V (k + 1) ≤ policyBellman M γ (σ k) (V (k + 1)) := fun k ↦
    step_mono hM hγ0 hγ1 hl0 hl1 (σ k) (hstep k) (by rw [hgreedy k]; exact hinv k)
  have hpol : ∀ k, V (k + 1) ≤ policyValue M γ hM hγ0 hγ1 (σ k) := fun k ↦
    le_policyValue_of_le_policyBellman hM hγ0 hγ1 (σ k) (hs k).2
  have hopt : ∀ k, V (k + 1) ≤ optimalValue M γ hM hγ0 hγ1 := fun k ↦
    (hpol k).trans (policyValue_le_optimalValue hM hγ0 hγ1 (σ k))
  have hinc : ∀ k, V k ≤ V (k + 1) := fun k ↦
    (hinv k).trans ((hgreedy k).symm.le.trans (hs k).1)
  have hvi : ∀ k, valueIteration M γ k (V 0) ≤ V k := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
      exact (bellman_mono hM hγ0 ih).trans ((hgreedy k).symm.le.trans (hs k).1)
  refine fun k ↦ ⟨hvi k, hinc k, hpol k, ?_⟩
  cases k with
  | zero => exact (hinc 0).trans (hopt 0)
  | succ k => exact hopt k

/-- **λ-policy iteration on a finite discounted process with $0 \le \gamma < 1$ and $0 \le \lambda
\le 1$: well-posedness, the monotone case and a bound from every start.** Let $M$ be a Markov
decision process with finitely many states, a finite nonempty set of actions, real rewards $r(s, a)$
and transition probabilities $p(s, a, y)$ that are nonnegative and sum to $1$ over $y$, and let $0
\le \gamma < 1$ and $0 \le \lambda \le 1$. For a map $\pi$ from states to actions let $T_\pi V(s) =
r(s, \pi(s)) + \gamma \sum_y p(s, \pi(s), y) V(y)$ and $T V(s) = \max_a \big( r(s, a) + \gamma
\sum_y p(s, a, y) V(y) \big)$; let $V^*$ be the optimal value ($T V^* = V^*$), $V^\pi$ the value of
$\pi$ ($T_\pi V^\pi = V^\pi$), $T^k$ the $k$-th iterate of $T$, $\|V\|_\infty = \max_s |V(s)|$ ($0$
when there are no states) and $\beta = \gamma (1 - \lambda) / (1 - \lambda \gamma)$. Let $V_0, V_1,
\dots$ be functions on the states and $\sigma_0, \sigma_1, \dots$ maps from states to actions with,
for every $k$, $T_{\sigma_k} V_k = T V_k$ and $V_{k+1} = (1 - \lambda) T_{\sigma_k} V_k + \lambda
T_{\sigma_k} V_{k+1}$. Then:

1. for every $W$ and every $\pi$ there is exactly one $U$ with
   $U = (1 - \lambda) T_\pi W + \lambda T_\pi U$;
2. if $V_0 \le T V_0$, then for every $k$: $T^k V_0 \le V_k \le V_{k+1}$,
   $V_{k+1} \le V^{\sigma_k}$ and $V_k \le V^*$;
3. for every $c \ge 0$ with $V_0(s) - T V_0(s) \le (1 - \gamma) c$ for every state $s$, and for
   every $k$: $V_k(s) \le V^*(s) + \beta^k c$ for every $s$, and
   $\|V_k - V^*\|_\infty \le \gamma^k (\|V_0 - V^*\|_\infty + c)$.

Source: for $\lambda < 1$, item 1 is Proposition 2(a) and (c) of D. P. Bertsekas and S. Ioffe,
*Temporal differences-based policy iteration and applications in neuro-dynamic programming*, Report
LIDS-P-2349, MIT, 1996 (revised 1997), and the inequalities of item 2 are (2.13)–(2.16) in the proof
of its Proposition 3, there in cost form (the bound by $T^k V_0$ follows from them by induction);
Sections 1 and 2 of the report were read. For $\lambda = 1$, where $V_{k+1} = V^{\sigma_k}$, item 1
is Proposition 2.6(d) of D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena
Scientific, 1996, p. 41 (not read; unverified), and the improvement $V_k \le V_{k+1} \le
V^{\sigma_k}$ in item 2 is in its Proposition 2.6(c) and (e), p. 41 (not read; unverified). Item 3
uses the shift of $V_0$ by a constant from the proof of Proposition 3 of the report. Derived here:
the bound of item 3 and the bound by $T^k V_0$ for $\lambda = 1$, with their proofs. -/
theorem lambdaPolicyIteration_bounds (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (V : ℕ → S → ℝ) (σ : ℕ → S → A)
    (hgreedy : ∀ k, policyBellman M γ (σ k) (V k) = bellman M γ (V k))
    (hstep : ∀ k s, V (k + 1) s =
      (1 - lam) * policyBellman M γ (σ k) (V k) s + lam * policyBellman M γ (σ k) (V (k + 1)) s) :
    (∀ (W : S → ℝ) (π : S → A), ∃! U : S → ℝ,
      ∀ s, U s = (1 - lam) * policyBellman M γ π W s + lam * policyBellman M γ π U s) ∧
    (V 0 ≤ bellman M γ (V 0) → ∀ k, valueIteration M γ k (V 0) ≤ V k ∧ V k ≤ V (k + 1) ∧
      V (k + 1) ≤ policyValue M γ hM hγ0 hγ1 (σ k) ∧ V k ≤ optimalValue M γ hM hγ0 hγ1) ∧
    ∀ c : ℝ, 0 ≤ c → (∀ s, V 0 s - bellman M γ (V 0) s ≤ (1 - γ) * c) → ∀ k,
      (∀ s, V k s ≤ optimalValue M γ hM hγ0 hγ1 s + (γ * (1 - lam) / (1 - lam * γ)) ^ k * c) ∧
      dist (V k) (optimalValue M γ hM hγ0 hγ1) ≤
        γ ^ k * (dist (V 0) (optimalValue M γ hM hγ0 hγ1) + c) := by
  have hlg : lam * γ < 1 := by nlinarith
  -- Item 1, from Banach's theorem for `U ↦ (1 - λ) T_π W + λ T_π U`.
  have item1 : ∀ (W : S → ℝ) (π : S → A), ∃! U : S → ℝ,
      ∀ s, U s = (1 - lam) * policyBellman M γ π W s + lam * policyBellman M γ π U s := by
    intro W π
    set F : (S → ℝ) → S → ℝ :=
      fun U s ↦ (1 - lam) * policyBellman M γ π W s + lam * policyBellman M γ π U s with hF
    have hcontr : ContractingWith (lam * γ).toNNReal F := by
      refine ⟨Real.toNNReal_lt_one.2 hlg, LipschitzWith.of_dist_le_mul fun U U' ↦ ?_⟩
      rw [Real.coe_toNNReal _ (mul_nonneg hl0 hγ0),
        dist_pi_le_iff (mul_nonneg (mul_nonneg hl0 hγ0) dist_nonneg)]
      intro s
      have hd : ∀ s', |U s' - U' s'| ≤ dist U U' := fun s' ↦ by
        rw [← Real.dist_eq]
        exact dist_le_pi_dist U U' s'
      have e : F U s - F U' s =
          lam * (policyBellman M γ π U s - policyBellman M γ π U' s) := by
        simp only [hF]
        ring
      rw [Real.dist_eq, e, abs_mul, abs_of_nonneg hl0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_policyBellman_sub_le hM hγ0 π hd s) hl0
    refine ⟨ContractingWith.fixedPoint F hcontr, fun s ↦ ?_, fun U hU ↦ ?_⟩
    · exact (congrFun (ContractingWith.fixedPoint_isFixedPt (f := F) hcontr) s).symm
    · exact ContractingWith.fixedPoint_unique hcontr (funext fun s ↦ (hU s).symm)
  have item2 := mono_run hM hγ0 hγ1 hl0 hl1 hgreedy hstep
  refine ⟨item1, item2, fun c hc0 hc k ↦ ?_⟩
  -- Item 3: the run shifted down by `β ^ k c` starts below its Bellman image.
  set β := γ * (1 - lam) / (1 - lam * γ) with hβdef
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hβ : (1 - lam) * γ + lam * γ * β = β := by
    rw [hβdef]
    field_simp
    ring
  have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg hγ0 (by linarith)) (by linarith)
  have hβγ : β ≤ γ := by
    rw [hβdef, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hγ0 hl0) (by linarith : (0 : ℝ) ≤ 1 - γ)]
  set U : ℕ → S → ℝ := fun k s ↦ V k s + -(β ^ k * c) with hU
  have hgreedyU : ∀ k, policyBellman M γ (σ k) (U k) = bellman M γ (U k) := fun k ↦ by
    simp only [hU, policyBellman_add_const hM, bellman_add_const hM, hgreedy k]
  have hstepU : ∀ k s, U (k + 1) s = (1 - lam) * policyBellman M γ (σ k) (U k) s +
      lam * policyBellman M γ (σ k) (U (k + 1)) s := by
    intro k s
    simp only [hU, policyBellman_add_const hM]
    rw [hstep k s, pow_succ]
    linear_combination (β ^ k * c) * hβ
  have h0U : U 0 ≤ bellman M γ (U 0) := fun s ↦ by
    simp only [hU, bellman_add_const hM, pow_zero, one_mul]
    linarith [hc s]
  have hmono := mono_run hM hγ0 hγ1 hl0 hl1 hgreedyU hstepU h0U k
  -- The value iterates of the shifted start, and their distance to the optimal value.
  have hviU : ∀ n, valueIteration M γ n (U 0) =
      fun s ↦ valueIteration M γ n (V 0) s + γ ^ n * -c := by
    intro n
    induction n with
    | zero => funext s; simp [valueIteration, hU]
    | succ n ih =>
      simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
      rw [ih, bellman_add_const hM]
      funext s
      ring
  have hviV : ∀ n s, |valueIteration M γ n (V 0) s - Vs s| ≤ γ ^ n * dist (V 0) Vs := by
    intro n
    induction n with
    | zero =>
      intro s
      rw [pow_zero, one_mul, ← Real.dist_eq]
      exact dist_le_pi_dist (V 0) Vs s
    | succ n ih =>
      intro s
      have h := abs_bellman_sub_le hM hγ0 ih s
      simp only [valueIteration, Function.iterate_succ_apply'] at h ⊢
      rw [congrFun (bellman_optimalValue hM hγ0 hγ1) s] at h
      calc _ ≤ γ * (γ ^ n * dist (V 0) Vs) := h
        _ = γ ^ (n + 1) * dist (V 0) Vs := by ring
  have hupper : ∀ s, V k s ≤ Vs s + β ^ k * c := fun s ↦ by
    have := hmono.2.2.2 s
    simp only [hU] at this
    linarith
  have hlower : ∀ s, valueIteration M γ k (V 0) s - γ ^ k * c + β ^ k * c ≤ V k s := fun s ↦ by
    have := hmono.1 s
    rw [hviU k] at this
    simp only [hU] at this
    linarith
  have hβk : β ^ k ≤ γ ^ k := pow_le_pow_left₀ hβ0 hβγ k
  have hγk : 0 ≤ γ ^ k := pow_nonneg hγ0 k
  have hd0 : 0 ≤ dist (V 0) Vs := dist_nonneg
  refine ⟨hupper, (dist_pi_le_iff (mul_nonneg hγk (add_nonneg hd0 hc0))).2 fun s ↦ ?_⟩
  rw [Real.dist_eq, abs_le]
  have h1 := abs_le.1 (hviV k s)
  have h2 := hupper s
  have h3 := hlower s
  have h4 : 0 ≤ β ^ k * c := mul_nonneg (pow_nonneg hβ0 k) hc0
  have h5 : β ^ k * c ≤ γ ^ k * c := mul_le_mul_of_nonneg_right hβk hc0
  have h6 : 0 ≤ γ ^ k * dist (V 0) Vs := mul_nonneg hγk hd0
  constructor <;> nlinarith

/-- **λ-policy iteration on a finite discounted process with $0 \le \gamma < 1$ and $0 \le \lambda
\le 1$: optimal policies and the rate $\beta = \gamma (1 - \lambda) / (1 - \lambda \gamma)$ from
some index on.** Let $M$ be a Markov decision process with finitely many states and actions, at
least one action, real rewards $r(s, a)$ and transition probabilities $p(s, a, y)$ that are
nonnegative and sum to $1$ over $y$; let $0 \le \gamma < 1$ and $0 \le \lambda \le 1$. For a map
$\pi$ from states to actions let $T_\pi V(s) = r(s, \pi(s)) + \gamma \sum_y p(s, \pi(s), y) V(y)$
and $T V(s) = \max_a \big( r(s, a) + \gamma \sum_y p(s, a, y) V(y) \big)$, let $V^\pi$ and $V^*$ be
the solutions of $V^\pi = T_\pi V^\pi$ and $V^* = T V^*$, and $\|V\|_\infty = \max_s |V(s)|$ ($0$
when there are no states). Let $V_0, V_1, \dots$ be functions on the states and $\sigma_0, \sigma_1,
\dots$ maps from states to actions with $T_{\sigma_k} V_k = T V_k$ and $V_{k+1} = (1 - \lambda)
T_{\sigma_k} V_k + \lambda T_{\sigma_k} V_{k+1}$ for every $k$, and let $\beta = \gamma (1 -
\lambda) / (1 - \lambda \gamma)$. Then there is $k_0$ such that for every $k \ge k_0$, the policy
$\sigma_k$ is optimal, $V^{\sigma_k} = V^*$, and $\|V_{k+1} - V^*\|_\infty \le \beta \|V_k -
V^*\|_\infty$. In particular, for $\lambda = 1$, $V_{k+1} = V^*$ for every $k \ge k_0$.

Source: for $\lambda < 1$, the rate is Proposition 3 of D. P. Bertsekas and S. Ioffe, *Temporal
differences-based policy iteration and applications in neuro-dynamic programming*, Report
LIDS-P-2349, MIT, 1996 (revised 1997), there in cost form, and the optimality of the policies from
some index on is in its proof; Sections 1 and 2 of the report were read. For $\lambda = 1$, where
$V_{k+1} = V^{\sigma_k}$ and $\beta = 0$, the optimality of $\sigma_k$ from some index on and
$V_{k+1} = V^*$ are Proposition 2.6(e), with (c), of D. P. Bertsekas and J. N. Tsitsiklis,
*Neuro-Dynamic Programming*, Athena Scientific, 1996, p. 41 (not read; unverified): policy iteration
improves its policies and ends with an optimal one. -/
theorem lambdaPolicyIteration_eventually (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (V : ℕ → S → ℝ) (σ : ℕ → S → A)
    (hgreedy : ∀ k, policyBellman M γ (σ k) (V k) = bellman M γ (V k))
    (hstep : ∀ k s, V (k + 1) s =
      (1 - lam) * policyBellman M γ (σ k) (V k) s + lam * policyBellman M γ (σ k) (V (k + 1)) s) :
    ∃ k₀, ∀ k, k₀ ≤ k → policyValue M γ hM hγ0 hγ1 (σ k) = optimalValue M γ hM hγ0 hγ1 ∧
      dist (V (k + 1)) (optimalValue M γ hM hγ0 hγ1) ≤
        γ * (1 - lam) / (1 - lam * γ) * dist (V k) (optimalValue M γ hM hγ0 hγ1) := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  -- A constant `c` for the bound from every start.
  set c := (∑ s, |V 0 s - bellman M γ (V 0) s|) / (1 - γ) with hcdef
  have h1γ : 0 < 1 - γ := by linarith
  have hc0 : 0 ≤ c := div_nonneg (sum_nonneg fun s _ ↦ abs_nonneg _) h1γ.le
  have hc : ∀ s, V 0 s - bellman M γ (V 0) s ≤ (1 - γ) * c := fun s ↦ by
    rw [hcdef, mul_div_cancel₀ _ h1γ.ne']
    exact (le_abs_self _).trans
      (single_le_sum (f := fun s ↦ |V 0 s - bellman M γ (V 0) s|) (fun s _ ↦ abs_nonneg _)
        (mem_univ s))
  have hbound := fun k ↦ ((lambdaPolicyIteration_bounds hM hγ0 hγ1 hl0 hl1 V σ hgreedy hstep).2.2
    c hc0 hc k).2
  obtain ⟨δ, hδ, hnear⟩ := exists_optimal_of_near hM hγ0 hγ1 (S := S) (A := A) (M := M)
  have ht : Tendsto (fun k : ℕ ↦ 2 * γ * (γ ^ k * (dist (V 0) Vs + c))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const
      (dist (V 0) Vs + c)).const_mul (2 * γ)
    simpa using this
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (ht.eventually_lt_const hδ)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hclose : 2 * γ * dist (V k) Vs < δ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hbound k) (by positivity)) (hk₀ k hk)
  have hopt := hnear (V k) (σ k) hclose (hgreedy k)
  exact ⟨(eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 (σ k) hopt).symm,
    dist_step_le hM hγ0 hγ1 hl0 hl1 (σ k) (hstep k) hopt⟩

end Cslib.Algorithms.Lean.MarkovDecision
