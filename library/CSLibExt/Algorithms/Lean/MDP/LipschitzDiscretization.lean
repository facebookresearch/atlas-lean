/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Group

/-!
# Lipschitz processes and discretization

For a finite discounted Markov decision process with a nonempty finite set of actions and a discount
`0 ≤ γ < 1`, let `d` be a real function on pairs of states, for example a pseudometric. If the
rewards are `L_r`-Lipschitz in the state with `L_r ≥ 0` and the transitions move the expectation of
every `1`-Lipschitz function by at most `L_p d(s, s')`, with `γ L_p < 1`, then the Bellman operator
sends `K`-Lipschitz functions with `K ≥ 0` to `(L_r + γ L_p K)`-Lipschitz functions, and the optimal
value is `L_r / (1 - γ L_p)`-Lipschitz (`lipschitz_optimalValue`).

A map `φ : S → S`, for example a projection onto a grid, gives the discretized iteration
`W ↦ (T W) ∘ φ`. It has exactly one fixed point `W`, at distance at most
`‖V* - V* ∘ φ‖ / (1 - γ)` from the optimal value; greedy policies for `W` lose at most
`2 γ ‖V* - V* ∘ φ‖ / (1 - γ) ^ 2`; with the Lipschitz bound and `d(s, φ s) ≤ h`, the error is at
most `h L_r / ((1 - γ)(1 - γ L_p))`. For an idempotent `φ`, `W` is the optimal value of the
process on the image of `φ` with transitions summed over the fibres, lifted by `φ`
(`discretization`).

## Implementation notes

The Lipschitz constant is propagated along value iteration from `0` (`tendsto_valueIteration`).
The discretized operator is `bellman_contracting` followed by composition with `φ`, and the greedy
bound is `dist_optimalValue_policyValue_le_of_greedy`.

## References

* K. Hinderer, *Lipschitz Continuity of Value Functions in Markovian Decision Processes*,
  Mathematical Methods of Operations Research 62(1), 3–22, 2005 (not read; unverified).
* C.-S. Chow and J. N. Tsitsiklis, *An Optimal One-Way Multigrid Algorithm for Discrete-Time
  Stochastic Control*, IEEE Transactions on Automatic Control 36(8), 898–914, 1991, Theorem 3.1, p.
  901 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Lipschitz value functions -/

omit [Fintype A] [Nonempty A] in
-- Under the hypothesis on the transitions, the expectations of a `K`-Lipschitz function with
-- `K ≥ 0` move by at most `K L_p d(s, s')`.
private theorem abs_sum_prob_sub_mul_le (hM : M.Stochastic) {d : S → S → ℝ} {Lp : ℝ}
    (hp : ∀ s s' a (f : S → ℝ), (∀ y z, |f y - f z| ≤ d y z) →
      |∑ y, (M.prob s a y - M.prob s' a y) * f y| ≤ Lp * d s s')
    {V : S → ℝ} {K : ℝ} (hK : 0 ≤ K) (hV : ∀ y z, |V y - V z| ≤ K * d y z) (s s' : S)
    (a : A) : |∑ y, (M.prob s a y - M.prob s' a y) * V y| ≤ K * Lp * d s s' := by
  rcases hK.eq_or_lt with rfl | hK
  · have hc : ∀ y, V y = V s := fun y => by
      have := hV y s
      rw [zero_mul] at this
      exact eq_of_sub_eq_zero (abs_nonpos_iff.1 this)
    have : ∑ y, (M.prob s a y - M.prob s' a y) * V y = 0 := by
      simp_rw [hc, ← Finset.sum_mul, Finset.sum_sub_distrib, hM.2]
      ring
    rw [this, abs_zero]
    simp
  · have h := hp s s' a (fun y => V y / K) fun y z => by
      rw [div_sub_div_same, abs_div, abs_of_pos hK, div_le_iff₀ hK]
      linarith [hV y z]
    have e : ∑ y, (M.prob s a y - M.prob s' a y) * V y =
        K * ∑ y, (M.prob s a y - M.prob s' a y) * (V y / K) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun y _ => by field_simp
    rw [e, abs_mul, abs_of_pos hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hK.le

-- The Bellman update of a `K`-Lipschitz function with `K ≥ 0` is `(L_r + γ L_p K)`-Lipschitz.
private theorem abs_bellman_apply_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {d : S → S → ℝ}
    {Lr Lp : ℝ} (hr : ∀ s s' a, |M.reward s a - M.reward s' a| ≤ Lr * d s s')
    (hp : ∀ s s' a (f : S → ℝ), (∀ y z, |f y - f z| ≤ d y z) →
      |∑ y, (M.prob s a y - M.prob s' a y) * f y| ≤ Lp * d s s')
    {V : S → ℝ} {K : ℝ} (hK : 0 ≤ K) (hV : ∀ y z, |V y - V z| ≤ K * d y z) (s s' : S) :
    |bellman M γ V s - bellman M γ V s'| ≤ (Lr + γ * Lp * K) * d s s' := by
  set c := (Lr + γ * Lp * K) * d s s'
  have hq : ∀ a, |qValue M γ V s a - qValue M γ V s' a| ≤ c := fun a => by
    have e : qValue M γ V s a - qValue M γ V s' a = (M.reward s a - M.reward s' a) +
        γ * ∑ y, (M.prob s a y - M.prob s' a y) * V y := by
      simp only [qValue, mul_sub_right_distrib, Finset.sum_sub_distrib]
      ring
    have h2 := abs_sum_prob_sub_mul_le hM hp hK hV s s' a
    rw [e]
    calc |M.reward s a - M.reward s' a + γ * ∑ y, (M.prob s a y - M.prob s' a y) * V y|
        ≤ |M.reward s a - M.reward s' a| + γ * |∑ y, (M.prob s a y - M.prob s' a y) * V y| := by
          rw [← abs_of_nonneg hγ0, ← abs_mul, abs_of_nonneg hγ0]
          exact abs_add_le _ _
      _ ≤ Lr * d s s' + γ * (K * Lp * d s s') :=
          add_le_add (hr s s' a) (mul_le_mul_of_nonneg_left h2 hγ0)
      _ = c := by ring
  have h1 : bellman M γ V s ≤ bellman M γ V s' + c :=
    Finset.sup'_le _ _ fun a _ => by
      have := (abs_sub_le_iff.1 (hq a)).1
      have := Finset.le_sup' (qValue M γ V s') (mem_univ a)
      simp only [bellman]
      linarith
  have h2 : bellman M γ V s' ≤ bellman M γ V s + c :=
    Finset.sup'_le _ _ fun a _ => by
      have := (abs_sub_le_iff.1 (hq a)).2
      have := Finset.le_sup' (qValue M γ V s) (mem_univ a)
      simp only [bellman]
      linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Lipschitz optimal values.** Let $S$ and $\mathcal A$ be finite
sets of states and actions, $\mathcal A$ nonempty, with real rewards $r(s, a)$ and transition
probabilities $P(y \mid s, a)$, let $0 \le \gamma < 1$, and let $T$ be the Bellman optimality
operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)\bigr)$, with optimal value
$V^*$, the solution of $V^* = T V^*$.
Let $d$ be a real function on pairs of states, for example a pseudometric, and call a
function $f$ on the states $K$-Lipschitz when $|f(y) - f(z)| \le K d(y, z)$ for all states $y, z$.
Let $L_r \ge 0$ and $L_p$ be real numbers with $\gamma L_p < 1$ such that, for all states $s, s'$
and actions $a$, $|r(s, a) - r(s', a)| \le L_r d(s, s')$ and
$\bigl|\sum_y (P(y \mid s, a) - P(y \mid s', a)) f(y)\bigr| \le L_p d(s, s')$ for every
$1$-Lipschitz $f$. Then:

1. if $V$ is $K$-Lipschitz with $K \ge 0$, then $TV$ is $(L_r + \gamma L_p K)$-Lipschitz;
2. the optimal value $V^*$ is $L_r / (1 - \gamma L_p)$-Lipschitz.

Source: for a metric $d$ on the states, item 2 is known: K. Hinderer, *Lipschitz Continuity of Value
Functions in Markovian Decision Processes*, Mathematical Methods of Operations Research 62(1), 3–22,
2005 (not read; unverified), gives the Lipschitz constant $L_r / (1 - \gamma L_p)$ of the optimal
value of a discounted Markovian decision process on a metric space, for transitions that are
Lipschitz in the Kantorovich distance with $\gamma L_p < 1$. Derived here: the statements for a real
function $d$ on pairs of states that need not be a metric, with their proofs. -/
theorem lipschitz_optimalValue (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {d : S → S → ℝ} {Lr Lp : ℝ} (hr : ∀ s s' a, |M.reward s a - M.reward s' a| ≤ Lr * d s s')
    (hp : ∀ s s' a (f : S → ℝ), (∀ y z, |f y - f z| ≤ d y z) →
      |∑ y, (M.prob s a y - M.prob s' a y) * f y| ≤ Lp * d s s')
    (hLr : 0 ≤ Lr) (hLp : γ * Lp < 1) :
    (∀ (V : S → ℝ) (K : ℝ), 0 ≤ K → (∀ y z, |V y - V z| ≤ K * d y z) →
      ∀ s s', |bellman M γ V s - bellman M γ V s'| ≤ (Lr + γ * Lp * K) * d s s') ∧
    ∀ s s', |optimalValue M γ hM hγ0 hγ1 s - optimalValue M γ hM hγ0 hγ1 s'| ≤
      Lr / (1 - γ * Lp) * d s s' := by
  refine ⟨fun V K hK hV s s' => abs_bellman_apply_sub_le hM hγ0 hr hp hK hV s s', fun s s' => ?_⟩
  set L := Lr / (1 - γ * Lp)
  have h1 : 0 < 1 - γ * Lp := by linarith
  have hL : 0 ≤ L := div_nonneg hLr h1.le
  have hfix : Lr + γ * Lp * L = L := by
    simp only [L]
    field_simp
    ring
  have hd : ∀ y z, 0 ≤ L * d y z := fun y z => by
    obtain ⟨a⟩ := ‹Nonempty A›
    have := (abs_nonneg _).trans (hr y z a)
    rw [show L * d y z = Lr * d y z / (1 - γ * Lp) by simp only [L]; ring]
    exact div_nonneg this h1.le
  have hiter : ∀ n y z, |valueIteration M γ n 0 y - valueIteration M γ n 0 z| ≤ L * d y z := by
    intro n
    induction n with
    | zero => intro y z; simpa [valueIteration] using hd y z
    | succ n ih =>
      intro y z
      have := abs_bellman_apply_sub_le hM hγ0 hr hp hL ih y z
      rw [hfix] at this
      simpa [valueIteration, Function.iterate_succ_apply'] using this
  have ht := tendsto_pi_nhds.1 (tendsto_valueIteration hM hγ0 hγ1 0)
  exact le_of_tendsto' (((ht s).sub (ht s')).abs) fun n => hiter n s s'

/-! ### Discretization -/

-- Composing with `φ` after the Bellman operator gives a `γ`-contraction.
private theorem contractingWith_comp_bellman (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (φ : S → S) : ContractingWith γ.toNNReal (fun W => bellman M γ W ∘ φ) := by
  have h := bellman_contracting hM hγ0 hγ1
  refine ⟨h.1, LipschitzWith.of_dist_le_mul fun U V => ?_⟩
  refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
  exact (dist_le_pi_dist _ _ (φ s)).trans (h.2.dist_le_mul U V)

/-- **Process on the image of a map of the states.** Let a Markov decision process have a finite set
of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and real transition
weights $P(y \mid s, a)$, and let $\varphi : S \to S$. The process on the image of $\varphi$ has the
states $g \in \varphi(S)$, the rewards $r(g, a)$ and the transition weights $\bar P(g' \mid g, a) =
\sum_{y \in S : \varphi(y) = g'} P(y \mid g, a)$ for $g, g' \in \varphi(S)$ and every action $a$.

Source: introduced here. -/
noncomputable def imageMDP [DecidableEq S] (M : MDP S A ℝ) (φ : S → S) :
    MDP (Set.range φ) A ℝ where
  reward g a := M.reward g a
  prob g a g' := ∑ y with φ y = g', M.prob g a y

omit [Fintype A] [Nonempty A] in
-- Summing over the image of `φ` and then over its fibres is summing over the states.
private theorem sum_imageMDP_prob_mul [DecidableEq S] (φ : S → S) (g : Set.range φ) (a : A)
    (f : S → ℝ) : ∑ g' : Set.range φ, (imageMDP M φ).prob g a g' * f g' =
      ∑ y, M.prob g a y * f (φ y) := by
  set ψ : S → Set.range φ := fun y => ⟨φ y, Set.mem_range_self y⟩
  rw [← Finset.sum_fiberwise univ ψ]
  refine sum_congr rfl fun g' _ => ?_
  simp only [imageMDP, Finset.sum_mul]
  refine sum_congr (by ext y; simp [ψ, Subtype.ext_iff]) fun y hy => ?_
  have : φ y = g' := by simpa [ψ, Subtype.ext_iff] using hy
  rw [this]

omit [Fintype A] [Nonempty A] in
/-- **The process on the image of a map of the states is stochastic.** Let a Markov decision process
have a finite set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and
transition probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$ over $y$, and let
$\varphi : S \to S$. Then the transition weights $\bar P(g' \mid g, a) = \sum_{y \in S : \varphi(y)
= g'} P(y \mid g, a)$, for states $g, g'$ of the image $\varphi(S)$ and actions $a$, are nonnegative
and sum to $1$ over $g' \in \varphi(S)$.

Source: derived here. -/
theorem imageMDP_stochastic [DecidableEq S] (hM : M.Stochastic) (φ : S → S) :
    (imageMDP M φ).Stochastic := by
  refine ⟨fun g a g' => sum_nonneg fun y _ => hM.1 _ _ _, fun g a => ?_⟩
  have := sum_imageMDP_prob_mul (M := M) φ g a fun _ => 1
  simp only [mul_one] at this
  rw [this, hM.2]

/-- **Discretization.** Let $S$ and $\mathcal A$ be finite
sets of states and actions, $\mathcal A$ nonempty, with real rewards $r(s, a)$ and transition
probabilities $P(y \mid s, a)$, let $0 \le \gamma < 1$, and let $T$ be the Bellman optimality
operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)\bigr)$, with optimal value
$V^*$, the solution of $V^* = T V^*$.
Value functions carry the sup norm $\|V\| = \max_s |V(s)|$, and a deterministic stationary policy
$\pi$ is greedy for $W$ when $\pi(s)$ maximizes $r(s, a) + \gamma \sum_y P(y \mid s, a) W(y)$ in
every state $s$; $V^\pi$ is its value. Let $\varphi : S \to S$ be any map. Then:

1. exactly one value function $W$ satisfies $W(s) = (TW)(\varphi(s))$ for every state $s$;
2. $\|V^* - W\| \le \|V^* - V^* \circ \varphi\| / (1 - \gamma)$;
3. every policy $\pi$ greedy for $W$ has
   $\|V^* - V^\pi\| \le 2 \gamma \|V^* - V^* \circ \varphi\| / (1 - \gamma)^2$;
4. let $d$ be a real function on pairs of states, and let $L_r \ge 0$ and $L_p$ be real numbers
   with $\gamma L_p < 1$ such that, for all states $s, s'$ and actions $a$,
   $|r(s, a) - r(s', a)| \le L_r d(s, s')$ and
   $\bigl|\sum_y (P(y \mid s, a) - P(y \mid s', a)) f(y)\bigr| \le L_p d(s, s')$ for every
   function $f$ with $|f(y) - f(z)| \le d(y, z)$ for all $y, z$; if $d(s, \varphi(s)) \le h$
   for every state $s$, then for every state $s$ and every policy $\pi$ greedy for $W$,
   $|V^*(s) - W(s)| \le h L_r / ((1 - \gamma)(1 - \gamma L_p))$ and
   $|V^*(s) - V^\pi(s)| \le 2 \gamma h L_r / ((1 - \gamma)^2 (1 - \gamma L_p))$;
5. if $\varphi(\varphi(s)) = \varphi(s)$ for every state $s$, then $W(s) = \bar V(\varphi(s))$ for
   every state $s$, where $\bar V$ is the optimal value of the process whose states are the
   values of $\varphi$, with rewards $r(g, a)$ and transition probabilities
   $\bar P(g' \mid g, a) = \sum_{y : \varphi(y) = g'} P(y \mid g, a)$.

Source: derived here. For a metric $d$, the Lipschitz constant $L_r / (1 - \gamma L_p)$ of the
optimal value that enters item 4 is known from K. Hinderer, *Lipschitz Continuity of Value Functions
in Markovian Decision Processes*, Mathematical Methods of Operations Research 62(1), 3–22, 2005 (not
read; unverified). A different discretization scheme, with sampled and normalized transition
densities and constants that are not given, has an error bound in C.-S. Chow and J. N. Tsitsiklis,
*An Optimal One-Way Multigrid Algorithm for Discrete-Time Stochastic Control*, IEEE Transactions on
Automatic Control 36(8), 898–914, 1991, Theorem 3.1, p. 901 (not read; unverified). -/
theorem discretization [DecidableEq S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (φ : S → S) :
    ∃ W : S → ℝ, bellman M γ W ∘ φ = W ∧ (∀ W', bellman M γ W' ∘ φ = W' → W' = W) ∧
      dist (optimalValue M γ hM hγ0 hγ1) W ≤
        dist (optimalValue M γ hM hγ0 hγ1) (optimalValue M γ hM hγ0 hγ1 ∘ φ) / (1 - γ) ∧
      (∀ π : S → A, policyBellman M γ π W = bellman M γ W →
        dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
          2 * γ * dist (optimalValue M γ hM hγ0 hγ1) (optimalValue M γ hM hγ0 hγ1 ∘ φ) /
            (1 - γ) ^ 2) ∧
      (∀ (d : S → S → ℝ) (Lr Lp h : ℝ),
        (∀ s s' a, |M.reward s a - M.reward s' a| ≤ Lr * d s s') →
        (∀ s s' a (f : S → ℝ), (∀ y z, |f y - f z| ≤ d y z) →
          |∑ y, (M.prob s a y - M.prob s' a y) * f y| ≤ Lp * d s s') →
        0 ≤ Lr → γ * Lp < 1 → (∀ s, d s (φ s) ≤ h) →
        (∀ s, |optimalValue M γ hM hγ0 hγ1 s - W s| ≤ h * Lr / ((1 - γ) * (1 - γ * Lp))) ∧
        ∀ π : S → A, policyBellman M γ π W = bellman M γ W → ∀ s,
          |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s| ≤
            2 * γ * h * Lr / ((1 - γ) ^ 2 * (1 - γ * Lp))) ∧
      ((∀ s, φ (φ s) = φ s) → ∀ s, W s = optimalValue (imageMDP M φ) γ
        (imageMDP_stochastic hM φ) hγ0 hγ1 ⟨φ s, Set.mem_range_self s⟩) := by
  have hC := contractingWith_comp_bellman hM hγ0 hγ1 φ
  set W := ContractingWith.fixedPoint _ hC
  have hW : bellman M γ W ∘ φ = W := ContractingWith.fixedPoint_isFixedPt hC
  set V := optimalValue M γ hM hγ0 hγ1
  have hT : bellman M γ V = V := bellman_optimalValue hM hγ0 hγ1
  have h1γ : 0 < 1 - γ := by linarith
  -- `‖V* - W‖ ≤ ‖V* - V* ∘ φ‖ + γ ‖V* - W‖`
  have hmain : dist V W ≤ dist V (V ∘ φ) / (1 - γ) := by
    rw [le_div_iff₀ h1γ]
    have hc := hC.dist_le_mul V W
    rw [Real.coe_toNNReal γ hγ0] at hc
    have : dist (V ∘ φ) W ≤ γ * dist V W := by
      have e : dist (V ∘ φ) W = dist ((fun W => bellman M γ W ∘ φ) V)
          ((fun W => bellman M γ W ∘ φ) W) := by simp only [hT, hW]
      rw [e]
      exact hc
    nlinarith [dist_triangle V (V ∘ φ) W]
  -- greedy policies
  have hgreedy : ∀ π : S → A, policyBellman M γ π W = bellman M γ W →
      dist V (policyValue M γ hM hγ0 hγ1 π) ≤ 2 * γ / (1 - γ) * dist V W := fun π hπ => by
    rcases isEmpty_or_nonempty S with hS | hS
    · rw [Subsingleton.elim V (policyValue M γ hM hγ0 hγ1 π), dist_self]
      exact mul_nonneg (div_nonneg (by linarith) h1γ.le) dist_nonneg
    · exact dist_optimalValue_policyValue_le_of_greedy hM hγ0 hγ1 W π hπ
  have hk : 0 ≤ 2 * γ / (1 - γ) := div_nonneg (by linarith) h1γ.le
  refine ⟨W, hW, fun W' hW' => ContractingWith.fixedPoint_unique hC hW', hmain,
    fun π hπ => ?_, fun d Lr Lp h hr hp hLr hLp hφ => ?_, fun hφ s => ?_⟩
  · calc dist V (policyValue M γ hM hγ0 hγ1 π) ≤ 2 * γ / (1 - γ) * dist V W := hgreedy π hπ
      _ ≤ 2 * γ / (1 - γ) * (dist V (V ∘ φ) / (1 - γ)) := mul_le_mul_of_nonneg_left hmain hk
      _ = 2 * γ * dist V (V ∘ φ) / (1 - γ) ^ 2 := by field_simp
  · -- the Lipschitz bound on `V*` bounds `‖V* - V* ∘ φ‖`
    have h1 : 0 < 1 - γ * Lp := by linarith
    have hlip := (lipschitz_optimalValue hM hγ0 hγ1 hr hp hLr hLp).2
    have hB : ∀ s₀ : S, 0 ≤ h * Lr / (1 - γ * Lp) := fun s₀ => by
      obtain ⟨a⟩ := ‹Nonempty A›
      have := (abs_nonneg _).trans (hr s₀ (φ s₀) a)
      have : Lr * d s₀ (φ s₀) ≤ Lr * h := mul_le_mul_of_nonneg_left (hφ s₀) hLr
      exact div_nonneg (by nlinarith) h1.le
    have hVφ : ∀ s₀ : S, dist V (V ∘ φ) ≤ h * Lr / (1 - γ * Lp) := fun s₀ =>
      (dist_pi_le_iff (hB s₀)).2 fun s => by
        rw [Real.dist_eq]
        calc |V s - V (φ s)| ≤ Lr / (1 - γ * Lp) * d s (φ s) := hlip s (φ s)
          _ ≤ Lr / (1 - γ * Lp) * h :=
              mul_le_mul_of_nonneg_left (hφ s) (div_nonneg hLr h1.le)
          _ = h * Lr / (1 - γ * Lp) := by ring
    have hVW : ∀ s₀ : S, dist V W ≤ h * Lr / ((1 - γ) * (1 - γ * Lp)) := fun s₀ => by
      calc dist V W ≤ dist V (V ∘ φ) / (1 - γ) := hmain
        _ ≤ h * Lr / (1 - γ * Lp) / (1 - γ) := div_le_div_of_nonneg_right (hVφ s₀) h1γ.le
        _ = h * Lr / ((1 - γ) * (1 - γ * Lp)) := by field_simp
    refine ⟨fun s => ?_, fun π hπ s => ?_⟩
    · rw [← Real.dist_eq]
      exact (dist_le_pi_dist V W s).trans (hVW s)
    · rw [← Real.dist_eq]
      refine (dist_le_pi_dist V _ s).trans ((hgreedy π hπ).trans ?_)
      calc 2 * γ / (1 - γ) * dist V W ≤ 2 * γ / (1 - γ) * (h * Lr / ((1 - γ) * (1 - γ * Lp))) :=
            mul_le_mul_of_nonneg_left (hVW s) hk
        _ = 2 * γ * h * Lr / ((1 - γ) ^ 2 * (1 - γ * Lp)) := by field_simp
  · -- for an idempotent `φ`, `W` restricted to the image solves the image's Bellman equation
    have hWφ : ∀ x, W (φ x) = W x := fun x => by
      have h1 := congrFun hW (φ x)
      have h2 := congrFun hW x
      simp only [Function.comp_apply, hφ] at h1 h2
      rw [← h1, h2]
    have hU : (fun g : Set.range φ => W g) = optimalValue (imageMDP M φ) γ
        (imageMDP_stochastic hM φ) hγ0 hγ1 := by
      refine eq_optimalValue_of_bellman_eq _ hγ0 hγ1 (funext fun g => ?_)
      obtain ⟨_, t, rfl⟩ := g
      have hq : ∀ a, qValue (imageMDP M φ) γ (fun g : Set.range φ => W g)
          ⟨φ t, Set.mem_range_self t⟩ a = qValue M γ W (φ t) a := fun a => by
        simp only [qValue, sum_imageMDP_prob_mul, hWφ]
        rfl
      have h3 := congrFun hW (φ t)
      simp only [Function.comp_apply, hφ] at h3
      simp only [bellman, hq]
      exact h3
    rw [← hWφ s]
    exact congrFun hU ⟨φ s, Set.mem_range_self s⟩

end Cslib.Algorithms.Lean.MarkovDecision
