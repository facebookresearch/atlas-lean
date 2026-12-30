/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AbstractDynamicProgramming
public import MathlibExt.GameTheory.StochasticValueIteration

/-!
# Approximate dynamic programming for zero-sum stochastic games

In a two-player zero-sum stochastic game with a stopping chance, Shapley's operator (`update`) is
the optimality operator of a monotone contractive model whose controls are the lotteries of the
row player: at a state $s$, a lottery is worth the smallest, over the column moves, of its
expected stage reward plus continuation value. The error bounds of
`AbstractDynamicProgramming` then apply, and the bound for a stationary lottery whose one-stage
guarantee dominates a function on the states (`truncated_ge_of_le_stage` in
`StochasticValueIteration`) turns them into guarantees against an opponent who sees the whole
history (`truncated`).

* `truncated_ge_of_approxStage`: if at every state the row player plays a lottery that is
  optimal within $\delta$ in the stage game of an estimate within $\varepsilon$ of the value
  $v^*$, then against every opponent its expected reward over $k$ stages is at least
  $v^*(s) - (2q\varepsilon + \delta)/(1 - q)$ up to an explicit error of order $q^k$, and its
  limit is at least $v^*(s) - (2q\varepsilon + \delta)/(1 - q)$. Along approximate value
  iteration, the bound over $k$ stages holds with $\varepsilon$ replaced by the distance bound of
  the iterates to $v^*$.

A player who solves the stage games with approximate continuation values is almost as safe as the
value.

## References

* [D. P. Bertsekas, *Abstract Dynamic Programming*, third edition][bertsekas2022abstract]
* [J. Perolat, B. Scherrer, B. Piot and O. Pietquin, *Approximate Dynamic Programming for
  Two-Player Zero-Sum Markov Games*][perolat2015approximate]
* S. D. Patek, *Stochastic Shortest Path Games: Theory and Algorithms*, PhD thesis, Massachusetts
  Institute of Technology, 1997 (not read; unverified)
* L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953),
  1095–1100 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Filter Topology Matrix Convexity
open scoped NNReal
open MathlibExt.GameTheory.StochasticValue MathlibExt.GameTheory.ZeroSumLP

variable {S : Type*} [Fintype S] {m n : S → ℕ}

-- The guarantee of the row lottery `x` at the state `s` in the one-stage game with continuation
-- values `J`: the smallest over the column moves `j` of the expected stage reward plus the
-- expected continuation value.
@[nolint docBlame]
noncomputable def stageGuarantee (g : (s : S) → Fin (m s) → Fin (n s) → ℝ)
    (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ) (s : S) (x : StdSimplex ℝ (Fin (m s)))
    (J : S → ℝ) : ℝ :=
  ⨅ j : Fin (n s), ∑ i, x.weights i * (g s i j + ∑ t, P s i j t * J t)

-- The average of a lottery is at most the largest absolute value.
private theorem avg_le_sum_abs {k : ℕ} (p : StdSimplex ℝ (Fin k)) (a : Fin k → ℝ) :
    ∑ i, p.weights i * a i ≤ ∑ i, |a i| := by
  calc ∑ i, p.weights i * a i ≤ ∑ i, p.weights i * ∑ i', |a i'| :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (single_le_sum (f := fun i' => |a i'|)
            (fun _ _ => abs_nonneg _) (mem_univ i))) (p.weights_nonneg i)
    _ = ∑ i, |a i| := by rw [← sum_mul, p.total_of_fintype, one_mul]

-- The averages of a lottery differ by at most `d` when the entries do.
private theorem abs_avg_sub_le {k : ℕ} (p : StdSimplex ℝ (Fin k)) (a b : Fin k → ℝ) {d : ℝ}
    (h : ∀ i, |a i - b i| ≤ d) : |∑ i, p.weights i * a i - ∑ i, p.weights i * b i| ≤ d := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc |∑ i, p.weights i * (a i - b i)| ≤ ∑ i, |p.weights i * (a i - b i)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p.weights i * d := sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (p.weights_nonneg i)]
        exact mul_le_mul_of_nonneg_left (h i) (p.weights_nonneg i)
    _ = d := by rw [← sum_mul, p.total_of_fintype, one_mul]

-- The smallest entries of two finite families differ by at most `d` when the entries do.
private theorem abs_iInf_sub_le {k : ℕ} (hk : 0 < k) (a b : Fin k → ℝ) {d : ℝ}
    (h : ∀ j, |a j - b j| ≤ d) : |(⨅ j, a j) - ⨅ j, b j| ≤ d := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have one : ∀ a b : Fin k → ℝ, (∀ j, |a j - b j| ≤ d) → (⨅ j, a j) ≤ (⨅ j, b j) + d := by
    intro a b h
    have : (⨅ j, a j) - d ≤ ⨅ j, b j := le_ciInf fun j => by
      have : (⨅ j, a j) ≤ a j := ciInf_le (Set.finite_range a).bddBelow j
      linarith [(abs_le.1 (h j)).2]
    linarith
  have h1 := one a b h
  have h2 := one b a fun j => by rw [abs_sub_comm]; exact h j
  rw [abs_le]
  constructor <;> linarith

-- The one-stage guarantees form a monotone contractive model with unit weights and modulus `q`.
private theorem isContractiveModel_stageGuarantee (hn : ∀ s, 0 < n s)
    (g : (s : S) → Fin (m s) → Fin (n s) → ℝ) (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ)
    {q : ℝ≥0} (hq : q < 1) (hnn : ∀ s i j t, 0 ≤ P s i j t)
    (hP : ∀ s i j, ∑ t, P s i j t ≤ q) :
    IsContractiveModel (stageGuarantee g P) (fun _ => 1) q where
  weight_pos _ := one_pos
  nonneg := q.2
  lt_one := by exact_mod_cast hq
  mono s x J J' h := by
    have : Nonempty (Fin (n s)) := ⟨⟨0, hn s⟩⟩
    refine le_ciInf fun j => (ciInf_le (Set.finite_range _).bddBelow j).trans ?_
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (x.weights_nonneg i)
    exact add_le_add_right (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t)
      (hnn s i j t)) _
  contract s x J J' c h := by
    refine abs_iInf_sub_le (hn s) _ _ fun j => abs_avg_sub_le x _ _ fun i => ?_
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    have hc : 0 ≤ c := (abs_nonneg _).trans ((h s).trans (by rw [mul_one]))
    calc |∑ t, P s i j t * (J t - J' t)| ≤ ∑ t, |P s i j t * (J t - J' t)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, P s i j t * c := sum_le_sum fun t _ => by
          rw [abs_mul, abs_of_nonneg (hnn s i j t)]
          exact mul_le_mul_of_nonneg_left ((h t).trans (by rw [mul_one])) (hnn s i j t)
      _ = (∑ t, P s i j t) * c := by rw [sum_mul]
      _ ≤ q * c := mul_le_mul_of_nonneg_right (hP s i j) hc
      _ = q * c * 1 := by ring
  bddAbove s := by
    have : Nonempty (Fin (n s)) := ⟨⟨0, hn s⟩⟩
    refine ⟨∑ i, |g s i ⟨0, hn s⟩|, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine (ciInf_le (Set.finite_range _).bddBelow ⟨0, hn s⟩).trans ?_
    simpa using avg_le_sum_abs x (fun i => g s i ⟨0, hn s⟩)

-- The best one-stage guarantee is the value of the stage game: the optimality operator of the
-- model is Shapley's update.
private theorem abstractBellman_stageGuarantee (hm : ∀ s, 0 < m s) (hn : ∀ s, 0 < n s)
    (g : (s : S) → Fin (m s) → Fin (n s) → ℝ) (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ)
    (J : S → ℝ) : abstractBellman (stageGuarantee g P) J = update g P J := by
  funext s
  set A := Matrix.of fun i j => g s i j + ∑ t, P s i j t * J t
  have : Nonempty (Fin (n s)) := ⟨⟨0, hn s⟩⟩
  have : Nonempty (StdSimplex ℝ (Fin (m s))) := ⟨StdSimplex.single ⟨0, hm s⟩⟩
  have hvec : ∀ (x : StdSimplex ℝ (Fin (m s))) (j : Fin (n s)),
      (x.weights ᵥ* A) j = ∑ i, x.weights i * (g s i j + ∑ t, P s i j t * J t) := fun x j => by
    simp [A, vecMul, dotProduct]
  have hle : ∀ x : StdSimplex ℝ (Fin (m s)), stageGuarantee g P s x J ≤ update g P J s := by
    intro x
    have h := rowObjective_le_value (hm s) (hn s) (isRowLPFeasible_splitLift A x
      (t := stageGuarantee g P s x J) fun j => by
        rw [hvec]; exact ciInf_le (Set.finite_range _).bddBelow j)
    rwa [splitObjective_dotProduct_splitLift] at h
  refine le_antisymm (ciSup_le hle) ?_
  obtain ⟨a, -, ha, -, ea, -⟩ := exists_isRowLPOptimal_isColLPOptimal (hm s) (hn s) A
  obtain ⟨x, -, hx⟩ := ha.1.exists_stdSimplex
  rw [ea] at hx
  refine le_trans ?_ (le_ciSup ⟨update g P J s, by rintro _ ⟨x, rfl⟩; exact hle x⟩ x)
  exact le_ciInf fun j => by rw [← hvec]; exact hx j

/-- **Solving the stage games with approximate continuation values.** Consider a two-player
zero-sum stochastic game with finitely many states $s$, at each state $m_s \ge 1$ moves $i$ for
the row player and $n_s \ge 1$ moves $j$ for the column player, a real reward $g(s, i, j)$ paid to
the row player, and nonnegative probabilities $P(s, i, j, t)$ of moving to the state $t$ with
$\sum_t P(s, i, j, t) \le q$, where $0 \le q < 1$; the missing mass stops play. For a real
function $v$ on the states, $(Tv)(s)$ is the value of the matrix game with entries
$g(s, i, j) + \sum_t P(s, i, j, t)\,v(t)$, and $v^*$ is the fixed point of $T$. A stationary
lottery $x$ of the row player plays the move $i$ with probability $x_s(i)$ at the state $s$; it is
optimal within $\delta$ in the stage games of $v$ when
$\sum_i x_s(i)\bigl(g(s, i, j) + \sum_t P(s, i, j, t)\,v(t)\bigr) \ge (Tv)(s) - \delta$ for every
state $s$ and every column move $j$. The expected reward of $x$ over $k$ stages is taken from a
given history and state, against a column player whose lotteries may depend on the whole history,
and $\lVert v \rVert_\infty = \max_s |v(s)|$.
1. Let $v$ be a real function on the states and $\varepsilon$, $\delta$ reals with
   $|v(t) - v^*(t)| \le \varepsilon$ in every state $t$, let $x$ be optimal within $\delta$ in the
   stage games of $v$, and let $c = (2q\varepsilon + \delta)/(1 - q)$. Against every such column
   player, from every history and every state $s$, the expected reward of $x$ over $k$ stages is
   at least $v^*(s) - c - q^k(\lVert v^* \rVert_\infty + c)$, and it converges as $k$ grows to a
   limit of at least $v^*(s) - c$.
2. Let $v_0, v_1, \dots$ be real functions on the states and $\varepsilon$, $\delta$, $e_0$ reals
   with $|v_0(t) - v^*(t)| \le e_0$ and $|v_{k+1}(t) - (Tv_k)(t)| \le \varepsilon$ for every $k$
   and every state $t$, let each $x^k$ be optimal within $\delta$ in the stage games of $v_k$, and
   let $c_k = \bigl(2q(q^k e_0 + (1 - q^k)\varepsilon/(1 - q)) + \delta\bigr)/(1 - q)$. Against
   every such column player, from every history and every state $s$, the expected reward of
   $x^k$ over $K$ stages is at least $v^*(s) - c_k - q^K(\lVert v^* \rVert_\infty + c_k)$.

Source: derived here, except that for $\varepsilon = \delta = 0$ the limit in item 1 is the
guarantee of an optimal stationary strategy in L. S. Shapley,
[*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953), Theorems 1–2,
pp. 1096–1097 (not read; unverified). The one-stage guarantees form a monotone contractive model
whose controls are the lotteries of one player, as in [D. P. Bertsekas, *Abstract Dynamic
Programming*, third edition (Section 1.2, Example 1.2.4, pp. 13–15)][bertsekas2022abstract]
(read: Example 1.2.4), there with costs and with the roles of the players exchanged; the proof
applies to this model the one-step bound of the same book (proof of Proposition 2.3.2, p. 69).
Background: [J. Perolat, B. Scherrer, B. Piot and O. Pietquin, *Approximate Dynamic Programming
for Two-Player Zero-Sum Markov Games* (Sections 2 and 3, Theorem 1 and
Remark 7)][perolat2015approximate] (read: Sections 1 to 3), which bound approximate value and policy
iteration for these games by the value of the row strategy against its best stationary reply; and
S. D. Patek, *Stochastic Shortest Path Games: Theory and Algorithms*, PhD thesis, Massachusetts
Institute of Technology, 1997 (not read; unverified), to which that paper credits the analysis of
policy iteration for these games in the maximum norm. -/
theorem truncated_ge_of_approxStage (hm : ∀ s, 0 < m s) (hn : ∀ s, 0 < n s)
    (g : (s : S) → Fin (m s) → Fin (n s) → ℝ) (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ)
    {q : ℝ≥0} (hq : q < 1) (hnn : ∀ s i j t, 0 ≤ P s i j t)
    (hP : ∀ s i j, ∑ t, P s i j t ≤ q) {vstar : S → ℝ} (hstar : update g P vstar = vstar) :
    (∀ (v : S → ℝ) (x : (s : S) → StdSimplex ℝ (Fin (m s))) (ε δ : ℝ),
      (∀ t, |v t - vstar t| ≤ ε) →
      (∀ s j, update g P v s - δ ≤ ∑ i, (x s).weights i * (g s i j + ∑ t, P s i j t * v t)) →
      (∀ Y k h s, vstar s - (2 * q * ε + δ) / (1 - q) -
        (q : ℝ) ^ k * (‖vstar‖ + (2 * q * ε + δ) / (1 - q)) ≤
          truncated g P (fun _ => x) Y k h s) ∧
      ∀ Y h s, ∃ r, Tendsto (fun k => truncated g P (fun _ => x) Y k h s) atTop (𝓝 r) ∧
        vstar s - (2 * q * ε + δ) / (1 - q) ≤ r) ∧
    ∀ (v : ℕ → S → ℝ) (x : ℕ → (s : S) → StdSimplex ℝ (Fin (m s))) (ε δ e₀ : ℝ),
      (∀ t, |v 0 t - vstar t| ≤ e₀) → (∀ k t, |v (k + 1) t - update g P (v k) t| ≤ ε) →
      (∀ k s j, update g P (v k) s - δ ≤
        ∑ i, (x k s).weights i * (g s i j + ∑ t, P s i j t * v k t)) →
      ∀ k Y K h s,
        vstar s - (2 * q * (q ^ k * e₀ + (1 - q ^ k) * ε / (1 - q)) + δ) / (1 - q) -
          (q : ℝ) ^ K * (‖vstar‖ + (2 * q * (q ^ k * e₀ + (1 - q ^ k) * ε / (1 - q)) + δ) /
            (1 - q)) ≤ truncated g P (fun _ => x k) Y K h s := by
  have : ∀ s, Nonempty (StdSimplex ℝ (Fin (m s))) := fun s => ⟨StdSimplex.single ⟨0, hm s⟩⟩
  have hH := isContractiveModel_stageGuarantee hn g P hq hnn hP
  have hT := abstractBellman_stageGuarantee hm hn g P
  have hstar' : abstractBellman (stageGuarantee g P) vstar = vstar := by rw [hT, hstar]
  have hq1 : (q : ℝ) < 1 := by exact_mod_cast hq
  have h1q : 0 < 1 - (q : ℝ) := by linarith
  -- the guarantee for one estimate `v`, through the value `J_x` of the stationary lottery `x`
  have one : ∀ (v : S → ℝ) (x : (s : S) → StdSimplex ℝ (Fin (m s))) (ε δ : ℝ),
      (∀ t, |v t - vstar t| ≤ ε) →
      (∀ s j, update g P v s - δ ≤ ∑ i, (x s).weights i * (g s i j + ∑ t, P s i j t * v t)) →
      ∃ Jx : S → ℝ, (∀ s, vstar s - (2 * q * ε + δ) / (1 - q) ≤ Jx s) ∧
        (∀ s, Jx s ≤ vstar s) ∧
        ∀ s j, Jx s ≤ ∑ i, (x s).weights i * (g s i j + ∑ t, P s i j t * Jx t) := by
    intro v x ε δ hv hx
    obtain ⟨Jx, hJx, -⟩ := (abstractDP_greedy_le hH).2.1 x
    have hg : ∀ t, abstractBellman (stageGuarantee g P) v t - δ * 1 ≤
        abstractPolicyBellman (stageGuarantee g P) x v t := fun t => by
      have : Nonempty (Fin (n t)) := ⟨⟨0, hn t⟩⟩
      rw [hT, mul_one]
      exact le_ciInf fun j => hx t j
    have hb := (abstractDP_greedy_le hH).2.2.2 x vstar Jx v ε δ hstar' hJx
      (fun t => by rw [mul_one]; exact hv t) hg
    refine ⟨Jx, fun s => by linarith [hb s], fun s => (abstractDP_greedy_le hH).2.2.1 x vstar Jx
      hstar' hJx s, fun s j => ?_⟩
    have := congrFun hJx s
    simp only [abstractPolicyBellman, stageGuarantee] at this
    rw [← this]
    exact ciInf_le (Set.finite_range _).bddBelow j
  -- from `J_x` to the guarantee over `k` stages
  have two : ∀ (x : (s : S) → StdSimplex ℝ (Fin (m s))) (c : ℝ) (Jx : S → ℝ),
      (∀ s, vstar s - c ≤ Jx s) → (∀ s, Jx s ≤ vstar s) →
      (∀ s j, Jx s ≤ ∑ i, (x s).weights i * (g s i j + ∑ t, P s i j t * Jx t)) →
      ∀ Y k h s, vstar s - c - (q : ℝ) ^ k * (‖vstar‖ + c) ≤
        truncated g P (fun _ => x) Y k h s := by
    intro x c Jx hlo hhi hJ Y k h s
    have hc : 0 ≤ c := by linarith [hlo s, hhi s]
    have hnorm : ‖Jx‖ ≤ ‖vstar‖ + c := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => ?_
      have h1 := hlo t
      have h2 := hhi t
      have h3 : |vstar t| ≤ ‖vstar‖ := norm_le_pi_norm vstar t
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(abs_le.1 h3).1, (abs_le.1 h3).2]
    have h := truncated_ge_of_le_stage g P hnn hP Jx x hJ Y k h s
    have hpow : 0 ≤ (q : ℝ) ^ k := pow_nonneg q.2 k
    nlinarith [hlo s, mul_le_mul_of_nonneg_left hnorm hpow]
  have item1 : ∀ (v : S → ℝ) (x : (s : S) → StdSimplex ℝ (Fin (m s))) (ε δ : ℝ),
      (∀ t, |v t - vstar t| ≤ ε) →
      (∀ s j, update g P v s - δ ≤ ∑ i, (x s).weights i * (g s i j + ∑ t, P s i j t * v t)) →
      ∀ Y k h s, vstar s - (2 * q * ε + δ) / (1 - q) -
        (q : ℝ) ^ k * (‖vstar‖ + (2 * q * ε + δ) / (1 - q)) ≤
          truncated g P (fun _ => x) Y k h s := fun v x ε δ hv hx => by
    obtain ⟨Jx, hlo, hhi, hJ⟩ := one v x ε δ hv hx
    exact two x _ Jx hlo hhi hJ
  refine ⟨fun v x ε δ hv hx => ⟨item1 v x ε δ hv hx, fun Y h s => ?_⟩,
    fun v x ε δ e₀ h0 hstep hx k => ?_⟩
  · obtain ⟨Jx, hlo, -, hJ⟩ := one v x ε δ hv hx
    obtain ⟨r, hr⟩ := truncated_converges g P hq hnn hP (fun _ => x) Y h s
    refine ⟨r, hr, (hlo s).trans ?_⟩
    have hz : Tendsto (fun k : ℕ => (q : ℝ) ^ k * ‖Jx‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q.2 hq1).mul_const ‖Jx‖
    simpa using le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := Jx s)).sub hz) hr
      (Eventually.of_forall fun k => truncated_ge_of_le_stage g P hnn hP Jx x hJ Y k h s)
  · have hd := ((abstractDP_iteration_le hH).1 v vstar ε e₀ hstar'
      (fun k t => by rw [hT, mul_one]; exact hstep k t) (fun t => by rw [mul_one]; exact h0 t)).1
    exact item1 (v k) (x k) _ δ (fun t => by simpa using hd k t) (hx k)

end Cslib.Algorithms.Lean.MarkovDecision
