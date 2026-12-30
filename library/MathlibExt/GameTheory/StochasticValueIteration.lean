/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.StochasticValue

open Convexity Matrix Finset Filter
open scoped Topology NNReal
open ZeroSumLP

private theorem value_mono {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A B : Matrix (Fin m) (Fin n) ℝ} (h : ∀ i j, A i j ≤ B i j) :
    matrixGameValue A ≤ matrixGameValue B := by
  obtain ⟨x, _, hx, _, hxv, _⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
  obtain ⟨p, _, hp⟩ := hx.1.exists_stdSimplex
  have hrow (j) : matrixGameValue A ≤ (p.weights ᵥ* B) j := by
    rw [← hxv]; apply (hp j).trans
    simpa only [Matrix.vecMul, dotProduct] using
      (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i j) (p.weights_nonneg i))
  simpa only [splitObjective_dotProduct_splitLift] using
    rowObjective_le_value hm hn (isRowLPFeasible_splitLift B p hrow)

-- The value of a matrix game moves by at most `d` when every entry moves by at most `d`.
theorem abs_matrixGameValue_sub_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A B : Matrix (Fin m) (Fin n) ℝ) (d : ℝ) (h : ∀ i j, |A i j - B i j| ≤ d) :
    |matrixGameValue A - matrixGameValue B| ≤ d := by
  have calc' (C D : Matrix (Fin m) (Fin n) ℝ) (hc : ∀ i j, C i j ≤ D i j + d) :
      matrixGameValue C ≤ matrixGameValue D + d := by
    rw [← matrixGameValue_add_const hm hn D d]; exact value_mono hm hn hc
  have hab := calc' A B fun i j => by linarith [(abs_le.mp (h i j)).2]
  have hba := calc' B A fun i j => by linarith [(abs_le.mp (h i j)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {S : Type*} [Fintype S] {m n : S → ℕ}

/-- **One-stage update in a stochastic game.** In a finite-state zero-sum game with $m_s$ row moves
and $n_s$ column moves at state $s$, let $g(s,i,j)$ be the immediate reward to the row player. Let
$P(s,i,j,t)$ be the probability of moving to state $t$; any missing mass means stopping.
Given terminal values $v$, the update at $s$ is the mixed matrix-game value with entries
$g(s,i,j)+\sum_t P(s,i,j,t)v(t)$.

Source: L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095),
PNAS 39 (1953), “Existence of a Solution,” definition of $T$ before Theorem 1, pp. 1096–1097. -/
noncomputable def update (g : (s : S) → Fin (m s) → Fin (n s) → ℝ)
    (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  matrixGameValue (Matrix.of fun i j => g s i j + ∑ t, P s i j t * v t)

/-- **Geometric convergence of stochastic game value iteration.** Suppose every state in a
finite two-player zero-sum game has nonempty finite action sets, real stage rewards and
nonnegative transition probabilities. Suppose every state and action pair has total
continuation probability at most $q$, with $0\le q<1$. There is exactly one vector $v$ equal
to its Shapley update (the value of playing one stage and then receiving the continuation
value). Starting from any terminal vector $w$, the iterates converge to $v$ in the maximum
norm. Their error after $k$ updates is bounded by $q^k\|w-v\|_\infty$.

Source: L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095),
PNAS 39 (1953), “Existence of a Solution,” (2)–(3) and Theorem 1, pp. 1096–1097, for the
value recursion and its unique limit; the explicit iterate estimate is proved here. -/
theorem exists_unique_value (hm : ∀ s, 0 < m s) (hn : ∀ s, 0 < n s)
    (g : (s : S) → Fin (m s) → Fin (n s) → ℝ) (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ)
    {q : ℝ≥0} (hq : q < 1) (hnn : ∀ s i j t, 0 ≤ P s i j t)
    (hP : ∀ s i j, ∑ t, P s i j t ≤ q) :
    ∃! v : S → ℝ, update g P v = v ∧ ∀ w : S → ℝ,
      Tendsto (fun k : ℕ => (update g P)^[k] w) atTop (𝓝 v) ∧
      ∀ k : ℕ, dist ((update g P)^[k] w) v ≤ (q : ℝ)^k * dist w v := by
  have con : ContractingWith q (update g P) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    apply (dist_pi_le_iff (mul_nonneg q.2 dist_nonneg)).2
    intro s; rw [Real.dist_eq]; apply abs_matrixGameValue_sub_le (hm s) (hn s); intro i j
    change |(g s i j + ∑ t, P s i j t * v t) - (g s i j + ∑ t, P s i j t * w t)| ≤ _
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    calc _ ≤ ∑ t, |P s i j t * (v t - w t)| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ t, P s i j t * dist v w := by
           apply sum_le_sum; intro t _; rw [abs_mul, abs_of_nonneg (hnn ..)]
           exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v w t) (hnn ..)
         _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hP ..) dist_nonneg
  let v := ContractingWith.fixedPoint _ con
  have fixed : Function.IsFixedPt (update g P) v := con.fixedPoint_isFixedPt
  refine ⟨v, ⟨fixed, fun w => ⟨con.tendsto_iterate_fixedPoint w, fun k => ?_⟩⟩,
    fun z hz => con.fixedPoint_unique hz.1⟩
  have bd := (con.2.iterate k).dist_le_mul w v
  rw [(fixed.iterate k).eq] at bd
  simpa only [NNReal.coe_pow] using bd

/-- **Public play history.** In a game with states $s$ and action counts $m_s,n_s$, this list
records the preceding states and the two actions played at each, most recent first. The current
state is supplied separately to each player's strategy.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.2, Definitions 6.2.1–6.2.4, pp. 160–161; the list convention
is used here. -/
abbrev History {S : Type*} (m n : S → ℕ) := List ((s : S) × (Fin (m s) × Fin (n s)))

/-- **Truncated expected reward under behavioral play.** Two players observe the current state
and past states and moves; independently they sample from their respective action lotteries
$X,Y$. A move pair $(i,j)$ at $s$ pays the row player $g(s,i,j)$ and continues to $t$ with
probability $P(s,i,j,t)$. Missing mass stops play. Starting at a given history and state, this
recursion sums expected rewards for at most $k$ more stages with zero terminal payment.

Source: L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095),
PNAS 39 (1953), pp. 1095–1097, finite truncations in the proof of Theorems 1–2; the public
history recursion is defined here. -/
noncomputable def truncated (g : (s : S) → Fin (m s) → Fin (n s) → ℝ)
    (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ)
    (X : History m n → (s : S) → StdSimplex ℝ (Fin (m s)))
    (Y : History m n → (s : S) → StdSimplex ℝ (Fin (n s))) : ℕ → History m n → S → ℝ
  | 0, _, _ => 0
  | k + 1, h, s => ∑ i, (X h s).weights i * ∑ j, (Y h s).weights j *
      (g s i j + ∑ t, P s i j t * truncated g P X Y k (⟨s, i, j⟩ :: h) t)

private theorem avg_mono {k : ℕ} (p : StdSimplex ℝ (Fin k)) {a b : Fin k → ℝ}
    (h : ∀ i, a i ≤ b i) : ∑ i, p.weights i * a i ≤ ∑ i, p.weights i * b i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.weights_nonneg i)

private theorem avg_const {k : ℕ} (p : StdSimplex ℝ (Fin k)) (c : ℝ) :
    ∑ i, p.weights i * c = c := by rw [← sum_mul, p.total_of_fintype, one_mul]

private theorem avg_shift {k : ℕ} (p : StdSimplex ℝ (Fin k)) (a : Fin k → ℝ) (c : ℝ) :
    ∑ i, p.weights i * (a i + c) = (∑ i, p.weights i * a i) + c := by
  simp only [mul_add, sum_add_distrib, avg_const]

private theorem avg_swap {k l : ℕ} (p : StdSimplex ℝ (Fin k)) (u : StdSimplex ℝ (Fin l))
    (a : Fin k → Fin l → ℝ) : (∑ i, p.weights i * ∑ j, u.weights j * a i j) =
      ∑ j, u.weights j * ∑ i, p.weights i * a i j := by
  simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
  exact sum_congr rfl fun i _ => mul_left_comm ..

-- A stationary row lottery whose one-stage guarantee against the continuation values `v` is at
-- least `v` in every state keeps at least `v(s) - q^k ‖v‖` over `k` more stages, against every
-- column player who sees the whole history.
theorem truncated_ge_of_le_stage (g : (s : S) → Fin (m s) → Fin (n s) → ℝ)
    (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ) {q : ℝ≥0} (hnn : ∀ s i j t, 0 ≤ P s i j t)
    (hP : ∀ s i j, ∑ t, P s i j t ≤ q) (v : S → ℝ) (x : (s : S) → StdSimplex ℝ (Fin (m s)))
    (hx : ∀ s j, v s ≤ ∑ i, (x s).weights i * (g s i j + ∑ t, P s i j t * v t)) :
    ∀ Y k h s, v s - (q : ℝ)^k * ‖v‖ ≤ truncated g P (fun _ => x) Y k h s := by
  intro Y k; induction k with
  | zero => intro h s; simp only [pow_zero, one_mul, truncated];
            linarith [(abs_le.mp (show |v s| ≤ ‖v‖ from norm_le_pi_norm v s)).2]
  | succ k ih =>
    intro h s
    let d := (q : ℝ)^k * ‖v‖
    have hd : 0 ≤ d := mul_nonneg (pow_nonneg q.2 _) (norm_nonneg _)
    have lo i j : (g s i j + ∑ t, P s i j t * v t) + -((q : ℝ)*d) ≤ g s i j + ∑ t, P s i j t *
        truncated g P (fun _ => x) Y k (⟨s,i,j⟩::h) t := by
      have e := sum_le_sum (s := univ) (fun t _ =>
        mul_le_mul_of_nonneg_left (ih (⟨s,i,j⟩::h) t) (hnn s i j t))
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at e
      have b := mul_le_mul_of_nonneg_right (hP s i j) hd
      dsimp [d] at b ⊢; linarith
    have base : v s ≤ ∑ i, (x s).weights i * ∑ j, (Y h s).weights j *
        (g s i j + ∑ t, P s i j t * v t) := by
      calc v s = ∑ j, (Y h s).weights j * v s := (avg_const ..).symm
           _ ≤ ∑ j, (Y h s).weights j * ∑ i, (x s).weights i *
               (g s i j + ∑ t, P s i j t * v t) := avg_mono _ (hx s)
           _ = _ := (avg_swap (x s) (Y h s) (fun i j => g s i j + ∑ t, P s i j t * v t)).symm
    have step := avg_mono (x s) (fun i => avg_mono (Y h s) (lo i))
    simp only [avg_shift] at step
    change _ ≤ ∑ i, _
    rw [pow_succ]; dsimp [d] at step; linarith

/-- **Stationary security under a positive stopping chance.** Consider a finite zero-sum game
with real stage rewards $g$, at least one move per player and state, and nonnegative transition
masses whose sum for each state and move pair is at most $q<1$. There are state-dependent
lotteries for both players and a fixed value vector $v$ for the Shapley update. For every past
history and state $s$, against any opponent who can condition on all previous states and moves,
the row lottery guarantees at least $v(s)-q^k\|v\|_\infty$ in expected reward over $k$ more
stages. The column lottery guarantees at most $v(s)+q^k\|v\|_\infty$ on the same horizon.
Thus either guarantee can be made arbitrarily close to the value without changing strategy.

Source: L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095),
PNAS 39 (1953), Theorem 2 and its finite-horizon argument, p. 1097; the uniform bounds with
terminal error $q^k\|v\|_\infty$ are proved here. -/
theorem stationary_security (hm : ∀ s, 0 < m s) (hn : ∀ s, 0 < n s)
    (g : (s : S) → Fin (m s) → Fin (n s) → ℝ) (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ)
    {q : ℝ≥0} (hq : q < 1) (hnn : ∀ s i j t, 0 ≤ P s i j t)
    (hP : ∀ s i j, ∑ t, P s i j t ≤ q) :
    ∃ (v : S → ℝ) (x : (s : S) → StdSimplex ℝ (Fin (m s)))
      (y : (s : S) → StdSimplex ℝ (Fin (n s))), update g P v = v ∧
      (∀ Y k h s, v s - (q : ℝ)^k * ‖v‖ ≤ truncated g P (fun _ => x) Y k h s) ∧
      ∀ X k h s, truncated g P X (fun _ => y) k h s ≤ v s + (q : ℝ)^k * ‖v‖ := by
  classical
  obtain ⟨v, ⟨fixv, _⟩, _⟩ := exists_unique_value hm hn g P hq hnn hP
  let A (s : S) := Matrix.of fun i j => g s i j + ∑ t, P s i j t * v t
  have cert s : ∃ (x : StdSimplex ℝ (Fin (m s))) (y : StdSimplex ℝ (Fin (n s))),
      (∀ j, v s ≤ ∑ i, x.weights i * A s i j) ∧ ∀ i, (∑ j, y.weights j * A s i j) ≤ v s := by
    obtain ⟨a,b,ha,hb,ea,eb⟩ := exists_isRowLPOptimal_isColLPOptimal (hm s) (hn s) (A s)
    obtain ⟨x,_,hx⟩ := ha.1.exists_stdSimplex
    obtain ⟨y,_,hy⟩ := hb.1.exists_stdSimplex
    have e : matrixGameValue (A s) = v s := congrFun fixv s
    rw [ea,e] at hx; rw [eb,e] at hy
    refine ⟨x,y,fun j => ?_,fun i => ?_⟩
    · simpa only [vecMul, dotProduct] using hx j
    · simpa only [mulVec, dotProduct, mul_comm] using hy i
  choose x y hx hy using cert
  refine ⟨v,x,y,fixv,truncated_ge_of_le_stage g P hnn hP v x hx,?_⟩
  · intro X k; induction k with
    | zero => intro h s; simp only [pow_zero, one_mul, truncated];
              linarith [(abs_le.mp (show |v s| ≤ ‖v‖ from norm_le_pi_norm v s)).1]
    | succ k ih =>
      intro h s
      let d := (q : ℝ)^k * ‖v‖
      have hd : 0 ≤ d := mul_nonneg (pow_nonneg q.2 _) (norm_nonneg _)
      have hi i j : g s i j + (∑ t, P s i j t * truncated g P X (fun _ => y) k
          (⟨s,i,j⟩::h) t) ≤ A s i j + (q : ℝ)*d := by
        have e := sum_le_sum (s := univ) (fun t _ =>
          mul_le_mul_of_nonneg_left (ih (⟨s,i,j⟩::h) t) (hnn s i j t))
        simp only [mul_add, sum_add_distrib, ← sum_mul] at e
        have b := mul_le_mul_of_nonneg_right (hP s i j) hd
        change _ ≤ (g s i j + ∑ t, P s i j t * v t) + _
        dsimp [d] at b ⊢; linarith
      have base : (∑ i, (X h s).weights i * ∑ j, (y s).weights j * A s i j) ≤ v s := by
        calc _ ≤ ∑ i, (X h s).weights i * v s := avg_mono _ (hy s)
             _ = _ := avg_const ..
      have step := avg_mono (X h s) (fun i => avg_mono (y s) (hi i))
      simp only [avg_shift] at step
      change (∑ i, _) ≤ _
      rw [pow_succ]; dsimp [d] at step; linarith

private theorem avg_dist {k : ℕ} (p : StdSimplex ℝ (Fin k)) (a b : Fin k → ℝ) {C : ℝ}
    (hc : ∀ i, |a i - b i| ≤ C) : |(∑ i, p.weights i * a i) - (∑ i, p.weights i * b i)| ≤ C := by
  rw [← sum_sub_distrib]; simp_rw [← mul_sub]
  calc _ ≤ ∑ i, |p.weights i * (a i - b i)| := abs_sum_le_sum_abs ..
       _ ≤ ∑ i, p.weights i * C := by
         simp only [abs_mul, abs_of_nonneg (p.weights_nonneg _)]; exact avg_mono p hc
       _ = _ := avg_const ..

-- Under behavioral play, the truncated expected rewards converge as the horizon grows.
theorem truncated_converges (g : (s : S) → Fin (m s) → Fin (n s) → ℝ)
    (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ) {q : ℝ≥0} (hq : q < 1)
    (hnn : ∀ s i j t, 0 ≤ P s i j t) (hP : ∀ s i j, ∑ t, P s i j t ≤ q)
    (X : History m n → (s : S) → StdSimplex ℝ (Fin (m s)))
    (Y : History m n → (s : S) → StdSimplex ℝ (Fin (n s))) (h : History m n) (s : S) :
    ∃ r, Tendsto (fun k => truncated g P X Y k h s) atTop (𝓝 r) := by
  let f := truncated g P X Y
  have delta k (h : History m n) (s : S) : |f (k+1) h s - f k h s| ≤ ‖g‖ * (q:ℝ)^k := by
    induction k generalizing h s with
    | zero =>
      have gbd i j : |g s i j - 0| ≤ ‖g‖ := by
        simpa using (norm_le_pi_norm (g s i) j).trans
          ((norm_le_pi_norm (g s) i).trans (norm_le_pi_norm g s))
      have a := avg_dist (X h s) _ _ (fun i => avg_dist (Y h s) _ _ (gbd i))
      simpa [f, truncated, avg_const] using a
    | succ k ih =>
      let d := ‖g‖ * (q:ℝ)^k
      have step (i j) : |(g s i j + ∑ t, P s i j t * f (k+1) (⟨s,i,j⟩::h) t) -
          (g s i j + ∑ t, P s i j t * f k (⟨s,i,j⟩::h) t)| ≤ d * (q:ℝ) := by
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]; simp_rw [← mul_sub]
        calc _ ≤ ∑ t, |P s i j t * (f (k+1) (⟨s,i,j⟩::h) t - f k (⟨s,i,j⟩::h) t)| :=
               abs_sum_le_sum_abs ..
             _ ≤ ∑ t, P s i j t * d := by
               apply sum_le_sum; intro t _; rw [abs_mul, abs_of_nonneg (hnn ..)]
               exact mul_le_mul_of_nonneg_left (ih _ _) (hnn ..)
             _ ≤ _ := by rw [← sum_mul, mul_comm d]; gcongr; exact hP ..
      have a := avg_dist (X h s) _ _ (fun i => avg_dist (Y h s) _ _ (step i))
      simpa only [f, truncated, d, pow_succ, mul_assoc] using a
  apply cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q ‖g‖ (by exact_mod_cast hq) _)
  intro k; rw [dist_comm, Real.dist_eq]; exact delta k h s

/-- **Stationary saddle for total expected reward.** In a finite two-player zero-sum game,
assume each state gives both players nonempty finite move sets and the probability of stopping
after any move pair is at least $1-q>0$. The transition masses are nonnegative and the real
reward is paid to the row player. There is a fixed continuation value $v$ and one stationary
lottery (depending only on the current state) for each player. Against any history-dependent
opponent, from every history ending at $s$, expected rewards truncated after $k$ stages
converge as $k$ grows. The row lottery guarantees a limit at least $v(s)$ and the column
lottery a limit at most $v(s)$; playing both therefore gives exactly $v(s)$.

Source: L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095),
PNAS 39 (1953), Theorems 1–2, pp. 1096–1097. -/
theorem stationary_saddle (hm : ∀ s, 0 < m s) (hn : ∀ s, 0 < n s)
    (g : (s : S) → Fin (m s) → Fin (n s) → ℝ) (P : (s : S) → Fin (m s) → Fin (n s) → S → ℝ)
    {q : ℝ≥0} (hq : q < 1) (hnn : ∀ s i j t, 0 ≤ P s i j t)
    (hP : ∀ s i j, ∑ t, P s i j t ≤ q) :
    ∃ (v : S → ℝ) (x : (s : S) → StdSimplex ℝ (Fin (m s)))
      (y : (s : S) → StdSimplex ℝ (Fin (n s))), update g P v = v ∧
      (∀ Y h s, ∃ r, Tendsto (fun k => truncated g P (fun _ => x) Y k h s) atTop (𝓝 r) ∧
        v s ≤ r) ∧ ∀ X h s, ∃ r, Tendsto (fun k => truncated g P X (fun _ => y) k h s)
          atTop (𝓝 r) ∧ r ≤ v s := by
  obtain ⟨v,x,y,hv,hx,hy⟩ := stationary_security hm hn g P hq hnn hP
  have hz : Tendsto (fun k : ℕ => (q : ℝ)^k * ‖v‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q.2 (by exact_mod_cast hq)).mul_const ‖v‖
  refine ⟨v,x,y,hv,?_,?_⟩
  · intro Y h s; obtain ⟨r,hr⟩ := truncated_converges g P hq hnn hP (fun _ => x) Y h s
    refine ⟨r,hr,?_⟩
    simpa using le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := v s)).sub hz) hr
      (Eventually.of_forall (fun k => hx Y k h s))
  · intro X h s; obtain ⟨r,hr⟩ := truncated_converges g P hq hnn hP X (fun _ => y) h s
    refine ⟨r,hr,?_⟩
    simpa using le_of_tendsto_of_tendsto hr ((tendsto_const_nhds (x := v s)).add hz)
      (Eventually.of_forall (fun k => hy X k h s))

end MathlibExt.GameTheory.StochasticValue
