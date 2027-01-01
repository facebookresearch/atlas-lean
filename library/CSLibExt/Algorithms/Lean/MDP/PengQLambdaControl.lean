/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference

/-!
# Peng's Q(λ): fixed behavior and a behavior that follows the greedy policy

Consider a finite Markov decision process with nonempty state and action sets, stochastic
transitions, `0 ≤ γ < 1` and `0 ≤ λ ≤ 1`. For `λ < 1`, Peng's Q(λ) averages, with weights `(1 - λ)
λ^{n-1}`, the `n`-step returns of a behavior policy `μ`, each closed by `γ^n max_b Q(x_n, b)`, with
no correction for the difference between `μ` and the greedy policy. Its expected update sends an
action-value function `Q` to the solution `U` of `U(x, a) = r(x, a) + γ ∑_y P(y | x, a) (λ ∑_b μ(b |
y) U(y, b) + (1 - λ) max_b Q(y, b))`; this module treats these expected updates. The relation with
the `λ`-average of `n`-step returns, for `λ < 1`, is not formalized; for `λ = 1` the equation
evaluates the behavior `μ`, which is the limit of these averages as `λ → 1` (not formalized).

For a fixed behavior the updates converge to the best action value among the mixtures
`λ μ + (1 - λ) π`, which need not be the optimal action value. When the behavior moves towards the
greedy policy by a fixed fraction at each update, the values converge to the optimal action value
geometrically, for every `λ ∈ [0, 1]` and from any start.
-/

@[expose] public section

open Finset Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **Target of Peng's Q(λ).** For a Markov decision process with finitely many states, a finite
nonempty set of actions, rewards $r$ and transition weights $P$, real numbers $\gamma$ and
$\lambda$, a stochastic policy $\mu$ and action-value functions $Q$ and $U$, $$T_\mu(Q, U)(x, a) =
r(x, a) + \gamma \sum_y P(y \mid x, a) \Big(\lambda \sum_b \mu(b \mid y)\, U(y, b) + (1 - \lambda)
\max_b Q(y, b)\Big).$$ The expected update of Peng's Q(λ) with the behavior $\mu$ maps $Q$ to the
solution $U$ of $U = T_\mu(Q, U)$, which exists and is unique for stochastic transitions,
$0 \le \gamma < 1$ and $0 \le \lambda \le 1$.

Source: the target of Peng's Q(λ) of J. Peng and R. J. Williams, *Incremental Multi-Step
Q-Learning*, Machine Learning 22 (1996) (not read; unverified), here for the expected update. -/
noncomputable def pengTarget (M : MDP S A ℝ) (γ lam : ℝ) (μ : StochasticPolicy S A)
    (Q U : S → A → ℝ) : S → A → ℝ := fun x a =>
  M.reward x a + γ * ∑ y, M.prob x a y *
    (lam * ∑ b, μ.prob y b * U y b + (1 - lam) * univ.sup' univ_nonempty (Q y))


/-! ### Averages and maxima -/

section Basic

-- The largest action value at a state.
private noncomputable def mx (Q : S → A → ℝ) (y : S) : ℝ := univ.sup' univ_nonempty (Q y)

omit [Fintype S] [DecidableEq S] in
private theorem le_mx (Q : S → A → ℝ) (y : S) (b : A) : Q y b ≤ mx Q y :=
  le_sup' (Q y) (mem_univ b)

omit [Fintype S] [DecidableEq S] in
private theorem mx_le {Q : S → A → ℝ} {y : S} {m : ℝ} (h : ∀ b, Q y b ≤ m) : mx Q y ≤ m :=
  sup'_le _ _ fun b _ => h b

omit [Fintype S] [DecidableEq S] in
private theorem exists_mx (Q : S → A → ℝ) (y : S) : ∃ b, Q y b = mx Q y := by
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty (Q y)
  exact ⟨b, hb.symm⟩

omit [Fintype S] [DecidableEq S] in
-- `max Q - max Q' ≤ m` when `Q - Q' ≤ m` at every action.
private theorem mx_sub_le {Q Q' : S → A → ℝ} {y : S} {m : ℝ} (h : ∀ b, Q y b - Q' y b ≤ m) :
    mx Q y - mx Q' y ≤ m := by
  obtain ⟨b, hb⟩ := exists_mx Q y
  have := le_mx Q' y b
  have := h b
  linarith

omit [Fintype S] [DecidableEq S] in
-- The largest action value is monotone.
private theorem mx_mono {Q Q' : S → A → ℝ} (h : Q ≤ Q') (y : S) : mx Q y ≤ mx Q' y :=
  mx_le fun b => (h y b).trans (le_mx Q' y b)

omit [Fintype S] [DecidableEq S] in
-- Shifting by a constant shifts the largest value.
private theorem mx_sub_const (Q : S → A → ℝ) (c : ℝ) (y : S) :
    mx (fun x a => Q x a - c) y = mx Q y - c := by
  apply le_antisymm
  · exact mx_le fun b => by have := le_mx Q y b; linarith
  · obtain ⟨b, hb⟩ := exists_mx Q y
    have := le_mx (fun x a => Q x a - c) y b
    linarith

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- A `μ`-average is at most a bound of the values.
private theorem avg_le (μ : StochasticPolicy S A) {U : S → A → ℝ} {y : S} {m : ℝ}
    (h : ∀ b, U y b ≤ m) : ∑ b, μ.prob y b * U y b ≤ m := by
  calc ∑ b, μ.prob y b * U y b ≤ ∑ b, μ.prob y b * m :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (μ.prob_nonneg y b)
    _ = m := by rw [← sum_mul, μ.sum_prob y, one_mul]

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- A `μ`-average is at least a lower bound of the values.
private theorem le_avg (μ : StochasticPolicy S A) {U : S → A → ℝ} {y : S} {m : ℝ}
    (h : ∀ b, m ≤ U y b) : m ≤ ∑ b, μ.prob y b * U y b := by
  calc m = ∑ b, μ.prob y b * m := by rw [← sum_mul, μ.sum_prob y, one_mul]
    _ ≤ ∑ b, μ.prob y b * U y b :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (μ.prob_nonneg y b)

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The `μ`-average of a constant shift.
private theorem avg_sub_const (μ : StochasticPolicy S A) (U : S → A → ℝ) (c : ℝ) (y : S) :
    ∑ b, μ.prob y b * (U y b - c) = ∑ b, μ.prob y b * U y b - c := by
  rw [show (fun b => μ.prob y b * (U y b - c)) = fun b => μ.prob y b * U y b - μ.prob y b * c
    from funext fun b => by ring, sum_sub_distrib, ← sum_mul, μ.sum_prob y, one_mul]

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The `μ`-average of a difference.
private theorem avg_sub (μ : StochasticPolicy S A) (U U' : S → A → ℝ) (y : S) :
    ∑ b, μ.prob y b * (U y b - U' y b) = ∑ b, μ.prob y b * U y b - ∑ b, μ.prob y b * U' y b := by
  rw [← sum_sub_distrib]; exact sum_congr rfl fun b _ => by ring

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- `P`-averages are monotone.
private theorem pavg_mono {M : MDP S A ℝ} (hM : M.Stochastic) {x : S} {a : A} {f g : S → ℝ}
    (h : ∀ y, f y ≤ g y) :
    ∑ y, M.prob x a y * f y ≤ ∑ y, M.prob x a y * g y :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hM.1 x a y)

end Basic

/-! ### A maximum principle and a fixed point -/

section Principle

variable {M : MDP S A ℝ}

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- Maximum principle: if `D(x, a) ≤ κ ∑_y P(y | x, a) F(y) + e`, where `F(y)` is at most every
-- upper bound of `D(y, ·)`, and `0 ≤ κ < 1`, then `D ≤ e / (1 - κ)`.
private theorem le_of_principle [Finite A] (hM : M.Stochastic) {κ e : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    {D : S → A → ℝ} {F : S → ℝ} (hF : ∀ y m, (∀ b, D y b ≤ m) → F y ≤ m)
    (hD : ∀ x a, D x a ≤ κ * ∑ y, M.prob x a y * F y + e) : ∀ x a, D x a ≤ e / (1 - κ) := by
  intro x a
  have : Nonempty (S × A) := ⟨(x, a)⟩
  obtain ⟨p, hp⟩ := Finite.exists_max (fun q : S × A => D q.1 q.2)
  have hFp : ∀ y, F y ≤ D p.1 p.2 := fun y => hF y _ fun b => hp (y, b)
  have hPF : ∑ y, M.prob p.1 p.2 y * F y ≤ D p.1 p.2 := by
    calc ∑ y, M.prob p.1 p.2 y * F y ≤ ∑ y, M.prob p.1 p.2 y * D p.1 p.2 :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hFp y) (hM.1 _ _ y)
      _ = D p.1 p.2 := by rw [← sum_mul, hM.2, one_mul]
  have h1 := hD p.1 p.2
  have h2 : D p.1 p.2 ≤ e / (1 - κ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hPF hκ0]
  exact (hp (x, a)).trans h2

omit [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] in
-- A map on action-value functions that contracts the largest deviation by `κ < 1` has a fixed
-- point.
private theorem exists_fixedPoint [Finite S] [Finite A] {g : (S → A → ℝ) → S → A → ℝ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hg : ∀ U U' (d : ℝ), (∀ x a, |U x a - U' x a| ≤ d) → ∀ x a, |g U x a - g U' x a| ≤ κ * d) :
    ∃ U, g U = U := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  have hlip : LipschitzWith κ.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun U U' => ?_
    have hd : ∀ x a, |U x a - U' x a| ≤ dist U U' := fun x a => by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist (U x) (U' x) a).trans (dist_le_pi_dist U U' x)
    have := hg U U' _ hd
    rw [Real.coe_toNNReal κ hκ0]
    have h0 : 0 ≤ κ * dist U U' := mul_nonneg hκ0 dist_nonneg
    refine (dist_pi_le_iff h0).2 fun x => (dist_pi_le_iff h0).2 fun a => ?_
    rw [Real.dist_eq]
    exact this x a
  have hc : ContractingWith κ.toNNReal g := ⟨Real.toNNReal_lt_one.2 hκ1, hlip⟩
  exact ⟨ContractingWith.fixedPoint g hc, ContractingWith.fixedPoint_isFixedPt hc⟩

end Principle

/-! ### Peng's target -/

section Target

variable {M : MDP S A ℝ} {γ lam : ℝ}

omit [DecidableEq S] in
-- The difference of two targets.
private theorem target_sub (μ : StochasticPolicy S A) (Q Q' U U' : S → A → ℝ) (x : S) (a : A) :
    pengTarget M γ lam μ Q U x a - pengTarget M γ lam μ Q' U' x a =
      γ * ∑ y, M.prob x a y * (lam * ∑ b, μ.prob y b * (U y b - U' y b) +
        (1 - lam) * (mx Q y - mx Q' y)) := by
  simp only [pengTarget]
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [avg_sub]
  unfold mx
  ring

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)

omit [DecidableEq S] in
include hM hγ0 hγ1 hl0 hl1 in
-- One side of the contraction of `N_μ`.
private theorem sub_le_of_target {μ : StochasticPolicy S A} {Q Q' U U' : S → A → ℝ} {d : ℝ}
    (hQ : ∀ x a, Q x a - Q' x a ≤ d) (hU : pengTarget M γ lam μ Q U = U)
    (hU' : pengTarget M γ lam μ Q' U' = U') :
    ∀ x a, U x a - U' x a ≤ γ * (1 - lam) / (1 - γ * lam) * d := by
  have hγl : γ * lam < 1 := by nlinarith
  have hκ0 : 0 ≤ γ * lam := mul_nonneg hγ0 hl0
  have key := le_of_principle hM hκ0 hγl (D := fun x a => U x a - U' x a)
    (F := fun y => ∑ b, μ.prob y b * (U y b - U' y b)) (e := γ * (1 - lam) * d)
    (fun y m hm => avg_le μ (U := fun y b => U y b - U' y b) hm) (fun x a => by
      have e := target_sub (M := M) (γ := γ) (lam := lam) μ Q Q' U U' x a
      rw [hU, hU'] at e
      rw [e]
      have hP : ∑ y, M.prob x a y * (mx Q y - mx Q' y) ≤ d := by
        calc ∑ y, M.prob x a y * (mx Q y - mx Q' y) ≤ ∑ y, M.prob x a y * d :=
              pavg_mono hM fun y => mx_sub_le fun b => hQ y b
          _ = d := by rw [← sum_mul, hM.2, one_mul]
      have e2 : γ * ∑ y, M.prob x a y * (lam * ∑ b, μ.prob y b * (U y b - U' y b) +
          (1 - lam) * (mx Q y - mx Q' y)) = γ * lam * ∑ y, M.prob x a y *
            ∑ b, μ.prob y b * (U y b - U' y b) +
          γ * (1 - lam) * ∑ y, M.prob x a y * (mx Q y - mx Q' y) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> exact sum_congr rfl fun y _ => by ring_nf
      rw [e2]
      have h1l : 0 ≤ γ * (1 - lam) := mul_nonneg hγ0 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hP h1l])
  intro x a
  have := key x a
  rw [div_mul_eq_mul_div]
  exact this

omit [DecidableEq S] in
include hM hγ0 hγ1 hl0 hl1 in
-- `N_μ Q` exists.
private theorem exists_target (μ : StochasticPolicy S A) (Q : S → A → ℝ) :
    ∃ U, pengTarget M γ lam μ Q U = U := by
  refine exists_fixedPoint (mul_nonneg hγ0 hl0) (by nlinarith) fun U U' d hd x a => ?_
  rw [target_sub]
  simp only [sub_self, mul_zero, add_zero]
  have hb : ∀ y, |∑ b, μ.prob y b * (U y b - U' y b)| ≤ d := fun y => by
    rw [abs_le]
    exact ⟨le_avg μ (U := fun y b => U y b - U' y b) fun b => (abs_le.1 (hd y b)).1,
      avg_le μ (U := fun y b => U y b - U' y b) fun b => (abs_le.1 (hd y b)).2⟩
  have hP : |∑ y, M.prob x a y * (lam * ∑ b, μ.prob y b * (U y b - U' y b))| ≤ lam * d := by
    rw [abs_le]
    constructor
    · calc -(lam * d) = ∑ y, M.prob x a y * (-(lam * d)) := by rw [← sum_mul, hM.2, one_mul]
        _ ≤ _ := pavg_mono hM fun y => by
            have := mul_le_mul_of_nonneg_left (abs_le.1 (hb y)).1 hl0; linarith
    · calc _ ≤ ∑ y, M.prob x a y * (lam * d) := pavg_mono hM fun y =>
            mul_le_mul_of_nonneg_left (abs_le.1 (hb y)).2 hl0
        _ = lam * d := by rw [← sum_mul, hM.2, one_mul]
  rw [abs_mul, abs_of_nonneg hγ0, mul_assoc]
  exact mul_le_mul_of_nonneg_left hP hγ0

omit [DecidableEq S] in
include hM hγ0 hγ1 hl0 hl1 in
-- The fixed point of `N_μ` exists.
private theorem exists_fixed (μ : StochasticPolicy S A) :
    ∃ Qb, pengTarget M γ lam μ Qb Qb = Qb := by
  refine exists_fixedPoint hγ0 hγ1 fun U U' d hd x a => ?_
  rw [target_sub]
  have hb : ∀ y, |lam * ∑ b, μ.prob y b * (U y b - U' y b) + (1 - lam) * (mx U y - mx U' y)|
      ≤ d := fun y => by
    have h1 : |∑ b, μ.prob y b * (U y b - U' y b)| ≤ d := by
      rw [abs_le]
      exact ⟨le_avg μ (U := fun y b => U y b - U' y b) fun b => (abs_le.1 (hd y b)).1,
        avg_le μ (U := fun y b => U y b - U' y b) fun b => (abs_le.1 (hd y b)).2⟩
    have h2 : |mx U y - mx U' y| ≤ d := by
      rw [abs_le]
      constructor
      · have := mx_sub_le (Q := U') (Q' := U) (y := y) (m := d) fun b => by
          have := abs_le.1 (hd y b); linarith
        linarith
      · exact mx_sub_le fun b => (abs_le.1 (hd y b)).2
    calc _ ≤ |lam * ∑ b, μ.prob y b * (U y b - U' y b)| + |(1 - lam) * (mx U y - mx U' y)| :=
          abs_add_le _ _
      _ ≤ lam * d + (1 - lam) * d := by
          rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]
          gcongr
      _ = d := by ring
  rw [abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  rw [abs_le]
  constructor
  · calc -d = ∑ y, M.prob x a y * (-d) := by rw [← sum_mul, hM.2, one_mul]
      _ ≤ _ := pavg_mono hM fun y => (abs_le.1 (hb y)).1
  · calc _ ≤ ∑ y, M.prob x a y * d := pavg_mono hM fun y => (abs_le.1 (hb y)).2
      _ = d := by rw [← sum_mul, hM.2, one_mul]

omit [DecidableEq S] in
include hM hγ0 hγ1 hl0 hl1 in
-- The fixed point of `N_μ` is unique.
private theorem fixed_le {μ : StochasticPolicy S A} {Qb Qb' : S → A → ℝ}
    (h : pengTarget M γ lam μ Qb Qb = Qb) (h' : pengTarget M γ lam μ Qb' Qb' = Qb') :
    ∀ x a, Qb x a - Qb' x a ≤ 0 := by
  have key := le_of_principle hM hγ0 hγ1 (D := fun x a => Qb x a - Qb' x a)
    (F := fun y => lam * ∑ b, μ.prob y b * (Qb y b - Qb' y b) + (1 - lam) * (mx Qb y - mx Qb' y))
    (e := 0) (fun y m hm => by
      have h1 := avg_le μ (U := fun y b => Qb y b - Qb' y b) hm
      have h2 := mx_sub_le (y := y) hm
      have := mul_le_mul_of_nonneg_left h1 hl0
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - lam)
      linarith) (fun x a => by
      have e := target_sub (M := M) (γ := γ) (lam := lam) μ Qb Qb' Qb Qb' x a
      rw [h, h'] at e
      rw [e, add_zero])
  intro x a
  have := key x a
  rwa [zero_div] at this

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The action probabilities of the mixture `λ μ + (1 - λ) π`.
private theorem mix_prob_eq [DecidableEq A] (μ : StochasticPolicy S A) (π : S → A)
    (h0 : 0 ≤ 1 - lam) (h1 : 1 - lam ≤ 1) (y : S) (b : A) :
    (mix (1 - lam) h0 h1 μ (ofDet π)).prob y b =
      lam * μ.prob y b + (1 - lam) * (if b = π y then 1 else 0) := by
  rw [mix_prob, ofDet_prob]; ring

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The average under the mixture.
private theorem avg_mix (μ : StochasticPolicy S A) (π : S → A) (h0 : 0 ≤ 1 - lam)
    (h1 : 1 - lam ≤ 1) (U : S → A → ℝ) (y : S) :
    ∑ b, (mix (1 - lam) h0 h1 μ (ofDet π)).prob y b * U y b =
      lam * ∑ b, μ.prob y b * U y b + (1 - lam) * U y (π y) := by
  classical
  simp only [mix_prob_eq, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

omit [Nonempty A] in
include hM hγ0 hγ1 in
-- The action value of a stochastic policy solves its evaluation equation.
private theorem stochQValue_eq (σ : StochasticPolicy S A) (x : S) (a : A) :
    stochQValue hM hγ0 hγ1 σ x a = M.reward x a +
      γ * ∑ y, M.prob x a y * ∑ b, σ.prob y b * stochQValue hM hγ0 hγ1 σ y b := by
  rw [stochQValue, qValue]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  rw [stochValue_eq hM hγ0 hγ1 σ y]
  rfl

omit [DecidableEq S] in
include hM in
-- Shifting the arguments of the target by constants.
private theorem target_shift (μ : StochasticPolicy S A) (Q U : S → A → ℝ) (s t : ℝ) (x : S)
    (a : A) :
    pengTarget M γ lam μ (fun x a => Q x a - s) (fun x a => U x a - t) x a =
      pengTarget M γ lam μ Q U x a - γ * (lam * t + (1 - lam) * s) := by
  have hm : ∀ y, univ.sup' univ_nonempty (fun b => Q y b - s) =
      univ.sup' univ_nonempty (Q y) - s := fun y => mx_sub_const Q s y
  simp only [pengTarget, hm, avg_sub_const]
  have e : ∀ y, M.prob x a y * (lam * (∑ b, μ.prob y b * U y b - t) +
      (1 - lam) * (univ.sup' univ_nonempty (Q y) - s)) =
      M.prob x a y * (lam * ∑ b, μ.prob y b * U y b + (1 - lam) * univ.sup' univ_nonempty (Q y)) -
        M.prob x a y * (lam * t + (1 - lam) * s) := fun y => by ring
  rw [sum_congr rfl fun y _ => e y, sum_sub_distrib, ← sum_mul, hM.2, one_mul]
  ring

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The average under the mixture `(1 - α) μ + α π`.
private theorem avg_mix' {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (μ : StochasticPolicy S A)
    (π : S → A) (U : S → A → ℝ) (y : S) :
    ∑ b, (mix α hα0 hα1 μ (ofDet π)).prob y b * U y b =
      (1 - α) * ∑ b, μ.prob y b * U y b + α * U y (π y) := by
  classical
  simp only [mix_prob, ofDet_prob, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul,
    one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

omit [DecidableEq S] in
include hM hγ0 hγ1 in
-- If `Q ≤ T Q` for the optimality operator `T`, then `Q ≤ Q*`.
private theorem le_optimal_of_le {Q : S → A → ℝ}
    (h : ∀ x a, Q x a ≤ M.reward x a + γ * ∑ y, M.prob x a y * mx Q y) :
    ∀ x a, Q x a ≤ qValue M γ (optimalValue M γ hM hγ0 hγ1) x a := by
  have hVs : ∀ y, optimalValue M γ hM hγ0 hγ1 y = mx (qValue M γ (optimalValue M γ hM hγ0 hγ1)) y :=
    fun y => (congrFun (bellman_optimalValue hM hγ0 hγ1) y).symm
  have key := le_of_principle hM hγ0 hγ1 (e := 0)
    (D := fun x a => Q x a - qValue M γ (optimalValue M γ hM hγ0 hγ1) x a)
    (F := fun y => mx Q y - mx (qValue M γ (optimalValue M γ hM hγ0 hγ1)) y)
    (fun y m hm => mx_sub_le hm) (fun x a => by
      have := h x a
      have hQs : qValue M γ (optimalValue M γ hM hγ0 hγ1) x a = M.reward x a + γ * ∑ y,
          M.prob x a y * mx (qValue M γ (optimalValue M γ hM hγ0 hγ1)) y := by
        simp only [qValue, ← hVs]
      rw [add_zero, hQs]
      rw [mul_sum] at this
      rw [mul_sum, mul_sum]
      have e : ∀ y, γ * (M.prob x a y * (mx Q y - mx (qValue M γ (optimalValue M γ hM hγ0 hγ1)) y))
          = γ * (M.prob x a y * mx Q y) -
            γ * (M.prob x a y * mx (qValue M γ (optimalValue M γ hM hγ0 hγ1)) y) :=
        fun y => by ring
      rw [sum_congr rfl fun y _ => e y, sum_sub_distrib]
      linarith)
  intro x a
  have := key x a
  rw [zero_div] at this
  linarith

omit [DecidableEq S] in
include hM hγ0 hγ1 hl0 hl1 in
-- Theorem 2 when `Q_0 ≤ T_{μ_0} Q_0`: the values increase to `Q*` at rate `ρ`.
private theorem slow_aux {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (Q : ℕ → S → A → ℝ) (μ : ℕ → StochasticPolicy S A) (π : ℕ → S → A)
    (hπ : ∀ k x b, Q k x b ≤ Q k x (π (k + 1) x))
    (hμ : ∀ k, μ (k + 1) = mix α hα0.le hα1 (μ k) (ofDet (π (k + 1))))
    (hQ : ∀ k, pengTarget M γ lam (μ (k + 1)) (Q k) (Q (k + 1)) = Q (k + 1))
    (h0 : ∀ x a, Q 0 x a ≤ pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a) {e : ℝ}
    (he : ∀ x a, qValue M γ (optimalValue M γ hM hγ0 hγ1) x a - Q 0 x a ≤ e) :
    ∀ k, (∀ x a, Q k x a ≤ pengTarget M γ lam (μ k) (Q k) (Q k) x a) ∧
      (∀ x a, Q k x a ≤ qValue M γ (optimalValue M γ hM hγ0 hγ1) x a) ∧
      ∀ x a, qValue M γ (optimalValue M γ hM hγ0 hγ1) x a - Q k x a ≤
        (1 - α * (1 - γ)) ^ k * e := by
  set Qs := qValue M γ (optimalValue M γ hM hγ0 hγ1) with hQsdef
  have hVs : ∀ y, optimalValue M γ hM hγ0 hγ1 y = mx Qs y := fun y =>
    (congrFun (bellman_optimalValue hM hγ0 hγ1) y).symm
  have hQs : ∀ x a, Qs x a = M.reward x a + γ * ∑ y, M.prob x a y * mx Qs y := fun x a => by
    have : Qs x a = M.reward x a + γ * ∑ y, M.prob x a y * optimalValue M γ hM hγ0 hγ1 y := rfl
    rw [this]
    congr 2
    exact sum_congr rfl fun y _ => by rw [hVs y]
  have hl0' : 0 ≤ 1 - lam := by linarith
  have hγl : γ * lam < 1 := by nlinarith
  -- The target is at most the optimality operator.
  have hTle : ∀ (ν : StochasticPolicy S A) (U : S → A → ℝ) x a,
      pengTarget M γ lam ν U U x a ≤ M.reward x a + γ * ∑ y, M.prob x a y * mx U y :=
    fun ν U x a => by
      simp only [pengTarget]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (pavg_mono hM fun y => ?_) hγ0)
      have := mul_le_mul_of_nonneg_left (avg_le ν (U := U) (y := y) fun b => le_mx U y b) hl0
      change lam * ∑ b, ν.prob y b * U y b + (1 - lam) * mx U y ≤ mx U y
      linarith
  intro k
  induction k with
  | zero =>
    refine ⟨h0, le_optimal_of_le hM hγ0 hγ1 fun x a => (h0 x a).trans (hTle _ _ x a),
      fun x a => by rw [pow_zero, one_mul]; exact he x a⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    set U := Q (k + 1) with hU
    set ν := μ (k + 1) with hν
    have hUeq : ∀ x a, pengTarget M γ lam ν (Q k) U x a = U x a := fun x a =>
      congrFun (congrFun (hQ k) x) a
    have hgreedy : ∀ y, mx (Q k) y = Q k y (π (k + 1) y) := fun y =>
      le_antisymm (mx_le fun b => hπ k y b) (le_mx (Q k) y _)
    -- (i) The target of `μ_{k+1}` at `Q_k` mixes the two targets.
    have hmix : ∀ x a, pengTarget M γ lam ν (Q k) (Q k) x a =
        (1 - α) * pengTarget M γ lam (μ k) (Q k) (Q k) x a +
          α * (M.reward x a + γ * ∑ y, M.prob x a y * mx (Q k) y) := fun x a => by
      simp only [pengTarget, hν, hμ k, avg_mix', ← hgreedy]
      have e : ∀ y, M.prob x a y * (lam * ((1 - α) * ∑ b, (μ k).prob y b * Q k y b +
          α * mx (Q k) y) + (1 - lam) * univ.sup' univ_nonempty (Q k y)) =
          (1 - α) * (M.prob x a y * (lam * ∑ b, (μ k).prob y b * Q k y b +
            (1 - lam) * univ.sup' univ_nonempty (Q k y))) + α * (M.prob x a y * mx (Q k) y) :=
        fun y => by unfold mx; ring
      rw [sum_congr rfl fun y _ => e y, sum_add_distrib, ← mul_sum, ← mul_sum]
      ring
    -- (ii) It is at least `Q_k`.
    have hge : ∀ x a, Q k x a ≤ pengTarget M γ lam ν (Q k) (Q k) x a := fun x a => by
      rw [hmix]
      have := hTle (μ k) (Q k) x a
      have := ih1 x a
      nlinarith
    -- (iii) `U ≥ Q_k`.
    have hUge : ∀ x a, Q k x a - U x a ≤ 0 := by
      have key := le_of_principle hM (mul_nonneg hγ0 hl0) hγl (e := 0)
        (D := fun x a => Q k x a - U x a)
        (F := fun y => ∑ b, ν.prob y b * (Q k y b - U y b))
        (fun y m hm => avg_le ν (U := fun y b => Q k y b - U y b) hm) (fun x a => by
          have e := target_sub (M := M) (γ := γ) (lam := lam) ν (Q k) (Q k) (Q k) U x a
          rw [hUeq] at e
          simp only [sub_self, mul_zero, add_zero] at e
          have := hge x a
          have e2 : γ * ∑ y, M.prob x a y * (lam * ∑ b, ν.prob y b * (Q k y b - U y b)) =
              γ * lam * ∑ y, M.prob x a y * ∑ b, ν.prob y b * (Q k y b - U y b) := by
            rw [mul_assoc, mul_sum, mul_sum, mul_sum]
            exact sum_congr rfl fun y _ => by ring
          rw [add_zero]
          linarith)
      intro x a
      have := key x a
      rwa [zero_div] at this
    -- (iv) `U ≥ T_{μ_{k+1}} Q_k`.
    have hUge2 : ∀ x a, pengTarget M γ lam ν (Q k) (Q k) x a ≤ U x a := fun x a => by
      have e := target_sub (M := M) (γ := γ) (lam := lam) ν (Q k) (Q k) U (Q k) x a
      rw [hUeq] at e
      simp only [sub_self, mul_zero, add_zero] at e
      have hnn : 0 ≤ γ * ∑ y, M.prob x a y * (lam * ∑ b, ν.prob y b * (U y b - Q k y b)) :=
        mul_nonneg hγ0 (sum_nonneg fun y _ => mul_nonneg (hM.1 x a y) (mul_nonneg hl0
          (le_avg ν (U := fun y b => U y b - Q k y b) fun b => by linarith [hUge y b])))
      linarith
    refine ⟨fun x a => ?_, fun x a => ?_, fun x a => ?_⟩
    · -- (v) `U ≤ T_{μ_{k+1}} U`.
      have e := target_sub (M := M) (γ := γ) (lam := lam) ν U (Q k) U U x a
      rw [hUeq] at e
      simp only [sub_self, mul_zero, sum_const_zero, zero_add] at e
      have hnn : 0 ≤ γ * ∑ y, M.prob x a y * ((1 - lam) * (mx U y - mx (Q k) y)) :=
        mul_nonneg hγ0 (sum_nonneg fun y _ => mul_nonneg (hM.1 x a y) (mul_nonneg hl0'
          (sub_nonneg.2 (mx_mono (fun y b => by linarith [hUge y b]) y))))
      change U x a ≤ pengTarget M γ lam ν U U x a
      linarith
    · -- (vi) `U ≤ Q*`.
      have key := le_of_principle hM (mul_nonneg hγ0 hl0) hγl (e := 0)
        (D := fun x a => U x a - Qs x a)
        (F := fun y => ∑ b, ν.prob y b * (U y b - Qs y b))
        (fun y m hm => avg_le ν (U := fun y b => U y b - Qs y b) hm) (fun x a => by
          have e := target_sub (M := M) (γ := γ) (lam := lam) ν (Q k) Qs U Qs x a
          rw [hUeq] at e
          have hT : pengTarget M γ lam ν Qs Qs x a ≤ Qs x a := (hTle ν Qs x a).trans_eq
            (hQs x a).symm
          have hP : ∑ y, M.prob x a y * (lam * ∑ b, ν.prob y b * (U y b - Qs y b) +
              (1 - lam) * (mx (Q k) y - mx Qs y)) ≤
              lam * ∑ y, M.prob x a y * ∑ b, ν.prob y b * (U y b - Qs y b) := by
            rw [mul_sum]
            refine sum_le_sum fun y _ => ?_
            have hm : mx (Q k) y - mx Qs y ≤ 0 := sub_nonpos.2 (mx_mono (fun y b => ih2 y b) y)
            have := mul_nonneg (hM.1 x a y) (mul_nonneg hl0' (neg_nonneg.2 hm))
            nlinarith
          have := mul_le_mul_of_nonneg_left hP hγ0
          rw [add_zero]
          nlinarith)
      have := key x a
      rw [zero_div] at this
      linarith
    · -- (vii) The rate.
      have h1 := hUge2 x a
      rw [hmix] at h1
      have h2 := ih1 x a
      have hT : Qs x a - (M.reward x a + γ * ∑ y, M.prob x a y * mx (Q k) y) ≤
          γ * ((1 - α * (1 - γ)) ^ k * e) := by
        rw [hQs x a, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left ?_ hγ0
        simp only [← mul_sub]
        calc ∑ y, M.prob x a y * (mx Qs y - mx (Q k) y)
            ≤ ∑ y, M.prob x a y * ((1 - α * (1 - γ)) ^ k * e) :=
              pavg_mono hM fun y => mx_sub_le fun b => ih3 y b
          _ = _ := by rw [← sum_mul, hM.2, one_mul]
      have h3 := ih3 x a
      have hα' : 0 ≤ 1 - α := by linarith
      rw [pow_succ']
      nlinarith [mul_le_mul_of_nonneg_left h3 hα', mul_le_mul_of_nonneg_left hT hα0.le,
        mul_le_mul_of_nonneg_left h2 hα']

end Target

variable {M : MDP S A ℝ} {γ lam : ℝ}

/-- **Expected updates of Peng's Q(λ) with fixed behavior in a finite discounted Markov decision
process.** Let $M$ be a Markov decision process with finitely many states (at least one), a finite
nonempty set of actions, rewards $r$ and stochastic transitions $P$, let $0 \le \gamma < 1$, $0 \le
\lambda \le 1$ and let $\mu$ be a stochastic policy. For action-value functions $Q, U$ write
$$T_\mu(Q, U)(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a) \Big(\lambda \sum_b \mu(b \mid y)\,
U(y, b) + (1 - \lambda) \max_b Q(y, b)\Big)$$ and let $\beta = \gamma(1 - \lambda)/(1 -
\gamma\lambda) \le \gamma$. Let $Q^*$ be the optimal action value and $V^*$ the optimal value.

1. For every $Q$ the equation $U = T_\mu(Q, U)$ has exactly one solution $N_\mu Q$, the expected
   update of Peng's Q(λ). The map $N_\mu$ is monotone, and $|Q - Q'| \le d$ at every pair gives
   $|N_\mu Q - N_\mu Q'| \le \beta d$ at every pair.
2. The equation $\bar Q = T_\mu(\bar Q, \bar Q)$ has exactly one solution $\bar Q$, the fixed point
   of $N_\mu$. For every deterministic policy $\pi$ the action value of the stochastic policy
   $\lambda \mu + (1 - \lambda) \pi$ is at most $\bar Q$, with equality when $\pi$ is greedy for
   $\bar Q$. If $Q_{k+1} = N_\mu Q_k$ for every $k$ and $|Q_0 - \bar Q| \le d$, then
   $|Q_k - \bar Q| \le \beta^k d$.
3. For $\pi$ greedy for $\bar Q$, $\bar Q \le Q^\pi \le Q^*$, and
   $0 \le Q^* - \bar Q \le \gamma \lambda \delta / (1 - \gamma)$ with
   $\delta = \max_x \big(V^*(x) - \sum_b \mu(b \mid x) Q^*(x, b)\big)$.

The bound of item 3 is attained by some processes with one state.

Source: For the fixed behavior, the contraction with factor $\beta$ in item 1 and convergence at
rate $\beta^k$ to the action value of a mixture with a greedy policy in item 2 are known: T. Kozuno,
Y. Tang, M. Rowland, R. Munos, S. Kapturowski, W. Dabney, M. Valko and D. Abel, *Revisiting Peng's
Q(λ) for Modern Reinforcement Learning*, ICML 2021 (not read; unverified). Derived here: the bound
in terms of $\delta$ in item 3. For $\lambda = 0$, where $N_\mu$ is the Bellman optimality operator
on action values and $\bar Q = Q^*$: the contraction of item 1 is Tsitsiklis (1994), Section 7 (in
cost form) (not read; unverified), and M. L. Puterman, *Markov Decision Processes*, Wiley, 1994,
Theorem 6.2.3 (not read; unverified); its monotonicity is Tsitsiklis (1994), Assumption 4 (a) (not
read; unverified); the fixed point of item 2 is Watkins and Dayan (1992), Section 2 ($Q^* \equiv
Q^{\pi^*}$) (not read; unverified), and Tsitsiklis (1994), Theorem 4 (in cost form: $c = -r$, with
min for max) (not read; unverified); and the bound $Q^\pi \le Q^*$ of item 2 for deterministic
policies $\pi$, with equality for $\pi$ greedy for $Q^*$, is Puterman, *Markov Decision Processes*,
Wiley, 1994, Section 6.3 (not read; unverified); Bellman 1957 (not read; unverified). The bound
$|Q_k - Q^*| \le \gamma^k d$ of item 2 follows for $\lambda = 0$ by iterating this contraction. For
$\lambda = 1$ and a deterministic behavior $\sigma$, where $\bar Q = Q^\sigma$, the first inequality
of item 3 is the policy improvement theorem: Puterman, *Markov Decision Processes*, Wiley, 1994,
Theorems 6.4.1 and 6.4.2 (not read; unverified). For every $\lambda$ the monotonicity and the
contraction of item 1 and the fixed point and the iterates of item 2 also follow from the same
results of Tsitsiklis and of Puterman, since $N_\mu$ is the Bellman optimality operator on action
values of a process with the same states and actions, the discount $\beta$, the transition
probabilities $(1 - \gamma\lambda)(I - \gamma\lambda P^\mu)^{-1} P$ and the rewards $(I -
\gamma\lambda P^\mu)^{-1} r$, where $P^\mu$ is the transition matrix of the state-action pairs under
$\mu$ (not formalized). For every $\lambda$ the second inequality of item 3, $Q^\pi \le Q^*$, is
that no deterministic policy beats the optimal value: Puterman, *Markov Decision Processes*, Wiley,
1994, Section 6.3 (not read; unverified); Bellman 1957 (not read; unverified). Peng's Q(λ) is from
J. Peng and R. J. Williams, *Incremental Multi-Step Q-Learning*, Machine Learning 22 (1996) (not
read; unverified). -/
theorem pengQLambda_fixed_behavior [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (μ : StochasticPolicy S A) :
    let β := γ * (1 - lam) / (1 - γ * lam)
    let T := pengTarget M γ lam μ
    let Qs := qValue M γ (optimalValue M γ hM hγ0 hγ1)
    let δ := univ.sup' univ_nonempty fun x =>
      optimalValue M γ hM hγ0 hγ1 x - ∑ b, μ.prob x b * Qs x b
    ((∀ Q, ∃! U, T Q U = U) ∧
      (∀ Q Q' U U', Q ≤ Q' → T Q U = U → T Q' U' = U' → U ≤ U') ∧
      (∀ (Q Q' U U' : S → A → ℝ) (d : ℝ), (∀ x a, |Q x a - Q' x a| ≤ d) → T Q U = U →
        T Q' U' = U' → ∀ x a, |U x a - U' x a| ≤ β * d)) ∧
    (∃! Qb, T Qb Qb = Qb) ∧
    ∀ Qb, T Qb Qb = Qb →
      (∀ π : S → A,
        stochQValue hM hγ0 hγ1 (mix (1 - lam) (sub_nonneg.2 hl1) (sub_le_self 1 hl0) μ (ofDet π))
          ≤ Qb ∧
        ((∀ x b, Qb x b ≤ Qb x (π x)) →
          stochQValue hM hγ0 hγ1
            (mix (1 - lam) (sub_nonneg.2 hl1) (sub_le_self 1 hl0) μ (ofDet π)) = Qb)) ∧
      (∀ Q : ℕ → S → A → ℝ, (∀ k, T (Q k) (Q (k + 1)) = Q (k + 1)) → ∀ d : ℝ,
        (∀ x a, |Q 0 x a - Qb x a| ≤ d) → ∀ k x a, |Q k x a - Qb x a| ≤ β ^ k * d) ∧
      (∀ π : S → A, (∀ x b, Qb x b ≤ Qb x (π x)) → ∀ x a,
        Qb x a ≤ qValue M γ (policyValue M γ hM hγ0 hγ1 π) x a ∧
          qValue M γ (policyValue M γ hM hγ0 hγ1 π) x a ≤ Qs x a) ∧
      ∀ x a, 0 ≤ Qs x a - Qb x a ∧ Qs x a - Qb x a ≤ γ * lam * δ / (1 - γ) := by
  intro β T Qs δ
  have hcon : ∀ (Q Q' U U' : S → A → ℝ) (d : ℝ), (∀ x a, |Q x a - Q' x a| ≤ d) → T Q U = U →
      T Q' U' = U' → ∀ x a, |U x a - U' x a| ≤ β * d := fun Q Q' U U' d hd hU hU' x a => by
    rw [abs_le]
    constructor
    · have := sub_le_of_target hM hγ0 hγ1 hl0 hl1 (Q := Q') (Q' := Q) (d := d)
        (fun x a => by have := abs_le.1 (hd x a); linarith) hU' hU x a
      linarith
    · exact sub_le_of_target hM hγ0 hγ1 hl0 hl1 (fun x a => (abs_le.1 (hd x a)).2) hU hU' x a
  refine ⟨⟨fun Q => ?_, fun Q Q' U U' hQQ hU hU' x a => ?_, hcon⟩, ?_, fun Qb hQb => ?_⟩
  · obtain ⟨U, hU⟩ := exists_target hM hγ0 hγ1 hl0 hl1 μ Q
    refine ⟨U, hU, fun U' hU' => funext fun x => funext fun a => ?_⟩
    have := hcon Q Q U' U 0 (fun x a => by simp) hU' hU x a
    rw [mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · have := sub_le_of_target hM hγ0 hγ1 hl0 hl1 (d := 0)
      (fun x a => by have := hQQ x a; linarith) hU hU' x a
    rw [mul_zero] at this
    linarith
  · obtain ⟨Qb, hQb⟩ := exists_fixed hM hγ0 hγ1 hl0 hl1 μ
    refine ⟨Qb, hQb, fun Qb' hQb' => funext fun x => funext fun a => ?_⟩
    have h1 := fixed_le hM hγ0 hγ1 hl0 hl1 hQb hQb' x a
    have h2 := fixed_le hM hγ0 hγ1 hl0 hl1 hQb' hQb x a
    linarith
  -- The fixed point.
  have hQbx : ∀ x a, Qb x a = M.reward x a + γ * ∑ y, M.prob x a y *
      (lam * ∑ b, μ.prob y b * Qb y b + (1 - lam) * mx Qb y) := fun x a =>
    (congrFun (congrFun hQb x) a).symm
  have hgreedy : ∀ π : S → A, (∀ x b, Qb x b ≤ Qb x (π x)) → ∀ y, mx Qb y = Qb y (π y) :=
    fun π hπ y => le_antisymm (mx_le fun b => hπ y b) (le_mx Qb y (π y))
  have hl0' : 0 ≤ 1 - lam := by linarith
  have hc_aux : ∀ π : S → A, (∀ x b, Qb x b ≤ Qb x (π x)) → ∀ x a,
      Qb x a ≤ qValue M γ (policyValue M γ hM hγ0 hγ1 π) x a ∧
        qValue M γ (policyValue M γ hM hγ0 hγ1 π) x a ≤ Qs x a := by
    intro π hπ x a
    have hVπ : ∀ y, policyValue M γ hM hγ0 hγ1 π y =
        qValue M γ (policyValue M γ hM hγ0 hγ1 π) y (π y) := fun y =>
      (congrFun (policyBellman_policyValue hM hγ0 hγ1 π) y).symm
    refine ⟨?_, qValue_mono hM hγ0 (policyValue_le_optimalValue hM hγ0 hγ1 π) x a⟩
    have key := le_of_principle hM hγ0 hγ1 (e := 0)
      (D := fun x a => Qb x a - qValue M γ (policyValue M γ hM hγ0 hγ1 π) x a)
      (F := fun y => Qb y (π y) - qValue M γ (policyValue M γ hM hγ0 hγ1 π) y (π y))
      (fun y m hm => hm (π y)) (fun x a => by
        rw [hQbx x a, add_zero]
        conv_lhs => rw [qValue]
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
        simp only [← mul_sub]
        refine mul_le_mul_of_nonneg_left (pavg_mono hM fun y => ?_) hγ0
        rw [← hVπ y, hgreedy π hπ y]
        have := avg_le μ (U := Qb) (y := y) fun b => hπ y b
        have := mul_le_mul_of_nonneg_left this hl0
        linarith)
    have := key x a
    rw [zero_div] at this
    linarith
  refine ⟨fun π => ?_, fun Q hQ d hd k => ?_, fun π hπ x a => ?_, fun x a => ?_⟩
  · -- Mixtures.
    set σ := mix (1 - lam) (sub_nonneg.2 hl1) (sub_le_self 1 hl0) μ (ofDet π) with hσ
    have hle : ∀ x a, stochQValue hM hγ0 hγ1 σ x a - Qb x a ≤ 0 := by
      have key := le_of_principle hM hγ0 hγ1 (e := 0)
        (D := fun x a => stochQValue hM hγ0 hγ1 σ x a - Qb x a)
        (F := fun y => ∑ b, σ.prob y b * (stochQValue hM hγ0 hγ1 σ y b - Qb y b))
        (fun y m hm => avg_le σ (U := fun y b => stochQValue hM hγ0 hγ1 σ y b - Qb y b) hm)
        (fun x a => by
          rw [stochQValue_eq hM hγ0 hγ1 σ x a, hQbx x a, add_zero, add_sub_add_left_eq_sub,
            ← mul_sub, ← sum_sub_distrib]
          simp only [← mul_sub]
          refine mul_le_mul_of_nonneg_left (pavg_mono hM fun y => ?_) hγ0
          rw [avg_sub]
          simp only [hσ, avg_mix]
          have := mul_le_mul_of_nonneg_left (le_mx Qb y (π y)) hl0'
          linarith)
      intro x a
      have := key x a
      rwa [zero_div] at this
    refine ⟨fun x a => by linarith [hle x a], fun hπ => funext fun x => funext fun a => ?_⟩
    have hge : ∀ x a, Qb x a - stochQValue hM hγ0 hγ1 σ x a ≤ 0 := by
      have key := le_of_principle hM hγ0 hγ1 (e := 0)
        (D := fun x a => Qb x a - stochQValue hM hγ0 hγ1 σ x a)
        (F := fun y => ∑ b, σ.prob y b * (Qb y b - stochQValue hM hγ0 hγ1 σ y b))
        (fun y m hm => avg_le σ (U := fun y b => Qb y b - stochQValue hM hγ0 hγ1 σ y b) hm)
        (fun x a => by
          rw [stochQValue_eq hM hγ0 hγ1 σ x a, hQbx x a, add_zero, add_sub_add_left_eq_sub,
            ← mul_sub, ← sum_sub_distrib]
          simp only [← mul_sub]
          refine mul_le_mul_of_nonneg_left (pavg_mono hM fun y => ?_) hγ0
          rw [avg_sub]
          simp only [hσ, avg_mix]
          rw [hgreedy π hπ y])
      intro x a
      have := key x a
      rwa [zero_div] at this
    linarith [hle x a, hge x a]
  · -- Iterates.
    induction k with
    | zero => intro x a; rw [pow_zero, one_mul]; exact hd x a
    | succ k ih =>
      intro x a
      have := hcon (Q k) Qb (Q (k + 1)) Qb (β ^ k * d) ih (hQ k) hQb x a
      rwa [pow_succ', mul_assoc]
  · exact hc_aux π hπ x a
  · -- The distance to the optimal values.
    obtain ⟨π, hπ⟩ : ∃ π : S → A, ∀ x b, Qb x b ≤ Qb x (π x) :=
      ⟨fun y => (exists_mx Qb y).choose, fun y b => by
        rw [(exists_mx Qb y).choose_spec]; exact le_mx Qb y b⟩
    have hlow : 0 ≤ Qs x a - Qb x a := by
      have := hc_aux π hπ x a; linarith [this.1, this.2]
    refine ⟨hlow, ?_⟩
    have hVs : ∀ y, optimalValue M γ hM hγ0 hγ1 y = mx Qs y := fun y =>
      (congrFun (bellman_optimalValue hM hγ0 hγ1) y).symm
    have key := le_of_principle hM hγ0 hγ1 (e := γ * lam * δ)
      (D := fun x a => Qs x a - Qb x a)
      (F := fun y => lam * ∑ b, μ.prob y b * (Qs y b - Qb y b) + (1 - lam) * (mx Qs y - mx Qb y))
      (fun y m hm => by
        have h1 := avg_le μ (U := fun y b => Qs y b - Qb y b) hm
        have h2 := mx_sub_le (y := y) hm
        have := mul_le_mul_of_nonneg_left h1 hl0
        have := mul_le_mul_of_nonneg_left h2 hl0'
        linarith) (fun x a => by
        have hQsx : Qs x a = M.reward x a + γ * ∑ y, M.prob x a y * optimalValue M γ hM hγ0 hγ1 y :=
          rfl
        rw [hQsx, hQbx x a, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
        simp only [← mul_sub]
        have hpt : ∀ y, optimalValue M γ hM hγ0 hγ1 y -
            (lam * ∑ b, μ.prob y b * Qb y b + (1 - lam) * mx Qb y) ≤
            lam * δ + (lam * ∑ b, μ.prob y b * (Qs y b - Qb y b) +
              (1 - lam) * (mx Qs y - mx Qb y)) := fun y => by
          have hδ : optimalValue M γ hM hγ0 hγ1 y - ∑ b, μ.prob y b * Qs y b ≤ δ :=
            le_sup' (fun x => optimalValue M γ hM hγ0 hγ1 x - ∑ b, μ.prob x b * Qs x b)
              (mem_univ y)
          rw [avg_sub]
          have := mul_le_mul_of_nonneg_left hδ hl0
          rw [hVs y] at this ⊢
          nlinarith
        calc γ * ∑ y, M.prob x a y * (optimalValue M γ hM hγ0 hγ1 y -
              (lam * ∑ b, μ.prob y b * Qb y b + (1 - lam) * mx Qb y))
            ≤ γ * ∑ y, M.prob x a y * (lam * δ + (lam * ∑ b, μ.prob y b * (Qs y b - Qb y b) +
              (1 - lam) * (mx Qs y - mx Qb y))) :=
              mul_le_mul_of_nonneg_left (pavg_mono hM hpt) hγ0
          _ = γ * ∑ y, M.prob x a y * (lam * ∑ b, μ.prob y b * (Qs y b - Qb y b) +
              (1 - lam) * (mx Qs y - mx Qb y)) + γ * lam * δ := by
              simp only [mul_add, sum_add_distrib, ← sum_mul, hM.2, one_mul]
              ring)
    have := key x a
    exact this

omit [DecidableEq S] in
/-- **Expected updates of Peng's Q(λ) in a finite discounted Markov decision process when the
behavior moves a fixed fraction $0 < \alpha \le 1$ toward a greedy policy before each update.** Let
$M$ be a Markov decision process with finitely many states (at least one), a finite nonempty set of
actions, rewards $r$ and stochastic transitions $P$, let $0 \le \gamma < 1$ and $0 \le \lambda \le
1$, and let $Q^*$ be the optimal action value. For a stochastic policy $\mu$ and action-value
functions $Q, U$ write $$T_\mu(Q, U)(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a) \Big(\lambda
\sum_b \mu(b \mid y)\, U(y, b) + (1 - \lambda) \max_b Q(y, b)\Big).$$ The expected update of Peng's
Q(λ) with the behavior $\mu$ maps $Q$ to the only solution $U$ of $U = T_\mu(Q, U)$. Let $\beta =
\gamma(1 - \lambda)/(1 - \gamma\lambda)$, $0 < \alpha \le 1$ and $\rho = 1 - \alpha(1 - \gamma) <
1$. Start from any action values $Q_0$ and any stochastic policy $\mu_0$. For $k \ge 0$ let
$\pi_{k+1}$ be greedy for $Q_k$ (with any choice among maximizers), let $\mu_{k+1} = \alpha
\pi_{k+1} + (1 - \alpha) \mu_k$, and let $Q_{k+1}$ be the update of $Q_k$ with the behavior
$\mu_{k+1}$, that is, $Q_{k+1} = T_{\mu_{k+1}}(Q_k, Q_{k+1})$: one update for each change of the
behavior. Then:

1. some $c \ge 0$ satisfies $Q_0 - c \le T_{\mu_0}(Q_0, Q_0) - \gamma c$ at every pair;
2. for every such $c$, every $k$ and every pair $(x, a)$,
   $-\beta^k c \le Q^*(x, a) - Q_k(x, a) \le \rho^k e_0 - \beta^k c$, where
   $e_0 = \max_{x, a} (Q^*(x, a) - Q_0(x, a) + c)$;
3. $Q_k \to Q^*$ at every pair.

If $Q_0 \le T_{\mu_0}(Q_0, Q_0)$ one can take $c = 0$, and then
$0 \le Q^* - Q_k \le \rho^k \max (Q^* - Q_0)$. The rate $\rho$ does not depend on $\lambda$.

Source: that the expected updates of Peng's Q(λ) converge to the optimal action value when the
behavior follows the greedy policy slowly, as in item 3, is known: T. Kozuno, Y. Tang, M. Rowland,
R. Munos, S. Kapturowski, W. Dabney, M. Valko and D. Abel, *Revisiting Peng's Q(λ) for Modern
Reinforcement Learning*, ICML 2021 (not read; unverified). For $\lambda = 0$, where $Q_{k+1}$ is the
image of $Q_k$ under the Bellman optimality operator on action values, whatever $\alpha$ is, the
convergence of item 3 is that of value iteration, Puterman, *Markov Decision Processes*, Wiley,
1994, Section 6.3 (not read; unverified); Bellman 1957 (not read; unverified); for $\lambda =
\alpha = 1$, where $Q_{k+1}$ is the action value of the policy $\pi_{k+1}$ greedy for $Q_k$, it is
that of policy iteration from $\pi_1$, Puterman, *Markov Decision Processes*, Wiley, 1994, Theorems
6.4.1 and 6.4.2 (not read; unverified). Derived here: items 1 and 2, the bounds with the rate $\rho$
and the constant $c$, with their proofs. -/
theorem pengQLambda_tendsto_optimal [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (Q : ℕ → S → A → ℝ) (μ : ℕ → StochasticPolicy S A) (π : ℕ → S → A)
    (hπ : ∀ k x b, Q k x b ≤ Q k x (π (k + 1) x))
    (hμ : ∀ k, μ (k + 1) = mix α hα0.le hα1 (μ k) (ofDet (π (k + 1))))
    (hQ : ∀ k, pengTarget M γ lam (μ (k + 1)) (Q k) (Q (k + 1)) = Q (k + 1)) :
    let β := γ * (1 - lam) / (1 - γ * lam)
    let ρ := 1 - α * (1 - γ)
    let Qs := qValue M γ (optimalValue M γ hM hγ0 hγ1)
    (∃ c : ℝ, 0 ≤ c ∧ ∀ x a, Q 0 x a - c ≤ pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a - γ * c) ∧
    (∀ c : ℝ, 0 ≤ c → (∀ x a, Q 0 x a - c ≤ pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a - γ * c) →
      ∀ k x a, -(β ^ k * c) ≤ Qs x a - Q k x a ∧
        Qs x a - Q k x a ≤ ρ ^ k * (univ.sup' univ_nonempty fun x =>
          univ.sup' univ_nonempty fun a => Qs x a - Q 0 x a + c) - β ^ k * c) ∧
    ∀ x a, Tendsto (fun k => Q k x a) atTop (𝓝 (Qs x a)) := by
  intro β ρ Qs
  have h1γl : 0 < 1 - γ * lam := by nlinarith
  have hβ : γ * (lam * β + (1 - lam)) = β := by
    simp only [β]; field_simp; ring
  have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg hγ0 (by linarith)) h1γl.le
  have hβ1 : β < 1 := by
    have : β ≤ γ := by
      simp only [β]; rw [div_le_iff₀ h1γl]; nlinarith [mul_nonneg hγ0 hl0]
    linarith
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; nlinarith
  have hρ1 : ρ < 1 := by simp only [ρ]; nlinarith
  -- The bounds, for every admissible `c`.
  have hbounds : ∀ c : ℝ, 0 ≤ c →
      (∀ x a, Q 0 x a - c ≤ pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a - γ * c) →
      ∀ k x a, -(β ^ k * c) ≤ Qs x a - Q k x a ∧
        Qs x a - Q k x a ≤ ρ ^ k * (univ.sup' univ_nonempty fun x =>
          univ.sup' univ_nonempty fun a => Qs x a - Q 0 x a + c) - β ^ k * c := by
    intro c hc0 hc k x a
    set Q' : ℕ → S → A → ℝ := fun k x a => Q k x a - β ^ k * c with hQ'
    have hQ'eq : ∀ k, pengTarget M γ lam (μ (k + 1)) (Q' k) (Q' (k + 1)) = Q' (k + 1) := by
      intro k
      funext x a
      simp only [hQ']
      rw [target_shift hM, hQ k]
      rw [pow_succ']
      have : γ * (lam * (β * β ^ k * c) + (1 - lam) * (β ^ k * c)) = β * β ^ k * c := by
        linear_combination (β ^ k * c) * hβ
      linarith
    have hπ' : ∀ k x b, Q' k x b ≤ Q' k x (π (k + 1) x) := fun k x b => by
      simp only [hQ']; linarith [hπ k x b]
    have h0' : ∀ x a, Q' 0 x a ≤ pengTarget M γ lam (μ 0) (Q' 0) (Q' 0) x a := fun x a => by
      simp only [hQ', pow_zero, one_mul]
      rw [target_shift hM]
      have := hc x a
      nlinarith
    have he' : ∀ x a, Qs x a - Q' 0 x a ≤ univ.sup' univ_nonempty fun x =>
        univ.sup' univ_nonempty fun a => Qs x a - Q 0 x a + c := fun x a => by
      simp only [hQ', pow_zero, one_mul]
      refine le_trans ?_ (le_sup' (fun x => univ.sup' univ_nonempty fun a =>
        Qs x a - Q 0 x a + c) (mem_univ x))
      refine le_trans (le_of_eq ?_) (le_sup' (fun a => Qs x a - Q 0 x a + c) (mem_univ a))
      ring
    obtain ⟨-, h2, h3⟩ := slow_aux hM hγ0 hγ1 hl0 hl1 hα0 hα1 Q' μ π hπ' hμ hQ'eq h0' he' k
    have := h2 x a
    have := h3 x a
    simp only [hQ'] at *
    constructor <;> linarith
  -- An admissible `c`.
  have hex : ∃ c : ℝ, 0 ≤ c ∧
      ∀ x a, Q 0 x a - c ≤ pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a - γ * c := by
    refine ⟨(∑ x, ∑ a, |Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a|) / (1 - γ),
      div_nonneg (sum_nonneg fun x _ => sum_nonneg fun a _ => abs_nonneg _) (by linarith),
      fun x a => ?_⟩
    have h1 : |Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a| ≤
        ∑ x, ∑ a, |Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a| :=
      (single_le_sum (f := fun a => |Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a|)
        (fun a _ => abs_nonneg _) (mem_univ a)).trans
        (single_le_sum (f := fun x => ∑ a, |Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a|)
          (fun x _ => sum_nonneg fun a _ => abs_nonneg _) (mem_univ x))
    have h2 := le_abs_self (Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a)
    have h3 : (1 - γ) * ((∑ x, ∑ a, |Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a|) /
        (1 - γ)) = ∑ x, ∑ a, |Q 0 x a - pengTarget M γ lam (μ 0) (Q 0) (Q 0) x a| := by
      field_simp
    nlinarith
  refine ⟨hex, hbounds, fun x a => ?_⟩
  obtain ⟨c, hc0, hc⟩ := hex
  set e0 := univ.sup' univ_nonempty fun x => univ.sup' univ_nonempty fun a =>
    Qs x a - Q 0 x a + c
  have hlow : Tendsto (fun k => -(β ^ k * c)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const c
    simpa using this.neg
  have hup : Tendsto (fun k => ρ ^ k * e0 - β ^ k * c) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const e0
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const c
    simpa using h1.sub h2
  have hdiff : Tendsto (fun k => Qs x a - Q k x a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k => (hbounds c hc0 hc k x a).1)
      (fun k => (hbounds c hc0 hc k x a).2)
  have := (tendsto_const_nhds (x := Qs x a)).sub hdiff
  simpa using this

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
