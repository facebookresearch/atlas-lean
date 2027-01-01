/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Value iteration anchored at its start

Without discount the Bellman operator is only nonexpansive in the maximum norm: value iteration can
oscillate for ever. When a fixed point exists, averaging each update with the start gives a bound on
the residual. The anchored iteration (`anchoredIter`) starts at `x₀` and sets `x_{k+1} = (2 / (k +
2)) x₀ + (1 - 2 / (k + 2)) T x_k`.

* `anchoredIter_residual_le`: for a nonexpansive map `T` of a real normed space with a fixed point
  `x*`, the iterates stay within `‖x₀ - x*‖` of `x*`, and the residual satisfies
  `‖x_k - T x_k‖ ≤ 8 ‖x₀ - x*‖ / (k + 2)`.
* `anchoredValueIteration_residual_le`: the same bound for the Bellman optimality operator and the
  Bellman operator of a policy of a finite decision process with discount `0 ≤ γ ≤ 1`, in the
  maximum norm, whenever the operator has a fixed point.
* `swap_valueIteration_anchored`: two states that exchange their places, with reward `0` and no
  discount (`swapMDP`). Value iteration from `(1, 0)` has residual `1` at every step, while the
  anchored iterates are `((m + 1) / (2m + 1), m / (2m + 1))` at the times `2m` and `2m + 1`, with
  residual `1 / (2m + 1)` at the time `2m`.

The proof for nonexpansive maps: with `R = ‖x₀ - x*‖`, each iterate is a convex combination of `x₀`
and the image of the previous iterate, so it stays within `R` of `x*`, and `‖T x_k - x₀‖ ≤ 2R`. The
steps `d_k = ‖x_{k+1} - x_k‖` satisfy `d_0 = 0` and `d_{k+1} ≤ 4R / ((k + 2)(k + 3)) + ((k + 1) /
(k + 3)) d_k`, so `d_k ≤ 4Rk / ((k + 1)(k + 2))`; finally `x_k - T x_k = (x_k - x_{k+1}) + (2 / (k +
2)) (x₀ - T x_k)`. The Bellman operators are nonexpansive in the maximum norm for `0 ≤ γ ≤ 1`.

## References

* J. Lee and E. K. Ryu, *Accelerating Value Iteration with Anchoring*, Advances in Neural
  Information Processing Systems (NeurIPS), 2023, Theorems 1, 2 and 3 (not read; unverified)
* B. Halpern, *Fixed Points of Nonexpanding Maps*, Bulletin of the American Mathematical Society 73,
  1967 (not read; unverified)
* S. Sabach and S. Shtern, *A first order method for solving convex bilevel optimization problems*,
  SIAM Journal on Optimization 27, 2017 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.AnchoredValueIteration

/-! ### The anchored iteration -/

/-- **Iteration anchored at its start.** For a real vector space $X$, a map $T : X \to X$ and a
start $x_0 \in X$, the iterates are $x_0$ and $x_{k+1} = \frac{2}{k + 2} x_0 + \bigl(1 -
\frac{2}{k + 2}\bigr) T x_k$ for $k \ge 0$; so $x_1 = x_0$.

Source: the anchored iteration of B. Halpern, *Fixed Points of Nonexpanding Maps*, Bulletin of the
American Mathematical Society 73, 1967 (not read; unverified), with the coefficients $2/(k + 2)$. -/
noncomputable def anchoredIter {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (x₀ : X) :
    ℕ → X
  | 0 => x₀
  | k + 1 => (2 / ((k : ℝ) + 2)) • x₀ + (1 - 2 / ((k : ℝ) + 2)) • T (anchoredIter T x₀ k)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- The iterates stay in the ball of radius `‖x₀ - xs‖` around the fixed point.
private theorem norm_anchoredIter_sub_le {T : X → X} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {xs : X} (hxs : T xs = xs) (x₀ : X) :
    ∀ k, ‖anchoredIter T x₀ k - xs‖ ≤ ‖x₀ - xs‖ := by
  intro k
  induction k with
  | zero => simp [anchoredIter]
  | succ k ih =>
    set l : ℝ := 2 / ((k : ℝ) + 2)
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have e : anchoredIter T x₀ (k + 1) - xs =
        l • (x₀ - xs) + (1 - l) • (T (anchoredIter T x₀ k) - T xs) := by
      simp only [anchoredIter, hxs, smul_sub, sub_smul, one_smul, l]
      abel
    rw [e]
    calc ‖l • (x₀ - xs) + (1 - l) • (T (anchoredIter T x₀ k) - T xs)‖
        ≤ ‖l • (x₀ - xs)‖ + ‖(1 - l) • (T (anchoredIter T x₀ k) - T xs)‖ := norm_add_le _ _
      _ = l * ‖x₀ - xs‖ + (1 - l) * ‖T (anchoredIter T x₀ k) - T xs‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hl0, Real.norm_of_nonneg (by linarith)]
      _ ≤ l * ‖x₀ - xs‖ + (1 - l) * ‖x₀ - xs‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hT _ _).trans ih) (by linarith))
      _ = ‖x₀ - xs‖ := by ring

-- The steps: `‖x (k + 1) - x k‖ ≤ 4 R k / ((k + 1) (k + 2))` with `R = ‖x₀ - xs‖`.
private theorem norm_anchoredIter_succ_sub_le {T : X → X} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {xs : X} (hxs : T xs = xs) (x₀ : X) :
    ∀ k : ℕ, ‖anchoredIter T x₀ (k + 1) - anchoredIter T x₀ k‖ ≤
      4 * ‖x₀ - xs‖ * k / ((k + 1) * (k + 2)) := by
  set R := ‖x₀ - xs‖
  have hR : 0 ≤ R := norm_nonneg _
  -- `‖T x_k - x₀‖ ≤ 2 R`.
  have hTx : ∀ k, ‖T (anchoredIter T x₀ k) - x₀‖ ≤ 2 * R := fun k ↦ by
    calc ‖T (anchoredIter T x₀ k) - x₀‖ = ‖(T (anchoredIter T x₀ k) - T xs) + (xs - x₀)‖ := by
          rw [hxs]; congr 1; abel
      _ ≤ ‖T (anchoredIter T x₀ k) - T xs‖ + ‖xs - x₀‖ := norm_add_le _ _
      _ ≤ R + R :=
          add_le_add ((hT _ _).trans (norm_anchoredIter_sub_le hT hxs x₀ k))
            (by rw [norm_sub_rev])
      _ = 2 * R := by ring
  intro k
  induction k with
  | zero => simp [anchoredIter]
  | succ k ih =>
    set l : ℝ := 2 / ((k : ℝ) + 2)
    set l' : ℝ := 2 / ((k : ℝ) + 1 + 2)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : anchoredIter T x₀ (k + 1 + 1) - anchoredIter T x₀ (k + 1) =
        (l - l') • (T (anchoredIter T x₀ k) - x₀) +
          (1 - l') • (T (anchoredIter T x₀ (k + 1)) - T (anchoredIter T x₀ k)) := by
      have h1 : anchoredIter T x₀ (k + 1 + 1) =
          l' • x₀ + (1 - l') • T (anchoredIter T x₀ (k + 1)) := by
        simp only [anchoredIter, l']; push_cast; ring_nf
      have h2 : anchoredIter T x₀ (k + 1) = l • x₀ + (1 - l) • T (anchoredIter T x₀ k) := rfl
      rw [h1, h2]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hll : l - l' = 2 / ((k + 2) * (k + 3)) := by
      simp only [l, l']; field_simp; ring
    have hl' : 1 - l' = (k + 1) / (k + 3) := by
      simp only [l']; field_simp; ring
    have hll0 : 0 ≤ l - l' := by rw [hll]; positivity
    have hl'0 : 0 ≤ 1 - l' := by rw [hl']; positivity
    rw [e]
    calc ‖(l - l') • (T (anchoredIter T x₀ k) - x₀) +
            (1 - l') • (T (anchoredIter T x₀ (k + 1)) - T (anchoredIter T x₀ k))‖
        ≤ (l - l') * ‖T (anchoredIter T x₀ k) - x₀‖ +
            (1 - l') * ‖T (anchoredIter T x₀ (k + 1)) - T (anchoredIter T x₀ k)‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hll0, Real.norm_of_nonneg hl'0]
      _ ≤ (l - l') * (2 * R) + (1 - l') * (4 * R * k / ((k + 1) * (k + 2))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hTx k) hll0)
            (mul_le_mul_of_nonneg_left ((hT _ _).trans ih) hl'0)
      _ = 4 * R * ((k + 1 : ℕ) : ℝ) / ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2)) := by
          rw [hll, hl']
          push_cast
          field_simp
          ring

/-! ### Nonexpansive maps -/

/-- **Iterates of a nonexpansive map with a fixed point $x^*$, anchored at their start $x_0$, stay
within $\|x_0 - x^*\|$ of $x^*$ and have residual at most $8 \|x_0 - x^*\|/(k + 2)$.** Let $X$ be a
real normed space and $T : X \to X$ nonexpansive, $\|Tx - Ty\| \le \|x - y\|$, with a fixed point
$x^* = Tx^*$. From $x_0 \in X$ let $x_{k+1} = \frac{2}{k + 2} x_0 + \bigl(1 - \frac{2}{k + 2}\bigr)
T x_k$, and let $R = \|x_0 - x^*\|$. Then for every $k \ge 0$:

1. $\|x_k - x^*\| \le R$;
2. $\|x_k - Tx_k\| \le \frac{8R}{k + 2}$.

Source: The anchored iteration is from B. Halpern, *Fixed Points of Nonexpanding Maps*, Bulletin of
the American Mathematical Society 73, 1967 (not read; unverified), who studies convergence without a
rate. For the coefficients $2/(k+2)$, a residual bound of order $1/k$ is in S. Sabach and S. Shtern,
*A first order method for solving convex bilevel optimization problems*, SIAM Journal on
Optimization 27, 2017 (not read; unverified). Derived here: the proof of the bound with constant $8$
in any real normed space. -/
theorem anchoredIter_residual_le {T : X → X} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) {xs : X}
    (hxs : T xs = xs) (x₀ : X) (k : ℕ) :
    ‖anchoredIter T x₀ k - xs‖ ≤ ‖x₀ - xs‖ ∧
    ‖anchoredIter T x₀ k - T (anchoredIter T x₀ k)‖ ≤ 8 * ‖x₀ - xs‖ / (k + 2) := by
  refine ⟨norm_anchoredIter_sub_le hT hxs x₀ k, ?_⟩
  set R := ‖x₀ - xs‖
  have hR : 0 ≤ R := norm_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set l : ℝ := 2 / ((k : ℝ) + 2)
  have hl0 : 0 ≤ l := by positivity
  -- `x_k - T x_k = (x_k - x_{k+1}) + l (x₀ - T x_k)`.
  have e : anchoredIter T x₀ k - T (anchoredIter T x₀ k) =
      (anchoredIter T x₀ k - anchoredIter T x₀ (k + 1)) + l • (x₀ - T (anchoredIter T x₀ k)) := by
    have h : anchoredIter T x₀ (k + 1) = l • x₀ + (1 - l) • T (anchoredIter T x₀ k) := rfl
    rw [h]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hstep := norm_anchoredIter_succ_sub_le hT hxs x₀ k
  have hTx : ‖x₀ - T (anchoredIter T x₀ k)‖ ≤ 2 * R := by
    calc ‖x₀ - T (anchoredIter T x₀ k)‖ = ‖(x₀ - xs) + (T xs - T (anchoredIter T x₀ k))‖ := by
          rw [hxs]; congr 1; abel
      _ ≤ ‖x₀ - xs‖ + ‖T xs - T (anchoredIter T x₀ k)‖ := norm_add_le _ _
      _ ≤ R + R := add_le_add le_rfl ((hT _ _).trans (by
          rw [norm_sub_rev]; exact norm_anchoredIter_sub_le hT hxs x₀ k))
      _ = 2 * R := by ring
  rw [e]
  calc ‖(anchoredIter T x₀ k - anchoredIter T x₀ (k + 1)) + l • (x₀ - T (anchoredIter T x₀ k))‖
      ≤ ‖anchoredIter T x₀ (k + 1) - anchoredIter T x₀ k‖ + l * (2 * R) := by
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_sub_rev _ _)) ?_)
        rw [norm_smul, Real.norm_of_nonneg hl0]
        exact mul_le_mul_of_nonneg_left hTx hl0
    _ ≤ 4 * R * k / ((k + 1) * (k + 2)) + l * (2 * R) := add_le_add hstep le_rfl
    _ ≤ 8 * R / (k + 2) := by
        have h1 : 4 * R * k / ((k + 1) * (k + 2)) ≤ 4 * R / (k + 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hR hk]
        have h2 : l * (2 * R) = 4 * R / (k + 2) := by simp only [l]; field_simp; ring
        have h3 : 8 * R / (k + 2) = 4 * R / (k + 2) + 4 * R / (k + 2) := by ring
        linarith

/-! ### Bellman operators -/

-- A pointwise bound `|T V s - T W s| ≤ γ d` whenever `|V - W| ≤ d`, with `γ ≤ 1`, makes `T`
-- nonexpansive for the maximum norm.
private theorem nonexpansive_of_abs_le {S : Type*} [Fintype S] {T : (S → ℝ) → S → ℝ} {γ : ℝ}
    (hγ1 : γ ≤ 1)
    (hT : ∀ (V W : S → ℝ) (d : ℝ), (∀ s, |V s - W s| ≤ d) → ∀ s, |T V s - T W s| ≤ γ * d)
    (V W : S → ℝ) : ‖T V - T W‖ ≤ ‖V - W‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s ↦ ?_
  have h : ∀ s', |V s' - W s'| ≤ ‖V - W‖ := fun s' ↦ by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (V - W) s'
  rw [Pi.sub_apply, Real.norm_eq_abs]
  calc |T V s - T W s| ≤ γ * ‖V - W‖ := hT V W _ h s
    _ ≤ 1 * ‖V - W‖ := mul_le_mul_of_nonneg_right hγ1 (norm_nonneg _)
    _ = ‖V - W‖ := one_mul _

/-- **Value iteration anchored at its start $V_0$, for a finite decision process with $0 \le \gamma
\le 1$ whose Bellman operator has a fixed point $V^*$, has residual at most $8 \max_s |V_0(s) -
V^*(s)|/(k + 2)$.** Let $M$ be a decision process with a finite set of states $S$, a nonempty finite
set of actions, real rewards and transition probabilities ($P(s, a, \cdot)$ a probability vector),
and a discount $0 \le \gamma \le 1$. We read a maximum of absolute values over an empty state set as
$0$. Let $T$ be either its Bellman optimality operator $(TV)(s) = \max_a \bigl(r(s, a) + \gamma
\sum_{s'} P(s, a, s') V(s')\bigr)$ or the Bellman operator $(TV)(s) = r(s, \pi(s)) + \gamma
\sum_{s'} P(s, \pi(s), s') V(s')$ of a deterministic policy $\pi$, and assume that $T$ has a fixed
point $V^*$. From $V_0$ let $V_{k+1} = \frac{2}{k + 2} V_0 + \bigl(1 - \frac{2}{k + 2}\bigr) T V_k$.
Then for every $k \ge 0$, $$\max_s |V_k(s) - (TV_k)(s)| \le \frac{8}{k + 2} \max_s |V_0(s) -
V^*(s)|.$$

Source: The anchored iteration is from B. Halpern, *Fixed Points of Nonexpanding Maps*, Bulletin of
the American Mathematical Society 73, 1967 (not read; unverified). For the Bellman optimality
operator and the Bellman operator of a policy, J. Lee and E. K. Ryu, *Accelerating Value Iteration
with Anchoring*, NeurIPS 2023, give residual bounds with coefficients $\beta_k = 1/\sum_{i=0}^k
\gamma^{-2i}$: Theorems 1 and 2 for $0 < \gamma < 1$ and Theorem 3 for $\gamma = 1$ with a fixed
point and $V_0 \le TV_0$ (not read; unverified). Derived here: the bound with constant $8$ for the
coefficients $2/(k+2)$ for every $0 \le \gamma \le 1$ for which the operator has a fixed point, with
its proof. -/
theorem anchoredValueIteration_residual_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (V₀ : S → ℝ) :
    (∀ Vs : S → ℝ, bellman M γ Vs = Vs → ∀ k : ℕ,
      ‖anchoredIter (bellman M γ) V₀ k - bellman M γ (anchoredIter (bellman M γ) V₀ k)‖ ≤
        8 * ‖V₀ - Vs‖ / (k + 2)) ∧
    ∀ (π : S → A) (Vs : S → ℝ), policyBellman M γ π Vs = Vs → ∀ k : ℕ,
      ‖anchoredIter (policyBellman M γ π) V₀ k -
          policyBellman M γ π (anchoredIter (policyBellman M γ π) V₀ k)‖ ≤
        8 * ‖V₀ - Vs‖ / (k + 2) := by
  refine ⟨fun Vs hVs k ↦ ?_, fun π Vs hVs k ↦ ?_⟩
  · exact (anchoredIter_residual_le (nonexpansive_of_abs_le hγ1
      fun V W d h s ↦ abs_bellman_sub_le hM hγ0 h s) hVs V₀ k).2
  · exact (anchoredIter_residual_le (nonexpansive_of_abs_le hγ1
      fun V W d h s ↦ abs_policyBellman_sub_le hM hγ0 π h s) hVs V₀ k).2

/-! ### Two states that exchange their places -/

/-- **Two states that exchange their places.** The process with the states $0$ and $1$, one action,
reward $0$, and transition probability $1$ from each state to the other one.

Source: introduced here. -/
noncomputable def swapMDP : MDP (Fin 2) Unit ℝ :=
  ⟨fun _ _ ↦ 0, fun s _ s' ↦ if s' = s then 0 else 1⟩

-- The Bellman operator without discount exchanges the two values.
private theorem bellman_swapMDP (V : Fin 2 → ℝ) : bellman swapMDP 1 V = ![V 1, V 0] := by
  funext s
  fin_cases s <;> simp [bellman, qValue, swapMDP, Fin.sum_univ_two]

-- A vector of `Fin 2` whose coordinates have absolute value `c` has norm `c`.
private theorem norm_eq_of_abs_eq {v : Fin 2 → ℝ} {c : ℝ} (h0 : |v 0| = c) (h1 : |v 1| = c) :
    ‖v‖ = c := by
  have hc : 0 ≤ c := h0 ▸ abs_nonneg _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hc).2 fun i ↦ ?_) ?_
  · fin_cases i <;> simp [Real.norm_eq_abs, h0, h1]
  · have := norm_le_pi_norm v 0
    rwa [Real.norm_eq_abs, h0] at this

-- The anchored iterates at even and odd times: `((m + 1) / (2 m + 1), m / (2 m + 1))`.
private theorem anchoredIter_swap (m : ℕ) :
    anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m) =
        ![((m : ℝ) + 1) / (2 * m + 1), m / (2 * m + 1)] ∧
      anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m + 1) =
        ![((m : ℝ) + 1) / (2 * m + 1), m / (2 * m + 1)] := by
  -- From the even time to the next odd time.
  have hodd : ∀ m : ℕ, anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m) =
      ![((m : ℝ) + 1) / (2 * m + 1), m / (2 * m + 1)] →
      anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m + 1) =
        ![((m : ℝ) + 1) / (2 * m + 1), m / (2 * m + 1)] := by
    intro m h
    rw [anchoredIter, h, bellman_swapMDP]
    funext i
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    fin_cases i <;> simp <;> field_simp <;> ring
  induction m with
  | zero =>
    have h0 : anchoredIter (bellman swapMDP 1) ![1, 0] (2 * 0) =
        ![(((0 : ℕ) : ℝ) + 1) / (2 * ((0 : ℕ) : ℝ) + 1),
          ((0 : ℕ) : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1)] := by
      funext i
      fin_cases i <;> simp [anchoredIter]
    exact ⟨h0, hodd 0 h0⟩
  | succ m ih =>
    have heven : anchoredIter (bellman swapMDP 1) ![1, 0] (2 * (m + 1)) =
        ![(((m + 1 : ℕ) : ℝ) + 1) / (2 * ((m + 1 : ℕ) : ℝ) + 1),
          ((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)] := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, anchoredIter, ih.2, bellman_swapMDP]
      funext i
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      fin_cases i <;> simp <;> field_simp <;> ring
    exact ⟨heven, hodd (m + 1) heven⟩

/-- **With two states that exchange their places, reward $0$ and no discount, value iteration from
$(1, 0)$ keeps the residual $1$, and the anchored iteration from $(1, 0)$ has the residual $1/(2m +
1)$ after $2m$ steps.** Consider two states, one action, reward $0$, no discount, and transitions
that move each state to the other, so that the Bellman operator is $T(a, b) = (b, a)$. Value
iteration $V_{k+1} = TV_k$ from $V_0 = (1, 0)$, and the anchored iteration $W_{k+1} = \frac{2}{k +
2} W_0 + \bigl(1 - \frac{2}{k + 2}\bigr) T W_k$ from $W_0 = (1, 0)$, satisfy:

1. $\max_s |V_k(s) - (TV_k)(s)| = 1$ for every $k$;
2. $W_{2m} = W_{2m+1} = \bigl(\frac{m + 1}{2m + 1}, \frac{m}{2m + 1}\bigr)$ for every $m$;
3. $\max_s |W_{2m}(s) - (TW_{2m})(s)| = \frac{1}{2m + 1}$ for every $m$.

Source: derived here: the example and the proof. -/
theorem swap_valueIteration_anchored :
    (∀ k : ℕ, ‖(bellman swapMDP 1)^[k] ![1, 0] -
        bellman swapMDP 1 ((bellman swapMDP 1)^[k] ![1, 0])‖ = 1) ∧
    ∀ m : ℕ, anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m) =
        ![((m : ℝ) + 1) / (2 * m + 1), m / (2 * m + 1)] ∧
      anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m + 1) =
        ![((m : ℝ) + 1) / (2 * m + 1), m / (2 * m + 1)] ∧
      ‖anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m) -
          bellman swapMDP 1 (anchoredIter (bellman swapMDP 1) ![1, 0] (2 * m))‖ =
        1 / (2 * m + 1) := by
  refine ⟨fun k ↦ ?_, fun m ↦ ⟨(anchoredIter_swap m).1, (anchoredIter_swap m).2, ?_⟩⟩
  · -- Plain value iteration alternates between `(1, 0)` and `(0, 1)`.
    have halt : ∀ k, (bellman swapMDP 1)^[k] ![1, 0] = ![1, 0] ∨
        (bellman swapMDP 1)^[k] ![1, 0] = ![0, 1] := by
      intro k
      induction k with
      | zero => left; rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · right; rw [h, bellman_swapMDP]; funext i; fin_cases i <;> simp
        · left; rw [h, bellman_swapMDP]; funext i; fin_cases i <;> simp
    rcases halt k with h | h <;> rw [h, bellman_swapMDP] <;>
      exact norm_eq_of_abs_eq (by simp) (by simp)
  · rw [(anchoredIter_swap m).1, bellman_swapMDP]
    have hm : (0 : ℝ) < 2 * m + 1 := by positivity
    refine norm_eq_of_abs_eq ?_ ?_
    · simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show ((m : ℝ) + 1) / (2 * m + 1) - m / (2 * m + 1) = 1 / (2 * m + 1) by
        field_simp; ring]
      exact abs_of_pos (by positivity)
    · simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (m : ℝ) / (2 * m + 1) - (m + 1) / (2 * m + 1) = -(1 / (2 * m + 1)) by
        field_simp; ring, abs_neg]
      exact abs_of_pos (by positivity)

end Cslib.Algorithms.Lean.MarkovDecision.AnchoredValueIteration
