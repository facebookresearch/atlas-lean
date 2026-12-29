/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex
import Mathlib.Tactic

/-!
# The exact price of the square loss on a ball

A forecaster predicts a point, then sees a point of the unit ball and pays the squared distance. How
much more than the best fixed point must it pay, and does the dimension matter? Exactly $V_T$ below,
in every real inner product space other than $\{0\}$, the line included.

In each of the rounds $t = 0, \dots, T - 1$ the forecaster predicts $x_t$ in a real inner product
space $E$ from $y_0, \dots, y_{t-1}$, then sees $y_t$ with $\|y_t\| \le 1$ and pays $\|x_t -
y_t\|^2$. Its regret is measured against the best fixed point of $E$ in hindsight, through the
infimum over $u \in E$ of $\sum_t \|u - y_t\|^2$. Let $c_0 = 1/T$ and $c_{k+1} = c_k + c_k^2$, and
$V_T = c_0 + \dots + c_{T-1}$, with $V_0 = 0$.

* `Strategy`: a deterministic forecaster, from the earlier points to a prediction.
* `play`: the prediction of a forecaster in round $t$.
* `regret`: the regret against the best fixed point in hindsight.
* `coef`: the coefficients $c_k$.
* `minimaxValue`: the value $V_T$.
* `minimaxStrategy`: the forecaster that predicts $c_{T-1-t} (y_0 + \dots + y_{t-1})$ in round $t$.
* `regret_eq`: the infimum of the total loss of a fixed point is $\sum_t \|y_t\|^2 - \|y_0 + \dots +
  y_{T-1}\|^2 / T$, with the quotient read as $0$ for $T = 0$.
* `regret_minimaxStrategy_le`: in every real inner product space, this forecaster has regret at most
  $V_T$ against every sequence of $T$ points of the unit ball.
* `exists_regret_ge`: in every real inner product space with a unit vector, every deterministic
  forecaster has regret at least $V_T$ against some sequence of $T$ unit vectors.
* `isLeast_guaranteedRegret`: in every real inner product space with a unit vector, the least regret
  that a deterministic forecaster can guarantee against points of the unit ball is exactly $V_T$.
* `minimaxValue_facts`: $V_0 = 0$, $V_1 = 1$, $V_2 = 5/4$; $c_k \le 1/(T - k)$ for $k < T$; for
  $1 \le t < T$ the coefficient of the sum of the earlier points in round $t$ is smaller than $1/t$,
  the coefficient of their mean; and $V_T \le 1 + \log T$ for every $T$, where $\log 0 = 0$ makes
  the case $T = 0$ true.

**Reading.** Against points of the unit ball, the least regret that a deterministic forecaster can
guarantee in $T$ rounds is $V_T$, at most $1 + \log T$, and the same on the line as in every higher
dimension. In every round after the first, the forecaster that attains it multiplies the sum of the
past points by a coefficient smaller than that of their mean. Following the mean of the past points,
with the prediction $0$ in round $0$, has regret $3$ on the two opposite points $1, -1$ of the line,
as a test computes, while $V_2 = 5/4$.

## References

* E. Takimoto and M. K. Warmuth, *The minimax strategy for Gaussian density estimation*, Proceedings
  of the 13th Annual Conference on Computational Learning Theory (COLT 2000), 2000.
* W. M. Koolen, A. Malek and P. L. Bartlett, *Efficient minimax strategies for square loss games*,
  Advances in Neural Information Processing Systems 27 (NIPS 2014).

-/

@[expose] public section

open Finset MathlibExt.Analysis.Convex
open scoped InnerProductSpace

namespace Cslib.MachineLearning.SquareLossBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Deterministic forecaster.** For a set $E$, a map that sends each $t \ge 0$ and each list
$y_0, \dots, y_{t-1}$ of elements of $E$, the points seen before round $t$, to the prediction of
round $t$.

Source: in substance the forecasters of E. Takimoto and M. K. Warmuth, *The minimax strategy for
Gaussian density estimation*, Proceedings of the 13th Annual Conference on Computational Learning
Theory (COLT 2000), 2000; written here as maps from the earlier points to a prediction. -/
abbrev Strategy (E : Type*) := (t : ℕ) → (Fin t → E) → E

/-- **Prediction of a round.** For a forecaster $A$, points $y_0, \dots, y_{T-1}$ and a round
$t < T$, the prediction $x_t = A(t, (y_0, \dots, y_{t-1}))$.

Source: introduced here as notation. -/
def play {T : ℕ} (A : Strategy E) (y : Fin T → E) (t : Fin T) : E :=
  A t fun i : Fin t => y (Fin.castLE t.isLt.le i)

/-- **Regret against the best fixed point in hindsight.** For a real inner product space $E$, a
forecaster and points $y_0, \dots, y_{T-1} \in E$, with $x_t$ the prediction of round $t$, the
number $\sum_{t < T} \|x_t - y_t\|^2 - m$, where $m$ is the infimum over $u \in E$ of
$\sum_{t < T} \|u - y_t\|^2$.

Source: in substance the regret of E. Takimoto and M. K. Warmuth, *The minimax strategy for Gaussian
density estimation*, Proceedings of the 13th Annual Conference on Computational Learning Theory
(COLT 2000), 2000. -/
noncomputable def regret {T : ℕ} (A : Strategy E) (y : Fin T → E) : ℝ :=
  ∑ t, ‖play A y t - y t‖ ^ 2 - ⨅ u : E, ∑ t, ‖u - y t‖ ^ 2

/-- **Coefficients of the minimax forecaster, counted from the end.** For a horizon $T$, $c_0 = 1/T$
(with $1/0 = 0$) and $c_{k+1} = c_k + c_k^2$.

Source: in substance the recursion of E. Takimoto and M. K. Warmuth, *The minimax strategy for
Gaussian density estimation*, Proceedings of the 13th Annual Conference on Computational Learning
Theory (COLT 2000), 2000; written here counted from the last round. -/
noncomputable def coef (T : ℕ) : ℕ → ℝ
  | 0 => 1 / T
  | k + 1 => coef T k + coef T k ^ 2

/-- **The value of the square loss on the ball.** For a horizon $T$,
$V_T = c_0 + c_1 + \dots + c_{T-1}$, with $c_0 = 1/T$ and $c_{k+1} = c_k + c_k^2$; $V_0 = 0$.

Source: in substance the minimax value of E. Takimoto and M. K. Warmuth, *The minimax strategy for
Gaussian density estimation*, Proceedings of the 13th Annual Conference on Computational Learning
Theory (COLT 2000), 2000. -/
noncomputable def minimaxValue (T : ℕ) : ℝ := ∑ k ∈ range T, coef T k

/-- **Minimax forecaster.** For a horizon $T$ and a real inner product space, the forecaster that
predicts in round $t$ the point $c_{T-1-t} (y_0 + \dots + y_{t-1})$, with $c_0 = 1/T$, $c_{k+1} =
c_k + c_k^2$ and $T - 1 - t$ read as $0$ for $t \ge T$; in round $0$ it predicts $0$.

Source: in substance the minimax strategy of E. Takimoto and M. K. Warmuth, *The minimax strategy
for Gaussian density estimation*, Proceedings of the 13th Annual Conference on Computational
Learning Theory (COLT 2000), 2000. -/
noncomputable def minimaxStrategy (T : ℕ) : Strategy E := fun t h => coef T (T - 1 - t) • ∑ i, h i

/-! ### The comparator -/

-- The total squared distance to a point.
private theorem sum_norm_sub_sq {T : ℕ} (y : Fin T → E) (u : E) :
    ∑ t, ‖u - y t‖ ^ 2 = T * ‖u‖ ^ 2 - 2 * ⟪u, ∑ t, y t⟫_ℝ + ∑ t, ‖y t‖ ^ 2 := by
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, inner_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The total loss of a fixed point in hindsight has infimum $\sum_t \|y_t\|^2 - \|y_0 + \dots +
y_{T-1}\|^2/T$.** For a real inner product space $E$, a forecaster and points $y_0, \dots, y_{T-1}
\in E$, with $x_t$ the prediction of round $t$, the regret against the best fixed point in hindsight
is $$\sum_t \|x_t - y_t\|^2 - \sum_t \|y_t\|^2 + \frac{1}{T} \Big\|\sum_t y_t\Big\|^2,$$ with sums
over $t < T$ and the quotient by $0$ read as $0$ for $T = 0$.

Source: in substance in E. Takimoto and M. K. Warmuth, *The minimax strategy for Gaussian density
estimation*, Proceedings of the 13th Annual Conference on Computational Learning Theory (COLT 2000),
2000, where the best fixed point is the mean of the points. Derived here: this form, with the
infimum over $E$ and the convention for $T = 0$, with its proof. -/
theorem regret_eq {T : ℕ} (A : Strategy E) (y : Fin T → E) :
    regret A y = ∑ t, ‖play A y t - y t‖ ^ 2 - (∑ t, ‖y t‖ ^ 2 - ‖∑ t, y t‖ ^ 2 / T) := by
  rw [regret]
  congr 1
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    set S := ∑ t, y t
    have hlow : ∀ u : E, ∑ t, ‖y t‖ ^ 2 - ‖S‖ ^ 2 / T ≤ ∑ t, ‖u - y t‖ ^ 2 := by
      intro u
      rw [sum_norm_sub_sq]
      have h0 : 0 ≤ ‖(T : ℝ) • u - S‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hTr.le, real_inner_smul_left] at h0
      have : ‖S‖ ^ 2 / T ≥ 2 * ⟪u, S⟫_ℝ - T * ‖u‖ ^ 2 := by
        rw [ge_iff_le, le_div_iff₀ hTr]
        nlinarith
      linarith
    apply le_antisymm
    · refine (ciInf_le ⟨∑ t, ‖y t‖ ^ 2 - ‖S‖ ^ 2 / T, ?_⟩ ((T : ℝ)⁻¹ • S)).trans_eq ?_
      · rintro _ ⟨u, rfl⟩
        exact hlow u
      · rw [sum_norm_sub_sq, norm_smul, real_inner_smul_left, Real.norm_of_nonneg (by positivity),
          real_inner_self_eq_norm_sq]
        field_simp
        ring
    · exact le_ciInf hlow

/-! ### Coefficients -/

private theorem coef_nonneg (T k : ℕ) : 0 ≤ coef T k := by
  induction k with
  | zero => simp only [coef]; positivity
  | succ k ih => simp only [coef]; positivity

private theorem coef_le (T : ℕ) : ∀ k, k < T → coef T k ≤ 1 / (T - k) := by
  intro k
  induction k with
  | zero => intro _; simp [coef]
  | succ k ih =>
    intro hk
    have hm : (2 : ℝ) ≤ T - k := by
      have : ((k + 2 : ℕ) : ℝ) ≤ T := by exact_mod_cast hk
      push_cast at this
      linarith
    have h1 := ih (by omega)
    have h0 := coef_nonneg T k
    simp only [coef]
    push_cast
    set m : ℝ := T - k
    have hm0 : 0 < m := by linarith
    calc coef T k + coef T k ^ 2 ≤ 1 / m + (1 / m) ^ 2 := by gcongr
      _ ≤ 1 / (m - 1) := by
          have hm1 : 0 < m - 1 := by linarith
          rw [div_pow, one_pow, ← sub_nonneg]
          have e : 1 / (m - 1) - (1 / m + 1 / m ^ 2) = 1 / (m ^ 2 * (m - 1)) := by
            field_simp
            ring
          rw [e]
          positivity
      _ = 1 / (T - (k + 1)) := by simp only [m]; ring_nf


/-! ### The upper bound -/

omit [InnerProductSpace ℝ E] in
-- The points extended by zero to all of `ℕ`.
private noncomputable def ext {T : ℕ} (y : Fin T → E) (k : ℕ) : E :=
  if hk : k < T then y ⟨k, hk⟩ else 0

omit [InnerProductSpace ℝ E] in
-- The sum of the first `t` points as a sum over `range t`.
private theorem sum_prefix {T : ℕ} (y : Fin T → E) {t : ℕ} (ht : t ≤ T) :
    ∑ i : Fin t, y (Fin.castLE ht i) = ∑ k ∈ range t, ext y k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ext y k) t]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ext, dite_eq_left (lt_of_lt_of_le i.isLt ht)]
  rfl

-- The regret as a sum of round terms plus the final term.
private theorem regret_eq_sum {T : ℕ} (A : Strategy E) (y : Fin T → E) :
    regret A y = ∑ t, (‖play A y t‖ ^ 2 - 2 * ⟪play A y t, y t⟫_ℝ) + ‖∑ t, y t‖ ^ 2 / T := by
  rw [regret_eq]
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

-- The coefficient of the potential after `n` rounds.
private theorem coef_step {T n : ℕ} (hn : n < T) :
    coef T (T - n) = coef T (T - (n + 1)) + coef T (T - (n + 1)) ^ 2 := by
  rw [show T - n = T - (n + 1) + 1 by omega]
  rfl

/-- **The minimax forecaster has regret at most $V_T$ against points of the unit ball.** For a real
inner product space $E$, a horizon $T \ge 0$ and points $y_0, \dots, y_{T-1} \in E$ with
$\|y_t\| \le 1$, the forecaster that predicts $c_{T-1-t} (y_0 + \dots + y_{t-1})$ in round $t$, with
$c_0 = 1/T$ and $c_{k+1} = c_k + c_k^2$, has regret against the best fixed point in hindsight at
most $V_T = c_0 + \dots + c_{T-1}$.

Source: in substance E. Takimoto and M. K. Warmuth, *The minimax strategy for Gaussian density
estimation*, Proceedings of the 13th Annual Conference on Computational Learning Theory (COLT
2000), 2000. -/
theorem regret_minimaxStrategy_le {T : ℕ} (y : Fin T → E) (hy : ∀ t, ‖y t‖ ≤ 1) :
    regret (minimaxStrategy T) y ≤ minimaxValue T := by
  set Y : ℕ → E := fun n => ∑ k ∈ range n, ext y k with hY
  set β : ℕ → ℝ := fun n => coef T (T - n) with hβ
  have hext : ∀ k, ‖ext y k‖ ≤ 1 := by
    intro k
    unfold ext
    split_ifs
    · exact hy _
    · simp
  have hplay : ∀ t : Fin T, play (minimaxStrategy T) y t = β (t + 1) • Y t := by
    intro t
    simp only [play, minimaxStrategy, hβ, hY, sum_prefix y t.isLt.le]
    congr 2
    omega
  have hsum : ∑ t, y t = Y T := by
    simp only [hY]
    rw [← Fin.sum_univ_eq_sum_range (fun k => ext y k) T]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ext, dite_eq_left t.isLt]
  have hround : ∑ t : Fin T, (‖play (minimaxStrategy T) y t‖ ^ 2 -
      2 * ⟪play (minimaxStrategy T) y t, y t⟫_ℝ) = ∑ k ∈ range T,
        (‖β (k + 1) • Y k‖ ^ 2 - 2 * ⟪β (k + 1) • Y k, ext y k⟫_ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ‖β (k + 1) • Y k‖ ^ 2 -
      2 * ⟪β (k + 1) • Y k, ext y k⟫_ℝ) T]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hplay t]
    simp only [ext, dite_eq_left t.isLt]
  have key : ∀ n ≤ T, ∑ k ∈ range n, (‖β (k + 1) • Y k‖ ^ 2 - 2 * ⟪β (k + 1) • Y k, ext y k⟫_ℝ)
      + β n * ‖Y n‖ ^ 2 ≤ ∑ k ∈ range n, β (k + 1) := by
    intro n
    induction n with
    | zero => intro _; simp [hY]
    | succ n ih =>
      intro hn
      have hnT : n < T := hn
      have hb := coef_nonneg T (T - (n + 1))
      have hstep := coef_step hnT
      have hYn : Y (n + 1) = Y n + ext y n := by simp only [hY, sum_range_succ]
      have hy2 : ‖ext y n‖ ^ 2 ≤ 1 := by
        have := hext n
        nlinarith [norm_nonneg (ext y n)]
      rw [sum_range_succ, sum_range_succ, hYn]
      have := ih hnT.le
      simp only [hβ] at this hstep ⊢
      rw [norm_smul, real_inner_smul_left, norm_add_sq_real, Real.norm_of_nonneg hb]
      nlinarith
  have hT := key T le_rfl
  rw [regret_eq_sum, hround, hsum]
  have hβT : β T = 1 / T := by simp [hβ, coef]
  rw [hβT] at hT
  have hval : ∑ k ∈ range T, β (k + 1) = minimaxValue T := by
    rw [minimaxValue, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hβ]
    congr 1
    have := Finset.mem_range.1 hk
    omega
  rw [hval] at hT
  calc _ = ∑ k ∈ range T, (‖β (k + 1) • Y k‖ ^ 2 - 2 * ⟪β (k + 1) • Y k, ext y k⟫_ℝ) +
        1 / T * ‖Y T‖ ^ 2 := by ring
    _ ≤ minimaxValue T := hT


/-! ### The lower bound -/

open Classical in
-- The adversary's point: the unit vector in the direction of `β Y - x`, or `e` if it is zero.
private noncomputable def advPoint (e : E) (β : ℝ) (Y x : E) : E :=
  if β • Y - x = 0 then e else ‖β • Y - x‖⁻¹ • (β • Y - x)

private theorem norm_advPoint {e : E} (he : ‖e‖ = 1) (β : ℝ) (Y x : E) :
    ‖advPoint e β Y x‖ = 1 := by
  unfold advPoint
  split_ifs with h
  · exact he
  · exact norm_smul_inv_norm h

private theorem inner_advPoint (e : E) (β : ℝ) (Y x : E) :
    ⟪β • Y - x, advPoint e β Y x⟫_ℝ = ‖β • Y - x‖ := by
  unfold advPoint
  split_ifs with h
  · rw [h, inner_zero_left, norm_zero]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖β • Y - x‖ ≠ 0 := norm_ne_zero_iff.2 h
    field_simp

-- The points of the adversary against the strategy `A`, round after round.
private noncomputable def advHist (T : ℕ) (e : E) (A : Strategy E) : (k : ℕ) → (Fin k → E)
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (advHist T e A k)
      (advPoint e (coef T (T - (k + 1))) (∑ i, advHist T e A k i) (A k (advHist T e A k)))

-- The history of length `n` extends the history of length `t ≤ n`.
private theorem advHist_castLE (T : ℕ) (e : E) (A : Strategy E) :
    ∀ (n t : ℕ) (h : t ≤ n) (i : Fin t),
      advHist T e A n (Fin.castLE h i) = advHist T e A t i := by
  intro n
  induction n with
  | zero =>
    intro t h i
    obtain rfl : t = 0 := by omega
    exact i.elim0
  | succ n ih =>
    intro t h i
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have h' : t ≤ n := by omega
      have hc : Fin.castLE h i = Fin.castSucc (Fin.castLE h' i) := rfl
      rw [hc]
      simp only [advHist, Fin.snoc_castSucc]
      exact ih t h' i

-- The sum of the first `k` points of the adversary has norm at most `k`.
private theorem norm_sum_advHist_le (T : ℕ) {e : E} (he : ‖e‖ = 1) (A : Strategy E) (k : ℕ) :
    ‖∑ i, advHist T e A k i‖ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [advHist, Fin.sum_snoc]
    calc _ ≤ ‖∑ i, advHist T e A k i‖ + 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_advPoint he]
      _ ≤ (k + 1 : ℕ) := by push_cast; linarith

omit [InnerProductSpace ℝ E] in
-- For a point `z` of the unit ball, `‖x‖² + 2‖z - x‖ ≥ ‖z‖²`.
private theorem norm_sq_le_of_norm_le_one {x z : E} (hz : ‖z‖ ≤ 1) :
    ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * ‖z - x‖ := by
  have h1 : ‖z‖ - ‖x‖ ≤ ‖z - x‖ := norm_sub_norm_le z x
  rcases le_total ‖z‖ ‖x‖ with h | h
  · nlinarith [norm_nonneg z, norm_nonneg (z - x)]
  · nlinarith [norm_nonneg x, norm_nonneg (z - x)]

/-- **In a space with a unit vector, every deterministic forecaster has regret at least $V_T$
against some unit vectors.** For a real inner product space $E$ that contains a unit vector, a
deterministic forecaster and a horizon $T \ge 0$, there are points $y_0, \dots, y_{T-1}$ of norm
$1$, chosen for this forecaster, against which its regret against the best fixed point in hindsight
is at least $V_T = c_0 + \dots + c_{T-1}$, with $c_0 = 1/T$ and $c_{k+1} = c_k + c_k^2$.

Source: in substance E. Takimoto and M. K. Warmuth, *The minimax strategy for Gaussian density
estimation*, Proceedings of the 13th Annual Conference on Computational Learning Theory (COLT
2000), 2000. -/
theorem exists_regret_ge {e : E} (he : ‖e‖ = 1) (A : Strategy E) (T : ℕ) :
    ∃ y : Fin T → E, (∀ t, ‖y t‖ = 1) ∧ minimaxValue T ≤ regret A y := by
  set y : Fin T → E := advHist T e A T with hy
  set Y : ℕ → E := fun n => ∑ i, advHist T e A n i with hY
  set β : ℕ → ℝ := fun n => coef T (T - n) with hβ
  have hplay : ∀ t : Fin T, play A y t = A t (advHist T e A t) := by
    intro t
    simp only [play, hy]
    congr 1
    funext i
    exact advHist_castLE T e A T t t.isLt.le i
  have hyt : ∀ t : Fin T, y t = advPoint e (β (t + 1)) (Y t) (A t (advHist T e A t)) := by
    intro t
    have := advHist_castLE T e A T (t + 1) t.isLt (Fin.last t)
    have hc : Fin.castLE t.isLt (Fin.last (t : ℕ)) = t := Fin.ext rfl
    rw [hc] at this
    rw [hy, this]
    simp only [advHist, Fin.snoc_last, hβ, hY]
  refine ⟨y, fun t => by rw [hyt]; exact norm_advPoint he _ _ _, ?_⟩
  -- the round terms along the adversary's points
  set F : ℕ → ℝ := fun k => ‖A k (advHist T e A k)‖ ^ 2 - 2 * ⟪A k (advHist T e A k),
    advPoint e (β (k + 1)) (Y k) (A k (advHist T e A k))⟫_ℝ with hF
  have hround : ∑ t : Fin T, (‖play A y t‖ ^ 2 - 2 * ⟪play A y t, y t⟫_ℝ) =
      ∑ k ∈ range T, F k := by
    rw [← Fin.sum_univ_eq_sum_range F T]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hplay t, hyt t]
  have hYsucc : ∀ k, Y (k + 1) = Y k + advPoint e (β (k + 1)) (Y k) (A k (advHist T e A k)) := by
    intro k
    simp only [hY, hβ, advHist, Fin.sum_snoc]
  have key : ∀ n ≤ T, ∑ k ∈ range n, β (k + 1) ≤ ∑ k ∈ range n, F k + β n * ‖Y n‖ ^ 2 := by
    intro n
    induction n with
    | zero => intro _; simp [hY]
    | succ n ih =>
      intro hn
      have hnT : n < T := hn
      have hb := coef_nonneg T (T - (n + 1))
      have hstep := coef_step hnT
      -- the coefficient of round `n` is at most `1 / (n + 1)`
      have hcoef : coef T (T - (n + 1)) ≤ 1 / (n + 1) := by
        have := coef_le T (T - (n + 1)) (by omega)
        rwa [show (T : ℝ) - ((T - (n + 1) : ℕ) : ℝ) = n + 1 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
      have hYn : ‖Y n‖ ≤ n := norm_sum_advHist_le T he A n
      have hz : ‖β (n + 1) • Y n‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hb]
        calc coef T (T - (n + 1)) * ‖Y n‖ ≤ 1 / (n + 1) * n := by
              gcongr
          _ ≤ 1 := by
              rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
              linarith
      set x := A n (advHist T e A n)
      set p := advPoint e (β (n + 1)) (Y n) x
      have hp1 : ‖p‖ = 1 := norm_advPoint he _ _ _
      have hpi : ⟪β (n + 1) • Y n - x, p⟫_ℝ = ‖β (n + 1) • Y n - x‖ := inner_advPoint e _ _ _
      have hsq := norm_sq_le_of_norm_le_one (x := x) hz
      rw [sum_range_succ, sum_range_succ, hYsucc n]
      have := ih hnT.le
      have e1 : ‖Y n + p‖ ^ 2 = ‖Y n‖ ^ 2 + 2 * ⟪Y n, p⟫_ℝ + 1 := by
        rw [norm_add_sq_real, hp1]
        ring
      have e2 : ⟪β (n + 1) • Y n - x, p⟫_ℝ = β (n + 1) * ⟪Y n, p⟫_ℝ - ⟪x, p⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left]
      have e3 : ‖β (n + 1) • Y n‖ ^ 2 = β (n + 1) ^ 2 * ‖Y n‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hb, mul_pow]
      simp only [hF]
      simp only [hβ] at this hstep e2 e3 hsq hpi ⊢
      rw [e1]
      nlinarith
  have hT := key T le_rfl
  have hβT : β T = 1 / T := by simp [hβ, coef]
  have hval : ∑ k ∈ range T, β (k + 1) = minimaxValue T := by
    rw [minimaxValue, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hβ]
    congr 1
    have := Finset.mem_range.1 hk
    omega
  rw [hval, hβT] at hT
  rw [regret_eq_sum, hround]
  have hsum : ∑ t, y t = Y T := rfl
  rw [hsum]
  calc minimaxValue T ≤ ∑ k ∈ range T, F k + 1 / T * ‖Y T‖ ^ 2 := hT
    _ = _ := by ring

/-- **In a space with a unit vector, the least regret that a deterministic forecaster can guarantee
against points of the unit ball is $V_T$.** For a real inner product space $E$ that contains a unit
vector and a horizon $T \ge 0$, the least real $c$ such that some deterministic forecaster has
regret at most $c$, against the best fixed point in hindsight, for every sequence of $T$ points of
norm at most $1$, is $V_T = c_0 + \dots + c_{T-1}$, with $c_0 = 1/T$ and $c_{k+1} = c_k + c_k^2$.

Source: in substance E. Takimoto and M. K. Warmuth, *The minimax strategy for Gaussian density
estimation*, Proceedings of the 13th Annual Conference on Computational Learning Theory (COLT 2000),
2000; for predictions and points in the ball, with the value of every sub-game as a quadratic
function of the sum of the points seen, given by a recursion, in substance also in W. M. Koolen, A.
Malek and P. L. Bartlett, *Efficient minimax strategies for square loss games*, Advances in Neural
Information Processing Systems 27 (NIPS 2014). -/
theorem isLeast_guaranteedRegret {e : E} (he : ‖e‖ = 1) (T : ℕ) :
    IsLeast {c : ℝ | ∃ A : Strategy E, ∀ y : Fin T → E, (∀ t, ‖y t‖ ≤ 1) → regret A y ≤ c}
      (minimaxValue T) := by
  refine ⟨⟨minimaxStrategy T, fun y hy => regret_minimaxStrategy_le y hy⟩, ?_⟩
  rintro c ⟨A, hA⟩
  obtain ⟨y, hy1, hy⟩ := exists_regret_ge he A T
  exact hy.trans (hA y fun t => (hy1 t).le)


/-! ### The value -/

/-- **Values and bounds: $V_0 = 0$, $V_1 = 1$, $V_2 = 5/4$, $c_k \le 1/(T - k)$ for $k < T$, the
coefficient of round $t$ is below $1/t$ for $1 \le t < T$, and $V_T \le 1 + \log T$.** With $c_0 =
1/T$, $c_{k+1} = c_k + c_k^2$ and $V_T = c_0 + \dots + c_{T-1}$:

1. $V_0 = 0$, $V_1 = 1$ and $V_2 = 5/4$;
2. $c_k \le 1/(T - k)$ for all $k < T$;
3. for $1 \le t < T$, the coefficient $c_{T-1-t}$ of round $t$ is smaller than $1/t$;
4. $V_T \le 1 + \log T$ for every $T \ge 0$, where $\log 0 = 0$ makes the case $T = 0$ true.

Source: derived here. -/
theorem minimaxValue_facts :
    minimaxValue 0 = 0 ∧ minimaxValue 1 = 1 ∧ minimaxValue 2 = 5 / 4 ∧
      (∀ T k : ℕ, k < T → coef T k ≤ 1 / (T - k)) ∧
      (∀ T t : ℕ, 1 ≤ t → t < T → coef T (T - 1 - t) < 1 / t) ∧
      ∀ T : ℕ, minimaxValue T ≤ 1 + Real.log T := by
  refine ⟨by simp [minimaxValue], by norm_num [minimaxValue, coef],
    by norm_num [minimaxValue, coef, Finset.sum_range_succ], coef_le, ?_, ?_⟩
  · intro T t ht htT
    have h := coef_le T (T - 1 - t) (by omega)
    rw [show (T : ℝ) - ((T - 1 - t : ℕ) : ℝ) = t + 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring] at h
    have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
    calc coef T (T - 1 - t) ≤ 1 / (t + 1) := h
      _ < 1 / t := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · intro T
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [minimaxValue]
    · calc minimaxValue T ≤ ∑ k ∈ range T, (1 : ℝ) / (T - k) :=
            Finset.sum_le_sum fun k hk => coef_le T k (Finset.mem_range.1 hk)
        _ = ∑ k ∈ range T, (1 : ℝ) / ((k : ℝ) + 1) := by
            rw [← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun k hk => ?_
            have := Finset.mem_range.1 hk
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            push_cast
            ring_nf
        _ ≤ 1 + Real.log T := OnlineGradientDescentStronglyConvex.harmonic_sum_le_one_add_log T hT

end Cslib.MachineLearning.SquareLossBall
