/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.FollowTheLeader
public import CSLibExt.MachineLearning.HedgeHoeffding
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CSLibExt.MachineLearning.OnlineGradientDescentAnytime
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Exponential weights with time-varying learning rates

The exponentially weighted average forecaster predicts, in each round $t = 0, 1, \dots$, the mean of
the predictions of $N \ge 1$ experts weighted by $e^{-\eta_t L_{i,t}}$, where $L_{i,t}$ is the loss
of expert $i$ over the rounds before $t$ and $\eta_t$ is a learning rate that may change from round
to round. These weights are positive, so the weighted mean is defined; the definitions also accept
$N = 0$, where they take conventional values. Let the loss be convex in the prediction with values
in $[0, 1]$ on a convex set holding the experts' predictions. With $N \ge 2$ and the rates
$\sqrt{8 \ln N / (t + 1)}$, its regret over the rounds $t < T$ is at most
$2 \sqrt{(T/2) \ln N} + \sqrt{\ln N / 8}$ for every $T \ge 1$. With $N \ge 1$ and a constant rate
$\eta > 0$, its loss is at most $(\eta L^* + \ln N) / (1 - e^{-\eta})$, where $L^*$ is the best
expert's loss.

## Main definitions

* The weights of each round, computed from the experts' cumulative losses, and the sum over the
  rounds of the weighted mean of the experts' losses.
* The potential $\Phi(S, x) = (\ln \sum_i e^{-x S_i} - \ln N) / x$ of a vector $S$ of cumulative
  losses.
* The forecaster's prediction and its cumulative loss.

## Main statements

* The log-ratio inequality for exponential sums at two rates (Lemma 2.3 of Cesa-Bianchi and Lugosi).
* A loss bound for losses in $[0, 1]$ and any positive non-increasing rates.
* The regret bound with the rates $\sqrt{8 \ln N / (t + 1)}$ (Theorem 2.3), the loss bound in terms
  of the best expert's loss (Theorem 2.4) and its tuned form (Corollary 2.4).

## Proof outline

The function $x \mapsto \ln \sum_i e^{-x S_i}$ is convex and equals $\ln N$ at $0$, so its secant
slope from $0$, the potential, is nondecreasing in $x > 0$. One round of exponential weights with
rate $x$ lowers the potential by at least the round's mean loss minus $x / 8$, by Hoeffding's
lemma. Summing over the rounds, and passing from each rate to the next, smaller one by the
monotonicity, bounds the sum over the rounds $t < T$ of the mean losses by
$L_{i,T} + \ln N / \eta_{T-1} + \sum_{t < T} \eta_t / 8$, for $N \ge 1$, $T \ge 1$, losses in
$[0, 1]$ and positive non-increasing rates.
This route differs from the source's proof of Theorem 2.3, which follows the current best expert,
and gives a smaller bound, which implies the stated one. Jensen's inequality then passes from the
mean of the experts' losses to the loss at the mean prediction.

## Conventions

The rounds are numbered from $0$: round $t$ uses the rate of the source's round $t + 1$, and the
source's rates $\sqrt{8 \ln N / t}$ are $\sqrt{8 \ln N / (t + 1)}$ here.

The definitions are total, with $x / 0 = 0$ and $\ln 0 = 0$. The potential is $0$ at the rate $0$
and when there are no experts. With no experts, the weighted mean of the losses is $0$ and the
forecaster predicts the zero vector, so its loss is $\sum_{t < T} \ell(0, y_t)$.

## References

* [N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (Chapter 2, Sections 2.3 and
  2.4)][cesabianchi2006prediction]
* [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed
  Bandit Problems* (proof of Theorem 3.1)][bubeck2012regret], whose potential argument the proof
  follows
-/

@[expose] public section

open Finset Real Cslib.MachineLearning.Hedge
open Cslib.MachineLearning.FollowTheLeader (cumLoss cumLoss_succ)

namespace Cslib.MachineLearning.ExponentialWeights

variable {n : ℕ}

/-! ### The potential -/

/-- **Potential of exponential weights.** For cumulative losses $S_1, \dots, S_N$ of $N$ experts and
a rate $x$, the potential is
$$\Phi(S, x) = \frac{1}{x} \Big(\ln \sum_{i=1}^{N} e^{-x S_i} - \ln N\Big),$$
with the conventions $x / 0 = 0$ and $\ln 0 = 0$, so that it is $0$ at the rate $x = 0$ and when
$N = 0$. -/
noncomputable def potential (S : Fin n → ℝ) (x : ℝ) : ℝ :=
  (Real.log (∑ i, Real.exp (-x * S i)) - Real.log n) / x

/- The log-sum-exp along the line `x ↦ -x S` is convex. -/
private theorem convexOn_log_sum_exp_neg_mul (hn : 0 < n) (S : Fin n → ℝ) :
    ConvexOn ℝ Set.univ fun x : ℝ ↦ Real.log (∑ i, Real.exp (-x * S i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := (Real.convexOn_logSumExp (ι := Fin n)).comp_linearMap
    (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (-S))
  refine (h.congr fun x _ ↦ ?_).subset (Set.subset_univ _) convex_univ
  simp only [Function.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
    Real.logSumExp, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring_nf

private theorem log_sum_exp_zero (S : Fin n → ℝ) :
    Real.log (∑ i, Real.exp (-(0 : ℝ) * S i)) = Real.log n := by
  simp

/-- **The potential of exponential weights is nondecreasing in a positive rate.** Let $N \ge 1$, let
$S_1, \dots, S_N$ be cumulative losses, and for a rate $x > 0$ let
$\Phi(S, x) = \frac{1}{x} \big(\ln \sum_{i=1}^{N} e^{-x S_i} - \ln N\big)$. Then
$\Phi(S, x) \le \Phi(S, y)$ for all positive rates $0 < x \le y$. -/
theorem potential_mono (hn : 0 < n) (S : Fin n → ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    potential S x ≤ potential S y := by
  have h := (convexOn_log_sum_exp_neg_mul hn S).secant_mono (a := 0) (Set.mem_univ _)
    (Set.mem_univ x) (Set.mem_univ y) hx.ne' (hx.trans_le hxy).ne' hxy
  simpa [potential, log_sum_exp_zero] using h

theorem potential_zero (x : ℝ) : potential (0 : Fin n → ℝ) x = 0 := by
  simp [potential]

/-- **The potential of exponential weights bounds the loss of every expert.** Let
$S_1, \dots, S_N$ be cumulative losses, $x > 0$ a rate and
$\Phi(S, x) = \frac{1}{x} \big(\ln \sum_{i=1}^{N} e^{-x S_i} - \ln N\big)$. Then
$-\Phi(S, x) \le \ln N / x + S_i$ for every expert $i$. -/
theorem neg_potential_le (S : Fin n → ℝ) {x : ℝ} (hx : 0 < x) (i : Fin n) :
    -potential S x ≤ Real.log n / x + S i := by
  have hle : Real.exp (-x * S i) ≤ ∑ j, Real.exp (-x * S j) :=
    single_le_sum (f := fun j ↦ Real.exp (-x * S j)) (fun j _ ↦ (exp_pos _).le) (mem_univ i)
  have hlog : -x * S i ≤ Real.log (∑ j, Real.exp (-x * S j)) := by
    rw [← Real.log_exp (-x * S i)]
    exact Real.log_le_log (exp_pos _) hle
  rw [potential, ← neg_div, div_add' _ _ _ hx.ne', div_le_div_iff_of_pos_right hx]
  linarith

/-- **A one-round bound on the potential difference of exponential weights.** Let $N \ge 1$, let
$S_1, \dots, S_N$ be cumulative losses, $\ell_1, \dots, \ell_N$ the losses of a round, $x > 0$ a
rate and $r$, $c$ reals, and let
$\Phi(T, x) = \frac{1}{x} \big(\ln \sum_{i=1}^{N} e^{-x T_i} - \ln N\big)$ for $T \in \mathbb{R}^N$.
Write $W = \sum_i e^{-x S_i}$ and $W' = \sum_i e^{-x (S_i + \ell_i)}$ for the total weights before
and after the round. If $W' \le W e^{-x r + x^2 c}$, then
$r \le \Phi(S, x) - \Phi(S + \ell, x) + x c$. -/
theorem potential_round_le {S ℓ : Fin n → ℝ} {x r c : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hstep : total (update x (fun i ↦ Real.exp (-x * S i)) ℓ) ≤
      total (fun i ↦ Real.exp (-x * S i)) * Real.exp (-x * r + x ^ 2 * c)) :
    r ≤ potential S x - potential (S + ℓ) x + x * c := by
  have hupd : total (update x (fun i ↦ Real.exp (-x * S i)) ℓ) =
      ∑ i, Real.exp (-x * (S + ℓ) i) := by
    unfold total update
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add, Pi.add_apply]
    ring_nf
  have hW : 0 < total (fun i ↦ Real.exp (-x * S i)) :=
    sum_pos (fun i _ ↦ exp_pos _) ⟨⟨0, hn⟩, mem_univ _⟩
  have hW' : 0 < ∑ i, Real.exp (-x * (S + ℓ) i) :=
    sum_pos (fun i _ ↦ exp_pos _) ⟨⟨0, hn⟩, mem_univ _⟩
  rw [hupd] at hstep
  have hlog := Real.log_le_log hW' hstep
  rw [Real.log_mul hW.ne' (exp_pos _).ne', Real.log_exp] at hlog
  unfold total at hlog
  rw [potential, potential, ← sub_div, div_add' _ _ _ hx.ne', le_div_iff₀ hx]
  nlinarith

/-- **Log-ratio of exponential sums at two rates.** Let $N \ge 1$, let $\alpha$ and $\beta$ be reals
with $0 < \alpha \le \beta$, and let $d_1, \dots, d_N$ be reals with
$\sum_{i=1}^{N} e^{-\alpha d_i} \ge 1$. Then
$$\ln \frac{\sum_{i=1}^{N} e^{-\alpha d_i}}{\sum_{j=1}^{N} e^{-\beta d_j}} \le
  \frac{\beta - \alpha}{\alpha} \ln N.$$

Source: [N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (Section 2.3, Lemma 2.3,
p. 18)][cesabianchi2006prediction], which takes $N \ge 2$, $\beta \ge \alpha \ge 0$ and
$d_1, \dots, d_N \ge 0$; the statement takes $\alpha > 0$, any $N \ge 1$ and any real $d_i$. -/
theorem log_sum_exp_div_le (hn : 0 < n) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (d : Fin n → ℝ)
    (h1 : 1 ≤ ∑ i, Real.exp (-α * d i)) :
    Real.log ((∑ i, Real.exp (-α * d i)) / ∑ j, Real.exp (-β * d j)) ≤
      (β - α) / α * Real.log n := by
  set g : ℝ → ℝ := fun x ↦ Real.log (∑ i, Real.exp (-x * d i)) with hg
  have hβ : 0 < β := hα.trans_le hαβ
  have hA : 0 < ∑ i, Real.exp (-α * d i) := sum_pos (fun i _ ↦ exp_pos _) ⟨⟨0, hn⟩, mem_univ _⟩
  have hB : 0 < ∑ i, Real.exp (-β * d i) := sum_pos (fun i _ ↦ exp_pos _) ⟨⟨0, hn⟩, mem_univ _⟩
  rw [Real.log_div hA.ne' hB.ne']
  have hgα : 0 ≤ g α := Real.log_nonneg h1
  have hg0 : g 0 = Real.log n := log_sum_exp_zero d
  -- `α` is the convex combination `(1 - α/β) • 0 + (α/β) • β`
  have ha : (0 : ℝ) ≤ 1 - α / β := by rw [sub_nonneg, div_le_one hβ]; exact hαβ
  have hb : (0 : ℝ) ≤ α / β := div_nonneg hα.le hβ.le
  have hab : 1 - α / β + α / β = 1 := by ring
  have hconv := (convexOn_log_sum_exp_neg_mul hn d).2 (Set.mem_univ 0) (Set.mem_univ β) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add] at hconv
  rw [div_mul_cancel₀ _ hβ.ne'] at hconv
  change g α ≤ (1 - α / β) * g 0 + α / β * g β at hconv
  rw [hg0] at hconv
  change g α - g β ≤ (β - α) / α * Real.log n
  have hkey : α * (g α - g β) ≤ α * ((β - α) / α * Real.log n) := by
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hα.ne']
    have h2 : β * g α ≤ (β - α) * Real.log n + α * g β := by
      have := mul_le_mul_of_nonneg_left hconv hβ.le
      have e : β * ((1 - α / β) * Real.log n + α / β * g β) =
          (β - α) * Real.log n + α * g β := by
        field_simp
      linarith
    nlinarith
  exact le_of_mul_le_mul_left hkey hα

/-! ### Exponential weights with time-varying learning rates -/

/-- **Weights of exponential weights with time-varying rates.** For losses $\ell_{s,i}$ of $N$
experts in rounds $s = 0, 1, \dots$ and rates $\eta_0, \eta_1, \dots$, the weight of expert $i$ in
round $t$ is $\exp\big(-\eta_t \sum_{s=0}^{t-1} \ell_{s,i}\big)$, a positive number: round $t$
reweights all earlier losses with its own rate $\eta_t$. -/
noncomputable def tvWeights (η : ℕ → ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  fun i ↦ Real.exp (-η t * cumLoss ℓ t i)

/-- **Sum of the weighted mean losses of exponential weights with time-varying rates.** For losses
$\ell_{s,i}$ of $N$ experts in rounds $s = 0, 1, \dots$ and rates $\eta_0, \eta_1, \dots$, let
$w_{t,i} = \exp\big(-\eta_t \sum_{s=0}^{t-1} \ell_{s,i}\big)$ be the weights of round $t$. The sum
of the weighted mean losses over the rounds $0, \dots, T - 1$ is
$$\sum_{t=0}^{T-1} \frac{\sum_{i=1}^{N} w_{t,i} \ell_{t,i}}{\sum_{j=1}^{N} w_{t,j}}.$$
For $N \ge 1$ the weights have a positive total, so each term is the mean of the round's losses
under the weights. For $N = 0$ each term is $0 / 0 = 0$, and the sum is $0$. -/
noncomputable def tvAlgLoss (η : ℕ → ℝ) (ℓ : ℕ → Fin n → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, roundLoss (tvWeights η ℓ t) (ℓ t)

private theorem cumLoss_zero_eq (ℓ : ℕ → Fin n → ℝ) : cumLoss ℓ 0 = 0 := by
  funext i
  simp [cumLoss]

private theorem cumLoss_succ_eq (ℓ : ℕ → Fin n → ℝ) (t : ℕ) :
    cumLoss ℓ (t + 1) = cumLoss ℓ t + ℓ t :=
  funext (cumLoss_succ ℓ t)

theorem tvWeights_pos (η : ℕ → ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    0 < tvWeights η ℓ t i :=
  exp_pos _

/- The general bound: if every round satisfies the step inequality with second-order coefficients
`c t`, the loss is at most `L_i + log n / η (T - 1) + ∑ t < T, η t * c t`. -/
theorem tvAlgLoss_le_of_step (hn : 0 < n) {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) (hanti : Antitone η)
    (ℓ : ℕ → Fin n → ℝ) (c : ℕ → ℝ)
    (hstep : ∀ t, total (update (η t) (tvWeights η ℓ t) (ℓ t)) ≤
      total (tvWeights η ℓ t) *
        Real.exp (-η t * roundLoss (tvWeights η ℓ t) (ℓ t) + η t ^ 2 * c t))
    {T : ℕ} (hT : 0 < T) (i : Fin n) :
    tvAlgLoss η ℓ T ≤ cumLoss ℓ T i + Real.log n / η (T - 1) + ∑ t ∈ range T, η t * c t := by
  -- the claim for every rate below the rates used so far
  have claim : ∀ T : ℕ, ∀ x : ℝ, 0 < x → (∀ t < T, x ≤ η t) →
      tvAlgLoss η ℓ T ≤ -potential (cumLoss ℓ T) x + ∑ t ∈ range T, η t * c t := by
    intro T
    induction T with
    | zero =>
      intro x _ _
      simp [tvAlgLoss, cumLoss_zero_eq, potential_zero]
    | succ T ih =>
      intro x hx hxle
      have ih' := ih (η T) (hη T) fun t ht ↦ hanti ht.le
      have hround := potential_round_le hn (hη T) (hstep T)
      have hmono := potential_mono hn (cumLoss ℓ (T + 1)) hx (hxle T (Nat.lt_succ_self T))
      rw [cumLoss_succ_eq] at hmono ⊢
      simp only [tvAlgLoss, sum_range_succ] at ih' ⊢
      linarith
  have h := claim T (η (T - 1)) (hη _) fun t ht ↦ hanti (by omega)
  have hfin := neg_potential_le (cumLoss ℓ T) (hη (T - 1)) i
  linarith

/-- **Bound on the weighted mean losses of exponential weights with non-increasing rates.** Let
$N \ge 1$, let the losses $\ell_{t,i}$ of $N$ experts in rounds $t = 0, 1, \dots$ lie in $[0, 1]$,
let the rates $\eta_0 \ge \eta_1 \ge \dots$ be positive, and let
$w_{t,i} = \exp\big(-\eta_t \sum_{s=0}^{t-1} \ell_{s,i}\big)$. Then for every $T \ge 1$ and every
expert $i$,
$$\sum_{t=0}^{T-1} \frac{\sum_{j=1}^{N} w_{t,j} \ell_{t,j}}{\sum_{j=1}^{N} w_{t,j}} \le
  \sum_{t=0}^{T-1} \ell_{t,i} + \frac{\ln N}{\eta_{T-1}} + \frac{1}{8} \sum_{t=0}^{T-1} \eta_t.$$
The left side is a sum of weighted mean losses, not a loss at weighted mean predictions. -/
theorem tvAlgLoss_le (hn : 0 < n) {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) (hanti : Antitone η)
    (ℓ : ℕ → Fin n → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : 0 < T)
    (i : Fin n) :
    tvAlgLoss η ℓ T ≤ cumLoss ℓ T i + Real.log n / η (T - 1) + (∑ t ∈ range T, η t) / 8 := by
  have h := tvAlgLoss_le_of_step hn hη hanti ℓ (fun _ ↦ 1 / 8) (fun t ↦ by
    have := total_update_le_hoeffding (tvWeights_pos η ℓ t) hn (hη t).le
      (fun i ↦ (hℓ t i).1) (fun i ↦ (hℓ t i).2)
    convert this using 3
    ring) hT i
  rw [← sum_mul] at h
  linarith

/- `log N / √(8 log N / T) + √(8 log N) / 8 * 2 √T ≤ 2 √((T / 2) log N)`. -/
private theorem tuned_bound {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    L / Real.sqrt (8 * L / T) + Real.sqrt (8 * L) / 8 * (2 * Real.sqrt T) ≤
      2 * Real.sqrt (T / 2 * L) := by
  have hsL := Real.sqrt_pos.2 hL
  have hsT := Real.sqrt_pos.2 hT
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have e1 : Real.sqrt (8 * L / T) = 2 * Real.sqrt 2 * Real.sqrt L / Real.sqrt T := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), h8]
  have e2 : Real.sqrt (8 * L) = 2 * Real.sqrt 2 * Real.sqrt L := by
    rw [Real.sqrt_mul (by norm_num), h8]
  have e3 : Real.sqrt (T / 2 * L) = Real.sqrt T * Real.sqrt L / Real.sqrt 2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div hT.le]
    ring
  rw [e1, e2, e3]
  have key : L / (2 * Real.sqrt 2 * Real.sqrt L / Real.sqrt T) =
      Real.sqrt T * Real.sqrt L / (2 * Real.sqrt 2) := by
    have hLL : L * Real.sqrt T = Real.sqrt T * Real.sqrt L * Real.sqrt L := by
      rw [mul_assoc, Real.mul_self_sqrt hL.le, mul_comm]
    rw [div_div_eq_mul_div, hLL, mul_comm (2 * Real.sqrt 2) (Real.sqrt L), mul_comm (Real.sqrt L),
      mul_div_mul_right _ _ hsL.ne']
  rw [key]
  have : Real.sqrt T * Real.sqrt L / (2 * Real.sqrt 2) +
      2 * Real.sqrt 2 * Real.sqrt L / 8 * (2 * Real.sqrt T) =
      3 / 2 * (Real.sqrt T * Real.sqrt L / Real.sqrt 2) := by
    field_simp
    nlinarith [hsq2]
  rw [this]
  have hpos : 0 ≤ Real.sqrt T * Real.sqrt L / Real.sqrt 2 := by positivity
  linarith

/-- **Bound on the weighted mean losses of exponential weights for the rates
$\sqrt{8 \ln N / (t + 1)}$.** Let $N \ge 2$, let the losses $\ell_{t,i}$ of $N$ experts in rounds
$t = 0, 1, \dots$ lie in $[0, 1]$, and let
$w_{t,i} = \exp\big(-\eta_t \sum_{s=0}^{t-1} \ell_{s,i}\big)$ with the rates
$\eta_t = \sqrt{8 \ln N / (t + 1)}$. Then for every $T \ge 1$ and every expert $i$,
$$\sum_{t=0}^{T-1} \frac{\sum_{j=1}^{N} w_{t,j} \ell_{t,j}}{\sum_{j=1}^{N} w_{t,j}} \le
  \sum_{t=0}^{T-1} \ell_{t,i} + 2 \sqrt{\frac{T}{2} \ln N} + \sqrt{\frac{\ln N}{8}}.$$
The left side is a sum of weighted mean losses, not a loss at weighted mean predictions. -/
theorem tvAlgLoss_le_sqrt (hn : 2 ≤ n) (ℓ : ℕ → Fin n → ℝ)
    (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : 0 < T) (i : Fin n) :
    tvAlgLoss (fun t ↦ Real.sqrt (8 * Real.log n / (t + 1))) ℓ T ≤
      cumLoss ℓ T i + 2 * Real.sqrt (T / 2 * Real.log n) + Real.sqrt (Real.log n / 8) := by
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hη : ∀ t : ℕ, 0 < Real.sqrt (8 * Real.log n / (t + 1)) :=
    fun t ↦ Real.sqrt_pos.2 (by positivity)
  have hanti : Antitone fun t : ℕ ↦ Real.sqrt (8 * Real.log n / (t + 1)) := by
    intro s t hst
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    linarith
  have h := tvAlgLoss_le (by omega) hη hanti ℓ hℓ hT i
  have hTcast : ((T - 1 : ℕ) : ℝ) + 1 = T := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hTcast] at h
  have hsum : ∑ t ∈ range T, Real.sqrt (8 * Real.log n / ((t : ℝ) + 1)) ≤
      Real.sqrt (8 * Real.log n) * (2 * Real.sqrt T) := by
    have e : ∀ t : ℕ, Real.sqrt (8 * Real.log n / ((t : ℝ) + 1)) =
        Real.sqrt (8 * Real.log n) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
      intro t
      rw [Real.sqrt_div (by positivity), mul_one_div]
    simp_rw [e, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (OnlineGradientDescentAnytime.ogd_inv_sqrt_sum_le T) (Real.sqrt_nonneg _)
  have htb := tuned_bound hL (show (0 : ℝ) < T by exact_mod_cast hT)
  have hnn : 0 ≤ Real.sqrt (Real.log n / 8) := Real.sqrt_nonneg _
  have : (∑ t ∈ range T, Real.sqrt (8 * Real.log n / ((t : ℝ) + 1))) / 8 ≤
      Real.sqrt (8 * Real.log n) / 8 * (2 * Real.sqrt T) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum (by norm_num)
  linarith

/-! ### The forecaster for a convex loss -/

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Exponentially weighted average forecaster with time-varying learning rates.** Let $E$ be a
real vector space, $\mathcal{Y}$ a set and $\ell : E \times \mathcal{Y} \to \mathbb{R}$ a loss.
Given predictions $f_{t,i} \in E$ of $N$ experts and outcomes $y_t \in \mathcal{Y}$ in rounds
$t = 0, 1, \dots$, and learning rates $\eta_0, \eta_1, \dots$, the forecaster predicts in round $t$
the weighted mean
$$\hat p_t = \frac{\sum_{i=1}^{N} w_{t,i} f_{t,i}}{\sum_{j=1}^{N} w_{t,j}}, \qquad
  w_{t,i} = e^{-\eta_t L_{i,t}}, \qquad L_{i,t} = \sum_{s=0}^{t-1} \ell(f_{s,i}, y_s).$$
For $N \ge 1$ the weights are positive, so $\hat p_t$ is a weighted mean of the experts'
predictions. For $N = 0$ the prediction is the zero vector of $E$.

Source: [N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (Chapter 2, pp. 7–9 and
14, and Section 2.3, pp. 17–18)][cesabianchi2006prediction], which numbers the rounds from $1$ and
takes the predictions in a convex set, a loss with values in $[0, \infty)$ and positive rates; the
definition takes any real vector space, any real loss and any rates. -/
noncomputable def prediction (η : ℕ → ℝ) (loss : E → Y → ℝ) (f : ℕ → Fin n → E) (y : ℕ → Y)
    (t : ℕ) : E :=
  univ.centerMass (tvWeights η (fun s i ↦ loss (f s i) (y s)) t) (f t)

/-- **Loss of the exponentially weighted average forecaster.** For a real vector space $E$, a set
$\mathcal{Y}$ of outcomes, a loss $\ell : E \times \mathcal{Y} \to \mathbb{R}$, predictions
$f_{t,i} \in E$ of $N$ experts, outcomes $y_t \in \mathcal{Y}$ and rates $\eta_t$ in rounds
$t = 0, 1, \dots$, the loss of the
exponentially weighted average forecaster over the rounds $0, \dots, T - 1$ is
$\sum_{t=0}^{T-1} \ell(\hat p_t, y_t)$, where $\hat p_t$ is its prediction in round $t$. For $N = 0$
the prediction is the zero vector, so this loss is $\sum_{t=0}^{T-1} \ell(0, y_t)$. -/
noncomputable def forecasterLoss (η : ℕ → ℝ) (loss : E → Y → ℝ) (f : ℕ → Fin n → E)
    (y : ℕ → Y) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, loss (prediction η loss f y t) (y t)

/-- **The forecaster's prediction lies in every convex set containing the experts' predictions.**
Let $N \ge 1$, let $\mathcal{D}$ be a convex set in a real vector space $E$, let $\mathcal{Y}$ be a
set of outcomes, and let $f_{t,i} \in \mathcal{D}$ be the predictions of $N$ experts and
$y_t \in \mathcal{Y}$ the outcomes in rounds $t = 0, 1, \dots$. Then for every loss
$\ell : E \times \mathcal{Y} \to \mathbb{R}$ and all rates, each prediction $\hat p_t$ of the
exponentially weighted average forecaster lies in $\mathcal{D}$. -/
theorem prediction_mem (hn : 0 < n) {D : Set E} (hD : Convex ℝ D) (η : ℕ → ℝ)
    (loss : E → Y → ℝ) (f : ℕ → Fin n → E) (hf : ∀ t i, f t i ∈ D) (y : ℕ → Y) (t : ℕ) :
    prediction η loss f y t ∈ D :=
  hD.centerMass_mem (fun i _ ↦ (tvWeights_pos _ _ _ i).le)
    (sum_pos (fun i _ ↦ tvWeights_pos _ _ _ i) ⟨⟨0, hn⟩, mem_univ _⟩) fun i _ ↦ hf t i

/-- **The forecaster loses at most the weighted mean of the experts' losses.** Let $N \ge 1$, let
$\mathcal{D}$ be a convex set in a real vector space $E$, let $\mathcal{Y}$ be a set of outcomes,
and let $\ell : E \times \mathcal{Y} \to \mathbb{R}$ be a loss such that $p \mapsto \ell(p, y)$ is
convex on $\mathcal{D}$ for every $y \in \mathcal{Y}$. Let $f_{t,i} \in \mathcal{D}$ be the
predictions of $N$ experts, $y_t \in \mathcal{Y}$ the outcomes and $\eta_t$ the rates in rounds
$t = 0, 1, \dots$, and let $w_{t,i} = \exp\big(-\eta_t \sum_{s=0}^{t-1} \ell(f_{s,i}, y_s)\big)$.
Then for every $T$,
$$\sum_{t=0}^{T-1} \ell(\hat p_t, y_t) \le
  \sum_{t=0}^{T-1} \frac{\sum_{i=1}^{N} w_{t,i} \ell(f_{t,i}, y_t)}{\sum_{j=1}^{N} w_{t,j}},$$
where $\hat p_t$ is the prediction of the exponentially weighted average forecaster in round $t$:
its loss is at most the sum of the weighted mean losses of the experts. -/
theorem forecasterLoss_le_tvAlgLoss (hn : 0 < n) {D : Set E} (η : ℕ → ℝ) (loss : E → Y → ℝ)
    (hconv : ∀ y, ConvexOn ℝ D fun p ↦ loss p y) (f : ℕ → Fin n → E) (hf : ∀ t i, f t i ∈ D)
    (y : ℕ → Y) (T : ℕ) :
    forecasterLoss η loss f y T ≤ tvAlgLoss η (fun s i ↦ loss (f s i) (y s)) T := by
  refine sum_le_sum fun t _ ↦ ?_
  have h := (hconv (y t)).map_centerMass_le (t := univ)
    (w := tvWeights η (fun s i ↦ loss (f s i) (y s)) t) (p := f t)
    (fun i _ ↦ (tvWeights_pos _ _ _ i).le)
    (sum_pos (fun i _ ↦ tvWeights_pos _ _ _ i) ⟨⟨0, hn⟩, mem_univ _⟩) fun i _ ↦ hf t i
  refine h.trans (le_of_eq ?_)
  simp only [centerMass, roundLoss, total, Function.comp_apply, smul_eq_mul]
  rw [inv_mul_eq_div]

/-- **Regret of the exponentially weighted average forecaster with rates
$\sqrt{8 \ln N / (t + 1)}$.** Let $N \ge 2$ be a number of experts, let $\mathcal{D}$ be a convex
set in a real vector space $E$, let $\mathcal{Y}$ be a set of outcomes, and let
$\ell : E \times \mathcal{Y} \to \mathbb{R}$ be a loss with values in $[0, 1]$ on
$\mathcal{D} \times \mathcal{Y}$ that is convex in its first argument on $\mathcal{D}$. Run the
exponentially weighted average forecaster with the rates $\eta_t = \sqrt{8 \ln N / (t + 1)}$ in
rounds $t = 0, 1, \dots$. Then for every $n \ge 1$, all expert predictions
$f_{t,i} \in \mathcal{D}$, all outcomes $y_t \in \mathcal{Y}$ and every expert $i$,
$$\hat L_n - L_{i,n} \le 2 \sqrt{\frac{n}{2} \ln N} + \sqrt{\frac{\ln N}{8}},$$
where $\hat L_n = \sum_{t=0}^{n-1} \ell(\hat p_t, y_t)$ with $\hat p_t$ the forecaster's prediction
in round $t$, and $L_{i,n} = \sum_{t=0}^{n-1} \ell(f_{t,i}, y_t)$ is the loss of expert $i$.

Source: [N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (Section 2.3,
Theorem 2.3, p. 17)][cesabianchi2006prediction], which numbers the rounds from $1$, with the rates
$\sqrt{8 \ln N / t}$, and states the theorem for every number of experts; the statement takes
$N \ge 2$. -/
theorem forecasterLoss_le (hn : 2 ≤ n) {D : Set E} (loss : E → Y → ℝ)
    (hconv : ∀ y, ConvexOn ℝ D fun p ↦ loss p y)
    (hrange : ∀ p ∈ D, ∀ y, loss p y ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → Fin n → E)
    (hf : ∀ t i, f t i ∈ D) (y : ℕ → Y) {T : ℕ} (hT : 0 < T) (i : Fin n) :
    forecasterLoss (fun t ↦ Real.sqrt (8 * Real.log n / (t + 1))) loss f y T ≤
      cumLoss (fun s i ↦ loss (f s i) (y s)) T i + 2 * Real.sqrt (T / 2 * Real.log n) +
        Real.sqrt (Real.log n / 8) :=
  (forecasterLoss_le_tvAlgLoss (by omega) _ loss hconv f hf y T).trans
    (tvAlgLoss_le_sqrt hn _ (fun t j ↦ hrange _ (hf t j) _) hT i)

/-- **Loss bound of the exponentially weighted average forecaster in terms of the best expert's
loss.** Let $N \ge 1$ be a number of experts, let $\mathcal{D}$ be a convex set in a real vector
space $E$, let $\mathcal{Y}$ be a set of outcomes, and let
$\ell : E \times \mathcal{Y} \to \mathbb{R}$ be a loss with values in $[0, 1]$ on
$\mathcal{D} \times \mathcal{Y}$ that is convex in its first argument on $\mathcal{D}$. Let
$\eta > 0$ and run the exponentially weighted average forecaster with the constant rate $\eta$. Then
for every $n$, all expert predictions $f_{t,i} \in \mathcal{D}$, all outcomes $y_t \in \mathcal{Y}$
and every expert $i$,
$$\hat L_n \le \frac{\eta L_{i,n} + \ln N}{1 - e^{-\eta}},$$
where $\hat L_n = \sum_{t=0}^{n-1} \ell(\hat p_t, y_t)$ with $\hat p_t$ the forecaster's prediction
in round $t$, and $L_{i,n} = \sum_{t=0}^{n-1} \ell(f_{t,i}, y_t)$ is the loss of expert $i$.

Source: [N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (Section 2.4,
Theorem 2.4, p. 21)][cesabianchi2006prediction], which states the bound for the best expert. -/
theorem forecasterLoss_le_of_const (hn : 0 < n) {D : Set E} (loss : E → Y → ℝ)
    (hconv : ∀ y, ConvexOn ℝ D fun p ↦ loss p y)
    (hrange : ∀ p ∈ D, ∀ y, loss p y ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → Fin n → E)
    (hf : ∀ t i, f t i ∈ D) (y : ℕ → Y) {η : ℝ} (hη : 0 < η) (T : ℕ) (i : Fin n) :
    forecasterLoss (fun _ ↦ η) loss f y T ≤
      (η * cumLoss (fun s i ↦ loss (f s i) (y s)) T i + Real.log n) / (1 - Real.exp (-η)) := by
  set ℓ : ℕ → Fin n → ℝ := fun s i ↦ loss (f s i) (y s) with hℓdef
  have hℓ : ∀ t j, ℓ t j ∈ Set.Icc (0 : ℝ) 1 := fun t j ↦ hrange _ (hf t j) _
  have hc : 0 < 1 - Real.exp (-η) := by
    have : Real.exp (-η) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    linarith
  -- total weight after `T` rounds
  have hW : ∀ T : ℕ, total (tvWeights (fun _ ↦ η) ℓ T) ≤
      n * Real.exp (-(1 - Real.exp (-η)) * tvAlgLoss (fun _ ↦ η) ℓ T) := by
    intro T
    induction T with
    | zero => simp [total, tvWeights, cumLoss_zero_eq, tvAlgLoss]
    | succ T ih =>
      have hstep := total_update_le (η := η) (tvWeights_pos (fun _ ↦ η) ℓ T) hn
        (fun j ↦ (hℓ T j).1) (fun j ↦ (hℓ T j).2)
      have hupd : update η (tvWeights (fun _ ↦ η) ℓ T) (ℓ T) = tvWeights (fun _ ↦ η) ℓ (T + 1) := by
        funext j
        simp only [update, tvWeights, cumLoss_succ_eq, Pi.add_apply]
        rw [← Real.exp_add]
        ring_nf
      rw [hupd] at hstep
      calc total (tvWeights (fun _ ↦ η) ℓ (T + 1))
          ≤ total (tvWeights (fun _ ↦ η) ℓ T) *
              Real.exp (-(1 - Real.exp (-η)) * roundLoss (tvWeights (fun _ ↦ η) ℓ T) (ℓ T)) :=
            hstep
        _ ≤ n * Real.exp (-(1 - Real.exp (-η)) * tvAlgLoss (fun _ ↦ η) ℓ T) *
              Real.exp (-(1 - Real.exp (-η)) * roundLoss (tvWeights (fun _ ↦ η) ℓ T) (ℓ T)) :=
            mul_le_mul_of_nonneg_right ih (exp_pos _).le
        _ = n * Real.exp (-(1 - Real.exp (-η)) * tvAlgLoss (fun _ ↦ η) ℓ (T + 1)) := by
            rw [mul_assoc, ← Real.exp_add, show tvAlgLoss (fun _ ↦ η) ℓ (T + 1) =
              tvAlgLoss (fun _ ↦ η) ℓ T + roundLoss (tvWeights (fun _ ↦ η) ℓ T) (ℓ T) from
                sum_range_succ _ _]
            ring_nf
  have hlow : Real.exp (-η * cumLoss ℓ T i) ≤ total (tvWeights (fun _ ↦ η) ℓ T) :=
    single_le_sum (f := fun j ↦ tvWeights (fun _ ↦ η) ℓ T j) (fun j _ ↦ (exp_pos _).le)
      (mem_univ i)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog := Real.log_le_log (exp_pos _) (hlow.trans (hW T))
  rw [Real.log_exp, Real.log_mul hnpos.ne' (exp_pos _).ne', Real.log_exp] at hlog
  rw [le_div_iff₀ hc]
  have := forecasterLoss_le_tvAlgLoss hn (fun _ ↦ η) loss hconv f hf y T
  nlinarith

/-- **Regret of the exponentially weighted average forecaster tuned to the best expert's loss.**
Let $N \ge 2$ be a number of experts, let $\mathcal{D}$ be a convex set in a real vector space $E$,
let $\mathcal{Y}$ be a set of outcomes, and let $\ell : E \times \mathcal{Y} \to \mathbb{R}$ be a
loss with values in $[0, 1]$ on $\mathcal{D} \times \mathcal{Y}$ that is convex in its first
argument on $\mathcal{D}$. Fix $n$ rounds of expert predictions $f_{t,i} \in \mathcal{D}$ and
outcomes $y_t \in \mathcal{Y}$, and an expert $i$ whose loss
$L = \sum_{t=0}^{n-1} \ell(f_{t,i}, y_t)$ over these rounds is positive. Run the exponentially
weighted average forecaster with the constant rate $\eta = \ln\big(1 + \sqrt{2 \ln N / L}\big)$.
Then the loss $\hat L_n = \sum_{t=0}^{n-1} \ell(\hat p_t, y_t)$ of its predictions $\hat p_t$
satisfies
$$\hat L_n \le L + \sqrt{2 L \ln N} + \ln N.$$

Source: [N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (Section 2.4,
Corollary 2.4, p. 21)][cesabianchi2006prediction], which takes for $L$ the best expert's loss and
states the result without restricting $N$; the statement takes $N \ge 2$. -/
theorem forecasterLoss_sub_le_tuned (hn : 2 ≤ n) {D : Set E} (loss : E → Y → ℝ)
    (hconv : ∀ y, ConvexOn ℝ D fun p ↦ loss p y)
    (hrange : ∀ p ∈ D, ∀ y, loss p y ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → Fin n → E)
    (hf : ∀ t i, f t i ∈ D) (y : ℕ → Y) (T : ℕ) {Lstar : ℝ} (hpos : 0 < Lstar)
    (hbest : ∃ i, cumLoss (fun s i ↦ loss (f s i) (y s)) T i = Lstar) :
    forecasterLoss (fun _ ↦ Real.log (1 + Real.sqrt (2 * Real.log n / Lstar))) loss f y T ≤
      Lstar + Real.sqrt (2 * Lstar * Real.log n) + Real.log n := by
  obtain ⟨i, hi⟩ := hbest
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  set s := Real.sqrt (2 * Lstar * Real.log n) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 2 * Lstar * Real.log n := Real.sq_sqrt (by positivity)
  set u := s / Lstar with hu
  have hu0 : 0 < u := div_pos hs0 hpos
  have husq : Real.sqrt (2 * Real.log n / Lstar) = u := by
    rw [hu, show 2 * Real.log n / Lstar = (s / Lstar) ^ 2 by
      rw [div_pow, hss]
      field_simp]
    exact Real.sqrt_sq hu0.le
  rw [husq]
  set η := Real.log (1 + u) with hηdef
  have hη : 0 < η := Real.log_pos (by linarith)
  have hexp : Real.exp η = 1 + u := Real.exp_log (by linarith)
  have hexpn : Real.exp (-η) = 1 / (1 + u) := by
    rw [Real.exp_neg, hexp, one_div]
  have h := forecasterLoss_le_of_const (by omega) loss hconv hrange f hf y hη T i
  rw [hi, hexpn] at h
  -- `η ≤ sinh η = u (u + 2) / (2 (1 + u))`
  have hsinh : η ≤ u * (u + 2) / (2 * (1 + u)) := by
    have h1 := Real.self_le_sinh_iff.2 hη.le
    rw [Real.sinh_eq, hexp, Real.exp_neg, hexp] at h1
    have e : (1 + u - (1 + u)⁻¹) / 2 = u * (u + 2) / (2 * (1 + u)) := by
      field_simp
      ring
    linarith
  have hden : 1 - 1 / (1 + u) = u / (1 + u) := by
    field_simp
    ring
  rw [hden] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hk : η * Lstar ≤ u * (u + 2) / (2 * (1 + u)) * Lstar :=
    mul_le_mul_of_nonneg_right hsinh hpos.le
  have hus : u * Lstar = s := by rw [hu]; field_simp
  have hus2 : u ^ 2 * Lstar = 2 * Real.log n := by
    have : u ^ 2 * Lstar ^ 2 = 2 * Lstar * Real.log n := by rw [← hss, ← hus]; ring
    have h2 : Lstar * (u ^ 2 * Lstar) = Lstar * (2 * Real.log n) := by nlinarith
    exact mul_left_cancel₀ hpos.ne' h2
  have e1 : u * (u + 2) / (2 * (1 + u)) * Lstar * (1 + u) = u * (u + 2) * Lstar / 2 := by
    field_simp
  have goal : (η * Lstar + Real.log n) * (1 + u) ≤ (Lstar + s + Real.log n) * u := by
    have h3 : η * Lstar * (1 + u) ≤ u * (u + 2) * Lstar / 2 := by
      calc η * Lstar * (1 + u) ≤ u * (u + 2) / (2 * (1 + u)) * Lstar * (1 + u) :=
            mul_le_mul_of_nonneg_right hk (by linarith)
        _ = _ := e1
    nlinarith
  calc (η * Lstar + Real.log n) = (η * Lstar + Real.log n) * (1 + u) / (1 + u) := by
        field_simp
    _ ≤ (Lstar + s + Real.log n) * u / (1 + u) :=
        div_le_div_of_nonneg_right goal (by linarith)
    _ = (Lstar + s + Real.log n) * (u / (1 + u)) := by ring

end Cslib.MachineLearning.ExponentialWeights
