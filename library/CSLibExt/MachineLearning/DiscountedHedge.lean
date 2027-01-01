/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.HedgeHoeffding
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field

/-!
# Exponential weights with discounted losses

When the losses drift, a learner may give the weight $\beta^s$ to a loss of $s$ rounds ago, with
$0 \le \beta \le 1$, and play exponential weights on these discounted cumulative losses. Its regret
against an expert is measured with the same discount: the regret after $T$ rounds is
$\sum_{t < T} \beta^{T - 1 - t} (p_t \cdot \ell_t - \ell_t(i))$. For losses in $[0, 1]$, a constant
step size $\eta > 0$ bounds it at every time by
$\log N / \eta + \frac{\eta}{8} \sum_{t < T} \beta^{T - 1 - t}$, and for $\beta < 1$ the step
$\eta = \sqrt{8 (1 - \beta) \log N}$ gives the bound $\sqrt{\log N / (2 (1 - \beta))}$ at every
time.

* `discounted_hedge_regret`: the bound for every $0 \le \beta \le 1$ and $\eta > 0$; for
  $\beta = 1$ it is the bound $\log N / \eta + \eta T / 8$ of exponential weights over $T$ rounds.
* `discounted_hedge_tuned`: for $0 \le \beta < 1$, the total discount weight
  $(1 - \beta^T) / (1 - \beta)$, the tuned bound at every time, and the bound per unit of weight.

## Implementation notes

The potential is $\Phi_t = \log \sum_i e^{-\eta L_t(i)}$, with the discounted cumulative losses
$L_{t+1} = \beta L_t + \ell_t$ and $L_0 = 0$; round $t$ plays the weights proportional to $e^{-\eta
\beta L_t(i)}$. Hoeffding's lemma for the average loss of a round
(`Hedge.total_update_le_hoeffding`, applied to these weights) gives $\Phi_{t+1} \le \log \sum_i
e^{-\eta \beta L_t(i)} - \eta\, p_t \cdot \ell_t + \eta^2 / 8$. For $\beta > 0$, the power mean
inequality with exponent $1/\beta$ gives $\log \sum_i e^{-\eta \beta L_t(i)} \le \beta \Phi_t + (1 -
\beta) \log N$; for $\beta = 0$ this is an equality. So $A_T = \Phi_T + \eta \sum_{t < T} \beta^{T -
1 - t} (p_t \cdot \ell_t - \eta / 8)$ satisfies $A_{T+1} \le \beta A_T + (1 - \beta) \log N$, hence
$A_T \le \log N$ by induction; with $\Phi_T \ge -\eta L_T(i)$ this is the bound. The tuned step
balances the two terms of the bound, using $\sum_{t < T} \beta^{T - 1 - t} \le 1 / (1 - \beta)$.

## Conventions

Rounds are counted from $0$; losses lie in $[0, 1]$; natural logarithms. With one expert the
regret is $0$.

## References

* Y. Freund and R. E. Schapire, *A Decision-Theoretic Generalization of On-Line Learning and an
  Application to Boosting*, Journal of Computer and System Sciences 55, 1997 (not read; unverified):
  the exponential weights algorithm.
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006
  (not read; unverified): the regret bound $\log N / \eta + \eta T / 8$ of exponential weights.
* A. Chernov and F. Zhdanov, *Prediction with Expert Advice under Discounted Loss*, ALT 2010,
  arXiv:1005.1918, Theorem 2 (not read; unverified): discounted exponential weights with a step that
  varies with time.
-/

@[expose] public section

namespace Cslib.MachineLearning.DiscountedHedge

open Finset Cslib.MachineLearning.Hedge

variable {N : ℕ}

/-- **Weights of exponential weights on discounted losses.** Let $N$ be a natural number, $\beta$
and $\eta$ real numbers and $\ell_s(i)$ the loss of the expert $i \in \{0, \dots, N - 1\}$ in the
round $s$. The weights of the round $t$, rounds being counted from $0$, are $$p_t(i) =
\frac{\exp\bigl(-\eta \sum_{s < t} \beta^{t - s} \ell_s(i)\bigr)}{\sum_j \exp\bigl(-\eta \sum_{s <
t} \beta^{t - s} \ell_s(j)\bigr)}.$$

Source: the exponential weights of Y. Freund and R. E. Schapire, *A Decision-Theoretic
Generalization of On-Line Learning and an Application to Boosting*, Journal of Computer and System
Sciences 55, 1997 (not read; unverified); adapted: here on the losses discounted by $\beta^{t -
s}$. -/
noncomputable def weight (β η : ℝ) (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) : ℝ :=
  Real.exp (-(η * ∑ s ∈ range t, β ^ (t - s) * ℓ s i)) /
    ∑ j, Real.exp (-(η * ∑ s ∈ range t, β ^ (t - s) * ℓ s j))

/-- **Discounted regret of exponential weights against an expert.** Let $N$ be a natural number,
$\beta$ and $\eta$ real numbers, $\ell_t(i)$ the losses of $N$ experts and $p_t$ the weights of
exponential weights on the losses discounted by $\beta$. The discounted regret after $T$ rounds
against the expert $i$ is $$R_T(i) = \sum_{t < T} \beta^{T - 1 - t} \Bigl(\sum_j p_t(j)\,
\ell_t(j) - \ell_t(i)\Bigr).$$

Source: introduced here. -/
noncomputable def regret (β η : ℝ) (ℓ : ℕ → Fin N → ℝ) (T : ℕ) (i : Fin N) : ℝ :=
  ∑ t ∈ range T, β ^ (T - 1 - t) * (∑ j, weight β η ℓ t j * ℓ t j - ℓ t i)

/-! ### Discounted sums -/

-- A discounted sum after one more round:
-- `∑_{t ≤ T} β^{T - t} x_t = β ∑_{t < T} β^{T - 1 - t} x_t + x_T`.
private lemma disc_succ (β : ℝ) (x : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ (T + 1 - 1 - t) * x t =
      β * ∑ t ∈ range T, β ^ (T - 1 - t) * x t + x T := by
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have htT : t < T := mem_range.1 ht
  rw [← mul_assoc, ← pow_succ']
  congr 2
  omega

-- `β` times the discounted cumulative loss is the exponent of the weights.
private lemma mul_disc (β : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    β * ∑ s ∈ range t, β ^ (t - 1 - s) * x s = ∑ s ∈ range t, β ^ (t - s) * x s := by
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hst : s < t := mem_range.1 hs
  rw [← mul_assoc, ← pow_succ']
  congr 2
  omega

-- The total weight `∑_{t < T} β^{T - 1 - t}` is the geometric sum `(1 - β^T) / (1 - β)`.
private lemma sum_disc_eq {β : ℝ} (hβ1 : β < 1) (T : ℕ) :
    ∑ t ∈ range T, β ^ (T - 1 - t) = (1 - β ^ T) / (1 - β) := by
  rw [sum_range_reflect (fun t => β ^ t) T, geom_sum_eq hβ1.ne]
  have h : (β - 1) ≠ 0 := by linarith
  have h' : (1 - β) ≠ 0 := by linarith
  field_simp
  ring

/-! ### The power mean step -/

-- `log ∑ exp (β aᵢ) ≤ β log ∑ exp aᵢ + (1 - β) log N` for `0 ≤ β ≤ 1`.
private lemma log_sum_exp_mul_le (hN : 0 < N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (a : Fin N → ℝ) :
    Real.log (∑ i, Real.exp (β * a i)) ≤
      β * Real.log (∑ i, Real.exp (a i)) + (1 - β) * Real.log N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : 0 < ∑ i, Real.exp (a i) := sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, mem_univ _⟩
  rcases hβ0.lt_or_eq with hβ | hβ
  · -- The power mean inequality with the exponent `1 / β ≥ 1`.
    have hp1 : 1 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
    have hw : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hpm := Real.rpow_arith_mean_le_arith_mean_rpow (s := univ) (fun _ => 1 / (N : ℝ))
      (fun i => Real.exp (β * a i)) (fun _ _ => by positivity) hw
      (fun i _ => (Real.exp_pos _).le) hp1
    have hz : ∀ i, Real.exp (β * a i) ^ (1 / β) = Real.exp (a i) := fun i => by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    simp only [hz, ← mul_sum] at hpm
    have hA : 0 < 1 / (N : ℝ) * ∑ i, Real.exp (β * a i) :=
      mul_pos (by positivity) (sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, mem_univ _⟩)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hA _) hpm
    have hlN : Real.log (1 / (N : ℝ)) = -Real.log N := by rw [one_div, Real.log_inv]
    rw [Real.log_rpow hA, Real.log_mul (by positivity) (sum_pos (fun i _ => Real.exp_pos _)
      ⟨⟨0, hN⟩, mem_univ _⟩).ne', Real.log_mul (by positivity) hS.ne', hlN] at hlog
    have := mul_le_mul_of_nonneg_left hlog hβ.le
    rw [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at this
    nlinarith
  · subst hβ
    simp [sum_const, card_univ, Fintype.card_fin]

/-! ### The potential -/

section Potential

variable {β η : ℝ} {ℓ : ℕ → Fin N → ℝ}

-- The discounted cumulative loss of the expert `i` after `T` rounds.
private noncomputable def cum (β : ℝ) (ℓ : ℕ → Fin N → ℝ) (T : ℕ) (i : Fin N) : ℝ :=
  ∑ t ∈ range T, β ^ (T - 1 - t) * ℓ t i

-- The potential `log ∑ exp (-η L_T(i))`.
private noncomputable def pot (β η : ℝ) (ℓ : ℕ → Fin N → ℝ) (T : ℕ) : ℝ :=
  Real.log (∑ i, Real.exp (-(η * cum β ℓ T i)))

-- The weights of round `t` are proportional to `exp (-η β L_t(i))`.
private lemma weight_eq (t : ℕ) (j : Fin N) :
    weight β η ℓ t j = Real.exp (-(η * (β * cum β ℓ t j))) /
      ∑ k, Real.exp (-(η * (β * cum β ℓ t k))) := by
  simp only [weight, cum, mul_disc]

-- One round: Hoeffding's lemma and the power mean inequality.
private lemma pot_succ (hN : 0 < N) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (t : ℕ) (hℓ : ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) :
    pot β η ℓ (t + 1) ≤ β * pot β η ℓ t + (1 - β) * Real.log N -
      η * ∑ j, weight β η ℓ t j * ℓ t j + η ^ 2 / 8 := by
  set w : Fin N → ℝ := fun i => Real.exp (-(η * (β * cum β ℓ t i))) with hw
  have hwpos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  have h := total_update_le_hoeffding hwpos hN hη (fun i => (hℓ i).1) (fun i => (hℓ i).2)
  have hupd : total (update η w (ℓ t)) = ∑ i, Real.exp (-(η * cum β ℓ (t + 1) i)) := by
    simp only [total, update, hw, ← Real.exp_add]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    have := disc_succ β (fun s => ℓ s i) t
    simp only [cum] at this ⊢
    rw [this]
    ring
  have hround : roundLoss w (ℓ t) = ∑ j, weight β η ℓ t j * ℓ t j := by
    simp only [roundLoss, total, hw, weight_eq, sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [hupd, hround] at h
  have hS : 0 < total w := sum_pos (fun i _ => hwpos i) ⟨⟨0, hN⟩, mem_univ _⟩
  have hS' : 0 < ∑ i, Real.exp (-(η * cum β ℓ (t + 1) i)) :=
    sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, mem_univ _⟩
  have hlog := Real.log_le_log hS' h
  rw [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  -- The power mean step for the weights `exp (-η β L_t)`.
  have hpm := log_sum_exp_mul_le hN hβ0 hβ1 (fun i => -(η * cum β ℓ t i))
  have e : ∀ i, β * -(η * cum β ℓ t i) = -(η * (β * cum β ℓ t i)) := fun i => by ring
  simp only [e] at hpm
  have htot : total w = ∑ i, Real.exp (-(η * (β * cum β ℓ t i))) := rfl
  rw [htot] at hlog
  simp only [pot]
  linarith

-- The potential stays below `log N` once the discounted losses of the algorithm are added.
private lemma pot_le (hN : 0 < N) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 ≤ η)
    (T : ℕ) (hℓ : ∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) :
    pot β η ℓ T + η * ∑ t ∈ range T, β ^ (T - 1 - t) * ∑ j, weight β η ℓ t j * ℓ t j -
      η ^ 2 / 8 * ∑ t ∈ range T, β ^ (T - 1 - t) ≤ Real.log N := by
  induction T with
  | zero => simp [pot, cum, sum_const, card_univ, Fintype.card_fin]
  | succ T ih =>
    have h1 := disc_succ β (fun t => ∑ j, weight β η ℓ t j * ℓ t j) T
    have h2 := disc_succ β (fun _ => (1 : ℝ)) T
    simp only [mul_one] at h2
    rw [h1, h2]
    have ih := ih fun t ht => hℓ t (Nat.lt_succ_of_lt ht)
    have hstep := pot_succ hN hβ0 hβ1 hη T (hℓ T (Nat.lt_succ_self T))
    have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    nlinarith

end Potential

/-- **Exponential weights with discounted losses: the regret at every time.** Let $N \ge 1$,
$0 \le \beta \le 1$ and $T \ge 0$, and let $\ell_t(i) \in [0, 1]$ be the losses of $N$ experts in
the rounds $t = 0, \dots, T - 1$. In round $t$ the algorithm plays the weights
$$p_t(i) = \frac{\exp\bigl(-\eta \sum_{s < t} \beta^{t - s} \ell_s(i)\bigr)}
  {\sum_j \exp\bigl(-\eta \sum_{s < t} \beta^{t - s} \ell_s(j)\bigr)},$$
and its discounted regret after $T$ rounds against the expert $i$ is
$R_T(i) = \sum_{t < T} \beta^{T - 1 - t} \bigl(\sum_j p_t(j) \ell_t(j) - \ell_t(i)\bigr)$.
If $\eta > 0$, then for every expert $i$,
$$R_T(i) \le \frac{\log N}{\eta} + \frac{\eta}{8} \sum_{t < T} \beta^{T - 1 - t}.$$

Source: for $\beta = 1$, the bound is $\log N / \eta + \eta T / 8$, the regret bound of the
exponential weights of Y. Freund and R. E. Schapire, *A Decision-Theoretic Generalization of On-Line
Learning and an Application to Boosting*, Journal of Computer and System Sciences 55, 1997 (not
read; unverified) for losses in $[0, 1]$, in the form of N. Cesa-Bianchi and G. Lugosi, *Prediction,
Learning, and Games*, Cambridge University Press, 2006 (not read; unverified). Derived here: the
case $\beta < 1$, with its proof. -/
theorem discounted_hedge_regret {N : ℕ} {β η : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 < η)
    (ℓ : ℕ → Fin N → ℝ) (T : ℕ) (hℓ : ∀ t < T, ∀ j, 0 ≤ ℓ t j ∧ ℓ t j ≤ 1) (k : Fin N) :
    regret β η ℓ T k ≤ Real.log N / η + η / 8 * ∑ t ∈ range T, β ^ (T - 1 - t) := by
  have hN : 0 < N := k.pos
  have hpot := pot_le hN hβ0 hβ1 hη.le T hℓ
  -- The potential is at least `-η L_T(k)`.
  have hlow : -(η * cum β ℓ T k) ≤ pot β η ℓ T := by
    rw [pot, ← Real.log_exp (-(η * cum β ℓ T k))]
    exact Real.log_le_log (Real.exp_pos _) (single_le_sum (f := fun j =>
      Real.exp (-(η * cum β ℓ T j))) (fun j _ => (Real.exp_pos _).le) (mem_univ k))
  have hreg : regret β η ℓ T k = ∑ t ∈ range T, β ^ (T - 1 - t) *
      ∑ j, weight β η ℓ t j * ℓ t j - cum β ℓ T k := by
    simp only [regret, cum, mul_sub, sum_sub_distrib]
  rw [hreg, div_add' _ _ _ hη.ne', le_div_iff₀ hη]
  nlinarith

-- With one expert, the discounted regret is `0`.
private lemma regret_one (β η : ℝ) (ℓ : ℕ → Fin 1 → ℝ) (T : ℕ) (k : Fin 1) :
    regret β η ℓ T k = 0 := by
  refine sum_eq_zero fun t _ => ?_
  have hw : weight β η ℓ t 0 = 1 := by
    simp only [weight, Fin.sum_univ_one]
    exact div_self (Real.exp_pos _).ne'
  rw [Fin.sum_univ_one, hw, one_mul, Subsingleton.elim k 0, sub_self, mul_zero]

/-- **Exponential weights with discounted losses: one tuned step for all times.** Let $N \ge 1$,
$0 \le \beta < 1$ and $T \ge 0$, let $\ell_t(i) \in [0, 1]$ be the losses of $N$ experts in the
rounds $t = 0, \dots, T - 1$, let $\eta = \sqrt{8 (1 - \beta) \log N}$, let $p_t$ be the weights
proportional to $\exp(-\eta \sum_{s < t} \beta^{t - s} \ell_s(i))$ and let
$R_T(i) = \sum_{t < T} \beta^{T - 1 - t} (\sum_j p_t(j) \ell_t(j) - \ell_t(i))$. The step $\eta$
does not depend on $T$. Then for every expert $i$:

1. $\sum_{t < T} \beta^{T - 1 - t} = (1 - \beta^T) / (1 - \beta)$;
2. $R_T(i) \le \sqrt{\log N / (2 (1 - \beta))}$;
3. if $T \ge 1$, then $R_T(i) \big/ \sum_{t < T} \beta^{T - 1 - t} \le
   \sqrt{(1 - \beta) \log N / 2} \,/\, (1 - \beta^T)$.

Source: derived here, for the exponential weights of Y. Freund and R. E. Schapire, *A
Decision-Theoretic Generalization of On-Line Learning and an Application to Boosting*, Journal of
Computer and System Sciences 55, 1997 (not read; unverified). Discounted exponential weights with a
step that varies with time, and the bound $\sqrt{\ln K\,(1 - a^T)/(1 - a)}$ for $K$ experts and the
discount factor $a$, are in A. Chernov and F. Zhdanov, *Prediction with Expert Advice under
Discounted Loss*, ALT 2010, arXiv:1005.1918, Theorem 2 (not read; unverified). -/
theorem discounted_hedge_tuned {N : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (ℓ : ℕ → Fin N → ℝ) (T : ℕ) (hℓ : ∀ t < T, ∀ j, 0 ≤ ℓ t j ∧ ℓ t j ≤ 1) (k : Fin N) :
    ∑ t ∈ range T, β ^ (T - 1 - t) = (1 - β ^ T) / (1 - β) ∧
    regret β (√(8 * (1 - β) * Real.log N)) ℓ T k ≤ √(Real.log N / (2 * (1 - β))) ∧
    (1 ≤ T → regret β (√(8 * (1 - β) * Real.log N)) ℓ T k / ∑ t ∈ range T, β ^ (T - 1 - t) ≤
      √((1 - β) * Real.log N / 2) / (1 - β ^ T)) := by
  have hu : 0 < 1 - β := by linarith
  have hS := sum_disc_eq hβ1 T
  set L := Real.log N with hL
  set c := √(L / (2 * (1 - β))) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  -- The tuned regret bound.
  have hreg : regret β (√(8 * (1 - β) * L)) ℓ T k ≤ c := by
    rcases Nat.lt_or_ge N 2 with hN | hN
    · have hN1 : N = 1 := by have := k.pos; omega
      subst hN1
      rw [regret_one]
      exact hc0
    have hLpos : 0 < L := Real.log_pos (by exact_mod_cast hN)
    have hη : √(8 * (1 - β) * L) = 4 * (1 - β) * c := by
      rw [hc, show 8 * (1 - β) * L = (4 * (1 - β)) ^ 2 * (L / (2 * (1 - β))) by
        field_simp; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hηpos : 0 < √(8 * (1 - β) * L) := by rw [hη]; positivity
    have h1 := discounted_hedge_regret hβ0 hβ1.le hηpos ℓ T hℓ k
    have hSle : ∑ t ∈ range T, β ^ (T - 1 - t) ≤ 1 / (1 - β) := by
      rw [hS]
      exact div_le_div_of_nonneg_right (by have := pow_nonneg hβ0 T; linarith) hu.le
    have hc2 : c ^ 2 = L / (2 * (1 - β)) := Real.sq_sqrt (by positivity)
    rw [hη] at h1 ⊢
    calc regret β (4 * (1 - β) * c) ℓ T k
        ≤ L / (4 * (1 - β) * c) + 4 * (1 - β) * c / 8 * ∑ t ∈ range T, β ^ (T - 1 - t) := h1
      _ ≤ L / (4 * (1 - β) * c) + 4 * (1 - β) * c / 8 * (1 / (1 - β)) := by
          gcongr
      _ = c := by
          have hL2 : L = 2 * (1 - β) * c ^ 2 := by rw [hc2]; field_simp
          rw [hL2]
          field_simp
          ring
  refine ⟨hS, hreg, fun hT => ?_⟩
  have hSpos : 0 < ∑ t ∈ range T, β ^ (T - 1 - t) := by
    rw [hS]
    refine div_pos ?_ hu
    have : β ^ T < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
    linarith
  have h1βT : 0 < 1 - β ^ T := by
    have : β ^ T < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
    linarith
  calc regret β (√(8 * (1 - β) * L)) ℓ T k / ∑ t ∈ range T, β ^ (T - 1 - t)
      ≤ c / ∑ t ∈ range T, β ^ (T - 1 - t) := div_le_div_of_nonneg_right hreg hSpos.le
    _ = c * (1 - β) / (1 - β ^ T) := by
        rw [hS]
        field_simp
    _ = √((1 - β) * L / 2) / (1 - β ^ T) := by
        congr 1
        have e : (1 - β) * L / 2 = (1 - β) ^ 2 * (L / (2 * (1 - β))) := by
          field_simp
        rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.le, hc]
        ring

end Cslib.MachineLearning.DiscountedHedge
