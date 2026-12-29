/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# Exponential weights over all paths by one backward pass

A plan is a sequence of actions; with $H$ steps and a set $A$ of actions there are $|A|^H$ plans,
too many experts to keep a weight for each. When the loss of a plan is the sum of the losses of
its steps and the plans move through states, can exponential weights over all plans be run
exactly?

**Setting.** $S$ is a set of states and $A$ a finite set of actions; the action $a$ leads from the
state $s$ at the level $h$ to the state $f_h(s, a)$. A plan of $n$ steps from the level $h$ and the
state $s$ visits $s_0 = s$ and $s_{k+1} = f_{h+k}(s_k, a_k)$, and its loss for real losses
$L_j(x, b)$ is $\sum_{k < n} L_{h+k}(s_k, a_k)$. Different plans may pass through the same states.
For a real rate $\eta$, $Z_0 = 1$ and $Z_{n+1}(h, s) = \sum_a e^{-\eta L_h(s, a)}
Z_n(h + 1, f_h(s, a))$, and $p_{n,h}(a \mid s) = e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a)) /
Z_{n+1}(h, s)$ is the law of the first action with $n + 1$ steps left.

* `planLoss`: the loss of a plan.
* `partition`: the normalizer $Z$, computed from the last step back.
* `stepProb`: the law $p$ of the first action.
* `planProb`: the probability of a plan drawn action by action.
* `cumLoss`: the cumulative losses of the rounds before a round.
* `occupancy`: the mass at a state after $k$ steps, for start weights that need not sum to $1$.
* `sum_exp_planLoss`: for every real $\eta$ and all real losses, the exponential weights of the
  plans add up to $Z_n(h, s)$, and a plan drawn action by action has probability
  $e^{-\eta \cdot \mathrm{loss}} / Z_n(h, s)$.
* `softMin_le`: for nonempty $A$ and $\eta > 0$, $-\log Z_n(h, s) / \eta$ lies between the least
  loss of a plan minus $n \log |A| / \eta$ and the least loss.
* `regret_le`: for losses of one step in $[0, 1]$ and the rate
  $\eta = \sqrt{8 \log |A| \, H / T} / H$, the learner that draws its plan action by action for the
  cumulative losses of the rounds before has expected regret at most $H \sqrt{T H \log |A| / 2}$
  after $T$ rounds against every plan.
* `sum_planProb_mul_planLoss`: for a finite set of states, the expected loss of a plan drawn action
  by action is a sum over the steps of the masses at the states times the expected loss of one
  action.

**Reading.** One pass from the last step back gives the normalizer and the law of each action, and
the plan is then drawn action by action; the regret is that of exponential weights over all
$|A|^H$ plans. The learner sees the losses of every level, state and action after each round, not
only those of the plan played: learning from the losses of the plan played only is not treated
here.

## References

* E. Takimoto and M. K. Warmuth, *Path kernels and multiplicative updates*, Journal of Machine
  Learning Research 4 (2003).
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press
  (2006).
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004).
-/

@[expose] public section

namespace Cslib.MachineLearning.PathHedge

open Finset
open Real (log exp)

variable {S A : Type*} (f : ℕ → S → A → S)

section Defs

variable [Fintype A]

/-- **The loss of a plan.** For a set $S$ of states, a finite set $A$ of actions, the next states
$f_h(s, a)$ and real losses $L_h(s, a)$, the loss of a plan $a_0, \dots, a_{n-1}$ of $n$ steps from
the level $h$ and the state $s$ is $\sum_{k < n} L_{h+k}(s_k, a_k)$, where $s_0 = s$ and
$s_{k+1} = f_{h+k}(s_k, a_k)$.

Source: the loss of a path as the sum of the losses of its edges, as in E. Takimoto and M. K.
Warmuth, *Path kernels and multiplicative updates*, Journal of Machine Learning Research 4 (2003);
written here for plans of actions from a state. -/
def planLoss (L : ℕ → S → A → ℝ) : (n : ℕ) → ℕ → S → (Fin n → A) → ℝ
  | 0, _, _, _ => 0
  | n + 1, h, s, a => L h s (a 0) + planLoss L n (h + 1) (f h s (a 0)) (Fin.tail a)

/-- **The normalizer of exponential weights over plans, computed from the last step back.** For
next states $f_h(s, a)$, real losses $L_h(s, a)$ and a real rate $\eta$, $Z_0(h, s) = 1$ and
$$Z_{n+1}(h, s) = \sum_a e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a)).$$

Source: the computation of the total weight of the paths by dynamic programming in E. Takimoto and
M. K. Warmuth, *Path kernels and multiplicative updates*, Journal of Machine Learning Research 4
(2003); written here for plans of actions from a state. -/
noncomputable def partition (L : ℕ → S → A → ℝ) (η : ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 1
  | n + 1, h, s => ∑ a, exp (-(η * L h s a)) * partition L η n (h + 1) (f h s a)

/-- **The law of the first action.** For next states $f_h(s, a)$, real losses $L_h(s, a)$, a real
rate $\eta$ and the normalizer $Z$, the probability of the action $a$ at the level $h$ and the state
$s$ with $n + 1$ steps left is
$$p_{n,h}(a \mid s) = \frac{e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a))}{Z_{n+1}(h, s)},$$
with $t / 0 = 0$.

Source: the drawing of a path edge by edge in E. Takimoto and M. K. Warmuth, *Path kernels and
multiplicative updates*, Journal of Machine Learning Research 4 (2003); written here for plans of
actions from a state. -/
noncomputable def stepProb (L : ℕ → S → A → ℝ) (η : ℝ) (n h : ℕ) (s : S) (a : A) : ℝ :=
  exp (-(η * L h s a)) * partition f L η n (h + 1) (f h s a) / partition f L η (n + 1) h s

/-- **The probability of a plan drawn action by action.** For next states $f_h(s, a)$, real losses
$L_h(s, a)$ and a real rate $\eta$, the plan $a_0, \dots, a_{n-1}$ from the level $h$ and the state
$s$ has the probability $\prod_{k < n} p_{n-k-1, h+k}(a_k \mid s_k)$, where $s_0 = s$,
$s_{k+1} = f_{h+k}(s_k, a_k)$ and $p$ is the law of the first action.

Source: the drawing of a path edge by edge in E. Takimoto and M. K. Warmuth, *Path kernels and
multiplicative updates*, Journal of Machine Learning Research 4 (2003); written here for plans of
actions from a state. -/
noncomputable def planProb (L : ℕ → S → A → ℝ) (η : ℝ) : (n : ℕ) → ℕ → S → (Fin n → A) → ℝ
  | 0, _, _, _ => 1
  | n + 1, h, s, a =>
    stepProb f L η n h s (a 0) * planProb L η n (h + 1) (f h s (a 0)) (Fin.tail a)

/-- **The cumulative losses of the rounds before a round.** For losses $\ell_r(h, s, a)$ of the
rounds $r = 0, 1, \dots$, the cumulative loss before the round $t$ is
$L_t(h, s, a) = \sum_{r < t} \ell_r(h, s, a)$.

Source: introduced here as notation. -/
def cumLoss (ℓ : ℕ → ℕ → S → A → ℝ) (t : ℕ) : ℕ → S → A → ℝ :=
  fun h s a => ∑ r ∈ range t, ℓ r h s a

end Defs

/-- **The mass at a state after $k$ steps.** For a finite set $S$ of states, next states
$f_h(s, a)$, real losses $L_h(s, a)$, a real rate $\eta$, a number $n$ of steps left at the level
$h$ and start weights $d$ on the states, which need not sum to $1$, the mass after $0$ steps is $d$
and
$$m_{k+1}(s') = \sum_s m_k(s) \sum_{a : f_{h+k}(s, a) = s'} p_{n-k-1, h+k}(a \mid s),$$
where $p$ is the law of the first action and $n - k - 1$ is truncated at $0$.

Source: introduced here as notation. -/
noncomputable def occupancy [Fintype S] [Fintype A] [DecidableEq S] (L : ℕ → S → A → ℝ) (η : ℝ)
    (n h : ℕ) (d : S → ℝ) : ℕ → S → ℝ
  | 0 => d
  | k + 1 => fun s' => ∑ s, occupancy L η n h d k s *
      ∑ a, if f (h + k) s a = s' then stepProb f L η (n - (k + 1)) (h + k) s a else 0

/-! ### Sums over plans -/

-- A sum over the plans of `n + 1` steps, split by the first action.
private theorem sum_plan_succ [Fintype A] {n : ℕ} (F : (Fin (n + 1) → A) → ℝ) :
    ∑ a, F a = ∑ b : A, ∑ a' : Fin n → A, F (Fin.cons b a') := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => A).sum_comp, Fintype.sum_prod_type]
  rfl

-- The loss of a plan that starts with a given action.
private theorem planLoss_cons (L : ℕ → S → A → ℝ) (n h : ℕ) (s : S) (b : A)
    (a : Fin n → A) :
    planLoss f L (n + 1) h s (Fin.cons b a) = L h s b + planLoss f L n (h + 1) (f h s b) a := by
  simp [planLoss]

-- The probability of a plan that starts with a given action.
private theorem planProb_cons [Fintype A] (L : ℕ → S → A → ℝ) (η : ℝ) (n h : ℕ) (s : S) (b : A)
    (a : Fin n → A) :
    planProb f L η (n + 1) h s (Fin.cons b a) =
      stepProb f L η n h s b * planProb f L η n (h + 1) (f h s b) a := by
  simp [planProb]

-- The normalizer is positive when there is an action.
private theorem partition_pos [Fintype A] [Nonempty A] (L : ℕ → S → A → ℝ) (η : ℝ) :
    ∀ n h s, 0 < partition f L η n h s := by
  intro n
  induction n with
  | zero => intro h s; exact one_pos
  | succ n ih =>
    intro h s
    exact sum_pos (fun a _ => mul_pos (Real.exp_pos _) (ih _ _)) univ_nonempty

-- The plan loss of cumulated losses is the sum of the plan losses.
private theorem planLoss_cumLoss (ℓ : ℕ → ℕ → S → A → ℝ) (t : ℕ) :
    ∀ n h s (a : Fin n → A),
      planLoss f (cumLoss ℓ t) n h s a = ∑ r ∈ range t, planLoss f (ℓ r) n h s a := by
  intro n
  induction n with
  | zero => intro h s a; simp [planLoss]
  | succ n ih =>
    intro h s a
    simp only [planLoss, ih, cumLoss, ← sum_add_distrib]

-- A plan loss of losses in `[0, 1]` lies in `[0, n]`.
private theorem planLoss_mem_Icc (L : ℕ → S → A → ℝ) :
    ∀ n h, (∀ k < n, ∀ s a, 0 ≤ L (h + k) s a ∧ L (h + k) s a ≤ 1) →
      ∀ s (a : Fin n → A), 0 ≤ planLoss f L n h s a ∧ planLoss f L n h s a ≤ n := by
  intro n
  induction n with
  | zero => intro h _ s a; simp [planLoss]
  | succ n ih =>
    intro h hL s a
    have h0 := hL 0 (by omega) s (a 0)
    have hrest := ih (h + 1) (fun k hk s' b => by
      have := hL (k + 1) (by omega) s' b
      rwa [show h + (k + 1) = h + 1 + k by omega] at this) (f h s (a 0)) (Fin.tail a)
    simp only [planLoss]
    rw [add_zero] at h0
    push_cast
    constructor <;> linarith [h0.1, h0.2, hrest.1, hrest.2]

/-- **For every real rate and all real losses, the exponential weights of the plans add up to the
normalizer computed from the last step back, and the probability of a plan drawn action by action
is its exponential weight divided by the normalizer.**

Let $S$ be a set of states, $A$ a finite set of actions and $f_h(s, a)$ the state that the action
$a$ leads to from the state $s$ at the level $h$. A plan of $n$ steps from the level $h$ and the
state $s$ is a sequence $a_0, \dots, a_{n-1}$ of actions; it visits $s_0 = s$ and
$s_{k+1} = f_{h+k}(s_k, a_k)$, and its loss for real losses $L_j(x, b)$ is
$\sum_{k < n} L_{h+k}(s_k, a_k)$.
For a real rate $\eta$, the normalizer is $Z_0(h, s) = 1$ and
$Z_{n+1}(h, s) = \sum_a e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a))$, and the law of the first
action with $n + 1$ steps left is
$p_{n,h}(a \mid s) = e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a)) / Z_{n+1}(h, s)$; a plan drawn
action by action has the probability $\prod_{k < n} p_{n-k-1, h+k}(a_k \mid s_k)$.

Then for every real $\eta$, all real losses, every $n$, $h$ and $s$:

1. $\sum_a e^{-\eta \cdot \mathrm{loss}(a)} = Z_n(h, s)$, the sum over the plans of $n$ steps from
   $h$ and $s$;
2. for every such plan $a$, its probability drawn action by action is
   $e^{-\eta \cdot \mathrm{loss}(a)} / Z_n(h, s)$.

Source: in substance, the computation of exponential weights over paths by dynamic programming, and
the drawing of a path edge by edge, of E. Takimoto and M. K. Warmuth, *Path kernels and
multiplicative updates*, Journal of Machine Learning Research 4 (2003). -/
theorem sum_exp_planLoss [Fintype A] (L : ℕ → S → A → ℝ) (η : ℝ) (n h : ℕ) (s : S) :
    ∑ a : Fin n → A, exp (-(η * planLoss f L n h s a)) = partition f L η n h s ∧
    ∀ a : Fin n → A, planProb f L η n h s a =
      exp (-(η * planLoss f L n h s a)) / partition f L η n h s := by
  induction n generalizing h s with
  | zero => simp [planLoss, partition, planProb]
  | succ n ih =>
    have hsum : ∑ a : Fin (n + 1) → A, exp (-(η * planLoss f L (n + 1) h s a)) =
        partition f L η (n + 1) h s := by
      rw [sum_plan_succ]
      simp only [planLoss_cons, partition]
      refine sum_congr rfl fun b _ => ?_
      rw [← (ih (h + 1) (f h s b)).1, mul_sum]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_add, neg_add, Real.exp_add]
    refine ⟨hsum, fun a => ?_⟩
    have : Nonempty A := ⟨a 0⟩
    have hZ := partition_pos f L η n (h + 1) (f h s (a 0))
    rw [← Fin.cons_self_tail a, planProb_cons, planLoss_cons, (ih (h + 1) _).2, stepProb,
      mul_add, neg_add, Real.exp_add]
    field_simp

/-- **For a nonempty finite set of actions, a rate $\eta > 0$ and real losses,
$-\log Z_n(h, s) / \eta$ lies between the least loss of a plan of $n$ steps from $h$ and $s$ minus
$n \log |A| / \eta$ and that least loss.**

Let $S$ be a set of states, $A$ a finite set of actions and $f_h(s, a)$ the state that the action
$a$ leads to from the state $s$ at the level $h$. A plan of $n$ steps from the level $h$ and the
state $s$ is a sequence $a_0, \dots, a_{n-1}$ of actions; it visits $s_0 = s$ and
$s_{k+1} = f_{h+k}(s_k, a_k)$, and its loss for real losses $L_j(x, b)$ is
$\sum_{k < n} L_{h+k}(s_k, a_k)$.
For a real rate $\eta$, the normalizer is $Z_0(h, s) = 1$ and
$Z_{n+1}(h, s) = \sum_a e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a))$.

Let $A$ be nonempty and $\eta > 0$, and let $m$ be the least loss of a plan of $n$ steps from $h$
and $s$. Then
$$m - \frac{n \log |A|}{\eta} \le -\frac{\log Z_n(h, s)}{\eta} \le m.$$
For $n = 0$ all three terms are $0$.

Source: the bounds of a log-sum-exp by the largest term and by the largest term plus the logarithm
of the number of terms, as in S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge
University Press (2004). Derived here: this form for the normalizer of the plans, with its proof. -/
theorem softMin_le [Fintype A] [Nonempty A] (L : ℕ → S → A → ℝ) {η : ℝ} (hη : 0 < η)
    (n h : ℕ) (s : S) :
    univ.inf' univ_nonempty (planLoss f L n h s) - n * log (Fintype.card A) / η ≤
      -(log (partition f L η n h s) / η) ∧
    -(log (partition f L η n h s) / η) ≤ univ.inf' univ_nonempty (planLoss f L n h s) := by
  set m := univ.inf' univ_nonempty (planLoss f L n h s)
  obtain ⟨b, -, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin n → A)) (planLoss f L n h s)
  have hZ := (sum_exp_planLoss f L η n h s).1
  have hZpos := partition_pos f L η n h s
  have hb' : m = planLoss f L n h s b := hb
  have hlow : exp (-(η * m)) ≤ partition f L η n h s := by
    rw [← hZ, hb']
    exact single_le_sum (f := fun a => exp (-(η * planLoss f L n h s a)))
      (fun a _ => (Real.exp_pos _).le) (mem_univ b)
  have hup : partition f L η n h s ≤ (Fintype.card A : ℝ) ^ n * exp (-(η * m)) := by
    rw [← hZ]
    calc ∑ a : Fin n → A, exp (-(η * planLoss f L n h s a))
        ≤ ∑ _a : Fin n → A, exp (-(η * m)) := by
          refine sum_le_sum fun a _ => Real.exp_le_exp.2 ?_
          have : m ≤ planLoss f L n h s a := inf'_le _ (mem_univ a)
          nlinarith
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have l1 := Real.log_le_log (Real.exp_pos _) hlow
  have l2 := Real.log_le_log hZpos hup
  rw [Real.log_exp] at l1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at l2
  have e1 : -(log (partition f L η n h s) / η) = (-log (partition f L η n h s)) / η := by ring
  have e2 : m - n * log (Fintype.card A) / η = (η * m - n * log (Fintype.card A)) / η := by
    field_simp
  rw [e1, e2]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hη.le
  · rw [div_le_iff₀ hη]
    linarith

/-! ### Hedge over the plans -/

-- Hedge on normalized costs, read round by round.
private theorem algCost_ofFn {N : ℕ} (η a b : ℝ) (c : ℕ → Fin N → ℝ) :
    ∀ (T : ℕ) (w : Fin N → ℝ), Hedge.algCost η a b (List.ofFn fun t : Fin T => c t) w =
      ∑ t ∈ range T, Hedge.roundLoss
        (fun i => w i * exp (-η * ∑ r ∈ range t, Hedge.normalizeLoss a b (c r) i)) (c t) := by
  intro T
  induction T generalizing c with
  | zero => intro w; simp [Hedge.algCost]
  | succ T ih =>
    intro w
    rw [List.ofFn_succ, Hedge.algCost]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [ih (fun t => c (t + 1)), sum_range_succ' _ T]
    simp only [sum_range_zero, mul_zero, Real.exp_zero, mul_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    congr 1
    funext i
    rw [sum_range_succ' _ t, Hedge.update, mul_add, Real.exp_add]
    ring

-- The loss of a round of the method is the Hedge average over the plans.
private theorem round_eq [Fintype A] (s₀ : S) {H : ℕ} (ℓ : ℕ → ℕ → S → A → ℝ) (η' : ℝ)
    (e : (Fin H → A) ≃ Fin (Fintype.card (Fin H → A))) (t : ℕ) :
    Hedge.roundLoss (fun i => (1 : ℝ) * exp (-η' * ∑ r ∈ range t,
        Hedge.normalizeLoss 0 H (fun j => planLoss f (ℓ r) H 0 s₀ (e.symm j)) i))
      (fun j => planLoss f (ℓ t) H 0 s₀ (e.symm j)) =
    ∑ a, planProb f (cumLoss ℓ t) (η' / H) H 0 s₀ a * planLoss f (ℓ t) H 0 s₀ a := by
  have hw : ∀ i, (1 : ℝ) * exp (-η' * ∑ r ∈ range t,
      Hedge.normalizeLoss 0 H (fun j => planLoss f (ℓ r) H 0 s₀ (e.symm j)) i) =
      exp (-(η' / H * planLoss f (cumLoss ℓ t) H 0 s₀ (e.symm i))) := by
    intro i
    rw [one_mul, planLoss_cumLoss]
    congr 1
    simp only [Hedge.normalizeLoss, sub_zero]
    rw [← sum_div]
    ring
  simp only [Hedge.roundLoss, Hedge.total, hw]
  have h1 := sum_exp_planLoss f (cumLoss ℓ t) (η' / H) H 0 s₀
  rw [e.symm.sum_comp (fun a => exp (-(η' / H * planLoss f (cumLoss ℓ t) H 0 s₀ a)) *
      planLoss f (ℓ t) H 0 s₀ a),
    e.symm.sum_comp (fun a => exp (-(η' / H * planLoss f (cumLoss ℓ t) H 0 s₀ a))), h1.1,
    sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [h1.2 a]
  ring

/-- **For losses of one step in $[0, 1]$ in the rounds $t < T$, the learner that draws in round
$t$ a plan of $H$ steps from $s_0$ action by action, with the law of exponential weights for the
cumulative losses of the rounds before $t$ and the rate $\eta = \sqrt{8 \log |A| \, H / T} / H$,
has expected regret at most $H \sqrt{T H \log |A| / 2}$ against every plan.**

Let $S$ be a set of states, $A$ a finite set of actions and $f_h(s, a)$ the state that the action
$a$ leads to from the state $s$ at the level $h$. A plan of $n$ steps from the level $h$ and the
state $s$ is a sequence $a_0, \dots, a_{n-1}$ of actions; it visits $s_0 = s$ and
$s_{k+1} = f_{h+k}(s_k, a_k)$, and its loss for real losses $L_j(x, b)$ is
$\sum_{k < n} L_{h+k}(s_k, a_k)$.
For a real rate $\eta$, the normalizer is $Z_0(h, s) = 1$ and
$Z_{n+1}(h, s) = \sum_a e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a))$, and the law of the first
action with $n + 1$ steps left is
$p_{n,h}(a \mid s) = e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a)) / Z_{n+1}(h, s)$; a plan drawn
action by action has the probability $\prod_{k < n} p_{n-k-1, h+k}(a_k \mid s_k)$.
In round $t$, the plan is drawn with the law $p$ for the cumulative losses
$L_t = \sum_{r < t} \ell_r$ of the rounds before $t$: the losses of every level, state and
action are seen after each round, not only those of the plan played.

Let $\ell_t(h, s, a) \in [0, 1]$ for every $t < T$, $h < H$, $s$ and $a$, and let
$\eta = \sqrt{8 \log |A| \, H / T} / H$, with $t / 0 = 0$. Then for every plan $b$ of $H$ steps from
$s_0$,
$$\sum_{t < T} \sum_a P_t(a)\, \mathrm{loss}_t(a) - \sum_{t < T} \mathrm{loss}_t(b) \le
H \sqrt{\frac{T H \log |A|}{2}},$$
where $P_t(a)$ is the probability of the plan $a$ in round $t$ and $\mathrm{loss}_t$ the loss of a
plan for the losses $\ell_t$.

Source: in substance, for the paths of a graph drawn edge by edge, the exponentially weighted
forecaster over all paths with the tuned rate and its regret bound, for losses of a path in $[0,
H]$, are treated in N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge
University Press (2006), for the shortest path problem, with the computation of E. Takimoto and M.
K. Warmuth, *Path kernels and multiplicative updates*, Journal of Machine Learning Research 4
(2003). Derived here: the form for plans of actions through level-dependent deterministic
transitions, with its proof. -/
theorem regret_le [Fintype A] (s₀ : S) {H T : ℕ} {ℓ : ℕ → ℕ → S → A → ℝ}
    (hℓ : ∀ t < T, ∀ h < H, ∀ s a, 0 ≤ ℓ t h s a ∧ ℓ t h s a ≤ 1) (b : Fin H → A) :
    ∑ t ∈ range T, ∑ a,
        planProb f (cumLoss ℓ t) (√(8 * log (Fintype.card A) * H / T) / H) H 0 s₀ a *
          planLoss f (ℓ t) H 0 s₀ a - ∑ t ∈ range T, planLoss f (ℓ t) H 0 s₀ b ≤
      H * √(T * H * log (Fintype.card A) / 2) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [planLoss]
  have : Nonempty A := ⟨b ⟨0, hH⟩⟩
  rcases (Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero : 1 ≤ Fintype.card A).eq_or_lt with
    hA | hA
  · -- one action: every plan is `b`
    have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 hA.ge
    set η := √(8 * log (Fintype.card A) * H / T) / H
    have hone : ∀ t, ∑ a : Fin H → A, planProb f (cumLoss ℓ t) η H 0 s₀ a = 1 := by
      intro t
      have h1 := sum_exp_planLoss f (cumLoss ℓ t) η H 0 s₀
      rw [sum_congr rfl fun a _ => h1.2 a, ← sum_div, h1.1]
      exact div_self (partition_pos f _ _ _ _ _).ne'
    have hb : ∀ t ∈ range T, ∑ a, planProb f (cumLoss ℓ t) η H 0 s₀ a *
        planLoss f (ℓ t) H 0 s₀ a = planLoss f (ℓ t) H 0 s₀ b := by
      intro t _
      rw [sum_congr rfl fun a _ => by
        rw [show planLoss f (ℓ t) H 0 s₀ a = planLoss f (ℓ t) H 0 s₀ b from
          congrArg _ (Subsingleton.elim a b)], ← sum_mul, hone t, one_mul]
    rw [sum_congr rfl hb, sub_self]
    positivity
  -- at least two actions
  set N := Fintype.card (Fin H → A) with hNdef
  have hNcard : (N : ℝ) = (Fintype.card A : ℝ) ^ H := by
    rw [hNdef, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  have hN : 1 < N := by
    rw [hNdef, Fintype.card_fun, Fintype.card_fin]
    exact Nat.one_lt_pow hH.ne' hA
  have hlogN : log N = H * log (Fintype.card A) := by rw [hNcard, Real.log_pow]
  set e := Fintype.equivFin (Fin H → A)
  set c : ℕ → Fin N → ℝ := fun r j => planLoss f (ℓ r) H 0 s₀ (e.symm j) with hc
  set cs := List.ofFn fun t : Fin T => c t
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hlen : cs.length = T := List.length_ofFn
  have hcs : ∀ x ∈ cs, ∀ i, (0 : ℝ) ≤ x i ∧ x i ≤ H := by
    intro x hx i
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
    exact planLoss_mem_Icc f (ℓ t) H 0 (fun k hk s a => by
      rw [zero_add]; exact hℓ t t.isLt k hk s a) s₀ (e.symm i)
  have hbound := Hedge.costRegret_le_sqrt_half hHpos cs hcs (by rw [hlen]; exact hT) hN (e b)
  rw [hlen, algCost_ofFn] at hbound
  have hη : √(8 * log N / T) / H = √(8 * log (Fintype.card A) * H / T) / H := by
    rw [hlogN]
    ring_nf
  have hround : ∀ t ∈ range T, Hedge.roundLoss (fun i => (1 : ℝ) * exp (-√(8 * log N / T) *
      ∑ r ∈ range t, Hedge.normalizeLoss 0 H (c r) i)) (c t) =
      ∑ a, planProb f (cumLoss ℓ t) (√(8 * log (Fintype.card A) * H / T) / H) H 0 s₀ a *
        planLoss f (ℓ t) H 0 s₀ a := by
    intro t _
    rw [← hη]
    exact round_eq f s₀ ℓ _ e t
  rw [sum_congr rfl hround] at hbound
  have hexp : Hedge.expertLoss (e b) cs = ∑ t ∈ range T, planLoss f (ℓ t) H 0 s₀ b := by
    simp only [Hedge.expertLoss, cs, List.map_ofFn, List.sum_ofFn, Function.comp_apply, c,
      Equiv.symm_apply_apply]
    exact Fin.sum_univ_eq_sum_range (fun t => planLoss f (ℓ t) H 0 s₀ b) T
  rw [hexp, hlogN, sub_zero] at hbound
  convert hbound using 3
  ring

/-! ### The expected loss by a forward pass -/

-- The probabilities of the plans add up to `1` when there is an action.
private theorem sum_planProb [Fintype A] [Nonempty A] (L : ℕ → S → A → ℝ) (η : ℝ) (n h : ℕ)
    (s : S) : ∑ a : Fin n → A, planProb f L η n h s a = 1 := by
  have h1 := sum_exp_planLoss f L η n h s
  rw [sum_congr rfl fun a _ => h1.2 a, ← sum_div, h1.1]
  exact div_self (partition_pos f _ _ _ _ _).ne'

-- The occupancy with one more step left is the occupancy after the first step.
private theorem occupancy_succ [Fintype S] [Fintype A] [DecidableEq S] (L : ℕ → S → A → ℝ)
    (η : ℝ) (n h : ℕ) (d : S → ℝ) :
    ∀ k, occupancy f L η (n + 1) h d (k + 1) = occupancy f L η n (h + 1)
      (fun s' => ∑ s, d s * ∑ a, if f h s a = s' then stepProb f L η n h s a else 0) k := by
  intro k
  induction k with
  | zero =>
    funext s'
    simp [occupancy]
  | succ k ih =>
    funext s'
    rw [occupancy, ih, occupancy, show h + (k + 1) = h + 1 + k by omega,
      show n + 1 - (k + 1 + 1) = n - (k + 1) by omega]

/-- **For a finite set of states and start weights $d$, the expected loss of a plan drawn action by
action is the sum over the steps $k$ of the mass at each state after $k$ steps times the expected
loss of one action there.**

Let $S$ be a set of states, $A$ a finite set of actions and $f_h(s, a)$ the state that the action
$a$ leads to from the state $s$ at the level $h$. A plan of $n$ steps from the level $h$ and the
state $s$ is a sequence $a_0, \dots, a_{n-1}$ of actions; it visits $s_0 = s$ and
$s_{k+1} = f_{h+k}(s_k, a_k)$, and its loss for real losses $L_j(x, b)$ is
$\sum_{k < n} L_{h+k}(s_k, a_k)$.
For a real rate $\eta$, the normalizer is $Z_0(h, s) = 1$ and
$Z_{n+1}(h, s) = \sum_a e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a))$, and the law of the first
action with $n + 1$ steps left is
$p_{n,h}(a \mid s) = e^{-\eta L_h(s, a)} Z_n(h + 1, f_h(s, a)) / Z_{n+1}(h, s)$; a plan drawn
action by action has the probability $\prod_{k < n} p_{n-k-1, h+k}(a_k \mid s_k)$.
For start weights $d$ on the states, which need not sum to $1$, the mass after $0$ steps is $d$
and $m_{k+1}(s') = \sum_s m_k(s) \sum_{a : f_{h+k}(s, a) = s'} p_{n-k-1, h+k}(a \mid s)$.

Let $S$ be finite. Then for losses $\ell$, possibly other than $L$,
$$\sum_s d(s) \sum_a P(a)\, \mathrm{loss}_\ell(a) = \sum_{k < n} \sum_s m_k(s) \sum_b
p_{n-k-1,h+k}(b \mid s)\, \ell_{h+k}(s, b),$$
where $P(a)$ is the probability of the plan $a$ of $n$ steps from $h$ and $s$ drawn action by
action and $\mathrm{loss}_\ell$ the loss of a plan for the losses $\ell$.

Source: in substance, the expected loss over paths as a sum over the edges of their probabilities,
computed from forward and backward sums, is in E. Takimoto and M. K. Warmuth, *Path kernels and
multiplicative updates*, Journal of Machine Learning Research 4 (2003). Derived here: the form with
start weights that need not sum to $1$ and with losses other than those of the weights, with its
proof. -/
theorem sum_planProb_mul_planLoss [Fintype S] [Fintype A] [DecidableEq S]
    (L ℓ : ℕ → S → A → ℝ) (η : ℝ) (n h : ℕ) (d : S → ℝ) :
    ∑ s, d s * ∑ a : Fin n → A, planProb f L η n h s a * planLoss f ℓ n h s a =
      ∑ k ∈ range n, ∑ s, occupancy f L η n h d k s *
        ∑ a, stepProb f L η (n - (k + 1)) (h + k) s a * ℓ (h + k) s a := by
  rcases isEmpty_or_nonempty A with hA | hA
  · cases n with
    | zero => simp [planLoss]
    | succ n => simp
  induction n generalizing h d with
  | zero => simp [planLoss]
  | succ n ih =>
    set d' : S → ℝ := fun s' => ∑ s, d s * ∑ a, if f h s a = s' then stepProb f L η n h s a else 0
    have hfirst : ∀ s, ∑ a : Fin (n + 1) → A, planProb f L η (n + 1) h s a *
        planLoss f ℓ (n + 1) h s a = ∑ b, stepProb f L η n h s b * ℓ h s b +
        ∑ b, stepProb f L η n h s b * ∑ a' : Fin n → A,
          planProb f L η n (h + 1) (f h s b) a' * planLoss f ℓ n (h + 1) (f h s b) a' := by
      intro s
      rw [sum_plan_succ, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      simp only [planProb_cons, planLoss_cons]
      have h1 := sum_planProb f L η n (h + 1) (f h s b)
      calc ∑ a' : Fin n → A, stepProb f L η n h s b * planProb f L η n (h + 1) (f h s b) a' *
            (ℓ h s b + planLoss f ℓ n (h + 1) (f h s b) a')
          = stepProb f L η n h s b * ℓ h s b *
              ∑ a' : Fin n → A, planProb f L η n (h + 1) (f h s b) a' +
            stepProb f L η n h s b * ∑ a' : Fin n → A,
              planProb f L η n (h + 1) (f h s b) a' * planLoss f ℓ n (h + 1) (f h s b) a' := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun a' _ => ?_
            ring
        _ = _ := by rw [h1, mul_one]
    obtain ⟨E, hE⟩ : ∃ E : S → ℝ, ∀ s', E s' = ∑ a' : Fin n → A,
        planProb f L η n (h + 1) s' a' * planLoss f ℓ n (h + 1) s' a' := ⟨_, fun _ => rfl⟩
    have hregroup : ∑ s, d s * ∑ b, stepProb f L η n h s b * E (f h s b) =
        ∑ s', d' s' * E s' := by
      have hsplit : ∀ s', d' s' * E s' = ∑ s, ∑ b,
          (if f h s b = s' then d s * stepProb f L η n h s b * E s' else 0) := by
        intro s'
        simp only [d', sum_mul, mul_sum]
        refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      rw [sum_congr rfl fun s' _ => hsplit s', sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_ite_eq]
      simp only [mem_univ, ↓reduceIte]
      ring
    simp only [← hE] at hfirst ih ⊢
    simp only [hfirst, mul_add, sum_add_distrib]
    rw [hregroup]
    simp only [hE]
    rw [ih (h + 1) d', sum_range_succ' _ n]
    simp only [occupancy_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
    rw [show h + (k + 1) = h + 1 + k by omega, show n + 1 - (k + 1 + 1) = n - (k + 1) by omega]

end Cslib.MachineLearning.PathHedge
