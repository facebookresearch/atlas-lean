/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineGradientDescentRegretBounds

/-!
# Online learning when the loss remembers past decisions

A controller, a pricing rule or a training schedule pays in each round a loss that depends on its
last decisions, not only on the present one, because the state of the system remembers them. In the
round $t$ the loss is $f_t(y_1, \dots, y_m, x)$, where $x$ is the present decision and $y_j$ the
decision $j$ rounds earlier. Let $g_t(x) = f_t(x, \dots, x, x)$ be the loss of a decision kept for
ever, on a set $K$ of diameter at most $D$, with vectors $s_t(x)$ of norm at most $G$ such that
$g_t(x) + \langle s_t(x), y - x\rangle \le g_t(y)$ for all $x, y \in K$, and assume that $f_t$
exceeds $g_t$ at the present decision by at most $L \ge 0$ times the distances to the last $m$
decisions. Online gradient descent on the losses $g_t$ with step $\eta > 0$ then has the following
guarantees over $T$ rounds.

* **The decisions move slowly.** They move by at most $\eta G j$ in $j$ rounds.
* **Regret.** Against every fixed decision, the regret with memory is at most
  $D^2/(2\eta) + \eta G^2 T/2 + \eta L G m(m + 1) T/2$.
* **Tuned step.** With $\eta = D/\sqrt{T(G^2 + LGm(m + 1))}$, for $D, G > 0$ and $T \ge 1$, the
  regret is at most $D\sqrt{T(G^2 + LGm(m + 1))}$. This is the bound $GD\sqrt{T}$ without memory
  times $\sqrt{1 + (L/G) m(m + 1)}$: still of the order of $\sqrt{T}$ for fixed $m$, $L$, $G$ and
  $D$.
* **Memory matters.** With a switching cost on $[0, 1]$, playing the best point of each present loss
  has regret $n - 1$ over $2n$ rounds, $n \ge 1$, although its regret on the present losses alone is
  $-n$; staying at $0$ has regret $0$.

Losses that depend on all the past, an unknown memory length, lower bounds and bandit feedback are
not treated.

## Statements

* `norm_ogdIterVarying_sub_le`: the decisions move slowly.
* `lossWithMemory_sub_le`: regret.
* `lossWithMemory_sub_le_tuned`: tuned step.
* `lossWithMemory_switchingLoss`: memory matters.

## Proof

One projected step moves the decision by at most $\eta G$, since the projection is nonexpansive
towards the present decision. So the decision $j$ rounds earlier is within $\eta G j$, and the
memory adds at most $L \eta G (1 + 2 + \dots + m) = \eta L G m(m+1)/2$ to each round. The losses of
kept decisions contribute the regret bound $D^2/(2\eta) + \eta G^2 T/2$ of online gradient descent.

## References

* O. Anava, E. Hazan and S. Mannor, *Online Learning for Adversaries with Memory: Price of Past
  Mistakes*, NeurIPS 2015, Theorem 3.1 (not read; unverified), for regularized follow-the-leader on
  losses that remember past decisions.
* N. Agarwal, B. Bullins, E. Hazan, S. M. Kakade and K. Singh, *Online Control with Adversarial
  Disturbances*, ICML 2019, Theorem 4.6 and Appendix B (not read; unverified), for online gradient
  descent on such losses.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace
open Cslib.MachineLearning.OnlineGradientDescentAnytime
  Cslib.MachineLearning.OnlineGradientDescentRegretBounds

namespace Cslib.MachineLearning.OnlineLearningWithMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- **Total loss of decisions when the loss remembers the last m decisions.** Let $E$ be a set and
$m \in \mathbb{N}$, and for every round $t$ let $f_t(y_1, \dots, y_m, x)$ be a real loss of the
present decision $x$ and of the decisions $y_j$ made $j$ rounds earlier. For decisions $x_0, x_1,
\dots$, the total loss over the rounds $0, \dots, T - 1$ is $\sum_{t < T} f_t(x_{t-1}, \dots,
x_{t-m}, x_t)$, where $x_{t-j}$ is read as $x_0$ when $j > t$.

Source: introduced here. -/
def lossWithMemory (f : ℕ → (Fin m → E) → E → ℝ) (x : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, f t (fun j ↦ x (t - (j + 1))) (x t)

-- One step of projected gradient descent moves by at most `η G`.
private theorem norm_succ_sub_le {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) (s : ℕ → E → E) {G : ℝ}
    (hG : ∀ t, ∀ x ∈ K, ‖s t x‖ ≤ G) {η : ℝ} (hη : 0 ≤ η) {x0 : E} (hx0 : x0 ∈ K) (t : ℕ) :
    ‖ogdIterVarying proj s (fun _ ↦ η) x0 (t + 1) - ogdIterVarying proj s (fun _ ↦ η) x0 t‖ ≤
      η * G := by
  have hxK := ogdIterVarying_mem hprojK s (fun _ ↦ η) hx0 t
  have h := hproj (ogdIterVarying proj s (fun _ ↦ η) x0 t -
    η • s t (ogdIterVarying proj s (fun _ ↦ η) x0 t)) _ hxK
  simp only [ogdIterVarying]
  refine h.trans ?_
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (hG t _ hxK) hη

-- The sum `∑_{j < m} (j + 1)` is `m (m + 1) / 2`.
private theorem sum_range_add_one_mul_two (m : ℕ) :
    (∑ j ∈ range m, ((j : ℝ) + 1)) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_mul, ih]
    push_cast
    ring

/-! ### The theorems -/

/-- **Projected gradient steps of size $\eta \ge 0$, started in the set of decisions and with
gradients of norm at most $G$ on this set, move the decision by at most $\eta G j$ in $j$ rounds.**
Let $K$ be a subset of a real inner product space, and let the projection $Q$ take values in $K$
with $\|Q(y) - z\| \le \|y - z\|$ for every $y$ and every $z \in K$. Let $s_t(x)$ be vectors with
$\|s_t(x)\| \le G$ for every round $t$ and every $x \in K$, and let $\eta \ge 0$. Online gradient
descent with step $\eta$ starts at $x_0 \in K$ and plays $x_{t+1} = Q(x_t - \eta\, s_t(x_t))$ in
the rounds $t = 0, 1, \dots$ Then $\|x_t - x_{t-j}\| \le \eta G j$ for all $t$ and $j$, where
$x_{t-j}$ is read as $x_0$ when $j > t$.

Source: derived here. -/
theorem norm_ogdIterVarying_sub_le {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) (s : ℕ → E → E) {G : ℝ}
    (hG : ∀ t, ∀ x ∈ K, ‖s t x‖ ≤ G) {η : ℝ} (hη : 0 ≤ η) {x0 : E} (hx0 : x0 ∈ K) (t j : ℕ) :
    ‖ogdIterVarying proj s (fun _ ↦ η) x0 t - ogdIterVarying proj s (fun _ ↦ η) x0 (t - j)‖ ≤
      η * G * j := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 x0 hx0)
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge j t with hjt | hjt
    · have hstep := norm_succ_sub_le hprojK hproj s hG hη hx0 (t - (j + 1))
      rw [show t - (j + 1) + 1 = t - j by omega] at hstep
      calc ‖ogdIterVarying proj s (fun _ ↦ η) x0 t -
            ogdIterVarying proj s (fun _ ↦ η) x0 (t - (j + 1))‖
          ≤ ‖ogdIterVarying proj s (fun _ ↦ η) x0 t -
              ogdIterVarying proj s (fun _ ↦ η) x0 (t - j)‖ +
            ‖ogdIterVarying proj s (fun _ ↦ η) x0 (t - j) -
              ogdIterVarying proj s (fun _ ↦ η) x0 (t - (j + 1))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ η * G * j + η * G := add_le_add ih hstep
        _ = η * G * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    · rw [show t - (j + 1) = t - j by omega]
      refine ih.trans ?_
      have : (0 : ℝ) ≤ η * G := mul_nonneg hη hG0
      push_cast
      nlinarith

/-- **When the loss of a round exceeds that of keeping the present decision by at most $L \ge 0$
times the distances to the last $m$ decisions, online gradient descent with step $\eta > 0$ on the
losses of kept decisions has regret at most $D^2/(2\eta) + \eta G^2 T/2 + \eta L G m(m + 1)T/2$
against every fixed decision, for subgradients of norm at most $G$ on a set of decisions of
diameter at most $D$.** Let $K$ be a subset of a real inner product space, and let the projection
$Q$ take values in $K$ with $\|Q(y) - z\| \le \|y - z\|$ for every $y$ and every $z \in K$. Let $K$
have diameter at most $D$, and let $m \ge 0$. In the round $t$ the loss is
$f_t(y_1, \dots, y_m, x)$, where $x$ is the present decision and $y_j$ the decision $j$ rounds
earlier, the decisions before the round $0$ being $x_0$. The loss of a decision kept for ever is
$g_t(x) = f_t(x, \dots, x, x)$, with $g_t(x) + \langle s_t(x), y - x\rangle \le g_t(y)$ and
$\|s_t(x)\| \le G$ for all $x, y \in K$, and the losses remember the past decisions with
$f_t(y_1, \dots, y_m, x) \le g_t(x) + L \sum_{j} \|y_j - x\|$ for all $y_1, \dots, y_m, x \in K$,
where $L \ge 0$. The regret over $T$ rounds against a decision $u$ is the total loss paid,
$\sum_{t < T} f_t(x_{t-1}, \dots, x_{t-m}, x_t)$, minus $\sum_{t < T} g_t(u)$; for $T = 0$ it is
$0$. Online gradient descent with step $\eta$ starts at $x_0 \in K$ and plays
$x_{t+1} = Q(x_t - \eta\, s_t(x_t))$ in the rounds $t = 0, 1, \dots$ with $\eta > 0$. Then for
every $u \in K$ and every $T \ge 0$ the regret over $T$ rounds against $u$ is at most
$D^2/(2\eta) + \eta G^2 T/2 + \eta L G m(m + 1) T/2$.

Source: a bound of the form $D^2/\eta + T G^2 \eta + L m^2 \eta G T$ for online gradient descent on
the losses of kept decisions, for losses with a memory of $m$ rounds that are Lipschitz with
constant $L$ in each past decision, is N. Agarwal, B. Bullins, E. Hazan, S. M. Kakade and K. Singh,
*Online Control with Adversarial Disturbances*, ICML 2019, Theorem 4.6, with its proof in Appendix B
(not read; unverified). For regularized follow-the-leader on the losses of kept decisions, with
losses in $[0, 1]$ that are Lipschitz in all the decisions together, a regret bound is O. Anava, E.
Hazan and S. Mannor, *Online Learning for Adversaries with Memory: Price of Past Mistakes*, NeurIPS
2015, Theorem 3.1 (not read; unverified); it does not treat online gradient descent. Derived here:
this bound with these constants, under a memory condition on one side only, with its proof. -/
theorem lossWithMemory_sub_le {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {D G L : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (f : ℕ → (Fin m → E) → E → ℝ) (s : ℕ → E → E)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t (fun _ ↦ x) x + ⟪s t x, y - x⟫_ℝ ≤ f t (fun _ ↦ y) y)
    (hG : ∀ t, ∀ x ∈ K, ‖s t x‖ ≤ G) (hL : 0 ≤ L)
    (hmem : ∀ t, ∀ y : Fin m → E, (∀ j, y j ∈ K) → ∀ x ∈ K,
      f t y x ≤ f t (fun _ ↦ x) x + L * ∑ j, ‖y j - x‖)
    {η : ℝ} (hη : 0 < η) {x0 : E} (hx0 : x0 ∈ K) {u : E} (hu : u ∈ K) (T : ℕ) :
    lossWithMemory f (ogdIterVarying proj s (fun _ ↦ η) x0) T -
        ∑ t ∈ range T, f t (fun _ ↦ u) u ≤
      D ^ 2 / (2 * η) + η * G ^ 2 * T / 2 + η * L * G * (m * (m + 1)) * T / 2 := by
  set x := ogdIterVarying proj s (fun _ ↦ η) x0 with hx
  have hxK : ∀ t, x t ∈ K := ogdIterVarying_mem hprojK s (fun _ ↦ η) hx0
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 x0 hx0)
  -- the price of the memory in one round
  have hround : ∀ t, f t (fun j ↦ x (t - (j + 1))) (x t) ≤
      f t (fun _ ↦ x t) (x t) + η * L * G * (m * (m + 1)) / 2 := by
    intro t
    refine (hmem t _ (fun j ↦ hxK _) (x t) (hxK t)).trans ?_
    have hsum : ∑ j : Fin m, ‖x (t - (j + 1)) - x t‖ ≤ η * G * (m * (m + 1)) / 2 := by
      calc ∑ j : Fin m, ‖x (t - (j + 1)) - x t‖
          ≤ ∑ j : Fin m, η * G * ((j : ℝ) + 1) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_sub_rev]
            have := norm_ogdIterVarying_sub_le hprojK hproj s hG hη.le hx0 t (j + 1)
            push_cast at this
            exact this
        _ = η * G * (m * (m + 1)) / 2 := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) + 1) m,
              show ∑ j ∈ range m, ((j : ℝ) + 1) = m * (m + 1) / 2 by
                linarith [sum_range_add_one_mul_two m]]
            ring
    have := mul_le_mul_of_nonneg_left hsum hL
    linarith
  have hmemsum : lossWithMemory f x T ≤ ∑ t ∈ range T, f t (fun _ ↦ x t) (x t) +
      T * (η * L * G * (m * (m + 1)) / 2) := by
    unfold lossWithMemory
    calc ∑ t ∈ range T, f t (fun j ↦ x (t - (j + 1))) (x t)
        ≤ ∑ t ∈ range T, (f t (fun _ ↦ x t) (x t) + η * L * G * (m * (m + 1)) / 2) :=
          Finset.sum_le_sum fun t _ ↦ hround t
      _ = _ := by rw [Finset.sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  -- the regret on the losses of kept decisions
  have hkept : ∑ t ∈ range T, f t (fun _ ↦ x t) (x t) - ∑ t ∈ range T, f t (fun _ ↦ u) u ≤
      D ^ 2 / (2 * η) + η * G ^ 2 * T / 2 := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp only [range_zero, sum_empty, sub_self, Nat.cast_zero, mul_zero, zero_div, add_zero]
      positivity
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    have h := dynamic_regret_le hprojK hproj hD (f := fun t x ↦ f t (fun _ ↦ x) x) hsub hG
      (η := fun _ ↦ η) (fun _ ↦ hη) (fun _ ↦ le_rfl) hx0 (u := fun _ ↦ u) (fun _ ↦ hu) n
    simp only [sub_self, norm_zero, sum_const_zero, mul_zero, add_zero, sum_const, card_range,
      nsmul_eq_mul] at h
    rw [← Finset.sum_sub_distrib]
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  have hfinal := add_le_add hmemsum hkept
  nlinarith [hfinal]

/-- **When the loss of a round exceeds that of keeping the present decision by at most $L \ge 0$
times the distances to the last $m$ decisions, online gradient descent with the step
$\eta = D/\sqrt{T(G^2 + LG m(m + 1))}$ on the losses of kept decisions has regret at most
$D\sqrt{T(G^2 + LG m(m + 1))}$ over $T \ge 1$ rounds against every fixed decision, for subgradients
of norm at most $G > 0$ on a set of decisions of diameter at most $D > 0$.** Let $K$ be a subset of
a real inner product space, and let the projection $Q$ take values in $K$ with
$\|Q(y) - z\| \le \|y - z\|$ for every $y$ and every $z \in K$. Let $K$ have diameter at most
$D > 0$, and let $m \ge 0$. In the round $t$ the loss is $f_t(y_1, \dots, y_m, x)$, where $x$ is
the present decision and $y_j$ the decision $j$ rounds earlier, the decisions before the round $0$
being $x_0$. The loss of a decision kept for ever is $g_t(x) = f_t(x, \dots, x, x)$, with
$g_t(x) + \langle s_t(x), y - x\rangle \le g_t(y)$ and $\|s_t(x)\| \le G$ for all $x, y \in K$,
where $G > 0$, and the losses remember the past decisions with
$f_t(y_1, \dots, y_m, x) \le g_t(x) + L \sum_{j} \|y_j - x\|$ for all $y_1, \dots, y_m, x \in K$,
where $L \ge 0$. The regret over $T$ rounds against a decision $u$ is the total loss paid,
$\sum_{t < T} f_t(x_{t-1}, \dots, x_{t-m}, x_t)$, minus $\sum_{t < T} g_t(u)$; for $T = 0$ it is
$0$. Online gradient descent with step $\eta$ starts at $x_0 \in K$ and plays
$x_{t+1} = Q(x_t - \eta\, s_t(x_t))$ in the rounds $t = 0, 1, \dots$ with
$\eta = D/\sqrt{T(G^2 + LGm(m + 1))}$, for a number of rounds $T \ge 1$. Then for every $u \in K$
the regret over $T$ rounds against $u$ is at most $D\sqrt{T(G^2 + LGm(m + 1))}$.

Source: a bound of the form $D^2/\eta + T G^2 \eta + L m^2 \eta G T$ for online gradient descent on
the losses of kept decisions, for losses with a memory of $m$ rounds that are Lipschitz with
constant $L$ in each past decision, from which a tuned step gives a regret of the order of $\sqrt
T$, is N. Agarwal, B. Bullins, E. Hazan, S. M. Kakade and K. Singh, *Online Control with Adversarial
Disturbances*, ICML 2019, Theorem 4.6, with its proof in Appendix B (not read; unverified). For
regularized follow-the-leader on the losses of kept decisions, with losses in $[0, 1]$ that are
Lipschitz in all the decisions together, a regret bound is O. Anava, E. Hazan and S. Mannor, *Online
Learning for Adversaries with Memory: Price of Past Mistakes*, NeurIPS 2015, Theorem 3.1 (not read;
unverified); it does not treat online gradient descent. Derived here: this bound with these
constants, under a memory condition on one side only, with its proof. -/
theorem lossWithMemory_sub_le_tuned {K : Set E} {proj : E → E} (hprojK : ∀ y, proj y ∈ K)
    (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {D G L : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (f : ℕ → (Fin m → E) → E → ℝ) (s : ℕ → E → E)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t (fun _ ↦ x) x + ⟪s t x, y - x⟫_ℝ ≤ f t (fun _ ↦ y) y)
    (hG : ∀ t, ∀ x ∈ K, ‖s t x‖ ≤ G) (hL : 0 ≤ L)
    (hmem : ∀ t, ∀ y : Fin m → E, (∀ j, y j ∈ K) → ∀ x ∈ K,
      f t y x ≤ f t (fun _ ↦ x) x + L * ∑ j, ‖y j - x‖)
    (hD0 : 0 < D) (hG0 : 0 < G) {x0 : E} (hx0 : x0 ∈ K) {u : E} (hu : u ∈ K) {T : ℕ}
    (hT : 1 ≤ T) :
    lossWithMemory f (ogdIterVarying proj s
        (fun _ ↦ D / Real.sqrt (T * (G ^ 2 + L * G * (m * (m + 1))))) x0) T -
        ∑ t ∈ range T, f t (fun _ ↦ u) u ≤
      D * Real.sqrt (T * (G ^ 2 + L * G * (m * (m + 1)))) := by
  set C := G ^ 2 + L * G * (m * (m + 1)) with hC
  have hCpos : 0 < C := by
    have : 0 ≤ L * G * (m * (m + 1)) := by positivity
    nlinarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set S := Real.sqrt (T * C) with hS
  have hSpos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS2 : S ^ 2 = T * C := Real.sq_sqrt (by positivity)
  have h := lossWithMemory_sub_le hprojK hproj hD f s hsub hG hL hmem
    (η := D / S) (by positivity) hx0 hu T
  refine h.trans (le_of_eq ?_)
  have hcomb : D ^ 2 / (2 * (D / S)) + D / S * G ^ 2 * T / 2 +
      D / S * L * G * (m * (m + 1)) * T / 2 = D * S / 2 + D * (T * C) / (2 * S) := by
    rw [hC]
    field_simp
    ring
  rw [hcomb, ← hS2]
  field_simp
  ring

/-- **Losses with a switching cost.** On the real line, the loss of the round $t$ is $f_t(y, x) =
(-1)^t x + |x - y|$, where $x$ is the present decision and $y$ the previous one.

Source: introduced here. -/
def switchingLoss : ℕ → (Fin 1 → ℝ) → ℝ → ℝ := fun t y x ↦ (-1) ^ t * x + |x - y 0|

/-- **Decisions that jump between 0 and 1.** The decision of the round $t$ is $0$ when $t$ is even
and $1$ when $t$ is odd.

Source: introduced here. -/
noncomputable def jumpingDecisions : ℕ → ℝ := fun t ↦ if t % 2 = 0 then 0 else 1

/-- **With a switching cost, playing the best point of each present loss has regret $n - 1$ over
$2n$ rounds, for $n \ge 1$, although its regret on the present losses alone is $-n$.** On the real
line, let the loss of the round $t$ be $f_t(y, x) = (-1)^t x + |x - y|$, where $x$ is the present
decision and $y$ the previous one, the decision before the round $0$ being the first decision. Let
the decisions be $x_t = 0$ for even $t$ and $x_t = 1$ for odd $t$, let $n$ be a natural number and
$u$ a real number. Then:

1. $(-1)^t x_t \le (-1)^t v$ for every $v \in [0, 1]$ and every $t$: since $x_t \in \{0, 1\}$, $x_t$
   minimizes the present loss $(-1)^t x$ over $[0, 1]$;
2. if $n \ge 1$, the total loss of these decisions over the rounds $0, \dots, 2n - 1$ minus that of
   the decision $u$ kept for ever is $n - 1$;
3. $\sum_{t < 2n} \big((-1)^t x_t - (-1)^t u\big) = -n$;
4. the decisions that stay at $0$ have total loss over the rounds $0, \dots, 2n - 1$ equal to that
   of the decision $u$ kept for ever.

Source: derived here. -/
theorem lossWithMemory_switchingLoss (n : ℕ) (u : ℝ) :
    (∀ t, ∀ v ∈ Set.Icc (0 : ℝ) 1, (-1) ^ t * jumpingDecisions t ≤ (-1) ^ t * v) ∧
    (1 ≤ n → lossWithMemory switchingLoss jumpingDecisions (2 * n) -
        ∑ t ∈ range (2 * n), switchingLoss t (fun _ ↦ u) u = n - 1) ∧
    ∑ t ∈ range (2 * n), ((-1) ^ t * jumpingDecisions t - (-1) ^ t * u) = -n ∧
    lossWithMemory switchingLoss (fun _ ↦ 0) (2 * n) -
        ∑ t ∈ range (2 * n), switchingLoss t (fun _ ↦ u) u = 0 := by
  -- the comparator pays `(-1)^t u`, and pairs of rounds cancel
  have hcomp : ∀ k, ∑ t ∈ range (2 * k), switchingLoss t (fun _ ↦ u) u = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
      simp only [switchingLoss, sub_self, abs_zero, add_zero, pow_succ, pow_mul]
      norm_num
  have hjump : ∀ k, lossWithMemory switchingLoss jumpingDecisions (2 * (k + 1)) = k := by
    intro k
    induction k with
    | zero =>
      simp [lossWithMemory, switchingLoss, jumpingDecisions, sum_range_succ]
    | succ k ih =>
      unfold lossWithMemory at ih ⊢
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
      have h1 : (2 * (k + 1)) % 2 = 0 := by omega
      have h2 : (2 * (k + 1) + 1) % 2 = 1 := by omega
      have h3 : (2 * (k + 1) - 1) % 2 = 1 := by omega
      have h4 : (2 * (k + 1) + 1 - 1) % 2 = 0 := by omega
      simp only [switchingLoss, jumpingDecisions, Fin.val_zero, zero_add, h1, h2, h3, h4,
        ↓reduceIte, one_ne_zero]
      rw [pow_succ, pow_mul]
      norm_num
  have hpresent : ∀ k, ∑ t ∈ range (2 * k), ((-1) ^ t * jumpingDecisions t - (-1) ^ t * u) =
      -k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp only [jumpingDecisions, h1, h2, ↓reduceIte, one_ne_zero, pow_succ, pow_mul]
      norm_num
      ring
  have hstay : ∀ k, lossWithMemory switchingLoss (fun _ ↦ 0) (2 * k) = 0 := by
    intro k
    simp [lossWithMemory, switchingLoss]
  refine ⟨fun t v hv ↦ ?_, fun hn ↦ ?_, hpresent _, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one t with h | h
    · obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r := ⟨t / 2, by omega⟩
      simp only [jumpingDecisions, h, ↓reduceIte, pow_mul]
      norm_num
      exact hv.1
    · obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r + 1 := ⟨t / 2, by omega⟩
      simp only [jumpingDecisions, h, one_ne_zero, pow_succ, pow_mul]
      norm_num
      exact hv.2
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hjump, hcomp]
    push_cast
    ring
  · rw [hstay, hcomp, sub_zero]

end Cslib.MachineLearning.OnlineLearningWithMemory
