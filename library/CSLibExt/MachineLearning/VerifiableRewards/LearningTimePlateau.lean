/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SoftmaxBanditGradients

/-!
# The time to learn from verifiable rewards

A question has one correct answer $c$ among the answers of a finite set $Y$; the reward is $1$
for $c$ and $0$ for the other answers. A softmax policy $\pi_\theta(a) = e^{\theta_a} /
\sum_b e^{\theta_b}$ is trained by exact gradient ascent on its success rate
$p(\theta) = \pi_\theta(c)$, whose gradient has the coordinates
$\pi_\theta(a)(\mathbf 1\{a = c\} - p(\theta))$. If the policy starts with a small success rate
$p_0$, nothing seems to happen for a long time, then the policy learns. With a constant step
$\eta$, the number of steps needed to reach the success rate $1/2$ lies between
$(1/p_0 - 2)/(2\eta)$ and $(4 + \eta)/(\eta p_0) + 1$: it is of the order of $1/p_0$, whatever the
probabilities of the wrong answers. With sampled rewards instead of the exact gradient, the first
correct answer needs about $1/p_0$ samples anyway (not formalized).

* `learning_time`: the success rate increases; $1/p$ decreases by at most $2\eta$ per step, and
  by at least $\eta/(4 + \eta)$ per step while $p \le 1/2$; hence the two bounds on the time.

## Implementation notes

One step multiplies $e^{\theta_c}$ by $e^{\eta p(1 - p)}$ and $e^{\theta_a}$, for $a \ne c$, by
$e^{-\eta p \pi(a)}$, so
$1/p_{n+1} = 1 + \frac1p \sum_{a \ne c} \pi(a) e^{-\eta p (\pi(a) + 1 - p)}$. As
$0 \le \pi(a) \le 1 - p$, each exponential lies between $e^{-2\eta p(1 - p)} \ge
1 - 2\eta p(1 - p)$ and $e^{-\eta p (1 - p)} \le 1/(1 + \eta p (1 - p))$, and
$\sum_{a \ne c} \pi(a) = 1 - p$. This gives
$1/p - 2\eta(1 - p)^2 \le 1/p_{n+1} \le 1/p - \eta (1 - p)^2 / (1 + \eta p (1 - p))$; for
$p \le 1/2$, $(1 - p)^2 \ge 1/4$ and $p(1 - p) \le 1/4$. The update is written with the gradient
`SoftmaxBandit.gradient` of the softmax objective without entropy term, whose derivative property
is `SoftmaxBandit.hasFDerivAt_objective`.

## Conventions

The answers form any finite type, so one answer is allowed (then $p = 1$ throughout). The step is
constant and the gradient exact; the logits are real and every answer has positive probability.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.LearningTimePlateau

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One step -/

-- `1 / π_w(c) = ∑ b, e^{w b - w c}`.
omit [DecidableEq ι] in
private lemma one_div_softmax (w : ι → ℝ) (c : ι) :
    1 / softmax w c = ∑ b, exp (w b - w c) := by
  simp only [softmax, one_div_div, sum_div, exp_sub]

-- `e^{z b - z c} = π_z(b) / π_z(c)`.
omit [DecidableEq ι] in
private lemma exp_sub_eq (z : ι → ℝ) (b c : ι) :
    exp (z b - z c) = softmax z b / softmax z c := by
  have : Nonempty ι := ⟨c⟩
  simp only [softmax]
  rw [div_div_div_cancel_right₀ (sum_exp_pos z).ne', exp_sub]

-- One step along `g`: `1 / π_{z + η g}(c) = (1 / π_z(c)) ∑ b, π_z(b) e^{η (g b - g c)}`.
omit [DecidableEq ι] in
private lemma one_div_softmax_add (z g : ι → ℝ) (η : ℝ) (c : ι) :
    1 / softmax (fun a => z a + η * g a) c =
      (∑ b, softmax z b * exp (η * (g b - g c))) / softmax z c := by
  rw [one_div_softmax, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [show z b + η * g b - (z c + η * g c) = (z b - z c) + η * (g b - g c) by ring, exp_add,
    exp_sub_eq]
  ring

-- The two bounds of one step of gradient ascent on the success probability.
private lemma step_bounds (z : ι → ℝ) (c : ι) {η : ℝ} (hη : 0 < η) :
    1 / softmax z c - 2 * η * (1 - softmax z c) ^ 2 ≤
      1 / softmax (fun a => z a + η * (softmax z a * ((if a = c then 1 else 0) -
        softmax z c))) c ∧
    1 / softmax (fun a => z a + η * (softmax z a * ((if a = c then 1 else 0) -
        softmax z c))) c ≤
      1 / softmax z c - η * (1 - softmax z c) ^ 2 /
        (1 + η * (softmax z c * (1 - softmax z c))) := by
  have : Nonempty ι := ⟨c⟩
  set p := softmax z c with hp
  have hp0 : 0 < p := softmax_pos z c
  set g : ι → ℝ := fun a => softmax z a * ((if a = c then 1 else 0) - p) with hg
  rw [one_div_softmax_add z g η c]
  have hgc : g c = p * (1 - p) := by simp [hg, hp]
  -- Split off the correct answer.
  set u := ∑ b ∈ univ.erase c, softmax z b * exp (η * (g b - g c)) with hu
  have hsplit : ∑ b, softmax z b * exp (η * (g b - g c)) = p + u := by
    rw [← add_sum_erase _ _ (mem_univ c), sub_self, mul_zero, exp_zero, mul_one]
  have hrest : ∑ b ∈ univ.erase c, softmax z b = 1 - p := by
    have := sum_softmax z
    rw [← add_sum_erase _ _ (mem_univ c)] at this
    linarith
  have hp1 : p < 1 ∨ p = 1 := by
    have : p ≤ 1 := by
      have := sum_softmax z
      rw [← add_sum_erase _ _ (mem_univ c)] at this
      have : 0 ≤ ∑ b ∈ univ.erase c, softmax z b :=
        sum_nonneg fun b _ => (softmax_pos z b).le
      linarith
    exact this.lt_or_eq
  have hp1' : p ≤ 1 := by rcases hp1 with h | h <;> linarith
  set x := η * (p * (1 - p)) with hx
  have hx0 : 0 ≤ x := by
    have : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
    positivity
  -- The exponents of the other answers.
  have hexp : ∀ b ∈ univ.erase c, η * (g b - g c) = -(η * p * (softmax z b + (1 - p))) := by
    intro b hb
    have hbc : b ≠ c := ne_of_mem_erase hb
    rw [hgc]
    simp only [hg, hbc, ite_false]
    ring
  have hπ : ∀ b ∈ univ.erase c, softmax z b ≤ 1 - p := by
    intro b hb
    rw [← hrest]
    exact single_le_sum (f := softmax z) (fun j _ => (softmax_pos z j).le) hb
  have hlow : (1 - p) * (1 - 2 * x) ≤ u := by
    rw [← hrest, sum_mul]
    refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (softmax_pos z b).le
    rw [hexp b hb]
    have h1 := add_one_le_exp (-(η * p * (softmax z b + (1 - p))))
    have h2 : η * p * (softmax z b + (1 - p)) ≤ 2 * x := by
      have := hπ b hb
      have : 0 ≤ η * p := by positivity
      nlinarith
    linarith
  have hup : u ≤ (1 - p) / (1 + x) := by
    rw [← hrest, sum_div]
    refine sum_le_sum fun b hb => ?_
    rw [hexp b hb, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (softmax_pos z b).le
    have h1 : exp (-(η * p * (softmax z b + (1 - p)))) ≤ exp (-x) :=
      exp_le_exp.2 (by
        have : 0 ≤ η * p * softmax z b := by have := softmax_pos z b; positivity
        nlinarith)
    have h2 : exp (-x) ≤ 1 / (1 + x) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp x])
    linarith
  rw [hsplit]
  constructor
  · rw [le_div_iff₀ hp0]
    have : (1 / p - 2 * η * (1 - p) ^ 2) * p = 1 - 2 * η * (1 - p) ^ 2 * p := by
      field_simp
    rw [this]
    nlinarith
  · rw [div_le_iff₀ hp0]
    have : (1 / p - η * (1 - p) ^ 2 / (1 + x)) * p = 1 - (1 - p) * x / (1 + x) := by
      rw [hx]
      field_simp
    rw [this]
    have e : (1 - p) / (1 + x) = (1 - p) - (1 - p) * x / (1 + x) := by
      field_simp
      ring
    linarith

-- The gradient of the softmax objective, without entropy term, for the reward of a correct answer.
private lemma gradient_eq (z : ι → ℝ) (c a : ι) :
    SoftmaxBandit.gradient 0 (fun b => if b = c then 1 else 0) z a =
      softmax z a * ((if a = c then 1 else 0) - softmax z c) := by
  simp [SoftmaxBandit.gradient, SoftmaxBandit.objective, SoftmaxBandit.regularizedValue]

/-- **The time to learn from verifiable rewards is of the order of the inverse of the initial
success rate.** Let $Y$ be a finite set of answers and $c \in Y$ the correct one. For logits
$\theta : Y \to \mathbb{R}$ let $\pi_\theta(a) = e^{\theta_a} / \sum_{b \in Y} e^{\theta_b}$. Let
$\eta > 0$, let $(\theta_n)_{n \ge 0}$ satisfy
$$\theta_{n+1}(a) = \theta_n(a) + \eta\, \pi_{\theta_n}(a) \bigl(\mathbf 1\{a = c\} - p_n\bigr)
\qquad \text{for every } a \in Y,$$
the step of gradient ascent on the success rate, and let $p_n = \pi_{\theta_n}(c)$. Then:

1. $p_n \le p_{n+1}$ for every $n$;
2. $1/p_{n+1} \ge 1/p_n - 2\eta$ for every $n$;
3. if $p_n \le 1/2$, then $1/p_{n+1} \le 1/p_n - \eta/(4 + \eta)$;
4. $1/p_n \ge 1/p_0 - 2\eta n$ for every $n$;
5. if $p_n \ge 1/2$, then $n \ge (1/p_0 - 2)/(2\eta)$;
6. there is an $n \le (4 + \eta)/(\eta\, p_0) + 1$ with $p_n > 1/2$.

Source: derived here. -/
theorem learning_time {c : ι} {η : ℝ} (hη : 0 < η) {θ : ℕ → ι → ℝ}
    (hθ : ∀ n a, θ (n + 1) a =
      θ n a + η * SoftmaxBandit.gradient 0 (fun b => if b = c then 1 else 0) (θ n) a) :
    (∀ n, softmax (θ n) c ≤ softmax (θ (n + 1)) c) ∧
    (∀ n, 1 / softmax (θ n) c - 2 * η ≤ 1 / softmax (θ (n + 1)) c) ∧
    (∀ n, softmax (θ n) c ≤ 1 / 2 →
      1 / softmax (θ (n + 1)) c ≤ 1 / softmax (θ n) c - η / (4 + η)) ∧
    (∀ n : ℕ, 1 / softmax (θ 0) c - 2 * η * n ≤ 1 / softmax (θ n) c) ∧
    (∀ n : ℕ, 1 / 2 ≤ softmax (θ n) c → (1 / softmax (θ 0) c - 2) / (2 * η) ≤ n) ∧
    ∃ n : ℕ, (n : ℝ) ≤ (4 + η) / η * (1 / softmax (θ 0) c) + 1 ∧ 1 / 2 < softmax (θ n) c := by
  have : Nonempty ι := ⟨c⟩
  have hpos : ∀ n, 0 < softmax (θ n) c := fun n => softmax_pos _ c
  have hle1 : ∀ n, softmax (θ n) c ≤ 1 := fun n => by
    have := sum_softmax (θ n)
    rw [← add_sum_erase _ _ (mem_univ c)] at this
    have : 0 ≤ ∑ b ∈ univ.erase c, softmax (θ n) b :=
      sum_nonneg fun b _ => (softmax_pos _ b).le
    linarith
  have hstep : ∀ n, θ (n + 1) = fun a => θ n a + η * (softmax (θ n) a *
      ((if a = c then 1 else 0) - softmax (θ n) c)) := fun n => by
    funext a
    rw [hθ n a, gradient_eq]
  have hb : ∀ n, 1 / softmax (θ n) c - 2 * η * (1 - softmax (θ n) c) ^ 2 ≤
      1 / softmax (θ (n + 1)) c ∧ 1 / softmax (θ (n + 1)) c ≤ 1 / softmax (θ n) c -
        η * (1 - softmax (θ n) c) ^ 2 / (1 + η * (softmax (θ n) c * (1 - softmax (θ n) c))) :=
    fun n => by rw [hstep n]; exact step_bounds (θ n) c hη
  have hden : ∀ n, 0 < 1 + η * (softmax (θ n) c * (1 - softmax (θ n) c)) := fun n => by
    have hp := hpos n
    have h1 := hle1 n
    have : 0 ≤ softmax (θ n) c * (1 - softmax (θ n) c) := mul_nonneg hp.le (by linarith)
    nlinarith
  -- Item 3.
  have h3 : ∀ n, softmax (θ n) c ≤ 1 / 2 →
      1 / softmax (θ (n + 1)) c ≤ 1 / softmax (θ n) c - η / (4 + η) := by
    intro n hn
    have hp := hpos n
    set p := softmax (θ n) c
    have hq : η / (4 + η) ≤ η * (1 - p) ^ 2 / (1 + η * (p * (1 - p))) := by
      rw [show η / (4 + η) = (η / 4) / (1 + η / 4) by field_simp]
      refine div_le_div₀ (mul_nonneg hη.le (sq_nonneg _)) ?_ (hden n) ?_
      · have h14 : 1 / 4 ≤ (1 - p) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h14 hη.le]
      · have h14 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
        nlinarith [mul_le_mul_of_nonneg_left h14 hη.le]
    linarith [(hb n).2]
  -- Item 2.
  have h2 : ∀ n, 1 / softmax (θ n) c - 2 * η ≤ 1 / softmax (θ (n + 1)) c := by
    intro n
    have hp := hpos n
    have := hle1 n
    have : (1 - softmax (θ n) c) ^ 2 ≤ 1 := by nlinarith
    nlinarith [(hb n).1]
  -- Item 4.
  have h4 : ∀ n : ℕ, 1 / softmax (θ 0) c - 2 * η * n ≤ 1 / softmax (θ n) c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h2 n
      push_cast
      linarith
  refine ⟨fun n => ?_, h2, h3, h4, fun n hn => ?_, ?_⟩
  · -- Item 1.
    have h := (hb n).2
    have : 0 ≤ η * (1 - softmax (θ n) c) ^ 2 /
        (1 + η * (softmax (θ n) c * (1 - softmax (θ n) c))) :=
      div_nonneg (mul_nonneg hη.le (sq_nonneg _)) (hden n).le
    have h' : 1 / softmax (θ (n + 1)) c ≤ 1 / softmax (θ n) c := by linarith
    exact (one_div_le_one_div (hpos _) (hpos _)).1 h'
  · -- Item 5.
    have h := h4 n
    have : 1 / softmax (θ n) c ≤ 2 := by
      rw [div_le_iff₀ (hpos n)]
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  · -- Item 6.
    by_contra hcon
    push Not at hcon
    set x := (4 + η) / η * (1 / softmax (θ 0) c) with hx
    set M := ⌈x⌉₊ with hM
    have hx0 : 0 ≤ x := by
      rw [hx]
      have := hpos 0
      exact mul_nonneg (div_nonneg (by linarith) hη.le) (by positivity)
    have hMx : x ≤ M := Nat.le_ceil x
    have hM1 : (M : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
    have hc : η / (4 + η) * x = 1 / softmax (θ 0) c := by
      rw [hx]
      field_simp
    have key : ∀ n : ℕ, n ≤ M → 1 / softmax (θ n) c ≤ 1 / softmax (θ 0) c - η / (4 + η) * n := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hnM : n ≤ M := by omega
        have hn' : (n : ℝ) ≤ x + 1 := by
          have : (n : ℝ) ≤ M := by exact_mod_cast hnM
          linarith
        have := h3 n (hcon n hn')
        have := ih hnM
        push_cast
        linarith
    have hfin := key M le_rfl
    have : η / (4 + η) * x ≤ η / (4 + η) * M :=
      mul_le_mul_of_nonneg_left hMx (div_nonneg hη.le (by linarith))
    have := hpos M
    have : 0 < 1 / softmax (θ M) c := by positivity
    linarith

end Cslib.MachineLearning.VerifiableRewards.LearningTimePlateau
