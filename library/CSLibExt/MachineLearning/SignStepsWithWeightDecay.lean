/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import MathlibExt.Algebra.AffineRecurrenceConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Sign steps with decoupled weight decay

Optimizers such as signSGD and Lion give each coordinate an update of size at most the step size
$\eta$, and decoupled weight decay multiplies the weights by $1 - \eta\lambda$ before each update.
What does the weight decay do to such steps? For $0 < \eta\lambda \le 1$ the distance of every
coordinate to the box $[-1/\lambda, 1/\lambda]$ tends to $0$ at a geometric rate. For sign descent
with $0 < \eta\lambda < 1$ on a separable loss whose partial derivatives have the sign of
$w(k) - c(k)$, a coordinate whose minimizer $c(k)$ lies outside $(-1/\lambda, 1/\lambda)$ goes to
the nearest end of the box, and a coordinate whose minimizer lies inside ends in an interval of
length $2\eta$ that contains $c(k)$ and is centred at $(1 - \eta\lambda) c(k)$. For
$0 < \eta(h + \lambda) < 2$, the gradient iteration for $(h/2)(w - c)^2 + (\lambda/2) w^2$ instead
converges to the critical point $hc/(h + \lambda)$.

In the first two theorems, $\eta$ is the step size and $\lambda > 0$ the weight decay; a run updates
every coordinate $k$ of $w$ by $w_{t+1}(k) = (1 - \eta\lambda) w_t(k) - \eta u_t(k)$.

* `box_attracts`: for $\eta \ge 0$, $\eta\lambda \le 1$ and updates with $|u_t(k)| \le 1$,
  $\max(|w_t(k)| - 1/\lambda, 0) \le (1 - \eta\lambda)^t \max(|w_0(k)| - 1/\lambda, 0)$ for every
  $t$ and $k$; a coordinate that starts in $[-1/\lambda, 1/\lambda]$ stays there; and for
  $\eta > 0$, $\max(|w_t(k)| - 1/\lambda, 0) \to 0$.
* `sign_descent_with_weight_decay`: for $\eta > 0$, $\eta\lambda < 1$, real numbers $c(k)$ and real
  functions $g_k$ with $\operatorname{sign} g_k(x) = \operatorname{sign}(x - c(k))$ for every real
  $x$, the sign descent $u_t(k) = \operatorname{sign} g_k(w_t(k))$ has, for every $k$:
  $w_t(k) \to 1/\lambda$ if $c(k) \ge 1/\lambda$, and $w_t(k) \to -1/\lambda$ if
  $c(k) \le -1/\lambda$; if $|c(k)| < 1/\lambda$, from some time on $w_t(k)$ lies in
  $[c(k) - \eta(1 + \lambda c(k)), c(k) + \eta(1 - \lambda c(k))]$, which contains $c(k)$; every
  step moves $w(k)$ by at least $\eta \min(1 - \lambda|c(k)|, \lambda|c(k)|)$; and for
  $0 < |c(k)| < 1/\lambda$ the run $w_t(k)$ does not converge.
* `penalty_comparison`: for real $h$, $\lambda$, $c$ and $\eta$ with $0 < \eta(h + \lambda) < 2$,
  the gradient iteration $w_{t+1} = w_t - \eta(h(w_t - c) + \lambda w_t)$ for
  $(h/2)(w - c)^2 + (\lambda/2) w^2$ converges to $hc/(h + \lambda)$.

**Reading.** With $\lambda = 1/10$ and $\eta = 1/100$ the box is $[-10, 10]$. For the loss
$(1/2)(w - 25)^2$, sign descent with weight decay goes to $10$ from every start, while gradient
descent with the penalty $(\lambda/2) w^2$ goes to $250/11$. For the loss $(1/2)(w - 3)^2$, sign
descent with weight decay ends in $[2987/1000, 3007/1000]$ and moves by at least $3/1000$ at every
step, while gradient descent with the penalty goes to $30/11$.

## References

* I. Loshchilov and F. Hutter, *Decoupled weight decay regularization*, International Conference
  on Learning Representations (2019).
* J. Bernstein, Y.-X. Wang, K. Azizzadenesheli and A. Anandkumar, *signSGD: compressed optimisation
  for non-convex problems*, International Conference on Machine Learning (2018).
* X. Chen et al., *Symbolic discovery of optimization algorithms*, Advances in Neural Information
  Processing Systems 36 (2023).
* L. Chen, B. Liu, K. Liang and Q. Liu, *Lion secretly solves constrained optimization: as Lyapunov
  predicts*, International Conference on Learning Representations (2024).
* S. Xie and Z. Li, *Implicit bias of AdamW: $\ell_\infty$-norm constrained optimization*,
  International Conference on Machine Learning (2024).
-/

@[expose] public section

namespace Cslib.MachineLearning.SignStepsWithWeightDecay

open Filter Topology Set

/-! ### Any update of size at most one -/

/-- **With decoupled weight decay $\lambda > 0$, a step $\eta \ge 0$ with $\eta\lambda \le 1$ and
updates of size at most one, the distance of every coordinate to the box $[-1/\lambda, 1/\lambda]$
is at most $(1 - \eta\lambda)^t$ times its initial value, so that it tends to $0$ when $\eta > 0$.**
Let $\iota$ be any index set, $\lambda > 0$ and $\eta \ge 0$ with $\eta\lambda \le 1$, and let
$u_t(k)$ be real numbers with $|u_t(k)| \le 1$, for instance signs of real numbers, as in signSGD
and Lion. Let $w_{t+1}(k) = (1 - \eta\lambda) w_t(k) - \eta u_t(k)$ for every $t$ and every $k$ in
$\iota$. Then:

1. $\max(|w_t(k)| - 1/\lambda, 0) \le (1 - \eta\lambda)^t \max(|w_0(k)| - 1/\lambda, 0)$ for every
   $t$ and $k$;
2. if $|w_0(k)| \le 1/\lambda$, then $|w_t(k)| \le 1/\lambda$ for every $t$;
3. if $\eta > 0$, then $\max(|w_t(k)| - 1/\lambda, 0) \to 0$ as $t \to \infty$, for every $k$.

Source: the update is decoupled weight decay, from I. Loshchilov and F. Hutter, *Decoupled weight
decay regularization*, International Conference on Learning Representations (2019), here with an
update of size at most one, as in J. Bernstein, Y.-X. Wang, K. Azizzadenesheli and A. Anandkumar,
*signSGD: compressed optimisation for non-convex problems*, International Conference on Machine
Learning (2018), and in X. Chen et al., *Symbolic discovery of optimization algorithms*, Advances in
Neural Information Processing Systems 36 (2023). In substance, the box $\|w\|_\infty \le 1/\lambda$
as the set that Lion with weight decay is drawn to is in L. Chen, B. Liu, K. Liang and Q. Liu,
*Lion secretly solves constrained optimization: as Lyapunov predicts*, International Conference on
Learning Representations (2024); written here for discrete steps with any update of size at most
one, and the proof is derived here. -/
theorem box_attracts {ι : Type*} {η lam : ℝ} (hlam : 0 < lam) (hη : 0 ≤ η) (hηlam : η * lam ≤ 1)
    (w u : ℕ → ι → ℝ) (hu : ∀ t k, |u t k| ≤ 1)
    (hw : ∀ t k, w (t + 1) k = (1 - η * lam) * w t k - η * u t k) :
    (∀ t k, max (|w t k| - 1 / lam) 0 ≤ (1 - η * lam) ^ t * max (|w 0 k| - 1 / lam) 0) ∧
      (∀ k, |w 0 k| ≤ 1 / lam → ∀ t, |w t k| ≤ 1 / lam) ∧
      (0 < η → ∀ k, Tendsto (fun t => max (|w t k| - 1 / lam) 0) atTop (𝓝 0)) := by
  have ha0 : 0 ≤ 1 - η * lam := by linarith
  have hstep : ∀ t k, max (|w (t + 1) k| - 1 / lam) 0 ≤
      (1 - η * lam) * max (|w t k| - 1 / lam) 0 := by
    intro t k
    have h1 : |w (t + 1) k| ≤ (1 - η * lam) * |w t k| + η := by
      rw [hw]
      calc |(1 - η * lam) * w t k - η * u t k| ≤ |(1 - η * lam) * w t k| + |η * u t k| :=
            abs_sub _ _
        _ = (1 - η * lam) * |w t k| + η * |u t k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hη]
        _ ≤ (1 - η * lam) * |w t k| + η * 1 := by gcongr; exact hu t k
        _ = (1 - η * lam) * |w t k| + η := by ring
    have e : (1 - η * lam) * |w t k| + η - 1 / lam = (1 - η * lam) * (|w t k| - 1 / lam) := by
      field_simp
      ring
    refine max_le ?_ (mul_nonneg ha0 (le_max_right _ _))
    calc |w (t + 1) k| - 1 / lam ≤ (1 - η * lam) * (|w t k| - 1 / lam) := by linarith
      _ ≤ (1 - η * lam) * max (|w t k| - 1 / lam) 0 := by gcongr; exact le_max_left _ _
  have hall : ∀ t k, max (|w t k| - 1 / lam) 0 ≤
      (1 - η * lam) ^ t * max (|w 0 k| - 1 / lam) 0 := by
    intro t k
    induction t with
    | zero => simp
    | succ t ih =>
      calc max (|w (t + 1) k| - 1 / lam) 0 ≤ (1 - η * lam) * max (|w t k| - 1 / lam) 0 :=
            hstep t k
        _ ≤ (1 - η * lam) * ((1 - η * lam) ^ t * max (|w 0 k| - 1 / lam) 0) := by gcongr
        _ = (1 - η * lam) ^ (t + 1) * max (|w 0 k| - 1 / lam) 0 := by ring
  refine ⟨hall, fun k hk t => ?_, fun hpos k => ?_⟩
  · have h := hall t k
    rw [max_eq_right (by linarith : |w 0 k| - 1 / lam ≤ 0), mul_zero] at h
    have := le_max_left (|w t k| - 1 / lam) 0
    linarith
  · have hlt : 1 - η * lam < 1 := by nlinarith
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 hlt).mul_const
      (max (|w 0 k| - 1 / lam) 0)
    rw [zero_mul] at hlim
    exact squeeze_zero (fun t => le_max_right _ _) (fun t => hall t k) hlim

/-! ### Sign descent on one coordinate -/

section Coordinate

variable {η lam c : ℝ} {w : ℕ → ℝ}

-- One step below the centre.
private lemma step_lt (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c))
    {t : ℕ} (h : w t < c) : w (t + 1) = (1 - η * lam) * w t + η := by
  rw [hw, Real.sign_of_neg (by linarith)]
  ring

-- One step above the centre.
private lemma step_gt (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c))
    {t : ℕ} (h : c < w t) : w (t + 1) = (1 - η * lam) * w t - η := by
  rw [hw, Real.sign_of_pos (by linarith)]
  ring

-- One step at the centre.
private lemma step_eq (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c))
    {t : ℕ} (h : w t = c) : w (t + 1) = (1 - η * lam) * w t := by
  rw [hw, h, sub_self, Real.sign_zero]
  ring

-- The run of `-w` is the run for the centre `-c`.
private lemma run_neg (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c)) :
    ∀ t, -w (t + 1) = (1 - η * lam) * -w t - η * Real.sign (-w t - -c) := by
  intro t
  rw [hw, show -w t - -c = -(w t - c) by ring, Real.sign_neg]
  ring

-- Below a centre `c ≥ 1/λ` the run stays below and approaches `1/λ` geometrically.
private lemma below_stays (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (hc : 1 ≤ lam * c)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c)) {T : ℕ}
    (hT : w T < c) :
    ∀ s, w (T + s) < c ∧ w (T + s) - 1 / lam = (1 - η * lam) ^ s * (w T - 1 / lam) := by
  have ha : 0 < 1 - η * lam := by linarith
  intro s
  induction s with
  | zero => simp [hT]
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [← add_assoc, step_lt hw h1]
    constructor
    · have : (1 - η * lam) * w (T + s) < (1 - η * lam) * c := by gcongr
      nlinarith
    · rw [pow_succ, mul_comm ((1 - η * lam) ^ s), mul_assoc, ← h2]
      field_simp
      ring

-- From above a centre `c ≥ 1/λ` the run gets below `c` after finitely many steps.
private lemma reach_below (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (hc : 1 ≤ lam * c)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c)) :
    ∃ T, w T < c := by
  by_contra hne
  push Not at hne
  have hcpos : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  have hdec : ∀ t, w t ≤ w 0 - 2 * η * t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rcases (hne t).lt_or_eq with hgt | heq
      · rw [step_gt hw hgt]
        have : 1 ≤ lam * w t := by nlinarith
        push_cast
        nlinarith
      · exfalso
        have h1 := step_eq hw heq.symm
        have h2 := hne (t + 1)
        rw [h1, ← heq] at h2
        nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((w 0 - c) / (2 * η))
  have h1 := hdec n
  have h2 := hne n
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

-- For a centre `c ≥ 1/λ` the run tends to `1/λ`.
private lemma tendsto_of_ge (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (hc : 1 ≤ lam * c)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c)) :
    Tendsto w atTop (𝓝 (1 / lam)) := by
  have ha : 0 ≤ 1 - η * lam := by linarith
  have ha1 : 1 - η * lam < 1 := by nlinarith
  obtain ⟨T, hT⟩ := reach_below hlam hη hηlam hc hw
  have hgeo := below_stays hlam hη hηlam hc hw hT
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const
    (w T - 1 / lam)).const_add (1 / lam)
  rw [zero_mul, add_zero] at hlim
  refine (tendsto_add_atTop_iff_nat T).1 (hlim.congr fun s => ?_)
  rw [add_comm s T]
  linarith [(hgeo s).2]

-- The band around a centre `|c| < 1/λ` is invariant.
private lemma band_step (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (hc1 : lam * c < 1) (hc2 : -1 < lam * c)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c)) {t : ℕ}
    (ht : w t ∈ Icc (c - η * (1 + lam * c)) (c + η * (1 - lam * c))) :
    w (t + 1) ∈ Icc (c - η * (1 + lam * c)) (c + η * (1 - lam * c)) := by
  have ha : 0 < 1 - η * lam := by linarith
  obtain ⟨hL, hU⟩ := ht
  rcases lt_trichotomy (w t) c with hlt | heq | hgt
  · rw [step_lt hw hlt]
    constructor
    · have h1 : (1 - η * lam) * (c - η * (1 + lam * c)) ≤ (1 - η * lam) * w t := by gcongr
      nlinarith [mul_pos hη hlam, mul_pos (mul_pos hη hlam) hη]
    · have h1 : (1 - η * lam) * w t ≤ (1 - η * lam) * c := by gcongr
      nlinarith
  · rw [step_eq hw heq, heq]
    constructor <;> nlinarith
  · rw [step_gt hw hgt]
    constructor
    · have h1 : (1 - η * lam) * c ≤ (1 - η * lam) * w t := by gcongr
      nlinarith
    · have h1 : (1 - η * lam) * w t ≤ (1 - η * lam) * (c + η * (1 - lam * c)) := by gcongr
      nlinarith [mul_pos hη hlam, mul_pos (mul_pos hη hlam) hη]

-- From below the band around a centre `|c| < 1/λ` the run enters the band.
private lemma reach_band_of_le (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (hc1 : lam * c < 1) (hc2 : -1 < lam * c)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c))
    (h0 : w 0 ≤ c + η * (1 - lam * c)) :
    ∃ T, w T ∈ Icc (c - η * (1 + lam * c)) (c + η * (1 - lam * c)) := by
  have ha : 0 ≤ 1 - η * lam := by linarith
  have ha1 : 1 - η * lam < 1 := by nlinarith
  have hLc : c - η * (1 + lam * c) < c := by nlinarith
  by_cases hL : c - η * (1 + lam * c) ≤ w 0
  · exact ⟨0, hL, h0⟩
  push Not at hL
  -- if the run stayed below the band, it would tend to `1/λ`, which is above the band
  have hex : ∃ t, c - η * (1 + lam * c) ≤ w t := by
    by_contra hne
    push Not at hne
    have hgeo : ∀ t, w t - 1 / lam = (1 - η * lam) ^ t * (w 0 - 1 / lam) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [step_lt hw (by linarith [hne t]), pow_succ, mul_comm ((1 - η * lam) ^ t), mul_assoc,
          ← ih]
        field_simp
        ring
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const
      (w 0 - 1 / lam)).const_add (1 / lam)
    rw [zero_mul, add_zero] at hlim
    have hw' : Tendsto w atTop (𝓝 (1 / lam)) :=
      hlim.congr fun t => by linarith [hgeo t]
    have hgt : c - η * (1 + lam * c) < 1 / lam := by
      rw [lt_div_iff₀ hlam]
      nlinarith
    obtain ⟨t, ht⟩ := (hw'.eventually (lt_mem_nhds hgt)).exists
    exact absurd (hne t) (not_lt.2 ht.le)
  classical
  let t₀ := Nat.find hex
  have ht₀ : c - η * (1 + lam * c) ≤ w t₀ := Nat.find_spec hex
  have hpos : t₀ ≠ 0 := by
    intro h
    have : c - η * (1 + lam * c) ≤ w 0 := h ▸ ht₀
    linarith
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : w s < c - η * (1 + lam * c) := by
    have := Nat.find_min hex (show s < t₀ by omega)
    push Not at this
    exact this
  refine ⟨t₀, ht₀, ?_⟩
  rw [hs, step_lt hw (by linarith)]
  have h1 : (1 - η * lam) * w s ≤ (1 - η * lam) * c := by gcongr; linarith
  nlinarith

-- For a centre `|c| < 1/λ` the run enters the band and stays in it.
private lemma eventually_band (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (hc1 : lam * c < 1) (hc2 : -1 < lam * c)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c)) :
    ∃ T, ∀ t, T ≤ t → w t ∈ Icc (c - η * (1 + lam * c)) (c + η * (1 - lam * c)) := by
  have hreach : ∃ T, w T ∈ Icc (c - η * (1 + lam * c)) (c + η * (1 - lam * c)) := by
    by_cases h0 : w 0 ≤ c + η * (1 - lam * c)
    · exact reach_band_of_le hlam hη hηlam hc1 hc2 hw h0
    · push Not at h0
      obtain ⟨T, hT1, hT2⟩ := reach_band_of_le (w := fun t => -w t) (c := -c) hlam hη hηlam
        (by linarith) (by linarith) (run_neg hw) (by show -w 0 ≤ -c + η * (1 - lam * -c); linarith)
      exact ⟨T, by linarith, by linarith⟩
  obtain ⟨T, hT⟩ := hreach
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t _ ih => exact band_step hlam hη hηlam hc1 hc2 hw ih

-- Every step moves the run by at least `η min(1 - λ|c|, λ|c|)`.
private lemma step_size (hlam : 0 < lam) (hη : 0 < η)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) * w t - η * Real.sign (w t - c)) (t : ℕ) :
    η * min (1 - lam * |c|) (lam * |c|) ≤ |w (t + 1) - w t| := by
  have hc0 : lam * c ≤ lam * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hlam.le
  have hc1 : -(lam * c) ≤ lam * |c| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs c) hlam.le
    linarith
  rcases lt_trichotomy (w t) c with hlt | heq | hgt
  · rw [step_lt hw hlt]
    have h1 : lam * w t < lam * c := mul_lt_mul_of_pos_left hlt hlam
    have h2 : η * (1 - lam * |c|) ≤ η * (1 - lam * w t) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    calc η * min (1 - lam * |c|) (lam * |c|) ≤ η * (1 - lam * |c|) := by
          gcongr; exact min_le_left _ _
      _ ≤ η * (1 - lam * w t) := h2
      _ = (1 - η * lam) * w t + η - w t := by ring
      _ ≤ |(1 - η * lam) * w t + η - w t| := le_abs_self _
  · rw [step_eq hw heq, heq]
    calc η * min (1 - lam * |c|) (lam * |c|) ≤ η * (lam * |c|) := by
          gcongr; exact min_le_right _ _
      _ = |(1 - η * lam) * c - c| := by
          rw [show (1 - η * lam) * c - c = -(η * lam) * c by ring, abs_mul, abs_neg,
            abs_of_pos (mul_pos hη hlam)]
          ring
  · rw [step_gt hw hgt]
    have h1 : lam * c < lam * w t := mul_lt_mul_of_pos_left hgt hlam
    have h2 : η * (1 - lam * |c|) ≤ η * (1 + lam * w t) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    calc η * min (1 - lam * |c|) (lam * |c|) ≤ η * (1 - lam * |c|) := by
          gcongr; exact min_le_left _ _
      _ ≤ η * (1 + lam * w t) := h2
      _ = -((1 - η * lam) * w t - η - w t) := by ring
      _ ≤ |(1 - η * lam) * w t - η - w t| := neg_le_abs _

end Coordinate

/-- **For partial derivatives with the sign of $x - c(k)$, sign descent with decoupled weight decay
goes to the nearest end of the box $[-1/\lambda, 1/\lambda]$ when $c(k)$ lies outside the open box,
and ends in an interval of length $2\eta$ that contains $c(k)$ when it lies inside.** Let $\iota$ be
any index set, $\lambda > 0$ and $\eta > 0$ with $\eta\lambda < 1$, let $c(k)$ be real numbers and
$g_k$ real functions with $\operatorname{sign} g_k(x) = \operatorname{sign}(x - c(k))$ for every $k$
in $\iota$ and every real $x$, for instance $g_k(x) = h(x - c(k))$ with $h > 0$, the derivative of
$(h/2)(x - c(k))^2$. Let
$w_{t+1}(k) = (1 - \eta\lambda) w_t(k) - \eta \operatorname{sign} g_k(w_t(k))$ for every $t$ and
$k$. Then for every $k$:

1. if $c(k) \ge 1/\lambda$, then $w_t(k) \to 1/\lambda$ as $t \to \infty$;
2. if $c(k) \le -1/\lambda$, then $w_t(k) \to -1/\lambda$ as $t \to \infty$;
3. if $|c(k)| < 1/\lambda$, then $c(k)$ lies in the interval
   $[c(k) - \eta(1 + \lambda c(k)), c(k) + \eta(1 - \lambda c(k))]$, of length $2\eta$, and there is
   a time $T$ with $w_t(k)$ in this interval for every $t \ge T$;
4. $|w_{t+1}(k) - w_t(k)| \ge \eta \min(1 - \lambda|c(k)|, \lambda|c(k)|)$ for every $t$;
5. if $0 < |c(k)| < 1/\lambda$, then $w_t(k)$ does not converge as $t \to \infty$.

Source: the reading of decoupled weight decay as the constraint $\|w\|_\infty \le 1/\lambda$, under
which the nearest end of the box in items 1 and 2 minimizes the loss, is, in substance, in L. Chen,
B. Liu, K. Liang and Q. Liu, *Lion secretly solves constrained optimization: as Lyapunov predicts*,
International Conference on Learning Representations (2024), for Lion, and in S. Xie and Z. Li,
*Implicit bias of AdamW: $\ell_\infty$-norm constrained optimization*, International Conference on
Machine Learning (2024), for AdamW. The five items are written here for sign descent with a constant
step and derived here, with their proofs. -/
theorem sign_descent_with_weight_decay {ι : Type*} {η lam : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (hηlam : η * lam < 1) (c : ι → ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ k x, Real.sign (g k x) = Real.sign (x - c k)) (w : ℕ → ι → ℝ)
    (hw : ∀ t k, w (t + 1) k = (1 - η * lam) * w t k - η * Real.sign (g k (w t k))) (k : ι) :
    (1 / lam ≤ c k → Tendsto (fun t => w t k) atTop (𝓝 (1 / lam))) ∧
      (c k ≤ -(1 / lam) → Tendsto (fun t => w t k) atTop (𝓝 (-(1 / lam)))) ∧
      (|c k| < 1 / lam → c k ∈ Icc (c k - η * (1 + lam * c k)) (c k + η * (1 - lam * c k)) ∧
        ∃ T, ∀ t, T ≤ t → w t k ∈ Icc (c k - η * (1 + lam * c k)) (c k + η * (1 - lam * c k))) ∧
      (∀ t, η * min (1 - lam * |c k|) (lam * |c k|) ≤ |w (t + 1) k - w t k|) ∧
      (c k ≠ 0 → |c k| < 1 / lam → ¬ ∃ L, Tendsto (fun t => w t k) atTop (𝓝 L)) := by
  have hrun : ∀ t, w (t + 1) k = (1 - η * lam) * w t k - η * Real.sign (w t k - c k) := by
    intro t
    rw [hw, hg]
  have hstep := step_size (w := fun t => w t k) hlam hη hrun
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, hstep, fun hc0 hc => ?_⟩
  · exact tendsto_of_ge hlam hη hηlam (by rwa [div_le_iff₀' hlam] at hc) hrun
  · have h := tendsto_of_ge (w := fun t => -w t k) (c := -c k) hlam hη hηlam
      (by
        have h' : 1 / lam ≤ -c k := by linarith
        rwa [div_le_iff₀' hlam] at h') (run_neg (w := fun t => w t k) hrun)
    have := h.neg
    simpa using this
  · have hc' := abs_lt.1 hc
    have h1 : lam * c k < 1 := (lt_div_iff₀' hlam).1 hc'.2
    have h2 : -1 < lam * c k := by
      have h' : -c k < 1 / lam := by linarith [hc'.1]
      have := (lt_div_iff₀' hlam).1 h'
      linarith
    have hp : 0 < η * (1 + lam * c k) := mul_pos hη (by linarith)
    have hq : 0 < η * (1 - lam * c k) := mul_pos hη (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, eventually_band hlam hη hηlam h1 h2 hrun⟩
  · rintro ⟨L, hL⟩
    have hδ : 0 < η * min (1 - lam * |c k|) (lam * |c k|) := by
      have h1 : lam * |c k| < 1 := (lt_div_iff₀' hlam).1 hc
      have h2 : 0 < lam * |c k| := mul_pos hlam (abs_pos.2 hc0)
      exact mul_pos hη (lt_min (by linarith) h2)
    have hd : Tendsto (fun t => w (t + 1) k - w t k) atTop (𝓝 0) := by
      have := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
      rw [sub_self] at this
      exact this
    have habs := (tendsto_zero_iff_abs_tendsto_zero _).1 hd
    obtain ⟨t, ht⟩ := (habs.eventually (gt_mem_nhds hδ)).exists
    exact absurd (hstep t) (not_le.2 ht)

/-! ### Gradient descent with a penalty -/

/-- **The gradient iteration for $(h/2)(w - c)^2 + (\lambda/2) w^2$ with a step $\eta$,
$0 < \eta(h + \lambda) < 2$, converges to its critical point $hc/(h + \lambda)$.** Let $h$,
$\lambda$, $c$ and $\eta$ be real numbers with $0 < \eta(h + \lambda) < 2$, and let
$w_{t+1} = w_t - \eta(h(w_t - c) + \lambda w_t)$ for every $t$, the gradient iteration for
$(h/2)(w - c)^2 + (\lambda/2) w^2$. Then $w_t \to hc/(h + \lambda)$ as $t \to \infty$.

Source: derived here, for the comparison with sign descent, from the convergence of affine
recursions whose slope, here $1 - \eta(h + \lambda)$, has absolute value below $1$. -/
theorem penalty_comparison {η lam h c : ℝ} (h0 : 0 < η * (h + lam)) (h2 : η * (h + lam) < 2)
    (w : ℕ → ℝ) (hw : ∀ t, w (t + 1) = w t - η * (h * (w t - c) + lam * w t)) :
    Tendsto w atTop (𝓝 (h * c / (h + lam))) := by
  have hη : η ≠ 0 := by rintro rfl; simp at h0
  have hhl : h + lam ≠ 0 := by rintro hz; rw [hz, mul_zero] at h0; exact lt_irrefl _ h0
  have hlim := MathlibExt.AffineRecurrence.affine_tendsto_fixedPoint
    (a := 1 - η * (h + lam)) (b := η * h * c) (x := w)
    (fun t => by rw [hw]; ring) (by rw [abs_lt]; constructor <;> linarith)
  convert hlim using 2
  field_simp
  ring

end Cslib.MachineLearning.SignStepsWithWeightDecay
