/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The order of problems

In which order should problems come when a policy is trained by policy gradient on right or wrong
rewards? In the model here, all problems share one number `θ`, the ability: a problem of
difficulty `d` is solved with probability `p = σ(θ - d)`, with `σ` the logistic function
(`Real.sigmoid`), as in Rasch's model. One exact gradient step of size `η` gives
`θ' = θ + η p(1 - p)` (`gain`, `ability`); the difficulty of the problem of step `t` may depend on
the step and on the current ability.

* `gain_le_quarter`: the step is gradient ascent on the success probability, and the gain
  `p(1 - p) = 1/(2 + e^{θ-d} + e^{d-θ})` is at most `1/4`, with equality exactly when `d = θ`
  (a success rate of `1/2`); it does not increase with `|θ - d|`.
* `ability_le` (for `η ≥ 0`): whatever the order of the problems, the ability does not decrease
  and gains at most `η/4` per step, so a gain `D` takes at least `4D/η` steps when `η > 0`.
* `le_ability_of_near` (for `η ≥ 0`): with a problem within `s` of the ability at every step, each
  step gains at least `η/(2 + e^s + e^{-s})`, so `D(2 + e^s + e^{-s})/η` steps are enough for a gain
  `D` when `η > 0`; a ladder of difficulties `θ₀ + 2sk`, `k ≤ K`, with `2sK ≥ D - s` always has one
  within `s` of an ability in `[θ₀, θ₀ + D)`.
* `exp_le_of_constantDifficulty` (for `η ≥ 0`): with one problem of difficulty `d` at every step, a
  success rate of at least `1/2` takes at least `(e^{d-θ₀} - 1)/η` steps when `η > 0`: exponential
  in the initial distance.

Together these compare three orders for the same gain `D`, for `η > 0`: at least `4D/η` steps for
every order, at most `D(2 + e^s + e^{-s})/η` with a ladder, and at least `(e^D - 1)/η` with the hard
problem of difficulty `θ₀ + D` alone. For `D = 12` and `η = 1` the numerical values (not theorems)
are `48` steps with `d = θ`, `50` with the nearest rung of the ladder of spacing `1`, and `162785`
with the hard problem alone. 

## Proof outline

* `p(1 - p) = 1/(2 + 2 cosh(θ - d))`, and `cosh` is at least `1`, equal to `1` only at `0`, and
  increasing in `|x|`. The derivative is `Real.hasDerivAt_sigmoid`.
* Summing the gains over the steps gives the bounds of the second and third results; the ladder
  rung is `k = ⌊(θ - θ₀)/(2s) + 1/2⌋`.
* With `u = e^{d - θ}`, one step gives `u' = u e^{-η p(1-p)} ≥ u(1 - η p(1 - p)) ≥ u - η`, since
  `u p(1 - p) = u²/(1 + u)² ≤ 1`.

## References

* Y. Bengio, J. Louradour, R. Collobert and J. Weston, *Curriculum Learning*, ICML 2009 (not read;
  unverified), on training with examples ordered from easy to hard.
-/

@[expose] public section

open Real

namespace Cslib.MachineLearning.VerifiableRewards.OrderOfProblems

/-! ### Definitions -/

/-- **Gain of one policy-gradient step on a problem of a given difficulty.** For an ability $\theta
\in \mathbb{R}$ and a difficulty $d \in \mathbb{R}$, let $p = \sigma(\theta - d)$, the probability
of solving the problem, where $\sigma(x) = 1/(1 + e^{-x})$ is the logistic function. The gain is
$g(\theta, d) = p(1 - p)$.

Source: introduced here. -/
noncomputable def gain (θ d : ℝ) : ℝ := sigmoid (θ - d) * (1 - sigmoid (θ - d))

/-- **Abilities along training by policy gradient with a chosen problem at every step.** Let $\eta,
\theta_0 \in \mathbb{R}$, and let $c_t(\theta) \in \mathbb{R}$ be the difficulty of the problem of
step $t$ at the ability $\theta$. The abilities are $\theta_0$ at step $0$ and $$\theta_{t+1} =
\theta_t + \eta\, g(\theta_t, c_t(\theta_t)),$$ where $g(\theta, d) = p(1 - p)$ with $p =
\sigma(\theta - d)$, and $\sigma(x) = 1/(1 + e^{-x})$ is the logistic function.

Source: introduced here. -/
noncomputable def ability (η : ℝ) (c : ℕ → ℝ → ℝ) (θ₀ : ℝ) : ℕ → ℝ
  | 0 => θ₀
  | t + 1 => ability η c θ₀ t + η * gain (ability η c θ₀ t) (c t (ability η c θ₀ t))

/-! ### The gain of one step -/

-- The gain in terms of the hyperbolic cosine of `θ - d`.
private theorem gain_eq_cosh (θ d : ℝ) : gain θ d = 1 / (2 + 2 * cosh (θ - d)) := by
  have hu := exp_pos (-(θ - d))
  have hσ : sigmoid (θ - d) = (1 + exp (-(θ - d)))⁻¹ := rfl
  rw [gain, hσ, cosh_eq, exp_neg (θ - d)]
  have hv := exp_pos (θ - d)
  field_simp
  ring

-- The gain is positive.
private theorem gain_pos (θ d : ℝ) : 0 < gain θ d := by
  rw [gain_eq_cosh]
  have := one_le_cosh (θ - d)
  positivity

-- The gain is at most `1/4`.
private theorem gain_le (θ d : ℝ) : gain θ d ≤ 1 / 4 := by
  rw [gain_eq_cosh]
  have := one_le_cosh (θ - d)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

-- The gain decreases with the distance `|θ - d|`.
private theorem gain_anti {θ d d' : ℝ} (h : |θ - d| ≤ |θ - d'|) : gain θ d' ≤ gain θ d := by
  rw [gain_eq_cosh, gain_eq_cosh]
  have h1 := cosh_le_cosh.2 h
  have := one_le_cosh (θ - d)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

-- The gain at a distance at most `s` is at least `1 / (2 + e^s + e^{-s})`.
private theorem le_gain {θ d s : ℝ} (h : |d - θ| ≤ s) :
    1 / (2 + exp s + exp (-s)) ≤ gain θ d := by
  have hs : |θ - d| ≤ |s| := by rw [abs_sub_comm]; exact h.trans (le_abs_self s)
  rw [gain_eq_cosh]
  have h1 := cosh_le_cosh.2 hs
  rw [cosh_eq s] at h1
  have := one_le_cosh (θ - d)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **The gain of one step of policy gradient is largest on a problem solved half of the time.** A
policy is trained by policy gradient on problems with right or wrong answers, with one number
$\theta$, the ability, shared by all problems: a problem of difficulty $d$ is solved with
probability $p = \sigma(\theta - d)$, where $\sigma(x) = 1/(1 + e^{-x})$ is the logistic function.
One exact gradient step of size $\eta$ on the problem replaces $\theta$ by $\theta + \eta\, p(1 -
p)$, the derivative of the success probability in $\theta$ being $p(1 - p)$. For an ability $\theta$
and a difficulty $d$, let $g(\theta, d) = p(1 - p)$ with $p = \sigma(\theta - d)$. Then:

1. the derivative of $\theta' \mapsto \sigma(\theta' - d)$ at $\theta$ is $g(\theta, d)$;
2. $g(\theta, d) = 1/(2 + e^{\theta - d} + e^{d - \theta})$;
3. $g(\theta, d) \le 1/4$;
4. $g(\theta, d) = 1/4$ if and only if $d = \theta$, that is, the success rate is $1/2$;
5. $g(\theta, d') \le g(\theta, d)$ whenever $|\theta - d| \le |\theta - d'|$.

Source: derived here. -/
theorem gain_le_quarter (θ d : ℝ) :
    HasDerivAt (fun θ' ↦ sigmoid (θ' - d)) (gain θ d) θ ∧
    gain θ d = 1 / (2 + exp (θ - d) + exp (d - θ)) ∧
    gain θ d ≤ 1 / 4 ∧
    (gain θ d = 1 / 4 ↔ d = θ) ∧
    ∀ d', |θ - d| ≤ |θ - d'| → gain θ d' ≤ gain θ d := by
  refine ⟨?_, ?_, gain_le θ d, ?_, fun d' h ↦ gain_anti h⟩
  · have h := (hasDerivAt_sigmoid (θ - d)).comp θ ((hasDerivAt_id θ).sub_const d)
    have e : gain θ d = sigmoid (θ - d) * (1 - sigmoid (θ - d)) * 1 := by rw [mul_one]; rfl
    rw [e]
    exact h
  · rw [gain_eq_cosh, cosh_eq, neg_sub]
    ring_nf
  · rw [gain_eq_cosh]
    have h1 := one_le_cosh (θ - d)
    constructor
    · intro h
      have hc : cosh (θ - d) = 1 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)] at h
        linarith
      have h0 : |θ - d| ≤ |(0 : ℝ)| := cosh_le_cosh.1 (by rw [hc, cosh_zero])
      rw [abs_zero, abs_nonpos_iff, sub_eq_zero] at h0
      exact h0.symm
    · rintro rfl
      rw [sub_self, cosh_zero]
      norm_num

/-- **When all problems share one ability and the step size is nonnegative, no order of the problems
raises it faster than linearly.** A policy is trained by policy gradient on problems with right or
wrong answers, with one number $\theta$, the ability, shared by all problems: a problem of
difficulty $d$ is solved with probability $p = \sigma(\theta - d)$, where $\sigma(x) = 1/(1 +
e^{-x})$ is the logistic function. One exact gradient step of size $\eta$ on the problem replaces
$\theta$ by $\theta + \eta\, p(1 - p)$, the derivative of the success probability in $\theta$ being
$p(1 - p)$. Starting from $\theta_0$, at step $t$ the problem has a difficulty $c_t(\theta_t)$ that
may depend on the step and on the current ability. Let $\eta \ge 0$. Then, for every choice of the
difficulties:

1. the abilities $\theta_t$ are nondecreasing in $t$;
2. $\theta_T \le \theta_0 + T\eta/4$ for every $T$;
3. if $\theta_T \ge \theta_0 + D$, then $4D \le T\eta$.

So, whatever the order of the problems, a gain $D$ of the ability takes at least $4D/\eta$ steps
when $\eta > 0$.

Source: derived here. -/
theorem ability_le {η : ℝ} (hη : 0 ≤ η) (c : ℕ → ℝ → ℝ) (θ₀ : ℝ) :
    Monotone (ability η c θ₀) ∧
    (∀ T : ℕ, ability η c θ₀ T ≤ θ₀ + T * η / 4) ∧
    ∀ (T : ℕ) (D : ℝ), θ₀ + D ≤ ability η c θ₀ T → 4 * D ≤ T * η := by
  have hmono : Monotone (ability η c θ₀) := monotone_nat_of_le_succ fun t ↦ by
    change ability η c θ₀ t ≤ ability η c θ₀ t + η * gain _ _
    have := gain_pos (ability η c θ₀ t) (c t (ability η c θ₀ t))
    nlinarith
  have hle : ∀ T : ℕ, ability η c θ₀ T ≤ θ₀ + T * η / 4 := by
    intro T
    induction T with
    | zero => simp [ability]
    | succ T ih =>
      change ability η c θ₀ T + η * gain _ _ ≤ _
      have := gain_le (ability η c θ₀ T) (c T (ability η c θ₀ T))
      push_cast
      nlinarith
  refine ⟨hmono, hle, fun T D h ↦ ?_⟩
  have := hle T
  linarith

/-- **When all problems share one ability and the step size is positive, problems near the ability
at every step raise it in linear time.** A policy is trained by policy gradient on problems with
right or wrong answers, with one number $\theta$, the ability, shared by all problems: a problem of
difficulty $d$ is solved with probability $p = \sigma(\theta - d)$, where $\sigma(x) = 1/(1 +
e^{-x})$ is the logistic function. One exact gradient step of size $\eta$ on the problem replaces
$\theta$ by $\theta + \eta\, p(1 - p)$, the derivative of the success probability in $\theta$ being
$p(1 - p)$. Starting from $\theta_0$, at step $t$ the problem has a difficulty $c_t(\theta_t)$ that
may depend on the step and on the current ability. Let $\eta \ge 0$ and $s$ a real number. Then:

1. if $|c_t(\theta_t) - \theta_t| \le s$ for every $t < T$, then
   $\theta_T \ge \theta_0 + T\eta/(2 + e^s + e^{-s})$;
2. if $|c_t(\theta) - \theta| \le s$ for every $t$ and every $\theta$ with
   $\theta_0 \le \theta < \theta_0 + D$, then $\theta_N \ge \theta_0 + D$ for every $N$ with
   $D(2 + e^s + e^{-s}) \le N\eta$;
3. for every $K$ with $D - s \le 2sK$, every $\theta$ with $\theta_0 \le \theta < \theta_0 + D$
   has a difficulty of the ladder $\theta_0 + 2sk$, $k \le K$, within $s$ of it.

So, with a problem within $s$ of the ability at every step, for instance the nearest rung of such
a ladder, $D(2 + e^s + e^{-s})/\eta$ steps are enough for a gain $D$ when $\eta > 0$.

Source: derived here. Training on examples ordered from easy to hard, a curriculum, is the subject
of Y. Bengio, J. Louradour, R. Collobert and J. Weston, *Curriculum Learning*, ICML 2009 (not read;
unverified). -/
theorem le_ability_of_near {η : ℝ} (hη : 0 ≤ η) (c : ℕ → ℝ → ℝ) (θ₀ s : ℝ) :
    (∀ T : ℕ, (∀ t < T, |c t (ability η c θ₀ t) - ability η c θ₀ t| ≤ s) →
      θ₀ + T * η / (2 + exp s + exp (-s)) ≤ ability η c θ₀ T) ∧
    (∀ D : ℝ, (∀ t θ, θ₀ ≤ θ → θ < θ₀ + D → |c t θ - θ| ≤ s) →
      ∀ N : ℕ, D * (2 + exp s + exp (-s)) ≤ N * η → θ₀ + D ≤ ability η c θ₀ N) ∧
    ∀ (D : ℝ) (K : ℕ), D - s ≤ 2 * s * K → ∀ θ, θ₀ ≤ θ → θ < θ₀ + D →
      ∃ k : ℕ, k ≤ K ∧ |θ₀ + 2 * s * k - θ| ≤ s := by
  set g := 1 / (2 + exp s + exp (-s)) with hg
  have hg0 : 0 < 2 + exp s + exp (-s) := by positivity
  have hstep : ∀ T : ℕ, (∀ t < T, |c t (ability η c θ₀ t) - ability η c θ₀ t| ≤ s) →
      θ₀ + T * η / (2 + exp s + exp (-s)) ≤ ability η c θ₀ T := by
    intro T
    induction T with
    | zero => intro _; simp [ability]
    | succ T ih =>
      intro h
      have h1 := ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
      have h2 := le_gain (h T (Nat.lt_succ_self T))
      change _ ≤ ability η c θ₀ T + η * gain _ _
      have h3 : η * (1 / (2 + exp s + exp (-s))) ≤ η * gain (ability η c θ₀ T)
          (c T (ability η c θ₀ T)) := mul_le_mul_of_nonneg_left h2 hη
      have h4 : ((T + 1 : ℕ) : ℝ) * η / (2 + exp s + exp (-s)) =
          T * η / (2 + exp s + exp (-s)) + η * (1 / (2 + exp s + exp (-s))) := by
        push_cast
        field_simp
      rw [h4]
      linarith
  have hmono := (ability_le hη c θ₀).1
  refine ⟨hstep, fun D hc N hN ↦ ?_, fun D K hK θ h0 h1 ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hnear : ∀ t < N, |c t (ability η c θ₀ t) - ability η c θ₀ t| ≤ s := fun t ht ↦
      hc t _ (by simpa [ability] using hmono (Nat.zero_le t))
        ((hmono ht.le).trans_lt hlt)
    have h1 := hstep N hnear
    have h2 : D ≤ N * η / (2 + exp s + exp (-s)) := by
      rw [le_div_iff₀ hg0]
      exact hN
    linarith
  · -- the interval is not empty, so `s > 0`
    have hs : 0 < s := by
      have hD : 0 < D := by linarith
      by_contra hs
      push Not at hs
      have : 2 * s * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg K)
      linarith
    set x := (θ - θ₀) / (2 * s) with hx
    have hx0 : 0 ≤ x := div_nonneg (by linarith) (by positivity)
    set j := ⌊x + 1 / 2⌋₊
    have hj1 : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
    have hj2 : x + 1 / 2 < j + 1 := Nat.lt_floor_add_one _
    have hjK : j ≤ K := by
      by_contra hjK
      push Not at hjK
      have : (K : ℝ) + 1 ≤ j := by exact_mod_cast hjK
      have h3 : (K : ℝ) + 1 / 2 ≤ x := by linarith
      have h4 : 2 * s * (K + 1 / 2) ≤ θ - θ₀ := by
        rw [hx, le_div_iff₀ (by positivity)] at h3
        linarith
      linarith
    refine ⟨j, hjK, abs_le.2 ⟨?_, ?_⟩⟩
    · have h3 : x - 1 / 2 < j := by linarith
      have : θ - θ₀ = 2 * s * x := by rw [hx]; field_simp
      nlinarith
    · have : θ - θ₀ = 2 * s * x := by rw [hx]; field_simp
      nlinarith

/-- **With one hard problem at every step, the number of steps until it is solved at least half of
the time is at least exponential in its initial distance to the ability.** A policy is trained by
policy gradient on problems with right or wrong answers, with one number $\theta$, the ability,
shared by all problems: a problem of difficulty $d$ is solved with probability $p = \sigma(\theta -
d)$, where $\sigma(x) = 1/(1 + e^{-x})$ is the logistic function. One exact gradient step of size
$\eta$ on the problem replaces $\theta$ by $\theta + \eta\, p(1 - p)$, the derivative of the success
probability in $\theta$ being $p(1 - p)$. Let $\theta_t$ be the ability after $t$ steps from
$\theta_0$. Let $\eta \ge 0$ and let every step use the same problem, of difficulty $d$. Then, for
every $T$:

1. $e^{d - \theta_0} - e^{d - \theta_T} \le T\eta$;
2. if $\theta_T \ge d$, that is, the success rate on the problem is at least $1/2$, then
   $e^{d - \theta_0} - 1 \le T\eta$.

So, with one problem of difficulty $d$, a success rate of $1/2$ takes at least
$(e^{d - \theta_0} - 1)/\eta$ steps when $\eta > 0$: exponential in the initial distance.

Source: derived here. Training on examples ordered from easy to hard, a curriculum, is the subject
of Y. Bengio, J. Louradour, R. Collobert and J. Weston, *Curriculum Learning*, ICML 2009 (not read;
unverified). -/
theorem exp_le_of_constantDifficulty {η : ℝ} (hη : 0 ≤ η) (θ₀ d : ℝ) (T : ℕ) :
    exp (d - θ₀) - exp (d - ability η (fun _ _ ↦ d) θ₀ T) ≤ T * η ∧
    (d ≤ ability η (fun _ _ ↦ d) θ₀ T → exp (d - θ₀) - 1 ≤ T * η) := by
  set θ := ability η (fun _ _ ↦ d) θ₀
  -- one step lowers `u = e^{d - θ}` by at most `η`
  have hstep : ∀ t, exp (d - θ t) - η ≤ exp (d - θ (t + 1)) := by
    intro t
    have he : θ (t + 1) = θ t + η * gain (θ t) d := rfl
    set u := exp (d - θ t) with hu
    have hu0 : 0 < u := exp_pos _
    have hg : gain (θ t) d = u / (1 + u) ^ 2 := by
      rw [gain_eq_cosh, cosh_eq, hu, show -(θ t - d) = d - θ t by ring,
        show θ t - d = -(d - θ t) by ring, exp_neg]
      field_simp
      ring
    have hug : u * gain (θ t) d ≤ 1 := by
      rw [hg, ← mul_div_assoc, div_le_one (by positivity)]
      nlinarith
    calc exp (d - θ t) - η ≤ u - η * (u * gain (θ t) d) := by
          rw [← hu]
          nlinarith [mul_le_mul_of_nonneg_left hug hη]
      _ = u * (1 - η * gain (θ t) d) := by ring
      _ ≤ u * exp (-(η * gain (θ t) d)) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(η * gain (θ t) d))]) hu0.le
      _ = exp (d - θ (t + 1)) := by
          rw [hu, ← exp_add, he]
          ring_nf
  have hT : ∀ T : ℕ, exp (d - θ₀) - T * η ≤ exp (d - θ T) := by
    intro T
    induction T with
    | zero => simp [θ, ability]
    | succ T ih =>
      have := hstep T
      push_cast
      linarith
  refine ⟨by linarith [hT T], fun h ↦ ?_⟩
  have h1 : exp (d - θ T) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.2 (by linarith)
  linarith [hT T]

end Cslib.MachineLearning.VerifiableRewards.OrderOfProblems
