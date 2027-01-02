/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Clipped errors hide rare large rewards

Value learning often clips its errors to an interval $[-\kappa, \kappa]$, for stability: the value
$v$ of a state is updated as $v \leftarrow v + \alpha \operatorname{clip}(R + \gamma v - v)$, where
$R$ is the reward, $\gamma$ the discount and
$\operatorname{clip}(x) = \max(-\kappa, \min(\kappa, x))$. What does it learn when large rewards are
rare? The updates are studied in expectation,
$v \leftarrow v + \alpha\, \mathbb{E}\operatorname{clip}(R + \gamma v - v)$, for a state that
returns to itself.

* **The learned value.** For $\kappa > 0$, $0 \le \gamma < 1$ and a reward $M \ge 0$ received with
  probability $0 \le p < 1/2$ and nothing otherwise, the expected update with a step $\alpha \ne 0$
  has exactly one fixed point, $\min(pM, p\kappa/(1 - p))/(1 - \gamma)$, and the updates with a step
  $0 < \alpha \le 1$ converge to it from every start. The true value is $pM/(1 - \gamma)$; for $p >
  0$ the two agree exactly when $M(1 - p) \le \kappa$. Beyond $M = \kappa/(1 - p)$ the learned value
  does not depend on $M$: with $\kappa = 1$ and no discount, a reward of $1000$ with probability
  $1/100$ is learned as $1/99 \approx 0.0101$ instead of $10$.
* **Comparison with a sure reward.** At $\gamma=0$ and $\kappa>0$, the clipped error for a sure
  reward $c$ vanishes exactly at $c$. For the rare reward above, every expected clipped-error zero
  lies below $c$ if $p\kappa/(1-p)<c$.
* **Not even determined.** Without discount, for a reward $\pm M$ with equal probabilities and $M
  \ge \kappa$, every value between $-(M - \kappa)$ and $M - \kappa$ is a fixed point of the expected
  update: for $M > \kappa$ the learned value depends on where learning starts.

For the rare reward above at $\gamma=0$, the limit is at most both $pM$ and $p\kappa/(1-p)$. Nothing
is claimed about deep networks, sampled updates or several states.

## Statements

* `expectedClippedError_eq_zero_iff`: the learned value.
* `clip_sure_and_learned_lt`: comparison of zeros with a sure reward.
* `expectedClippedError_symmetric`: zeros and stationary starts for symmetric rewards.

## Proof

With $u = (1 - \gamma)v$ the discounted error is the undiscounted one. At $u^\star = \min(pM,
p\kappa/(1 - p))$, which lies in $[0, \kappa)$ because $p < 1/2$, either nothing is clipped ($M(1 -
p) \le \kappa$) or only the large reward is clipped to $\kappa$, and the expected error vanishes; it
is positive below $u^\star$ and negative above, through the term of the reward $0$. The expected
error is nonincreasing and decreases at most as fast as $v$ grows, so for $0 < \alpha \le 1$ the
update is a nondecreasing map, the values move monotonically towards $u^\star/(1 - \gamma)$ and
their limit is a fixed point. For the reward $\pm M$ at $\gamma=0$ with $M\ge\kappa>0$, the clipped
errors equal $\kappa$ and $-\kappa$, respectively, exactly when $|v|\le M-\kappa$.

## References

* P. J. Huber, *Robust Estimation of a Location Parameter*, Annals of Mathematical Statistics 35,
  1964 (not read; unverified).
* V. Mnih and others, *Human-level control through deep reinforcement learning*, Nature 518, 2015
  (not read; unverified).
* J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16,
  1994 (not read; unverified).
-/

@[expose] public section

open Filter Topology

namespace Cslib.MachineLearning.StochasticApproximation.ClippedErrors

/-- **Clipping at $\pm\kappa$ for $\kappa\ge 0$ and its extension to real $\kappa$.** For real
numbers $\kappa$ and $x$, $\operatorname{clip}(x) = \max(-\kappa, \min(\kappa, x))$: for $\kappa \ge
0$ the point of $[-\kappa, \kappa]$ closest to $x$, and for $\kappa < 0$ the number $-\kappa$.

Source: the function that defines the estimate of location of P. J. Huber, *Robust Estimation of a
Location Parameter*, Annals of Mathematical Statistics 35, 1964 (not read; unverified). -/
def clip (κ x : ℝ) : ℝ := max (-κ) (min κ x)

/-- **Expected clipped error of a reward with two values.** For real numbers $\kappa$, $a$, $b$,
$p$, $\gamma$ and $v$, with $\operatorname{clip}(x) = \max(-\kappa, \min(\kappa, x))$, the number $p
\operatorname{clip}(a + \gamma v - v) + (1 - p) \operatorname{clip}(b + \gamma v - v)$: for $0\le
p\le1$, $\kappa\ge0$ and $0\le\gamma<1$, this is the mean clipped error at $v$ in a self-loop with
discount $\gamma$ and reward $a$ with probability $p$, $b$ otherwise.

Source: introduced here as notation. -/
def expectedClippedError (κ a b p γ v : ℝ) : ℝ :=
  p * clip κ (a + γ * v - v) + (1 - p) * clip κ (b + γ * v - v)

/-! ### Clipping -/

-- A number of `[-κ, κ]` is not changed by clipping.
private theorem clip_of_mem {κ x : ℝ} (h1 : -κ ≤ x) (h2 : x ≤ κ) : clip κ x = x := by
  simp only [clip, min_eq_right h2, max_eq_right h1]

-- A number at least `κ` is clipped to `κ`, for `κ ≥ 0`.
private theorem clip_of_le {κ x : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ x) : clip κ x = κ := by
  simp only [clip, min_eq_left h]
  exact max_eq_right (by linarith)

-- A number at most `-κ` is clipped to `-κ`.
private theorem clip_of_le_neg {κ x : ℝ} (h : x ≤ -κ) : clip κ x = -κ := by
  simp only [clip]
  exact max_eq_left ((min_le_right _ _).trans h)

-- Clipping is nondecreasing.
private theorem clip_mono {κ x y : ℝ} (h : x ≤ y) : clip κ x ≤ clip κ y :=
  max_le_max le_rfl (min_le_min le_rfl h)

-- Clipping moves two ordered numbers closer.
private theorem clip_sub_clip_le {κ x y : ℝ} (hκ : 0 ≤ κ) (h : x ≤ y) :
    clip κ y - clip κ x ≤ y - x := by
  simp only [clip, max_def, min_def]
  split_ifs <;> linarith

-- Clipping is continuous.
private theorem continuous_clip (κ : ℝ) : Continuous (clip κ) := by
  unfold clip
  fun_prop

/-! ### Iterations of a nonincreasing field -/

-- The iteration `v ↦ v + α g v` with `0 < α ≤ 1`, for a continuous nonincreasing `g` with
-- `g w - g v ≥ v - w` for `v ≤ w` and a unique zero `vstar`, converges to `vstar` from every start.
private theorem tendsto_iterate_add_mul {g : ℝ → ℝ} (hcont : Continuous g)
    (hanti : ∀ v w, v ≤ w → g w ≤ g v) (hlip : ∀ v w, v ≤ w → v - w ≤ g w - g v)
    {vstar : ℝ} (hzero : g vstar = 0) (huniq : ∀ v, g v = 0 → v = vstar)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (v₀ : ℝ) :
    Tendsto (fun n ↦ (fun v ↦ v + α * g v)^[n] v₀) atTop (𝓝 vstar) := by
  set T : ℝ → ℝ := fun v ↦ v + α * g v with hT
  have hTmono : Monotone T := by
    intro v w hvw
    have h := mul_le_mul_of_nonneg_left (hlip v w hvw) hα0.le
    simp only [hT]
    nlinarith
  have hTfix : T vstar = vstar := by simp [hT, hzero]
  have hTcont : Continuous T := by simp only [hT]; fun_prop
  -- a limit of the iterates is the zero
  have hlim : ∀ ℓ, Tendsto (fun n ↦ T^[n] v₀) atTop (𝓝 ℓ) → ℓ = vstar := by
    intro ℓ h
    have hfix : T ℓ = ℓ := isFixedPt_of_tendsto_iterate h hTcont.continuousAt
    simp only [hT, add_eq_left, mul_eq_zero, hα0.ne', false_or] at hfix
    exact huniq ℓ hfix
  rcases le_total vstar v₀ with h0 | h0
  · have hge : ∀ n, vstar ≤ T^[n] v₀ := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hTfix ▸ hTmono ih
    have hanti' : Antitone (fun n ↦ T^[n] v₀) := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      rw [Function.iterate_succ_apply']
      have := hanti _ _ (hge n)
      simp only [hT]
      nlinarith [hzero]
    have hbdd : BddBelow (Set.range fun n ↦ T^[n] v₀) := ⟨vstar, by
      rintro _ ⟨n, rfl⟩
      exact hge n⟩
    have h := tendsto_atTop_ciInf hanti' hbdd
    rwa [hlim _ h] at h
  · have hle : ∀ n, T^[n] v₀ ≤ vstar := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hTfix ▸ hTmono ih
    have hmono' : Monotone (fun n ↦ T^[n] v₀) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rw [Function.iterate_succ_apply']
      have := hanti _ _ (hle n)
      simp only [hT]
      nlinarith [hzero]
    have hbdd : BddAbove (Set.range fun n ↦ T^[n] v₀) := ⟨vstar, by
      rintro _ ⟨n, rfl⟩
      exact hle n⟩
    have h := tendsto_atTop_ciSup hmono' hbdd
    rwa [hlim _ h] at h

/-! ### The rare large reward -/

variable {κ M p : ℝ}

-- Without discount, the error at `u` for the rewards `M` and `0` is
-- `p clip(M - u) + (1 - p) clip(-u)`.
private theorem expectedClippedError_zero (κ M p u : ℝ) :
    expectedClippedError κ M 0 p 0 u = p * clip κ (M - u) + (1 - p) * clip κ (-u) := by
  simp only [expectedClippedError, zero_mul, add_zero, zero_sub]

-- The learned value `min (p M) (p κ / (1 - p))` lies in `[0, κ)` and the error vanishes there.
private theorem learned_spec (hκ : 0 < κ) (hM : 0 ≤ M) (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    0 ≤ min (p * M) (p * κ / (1 - p)) ∧ min (p * M) (p * κ / (1 - p)) < κ ∧
      expectedClippedError κ M 0 p 0 (min (p * M) (p * κ / (1 - p))) = 0 := by
  have h1p : 0 < 1 - p := by linarith
  have hq : p * κ / (1 - p) < κ := by
    rw [div_lt_iff₀ h1p]
    nlinarith
  have hq0 : 0 ≤ p * κ / (1 - p) := by positivity
  rcases le_total (M * (1 - p)) κ with hc | hc
  · -- no clipping
    have hmin : min (p * M) (p * κ / (1 - p)) = p * M := by
      refine min_eq_left ?_
      rw [le_div_iff₀ h1p]
      nlinarith
    rw [hmin, expectedClippedError_zero]
    have hpM : p * M ≤ M * (1 - p) := by nlinarith
    refine ⟨by positivity, by nlinarith, ?_⟩
    rw [clip_of_mem (by nlinarith) (by nlinarith), clip_of_mem (by nlinarith) (by nlinarith)]
    ring
  · -- the large reward is clipped to `κ`
    have hmin : min (p * M) (p * κ / (1 - p)) = p * κ / (1 - p) := by
      refine min_eq_right ?_
      rw [div_le_iff₀ h1p]
      nlinarith
    rw [hmin, expectedClippedError_zero]
    refine ⟨hq0, hq, ?_⟩
    have hge : κ ≤ M - p * κ / (1 - p) := by
      have : p * κ / (1 - p) * (1 - p) = p * κ := div_mul_cancel₀ _ h1p.ne'
      nlinarith
    rw [clip_of_le hκ.le hge, clip_of_mem (by linarith) (by linarith)]
    field_simp
    ring

-- Without discount, the error is positive below the learned value and negative above it.
private theorem sign_expectedClippedError (hκ : 0 < κ) (hM : 0 ≤ M) (hp0 : 0 ≤ p)
    (hp : p < 1 / 2) (u : ℝ) :
    (u < min (p * M) (p * κ / (1 - p)) → 0 < expectedClippedError κ M 0 p 0 u) ∧
    (min (p * M) (p * κ / (1 - p)) < u → expectedClippedError κ M 0 p 0 u < 0) := by
  obtain ⟨h0, hlt, hzero⟩ := learned_spec hκ hM hp0 hp
  set c := min (p * M) (p * κ / (1 - p)) with hc
  have h1p : 0 < 1 - p := by linarith
  rw [expectedClippedError_zero] at hzero
  have hclipc : clip κ (-c) = -c := clip_of_mem (by linarith) (by linarith)
  rw [expectedClippedError_zero]
  constructor
  · intro hu
    have h1 : clip κ (M - c) ≤ clip κ (M - u) := clip_mono (by linarith)
    have h2 : -c < clip κ (-u) := by
      simp only [clip]
      exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right _ _)
    nlinarith
  · intro hu
    have h1 : clip κ (M - u) ≤ clip κ (M - c) := clip_mono (by linarith)
    have h2 : clip κ (-u) < -c := by
      simp only [clip]
      exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    nlinarith

-- With the discount `γ`, the error at `v` is the error without discount at `(1 - γ) v`.
private theorem expectedClippedError_discount (κ M p γ v : ℝ) :
    expectedClippedError κ M 0 p γ v = expectedClippedError κ M 0 p 0 ((1 - γ) * v) := by
  simp only [expectedClippedError]
  congr 2 <;> ring_nf

/-! ### The theorems -/

/-- **For $\kappa>0$, $0\le\gamma<1$ and a reward $M\ge 0$ with probability $0\le p<1/2$ and zero
otherwise, the expected clipped update in a self-loop with fixed step $0<\alpha\le 1$ converges to
$\min(pM,p\kappa/(1-p))/(1-\gamma)$.** Let $\kappa > 0$ and write $\operatorname{clip}(x) =
\max(-\kappa, \min(\kappa, x))$ for a number clipped to $[-\kappa, \kappa]$. Let $M \ge 0$, $0 \le p
< 1/2$ and $0 \le \gamma < 1$, and let $R$ be a reward equal to $M$ with probability $p$ and to $0$
otherwise. For a state that returns to itself, the expected clipped update with step $\alpha$ is $v
\leftarrow v + \alpha\, g(v)$, with $$g(v) = \mathbb{E}\operatorname{clip}(R + \gamma v - v) = p
\operatorname{clip}(M + \gamma v - v) + (1 - p)\operatorname{clip}(\gamma v - v);$$ the true value
is $pM/(1 - \gamma)$. Let $v^\star = \min(pM, p\kappa/(1 - p))/(1 - \gamma)$. Then:

1. $g(v) = 0$ exactly when $v = v^\star$;
2. for every step $0 < \alpha \le 1$ and every start, the values of the expected clipped update
   converge to $v^\star$;
3. $v^\star \le pM/(1 - \gamma)$;
4. if $p > 0$, then $v^\star = pM/(1 - \gamma)$ exactly when $M(1 - p) \le \kappa$.

Source: For $\alpha = 1/2$, item 2 is a case of the averaged iteration in J. N. Tsitsiklis,
*Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16, 1994, Lemma 5 (not
read; unverified). Here $F(v)=v+g(v)$ is continuous and nondecreasing, with $v\le F(v)\le v^\star$
below the fixed point and $v^\star\le F(v)\le v$ above it. Derived here: items 1, 3 and 4, and item
2 for $\alpha \ne 1/2$, with their proofs. Without discount, the zero of $v \mapsto \mathbb E
\operatorname{clip}(R - v)$ is the estimate of location of P. J. Huber, *Robust Estimation of a
Location Parameter*, Annals of Mathematical Statistics 35, 1964 (not read; unverified), for the law
of $R$; clipping the errors of value updates is used by V. Mnih and others, *Human-level control
through deep reinforcement learning*, Nature 518, 2015 (not read; unverified). -/
theorem expectedClippedError_eq_zero_iff {γ : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) (hp0 : 0 ≤ p)
    (hp : p < 1 / 2) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ v, expectedClippedError κ M 0 p γ v = 0 ↔
      v = min (p * M) (p * κ / (1 - p)) / (1 - γ)) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ v₀ : ℝ,
      Tendsto (fun n ↦ (fun v ↦ v + α * expectedClippedError κ M 0 p γ v)^[n] v₀) atTop
        (𝓝 (min (p * M) (p * κ / (1 - p)) / (1 - γ)))) ∧
    min (p * M) (p * κ / (1 - p)) / (1 - γ) ≤ p * M / (1 - γ) ∧
    (0 < p → (min (p * M) (p * κ / (1 - p)) / (1 - γ) = p * M / (1 - γ) ↔
      M * (1 - p) ≤ κ)) := by
  set c := min (p * M) (p * κ / (1 - p)) with hc
  have h1γ : 0 < 1 - γ := by linarith
  have h1p : 0 < 1 - p := by linarith
  obtain ⟨-, -, hzero⟩ := learned_spec hκ hM hp0 hp
  have hsign := sign_expectedClippedError hκ hM hp0 hp
  -- the zeros without discount
  have hzero0 : ∀ u, expectedClippedError κ M 0 p 0 u = 0 ↔ u = c := by
    intro u
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hzero⟩
    rcases lt_trichotomy u c with hu | hu | hu
    · exact absurd h ((hsign u).1 hu).ne'
    · exact hu
    · exact absurd h ((hsign u).2 hu).ne
  have hiff : ∀ v, expectedClippedError κ M 0 p γ v = 0 ↔ v = c / (1 - γ) := by
    intro v
    rw [expectedClippedError_discount, hzero0, eq_div_iff h1γ.ne']
    constructor <;> intro h <;> linarith
  refine ⟨hiff, fun α hα0 hα1 v₀ ↦ ?_, div_le_div_of_nonneg_right (min_le_left _ _) h1γ.le,
    fun hp' ↦ ?_⟩
  · refine tendsto_iterate_add_mul ?_ (fun v w hvw ↦ ?_) (fun v w hvw ↦ ?_)
      ((hiff _).2 rfl) (fun v hv ↦ (hiff v).1 hv) hα0 hα1 v₀
    · unfold expectedClippedError
      have := continuous_clip κ
      fun_prop
    · rw [expectedClippedError_discount κ M p γ v, expectedClippedError_discount κ M p γ w,
        expectedClippedError_zero, expectedClippedError_zero]
      have hle : (1 - γ) * v ≤ (1 - γ) * w := mul_le_mul_of_nonneg_left hvw h1γ.le
      have h1 := clip_mono (κ := κ) (by linarith : M - (1 - γ) * w ≤ M - (1 - γ) * v)
      have h2 := clip_mono (κ := κ) (by linarith : -((1 - γ) * w) ≤ -((1 - γ) * v))
      nlinarith
    · rw [expectedClippedError_discount κ M p γ v, expectedClippedError_discount κ M p γ w,
        expectedClippedError_zero, expectedClippedError_zero]
      have hle : (1 - γ) * v ≤ (1 - γ) * w := mul_le_mul_of_nonneg_left hvw h1γ.le
      have h1 := clip_sub_clip_le (κ := κ) hκ.le
        (by linarith : M - (1 - γ) * w ≤ M - (1 - γ) * v)
      have h2 := clip_sub_clip_le (κ := κ) hκ.le
        (by linarith : -((1 - γ) * w) ≤ -((1 - γ) * v))
      have hγw : (1 - γ) * w - (1 - γ) * v ≤ w - v := by nlinarith
      nlinarith
  · rw [div_left_inj₀ h1γ.ne', hc, min_eq_left_iff, le_div_iff₀ h1p]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- **For clipping at $\kappa>0$ and $\gamma=0$, a sure reward $c$ has unique clipped-error zero
$c$. For reward $M\ge 0$ with probability $0\le p<1/2$ and zero otherwise, every expected
clipped-error zero is below $c$ if $p\kappa/(1-p)<c$.** Let $\kappa > 0$ and write
$\operatorname{clip}(x) = \max(-\kappa, \min(\kappa, x))$ for a number clipped to $[-\kappa,
\kappa]$. Let $c$ be a real number. Then:

1. the clipped error $\operatorname{clip}(c - v)$ of a sure reward $c$ vanishes exactly at $v = c$;
2. for every $M \ge 0$ and $0 \le p < 1/2$ with $p\kappa/(1 - p) < c$, every zero $v$ of
   $p \operatorname{clip}(M - v) + (1 - p)\operatorname{clip}(-v)$, the expected clipped error
   without discount of a reward equal to $M$ with probability $p$ and to $0$ otherwise, satisfies
   $v < c$.

Source: derived here. Without discount, the zero of $v \mapsto \mathbb E \operatorname{clip}(R - v)$
is the estimate of location of P. J. Huber, *Robust Estimation of a Location Parameter*, Annals of
Mathematical Statistics 35, 1964 (not read; unverified), for the law of $R$; clipping the errors of
value updates is used by V. Mnih and others, *Human-level control through deep reinforcement
learning*, Nature 518, 2015 (not read; unverified). -/
theorem clip_sure_and_learned_lt (hκ : 0 < κ) (c : ℝ) :
    (∀ v, clip κ (c - v) = 0 ↔ v = c) ∧
    ∀ M p : ℝ, 0 ≤ M → 0 ≤ p → p < 1 / 2 → p * κ / (1 - p) < c →
      ∀ v, expectedClippedError κ M 0 p 0 v = 0 → v < c := by
  refine ⟨fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun M p hM hp0 hp hc v hv ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : 0 < clip κ (c - v) := by
        simp only [clip]
        exact lt_of_lt_of_le (lt_min hκ (by linarith)) (le_max_right _ _)
      linarith
    · have : clip κ (c - v) < 0 := by
        simp only [clip]
        exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      linarith
  · rw [h, sub_self]
    exact clip_of_mem (by linarith) hκ.le
  · have h := ((expectedClippedError_eq_zero_iff (γ := 0) hκ hM hp0 hp le_rfl one_pos).1 v).1 hv
    rw [h, sub_zero, div_one]
    exact lt_of_le_of_lt (min_le_right _ _) hc

/-- **With errors clipped at $\kappa > 0$ and no discount, for a reward $\pm M$ with equal
probabilities, $M \ge \kappa$, the values left unchanged by the expected clipped update with a step
$\alpha \ne 0$ are exactly those between $-(M - \kappa)$ and $M - \kappa$.** Let $\kappa > 0$ and
write $\operatorname{clip}(x) = \max(-\kappa, \min(\kappa, x))$ for a number clipped to $[-\kappa,
\kappa]$. Let $M \ge \kappa$ and let $R$ be a reward equal to $M$ or $-M$ with probability $1/2$
each. Without discount, the expected clipped error at the value $v$ is $g(v) =
\frac{1}{2}\operatorname{clip}(M - v) + \frac{1}{2}\operatorname{clip}(-M - v)$ and the expected
clipped update with step $\alpha$ is $v \leftarrow v + \alpha\, g(v)$. Then:

1. $g(v) = 0$ exactly when $-(M - \kappa) \le v \le M - \kappa$;
2. for every real $\alpha$, the expected clipped update started at such a $v$ stays at $v$.

Source: At $\gamma=0$ this is the location equation with clipped score of P. J. Huber, *Robust
Estimation of a Location Parameter*, Annals of Mathematical Statistics 35, 1964 (not read;
unverified). The interval is the specialization to two equal masses; stationarity of the expected
update is derived here. -/
theorem expectedClippedError_symmetric (hκ : 0 < κ) (hκM : κ ≤ M) :
    {v | expectedClippedError κ M (-M) (1 / 2) 0 v = 0} = Set.Icc (-(M - κ)) (M - κ) ∧
    ∀ α v₀ : ℝ, v₀ ∈ Set.Icc (-(M - κ)) (M - κ) → ∀ n : ℕ,
      (fun v ↦ v + α * expectedClippedError κ M (-M) (1 / 2) 0 v)^[n] v₀ = v₀ := by
  have hform : ∀ v, expectedClippedError κ M (-M) (1 / 2) 0 v =
      (clip κ (M - v) + clip κ (-M - v)) / 2 := by
    intro v
    simp only [expectedClippedError, zero_mul, add_zero]
    ring
  have hzero : ∀ v, v ∈ Set.Icc (-(M - κ)) (M - κ) →
      expectedClippedError κ M (-M) (1 / 2) 0 v = 0 := by
    rintro v ⟨h1, h2⟩
    rw [hform, clip_of_le hκ.le (by linarith), clip_of_le_neg (by linarith)]
    ring
  refine ⟨Set.ext fun v ↦ ⟨fun hv ↦ ?_, hzero v⟩, fun α v₀ hv₀ n ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, hform] at hv
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · -- far below: the reward `-M` is clipped to `-κ` only partly, the reward `M` fully
      have h1 : clip κ (M - v) = κ := clip_of_le hκ.le (by linarith)
      have h2 : -κ < clip κ (-M - v) := by
        simp only [clip]
        exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right _ _)
      linarith
    · have h1 : clip κ (-M - v) = -κ := clip_of_le_neg (by linarith)
      have h2 : clip κ (M - v) < κ := by
        simp only [clip]
        exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      linarith
  · refine Function.iterate_fixed ?_ n
    simp only [hzero v₀ hv₀, mul_zero, add_zero]

end Cslib.MachineLearning.StochasticApproximation.ClippedErrors
