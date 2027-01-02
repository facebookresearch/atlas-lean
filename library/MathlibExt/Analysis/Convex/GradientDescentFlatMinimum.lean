/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.GradientDescentExponent

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gradient descent at a flat minimum

How fast does gradient descent with a constant step approach a minimum where the function is flat,
like $x^4$ at $0$?

On the real line, gradient descent with a step $\eta$ from $x_0$ is $x_{t+1} = x_t - \eta f'(x_t)$,
where $f'$ is the derivative of $f$, taken to be $0$ where $f$ is not differentiable. Let $p > 2$.
Since $|x|^p = (x^2)^{p/2}$ with $p/2 > 1$, the function $|x|^p/p$ is differentiable, with
derivative $x |x|^{p-2}$, also for $2 < p < 3$.

* `flat_minimum_rate`: on $|x|^p/p$, for $\eta > 0$ and $x_0 \ne 0$ with $\eta |x_0|^{p-2} < 1$, the
  distance $|x_t|$ to the minimum decreases strictly, stays positive, and
  $t (p - 2) \eta |x_t|^{p-2} \to 1$.
* `flat_minimum_lower_bound`: for $\eta \ge 0$ and $\eta (p - 1) |x_0|^{p-2} \le 1$, and every $f$
  with $0 \le x f'(x)$ and $|f'(x)| \le |x|^{p-1}$ for $|x| \le |x_0|$, the distance $|x_t|$ never
  increases and never falls below that of the iterates on $|x|^p/p$ from the same start; for
  $\eta > 0$ and $x_0 \ne 0$, $t (p - 2) \eta |x_t|^{p-2}$ is eventually above every number below
  $1$.

**Reading.** On $x^4/4$ with $\eta = 1/2$ from $x_0 = 1$, $t |x_t|^2 \to 1$. For $p > 2$,
$\eta \ge 0$ and $\eta(p - 1)|x_0|^{p-2} \le 1$, among the functions whose derivative satisfies the
two inequalities between $-|x_0|$ and $|x_0|$, none brings gradient descent closer to $0$ than
$|x|^p/p$ at any time, from the same start and with the same step.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.GradientDescentFlatMinimum

open Filter Topology

-- The derivative of `|x| ^ p / p` for `p ≥ 2`, through `|x| ^ p = (x ^ 2) ^ (p / 2)`.
private lemma hasDerivAt_flat {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun x : ℝ => |x| ^ p / p) (x * |x| ^ (p - 2)) x := by
  have hp0 : p ≠ 0 := by linarith
  have hsq : ∀ y a : ℝ, (y ^ 2) ^ a = |y| ^ (2 * a) := by
    intro y a
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
    norm_num
  have h1 : HasDerivAt (fun y : ℝ => y ^ (p / 2)) (p / 2 * (x ^ 2) ^ (p / 2 - 1)) (x ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have h2 := (HasDerivAt.comp (h := fun x : ℝ => x ^ 2) x h1 (hasDerivAt_pow 2 x)).div_const p
  have heq : (fun x : ℝ => |x| ^ p / p) =
      fun x => ((fun y : ℝ => y ^ (p / 2)) ∘ fun x : ℝ => x ^ 2) x / p := by
    funext y
    simp only [Function.comp, hsq]
    congr 2
    ring
  rw [heq]
  convert h2 using 1
  rw [hsq, show 2 * (p / 2 - 1) = p - 2 by ring]
  field_simp
  norm_num
  ring

-- One step of gradient descent on the line, with the derivative in place of the gradient.
private lemma traj_succ (f : ℝ → ℝ) (η x₀ : ℝ) (t : ℕ) :
    gradientDescentTrajectory f (fun _ => η) x₀ (t + 1) =
      gradientDescentTrajectory f (fun _ => η) x₀ t -
        η * deriv f (gradientDescentTrajectory f (fun _ => η) x₀ t) := by
  rw [gradientDescentTrajectory_succ, gradient_eq_deriv', smul_eq_mul]

-- `a * a ^ (p - 2) = a ^ (p - 1)` for `a ≥ 0` and `p > 2`.
private lemma mul_rpow_sub_two {p a : ℝ} (hp : 2 < p) (ha : 0 ≤ a) :
    a * a ^ (p - 2) = a ^ (p - 1) := by
  have h := Real.rpow_add' ha (show (p - 2) + 1 ≠ 0 by linarith)
  rw [Real.rpow_one] at h
  rw [show p - 1 = (p - 2) + 1 by ring, h, mul_comm]

-- On `|x| ^ p / p`, while `η |x_t| ^ (p - 2) ≤ 1`, the distance to `0` is multiplied by
-- `1 - η |x_t| ^ (p - 2)` at each step.
private lemma abs_traj_flat {p η x₀ : ℝ} (hp : 2 < p) (hη : 0 ≤ η)
    (hsmall : η * |x₀| ^ (p - 2) ≤ 1) (t : ℕ) :
    |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ t| ≤ |x₀| ∧
      |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ (t + 1)| =
        |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ t| *
          (1 - η * |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ t| ^
            (p - 2)) := by
  set y := gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ with hydef
  have hstep : ∀ t, |y t| ≤ |x₀| → |y (t + 1)| = |y t| * (1 - η * |y t| ^ (p - 2)) := by
    intro t ht
    have hle : η * |y t| ^ (p - 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht (by linarith)) hη).trans
        hsmall
    have hy : y (t + 1) = y t * (1 - η * |y t| ^ (p - 2)) := by
      rw [hydef, traj_succ, ← hydef, (hasDerivAt_flat hp.le (y t)).deriv]
      ring
    rw [hy, abs_mul, abs_of_nonneg (show 0 ≤ 1 - η * |y t| ^ (p - 2) by linarith)]
  have hbound : ∀ t, |y t| ≤ |x₀| := by
    intro t
    induction t with
    | zero => simp [y]
    | succ t ih =>
      rw [hstep t ih]
      have h0 : 0 ≤ η * |y t| ^ (p - 2) :=
        mul_nonneg hη (Real.rpow_nonneg (abs_nonneg _) _)
      nlinarith [abs_nonneg (y t)]
  exact ⟨hbound t, hstep t (hbound t)⟩

-- For q > 0 and η > 0, a sequence with `a (t + 1) = a t * (1 - η * a t ^ q)`, `0 < a 0` and
-- `η * a 0 ^ q < 1` stays positive, decreases strictly, and has `t * (q * η * a t ^ q) → 1`.
private lemma rate_of_rec {q η : ℝ} (hq : 0 < q) (hη : 0 < η) {a : ℕ → ℝ} (ha0 : 0 < a 0)
    (hsmall : η * a 0 ^ q < 1) (hrec : ∀ t, a (t + 1) = a t * (1 - η * a t ^ q)) :
    (∀ t, 0 < a (t + 1) ∧ a (t + 1) < a t) ∧
      Tendsto (fun t : ℕ => t * (q * η * a t ^ q)) atTop (𝓝 1) := by
  have hpos : ∀ t, 0 < a t ∧ a t ≤ a 0 := by
    intro t
    induction t with
    | zero => exact ⟨ha0, le_rfl⟩
    | succ t ih =>
      have hz : η * a t ^ q < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ih.1.le ih.2 hq.le) hη.le)
          hsmall
      have hz0 : 0 < η * a t ^ q := mul_pos hη (Real.rpow_pos_of_pos ih.1 q)
      rw [hrec t]
      exact ⟨mul_pos ih.1 (by linarith), by nlinarith [ih.1, ih.2]⟩
  have hz0 : ∀ t, 0 < η * a t ^ q := fun t => mul_pos hη (Real.rpow_pos_of_pos (hpos t).1 q)
  have hz1 : ∀ t, η * a t ^ q < 1 := fun t =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hpos t).1.le (hpos t).2 hq.le) hη.le) hsmall
  have hstep : ∀ t, 0 < a (t + 1) ∧ a (t + 1) < a t := fun t =>
    ⟨(hpos (t + 1)).1, by rw [hrec t]; nlinarith [(hpos t).1, hz0 t]⟩
  refine ⟨hstep, ?_⟩
  -- The sequence tends to `0`.
  have hanti : Antitone a := antitone_nat_of_succ_le fun t => (hstep t).2.le
  have hbdd : BddBelow (Set.range a) := ⟨0, fun _ ⟨t, ht⟩ => ht ▸ (hpos t).1.le⟩
  set ℓ := ⨅ t, a t
  have hℓ : Tendsto a atTop (𝓝 ℓ) := tendsto_atTop_ciInf hanti hbdd
  have hℓ0 : 0 ≤ ℓ := ge_of_tendsto' hℓ fun t => (hpos t).1.le
  have hlim : ℓ = 0 := by
    have h1 : Tendsto (fun t => a (t + 1)) atTop (𝓝 ℓ) := hℓ.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun t => a t * (1 - η * a t ^ q)) atTop
        (𝓝 (ℓ * (1 - η * ℓ ^ q))) :=
      hℓ.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hℓ.rpow_const (Or.inr hq.le))))
    have h3 : ℓ = ℓ * (1 - η * ℓ ^ q) := tendsto_nhds_unique h1 (by simpa only [hrec] using h2)
    have h4 : ℓ * (η * ℓ ^ q) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hη.ne'
      · exact ((Real.rpow_eq_zero_iff_of_nonneg hℓ0).1 h).1
  -- The products `z t = η * a t ^ q` tend to `0` from above.
  set z : ℕ → ℝ := fun t => η * a t ^ q
  have hz : Tendsto z atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hz0⟩
    have := (hℓ.rpow_const (Or.inr hq.le)).const_mul η
    rw [hlim, Real.zero_rpow hq.ne', mul_zero] at this
    exact this
  -- The slope of `w ↦ (1 - w) ^ (-q)` at `0` is `q`.
  have hg : HasDerivAt (fun w : ℝ => (1 - w) ^ (-q)) q 0 := by
    have h1 : HasDerivAt (fun w : ℝ => w ^ (-q)) (-q * (1 : ℝ) ^ (-q - 1)) (1 - 0) := by
      rw [sub_zero]
      exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have h2 : HasDerivAt (fun w : ℝ => (1 - w) ^ (-q)) (-q * (1 : ℝ) ^ (-q - 1) * (-1)) 0 :=
      h1.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub 1)
    rw [Real.one_rpow] at h2
    convert h2 using 1
    ring
  have hslope := hg.tendsto_slope_zero_right.comp hz
  -- The differences of `u t = (a t ^ q)⁻¹` tend to `η q`.
  set u : ℕ → ℝ := fun t => (a t ^ q)⁻¹
  have hdiff : ∀ t, u (t + 1) - u t =
      η * ((z t)⁻¹ • ((1 - (0 + z t)) ^ (-q) - (1 - 0) ^ (-q))) := by
    intro t
    have ha := (hpos t).1
    have h1 : 0 ≤ 1 - z t := by linarith [hz1 t]
    have hat : a t ^ q ≠ 0 := (Real.rpow_pos_of_pos ha q).ne'
    simp only [u, z, hrec t, smul_eq_mul, zero_add, sub_zero, Real.one_rpow]
    rw [Real.mul_rpow ha.le h1, Real.rpow_neg h1, mul_inv]
    field_simp
  have hu : Tendsto (fun t => u (t + 1) - u t) atTop (𝓝 (η * q)) := by
    simp only [hdiff]
    exact tendsto_const_nhds.mul hslope
  have hces := hu.cesaro
  simp only [Finset.sum_range_sub (f := u)] at hces
  have hu0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * u 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (u 0)
  have hun : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * u n) atTop (𝓝 (η * q)) := by
    have := hces.add hu0
    simp only [add_zero] at this
    refine this.congr fun n => ?_
    ring
  have hfin : Tendsto (fun n : ℕ => q * η / ((n : ℝ)⁻¹ * u n)) atTop (𝓝 1) := by
    have hne : η * q ≠ 0 := (mul_pos hη hq).ne'
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => q * η) atTop (𝓝 (q * η))).div hun hne
    rwa [show q * η / (η * q) = 1 by field_simp] at this
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hat : a n ^ q ≠ 0 := (Real.rpow_pos_of_pos (hpos n).1 q).ne'
  simp only [u]
  field_simp

-- `a ↦ a - η a ^ (p - 1)` does not decrease on `[0, M]` when `η (p - 1) M ^ (p - 2) ≤ 1`.
private lemma monotoneOn_step {p η M : ℝ} (hp : 2 < p) (hη : 0 ≤ η)
    (hsmall : η * (p - 1) * M ^ (p - 2) ≤ 1) :
    MonotoneOn (fun a : ℝ => a - η * a ^ (p - 1)) (Set.Icc 0 M) := by
  have hderiv : ∀ a : ℝ, 0 < a → HasDerivAt (fun a : ℝ => a - η * a ^ (p - 1))
      (1 - η * ((p - 1) * a ^ (p - 1 - 1))) a := fun a ha =>
    (hasDerivAt_id' a).sub ((Real.hasDerivAt_rpow_const (Or.inl ha.ne')).const_mul η)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 M)
  · exact (continuous_id.sub (continuous_const.mul
      (Real.continuous_rpow_const (by linarith)))).continuousOn
  · rw [interior_Icc]
    intro a ha
    exact (hderiv a ha.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha
    rw [(hderiv a ha.1).deriv]
    have h1 : a ^ (p - 1 - 1) ≤ M ^ (p - 2) := by
      rw [show p - 1 - 1 = p - 2 by ring]
      exact Real.rpow_le_rpow ha.1.le ha.2.le (by linarith)
    have h2 : η * ((p - 1) * a ^ (p - 1 - 1)) ≤ η * (p - 1) * M ^ (p - 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) hη
    linarith

-- A step against a derivative with the sign of the point, short enough, shortens the distance to
-- `0` by the step times the size of the derivative.
private lemma abs_sub_mul {x g η : ℝ} (hxg : 0 ≤ x * g) (hη : 0 ≤ η) (hsmall : η * |g| ≤ |x|) :
    |x - η * g| = |x| - η * |g| := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hg : g ≤ 0 := by nlinarith
    rw [abs_of_neg hx, abs_of_nonpos hg] at hsmall ⊢
    rw [abs_of_nonpos (by nlinarith)]
    ring
  · subst hx
    rw [abs_zero] at hsmall ⊢
    have h0 : η * |g| = 0 := le_antisymm hsmall (mul_nonneg hη (abs_nonneg g))
    have h1 : η * g = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h, zero_mul]
      · rw [abs_eq_zero.1 h, mul_zero]
    rw [h1, h0]
    simp
  · have hg : 0 ≤ g := by nlinarith
    rw [abs_of_pos hx, abs_of_nonneg hg] at hsmall ⊢
    rw [abs_of_nonneg (by nlinarith)]

/-! ### The function $|x|^p/p$ -/

/-- **On $|x|^p/p$ with $p > 2$, gradient descent with a constant step $\eta > 0$ from $x_0 \ne 0$
with $\eta |x_0|^{p-2} < 1$ approaches $0$ with $t (p - 2) \eta |x_t|^{p-2} \to 1$.** Let $p > 2$
and $f(x) = |x|^p / p$ on the real line; since $|x|^p = (x^2)^{p/2}$ with $p/2 > 1$, $f$ is
differentiable, with derivative $f'(x) = x |x|^{p-2}$, also for $2 < p < 3$. Let $\eta > 0$ and
$x_0 \ne 0$ with $\eta |x_0|^{p-2} < 1$, and let $x_{t+1} = x_t - \eta f'(x_t)$. Then:

1. $0 < |x_{t+1}| < |x_t|$ for every $t$;
2. $t (p - 2) \eta |x_t|^{p-2} \to 1$ as $t \to \infty$.

Source: derived here. -/
theorem flat_minimum_rate {p η x₀ : ℝ} (hp : 2 < p) (hη : 0 < η) (hx₀ : x₀ ≠ 0)
    (hsmall : η * |x₀| ^ (p - 2) < 1) :
    (∀ t, 0 < |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ (t + 1)| ∧
      |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ (t + 1)| <
        |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ t|) ∧
    Tendsto (fun t : ℕ => t * ((p - 2) * η *
      |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ t| ^ (p - 2)))
      atTop (𝓝 1) := by
  have h := rate_of_rec (q := p - 2) (by linarith) hη
    (a := fun t => |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ t|)
    (by simpa using abs_pos.2 hx₀) (by simpa using hsmall)
    (fun t => (abs_traj_flat hp hη.le hsmall.le t).2)
  exact h

/-! ### Comparison under local derivative bounds -/

/-- **For a function on the line whose derivative satisfies $0 \le x f'(x)$ and
$|f'(x)| \le |x|^{p-1}$ with $p > 2$, gradient descent with a step $\eta \ge 0$ from $x_0$ with
$\eta (p - 1) |x_0|^{p-2} \le 1$ never comes closer to $0$ than on $|x|^p/p$, and for $\eta > 0$ and
$x_0 \ne 0$, $t (p - 2) \eta |x_t|^{p-2}$ is eventually above every number below $1$.** Let $p > 2$,
$\eta \ge 0$ and $x_0$ real with $\eta (p - 1) |x_0|^{p-2} \le 1$. Let $f : \mathbb R \to \mathbb R$
have the derivative $f'$, taken to be $0$ where $f$ is not differentiable, with $0 \le x f'(x)$ and
$|f'(x)| \le |x|^{p-1}$ for $|x| \le |x_0|$. Let $x_{t+1} = x_t - \eta f'(x_t)$, and let $y_t$ be
the iterates of the same method on $|x|^p/p$, whose derivative is $x |x|^{p-2}$, from $y_0 = x_0$.
Then:

1. $|y_t| \le |x_t|$ for every $t$;
2. $|x_{t+1}| \le |x_t|$ for every $t$;
3. if $\eta > 0$ and $x_0 \ne 0$, then for every $\varepsilon > 0$,
   $1 - \varepsilon \le t (p - 2) \eta |x_t|^{p-2}$ for every $t$ large enough.

Source: derived here. -/
theorem flat_minimum_lower_bound {f : ℝ → ℝ} {p η x₀ : ℝ} (hp : 2 < p) (hη : 0 ≤ η)
    (hflat : ∀ x, |x| ≤ |x₀| → 0 ≤ x * deriv f x ∧ |deriv f x| ≤ |x| ^ (p - 1))
    (hsmall : η * (p - 1) * |x₀| ^ (p - 2) ≤ 1) :
    (∀ t, |gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ t| ≤
        |gradientDescentTrajectory f (fun _ => η) x₀ t|) ∧
    (∀ t, |gradientDescentTrajectory f (fun _ => η) x₀ (t + 1)| ≤
        |gradientDescentTrajectory f (fun _ => η) x₀ t|) ∧
    (0 < η → x₀ ≠ 0 → ∀ ε > 0, ∀ᶠ t : ℕ in atTop,
      1 - ε ≤ t * ((p - 2) * η * |gradientDescentTrajectory f (fun _ => η) x₀ t| ^ (p - 2))) := by
  set x := gradientDescentTrajectory f (fun _ => η) x₀ with hxdef
  set y := gradientDescentTrajectory (fun x : ℝ => |x| ^ p / p) (fun _ => η) x₀ with hydef
  have hM0 : 0 ≤ η * |x₀| ^ (p - 2) := mul_nonneg hη (Real.rpow_nonneg (abs_nonneg _) _)
  have hηM : η * |x₀| ^ (p - 2) ≤ 1 := by nlinarith
  have hmono := monotoneOn_step hp hη hsmall
  have hy := abs_traj_flat hp hη hηM
  -- One step of the run on `f`, from a point no farther from `0` than the start.
  have hxstep : ∀ t, |x t| ≤ |x₀| → |x t| - η * |x t| ^ (p - 1) ≤ |x (t + 1)| ∧
      |x (t + 1)| ≤ |x t| := by
    intro t ht
    obtain ⟨hxg, hg⟩ := hflat (x t) ht
    have hle : η * |x t| ^ (p - 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht (by linarith)) hη).trans
        hηM
    have hg' : η * |deriv f (x t)| ≤ η * |x t| ^ (p - 1) := mul_le_mul_of_nonneg_left hg hη
    have hsm : η * |deriv f (x t)| ≤ |x t| := by
      refine hg'.trans ?_
      rw [← mul_rpow_sub_two hp (abs_nonneg _)]
      nlinarith [abs_nonneg (x t)]
    have heq : |x (t + 1)| = |x t| - η * |deriv f (x t)| := by
      rw [hxdef, traj_succ, ← hxdef]
      exact abs_sub_mul hxg hη hsm
    rw [heq]
    exact ⟨by linarith, by nlinarith [mul_nonneg hη (abs_nonneg (deriv f (x t)))]⟩
  -- Both runs, step by step.
  have hrun : ∀ t, |x t| ≤ |x₀| ∧ |y t| ≤ |x t| := by
    intro t
    induction t with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ t ih =>
      obtain ⟨h1, h2⟩ := hxstep t ih.1
      refine ⟨h2.trans ih.1, ?_⟩
      have hyt : |y (t + 1)| = |y t| - η * |y t| ^ (p - 1) := by
        rw [(hy t).2, ← mul_rpow_sub_two hp (abs_nonneg _)]
        ring
      rw [hyt]
      refine le_trans ?_ h1
      exact hmono ⟨abs_nonneg _, ih.2.trans ih.1⟩ ⟨abs_nonneg _, ih.1⟩ ih.2
  refine ⟨fun t => (hrun t).2, fun t => (hxstep t (hrun t).1).2, ?_⟩
  intro hη0 hx₀ ε hε
  have hlt : η * |x₀| ^ (p - 2) < 1 := by
    have hpos : 0 < η * |x₀| ^ (p - 2) :=
      mul_pos hη0 (Real.rpow_pos_of_pos (abs_pos.2 hx₀) _)
    nlinarith
  have hrate := (flat_minimum_rate hp hη0 hx₀ hlt).2
  filter_upwards [hrate.eventually (le_mem_nhds (show 1 - ε < 1 by linarith))] with t ht
  refine ht.trans ?_
  have hc : 0 ≤ (t : ℝ) * ((p - 2) * η) := mul_nonneg (Nat.cast_nonneg t)
    (mul_nonneg (by linarith) hη)
  have hr : |y t| ^ (p - 2) ≤ |x t| ^ (p - 2) :=
    Real.rpow_le_rpow (abs_nonneg _) (hrun t).2 (by linarith)
  calc (t : ℝ) * ((p - 2) * η * |y t| ^ (p - 2)) = (t * ((p - 2) * η)) * |y t| ^ (p - 2) := by
        ring
    _ ≤ (t * ((p - 2) * η)) * |x t| ^ (p - 2) := mul_le_mul_of_nonneg_left hr hc
    _ = t * ((p - 2) * η * |x t| ^ (p - 2)) := by ring

end MathlibExt.Analysis.Convex.GradientDescentFlatMinimum
