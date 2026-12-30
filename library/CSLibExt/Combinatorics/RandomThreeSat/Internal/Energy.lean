/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Combine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared upper excursions as a smooth barrier
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Axis

noncomputable section

open Finset Census Occupancy Rates

variable {n K : ℕ} {x y : Census n} {s : Slab} {u v R ε P a b t : ℝ} {i : Axis}

/-- Signed difference between the observed value and the sum of target and radius. -/
def over (s : Slab) (u a : ℝ) (x : Census n) (i : Axis) := i.value x - (target s i u + a)

/-- `P` times the squared positive part of `z`. -/
def penalty (P z : ℝ) := P * (max 0 z)^2

/-- Derivative of the one-sided quadratic. -/
def slope (P z : ℝ) := 2*P*max 0 z

-- Upper quadratic remainder for a one-sided penalty.
private theorem penalty_upper (hP : 0 ≤ P) (z w : ℝ) :
    penalty P w - penalty P z ≤ slope P z * (w-z) + P*(w-z)^2 := by
  unfold penalty slope
  rcases le_total 0 z with hz|hz <;> rcases le_total 0 w with hw|hw
  · rw [max_eq_right hz,max_eq_right hw]; exact le_of_eq (by ring)
  · rw [max_eq_right hz,max_eq_left hw]; linarith only [mul_nonneg hP (sq_nonneg w)]
  · rw [max_eq_left hz,max_eq_right hw]
    linarith only [mul_nonneg hP (sq_nonneg z),mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP hw) hz]
  · rw [max_eq_left hz,max_eq_left hw]; linarith only [mul_nonneg hP (sq_nonneg (w-z))]

-- A tangent at the later point bounds the change of the time-dependent penalty from above.
private theorem penalty_time (hP : 0 ≤ P) (z w : ℝ) :
    penalty P w - penalty P z ≤ slope P w * (w-z) := by
  unfold penalty slope
  rcases le_total 0 z with hz|hz <;> rcases le_total 0 w with hw|hw
  · rw [max_eq_right hz,max_eq_right hw]; linarith only [mul_nonneg hP (sq_nonneg (w-z))]
  · rw [max_eq_right hz,max_eq_left hw]; linarith only [mul_nonneg hP (sq_nonneg z)]
  · rw [max_eq_left hz,max_eq_right hw]
    linarith only [mul_nonneg hP (sq_nonneg w),mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP hw) hz]
  · rw [max_eq_left hz,max_eq_left hw]; exact le_of_eq (by ring)

/-- The part of the comparison independent of the degree and clause counts. -/
def baseline (ε u : ℝ) := ε/2 + ε*(1-u)/4

/-- Baseline plus the total penalty, or `1 + ε` when the exponential moment exceeds `R*n`. -/
def energy (s : Slab) (R : ℝ) (K : ℕ) (P ε u a : ℝ) (x : Census n) : ℝ :=
  if x.score (expWeight 2) ≤ R*n then
    baseline ε u + ∑ i ∈ axes K, penalty P (over s u a x i)
  else 1 + ε

/-- The affine test obtained from a tangent at the endpoint of the time increment. -/
def tangent (s : Slab) (R : ℝ) (K : ℕ) (P ε v b : ℝ) (x : Census n) :=
  let p := fun i => slope P (over s v b x i)
  combine K p (n * energy s R K P ε v b x - ∑ i ∈ axes K, p i * i.obs.eval x)

/-- Coefficient allowance used for the tangent and the quadratic error estimate. -/
def curvature (K : ℕ) (P : ℝ) := 1 + (axes K).card * (4*P)

-- At the centre the tangent evaluates to the population times the energy.
private theorem tangent_touch (s : Slab) (R : ℝ) (K : ℕ) (P ε v b : ℝ) (x : Census n) :
    (tangent s R K P ε v b x).eval x = n * energy s R K P ε v b x := by
  simp only [tangent,eval_combine,sub_add_cancel]

private theorem one_error (hP : 0 ≤ P) (hn : 0 < (n : ℝ)) (h : y.Below x) (s : Slab)
    (v b : ℝ) (i : Axis) :
    n * (penalty P (over s v b y i) - penalty P (over s v b x i)) ≤
      slope P (over s v b x i) * (i.obs.eval y - i.obs.eval x) + 4*P*(x.spent y)^2/n := by
  have he : over s v b y i - over s v b x i = (i.obs.eval y - i.obs.eval x)/n := by
    rw [over,over,value,value,sub_sub_sub_cancel_right,div_sub_div_same]
  have hd := penalty_upper hP (over s v b x i) (over s v b y i)
  rw [he] at hd
  apply le_trans (mul_le_mul_of_nonneg_left hd hn.le)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (diff i h) 2
  rw [sq_abs] at h₁
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ hP]

private theorem error_sum (hP : 0 ≤ P) (hn : 0 < (n : ℝ)) (h : y.Below x)
    (hx : x.score (expWeight 2) ≤ R * n) (s : Slab) (v b ε : ℝ) (K : ℕ) :
    n * energy s R K P ε v b y ≤ (tangent s R K P ε v b x).eval y +
      curvature K P*(x.spent y)^2/n := by
  have hg := sum_le_sum (s := axes K) fun i _ => one_error hP hn h s v b i
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_sub,sum_sub_distrib,← mul_sum] at hg
  have hu := div_nonneg (sq_nonneg (x.spent y)) hn.le
  have hy := h.exp_le.trans hx
  simp only [tangent,eval_combine,energy,hx,hy,↓reduceIte,curvature]
  simp only [div_eq_mul_inv] at hg hu ⊢
  linarith only [hg,hu]

private theorem nonneg_sum (hP : 0 ≤ P) (s : Slab) (K : ℕ) (v b : ℝ) (x : Census n) :
    0 ≤ ∑ i ∈ axes K, penalty P (over s v b x i) :=
  sum_nonneg fun _ _ => mul_nonneg hP (sq_nonneg _)

-- For `P ≥ 0`, `ε > 0` and `v ≤ 1`, the energy is at least `ε/2`.
theorem energy_lower (hP : 0 ≤ P) (hε : 0 < ε) (hv : v ≤ 1) (s : Slab) (R : ℝ)
    (K : ℕ) (b : ℝ) (x : Census n) : ε/2 ≤ energy s R K P ε v b x := by
  unfold energy baseline
  split
  · linarith only [nonneg_sum hP s K v b x,mul_nonneg hε.le (sub_nonneg.mpr hv)]
  · linarith

-- For `P, ε, t > 0`, `u ≤ 1` and `P*t² ≥ 1`, energy below one enforces the moment bound and caps
-- each excess by `t`.
theorem energy_small (hP : 0 < P) (hε : 0 < ε) (hu : u ≤ 1) (ht : 0 < t)
    (he : 1 ≤ P * t ^ 2) (h : energy s R K P ε u a x < 1) :
    x.score (expWeight 2) ≤ R*n ∧ ∀ i ∈ axes K, over s u a x i ≤ t := by
  unfold energy baseline at h
  split at h
  · rename_i hm
    refine ⟨hm,?_⟩
    intro i hi
    have hs := single_le_sum (s := axes K) (f := fun j => penalty P (over s u a x j))
      (fun _ _ => mul_nonneg hP.le (sq_nonneg _)) hi
    by_contra! hh
    have h₁ := pow_le_pow_left₀ ht.le (hh.le.trans (le_max_right 0 _)) 2
    unfold penalty at hs h
    linarith only [hs,he,h,hε,mul_nonneg hε.le (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h₁ hP.le]
  · linarith

-- With positive population and tolerance, closeness to the start point gives initial energy at
-- most `ε`.
theorem energy_start (hε : 0 < ε) (h : Close x (point s 0) R K a) (hn : 0 < (n : ℝ)) (P : ℝ) :
    energy s R K P ε 0 a x ≤ ε := by
  obtain ⟨hx,hi⟩ := (close_iff hn).mp h
  have he : ∑ i ∈ axes K, penalty P (over s 0 a x i) = 0 := by
    refine sum_eq_zero fun i hmem => ?_
    simp [penalty,max_eq_left (show over s 0 a x i ≤ 0 from sub_nonpos.mpr (hi i hmem))]
  rw [energy,ite_eq_left hx,he,baseline]
  linarith

-- Check the tangent on a good slab at `v ∈ [0,1]` for positive `P, ε, n`, nonnegative radius,
-- bounded exponential moment and excesses at most two.
theorem tangent_valid (hP : 0 < P) (hε : 0 < ε) (hs : Good s) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 ≤ b) (hn : 0 < (n : ℝ)) (hx : x.score (expWeight 2) ≤ R * n)
    (h : ∀ i ∈ axes K, over s v b x i ≤ 2) :
    Tangent x (energy s R K P ε v b) (curvature K P) (tangent s R K P ε v b x) := by
  refine ⟨?_,le_trans (by positivity : 0 ≤ ε/2) (energy_lower hP.le hε hv.2 _ _ _ _ _),
    tangent_touch _ _ _ _ _ _ _ _,fun _ he _ _ => error_sum hP.le hn he hx _ _ _ _ _,
    mixed_combine _ _ _,?_⟩
  · apply bound_combine (D := 4*P)
    · intro i hi
      have hu : max 0 (over s v b x i) ≤ 2 := max_le (by norm_num) (h i hi)
      rw [slope,abs_of_nonneg (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hu hP.le]
    · unfold curvature; linarith
  · apply supp_combine
    intro i _ hi
    apply support hs hv hb
    by_contra! he
    have hz : over s v b x i ≤ 0 := sub_nonpos.mpr he
    exact hi (by simp [slope,max_eq_left hz])

-- At positive `T, n, P` and bounded moment, the active-coordinate velocity inequalities over a
-- step of size `1/(T*n)` leave the baseline contribution `-ε/4` as an upper bound.
theorem energy_drop {q : Quotas} {w : TestFn} {T : ℝ} (hT : 0 < T) (hn : 0 < (n : ℝ))
    (hP : 0 < P) (hx : x.score (expWeight 2) ≤ R * n) (hstep : T * n * (v - u) = 1)
    (h : ∀ i ∈ axes K, 0 < over s v b x i →
      fluid q x w i.obs ≤ T * n * ((target s i v + b) - (target s i u + a))) (ε : ℝ) :
    fluid q x w (tangent s R K P ε v b x) +
      T*(n*energy s R K P ε v b x - n*energy s R K P ε u a x) ≤ -(ε/4) := by
  have hlocal (i : Axis) (hi : i ∈ axes K) :
      slope P (over s v b x i) * fluid q x w i.obs +
      T*n*(penalty P (over s v b x i)-penalty P (over s u a x i)) ≤ 0 := by
    have hh := mul_le_mul_of_nonneg_left (penalty_time hP.le (over s u a x i) (over s v b x i))
      (show (0:ℝ) ≤ T*n by positivity)
    rcases le_or_gt (over s v b x i) 0 with hz|hz
    · have hs : slope P (over s v b x i) = 0 := by simp [slope,max_eq_left hz]
      rw [hs] at hh ⊢; linarith only [hh]
    · have hp : 0 ≤ slope P (over s v b x i) := by unfold slope; positivity
      have hu := mul_le_mul_of_nonneg_left (h i hi hz) hp
      rw [show over s v b x i - over s u a x i = -((target s i v+b)-(target s i u+a)) by
        unfold over; ring] at hh
      linarith only [hh,hu]
  have hd := sum_nonpos hlocal
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at hd
  simp only [tangent,fluid_combine,energy,hx,↓reduceIte,baseline]
  linarith only [hd,congrArg (fun z => ε*z) hstep]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Axis
