/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.BergmanPlateaux.Circle
public import MathlibExt.Analysis.Complex.BergmanPlateaux.LogBound
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Stopping successive Poisson averages

Represent the arriving mass by its action on continuous boundary data. The harmonic mean
property bounds that action on nonnegative functions by the ordinary angular mean. Thus
no joint measure on paths, nor even a formula for the transported density, is needed.
-/

open Metric Real Filter Topology Finset

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

private abbrev Trace := ℂ → ℝ
private abbrev Boundary (R : ℝ) (u : Trace) := ContinuousOn u (sphere (0 : ℂ) R)
private abbrev P (R : ℝ) (u : Trace) := Complex.poissonIntegral u 0 R

private structure Control (R : ℝ) (T : Trace → ℝ) : Prop where
  compare : ∀ {u v w : Trace} {a b : ℝ}, Boundary R u → Boundary R v → Boundary R w →
    (∀ z ∈ sphere (0 : ℂ) R, u z ≤ a * v z + b * w z) → T u ≤ a * T v + b * T w
  bound : ∀ {u : Trace}, Boundary R u → (∀ z ∈ sphere (0 : ℂ) R, 0 ≤ u z) →
    T u ≤ circleAverage u 0 R

private theorem Control.le {R : ℝ} {T : Trace → ℝ} (h : Control R T) {u v : Trace} {a : ℝ}
    (hu : Boundary R u) (hv : Boundary R v) (he : ∀ z ∈ sphere (0 : ℂ) R, u z ≤ a * v z) :
    T u ≤ a * T v := by
  simpa using h.compare (a := a) (b := 0) hu hv hv (fun z hz => by simpa using he z hz)

private theorem start {R : ℝ} (hR : 0 < R) : Control R (fun u => circleAverage u 0 R) := by
  refine ⟨?_, fun _ _ => le_rfl⟩
  intro u v w a b hu hv hw he
  have h₁ := (hv.const_mul a).circleIntegrable hR.le
  have h₂ := (hw.const_mul b).circleIntegrable hR.le
  refine (circleAverage_mono (hu.circleIntegrable hR.le)
    (((hv.const_mul a).fun_add (hw.const_mul b)).circleIntegrable hR.le)
      (by rwa [abs_of_pos hR])).trans_eq ?_
  rw [circleAverage_fun_add h₁ h₂]
  exact congrArg₂ (· + ·) (circleAverage_fun_smul (a := a) (f := v))
    (circleAverage_fun_smul (a := b) (f := w))

private theorem next_control {s R : ℝ} {T : Trace → ℝ} (hs : 0 < s) (hsR : s < R)
    (hT : Control s T) {w : Trace} (hw : Boundary s w)
    (hw' : ∀ z ∈ sphere (0 : ℂ) s, 0 ≤ w z ∧ w z ≤ 1 / 2) :
    Control R (fun u => T (fun z => (1 - w z) * P R u z)) := by
  have hR := hs.trans hsR
  have hj {u : Trace} (hu : Boundary R u) :=
    poisson_inner hs.le hsR (hu.circleIntegrable hR.le)
  have hc {u : Trace} (hu : Boundary R u) :=
    (continuousOn_const (c := (1 : ℝ)) |>.fun_sub hw).fun_mul (hj hu).1
  have hzR {z : ℂ} (hz : z ∈ sphere (0 : ℂ) s) := closedBall_subset_ball hsR
    (sphere_subset_closedBall hz)
  constructor
  · intro u v g a b hu hv hg he
    apply hT.compare (hc hu) (hc hv) (hc hg)
    intro z hz
    have hk : Boundary R (poissonKernel 0 z) := by
      have hz' : z ∉ sphere (0 : ℂ) |R| := by
        rw [abs_of_pos hR]
        exact fun hh => (mem_ball.mp (hzR hz)).ne (mem_sphere.mp hh)
      simpa [abs_of_pos hR] using continuousOn_poissonKernel hz'
    have hle : P R u z ≤ a * P R v z + b * P R g z := by
      apply (start hR).compare (hk.mul hu) (hk.mul hv) (hk.mul hg)
      intro x hx
      simp only [Pi.mul_apply]
      linarith [mul_le_mul_of_nonneg_left (he x hx) (poissonKernel_nonneg hx (hzR hz))]
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 - w z by linarith [(hw' z hz).2])]
  · intro u hu hn
    have hn' (z : ℂ) (hz : z ∈ sphere (0 : ℂ) s) : 0 ≤ P R u z := by
      apply circleAverage_nonneg_of_nonneg
      rw [abs_of_pos hR]
      exact fun x hx => mul_nonneg (poissonKernel_nonneg hx (hzR hz)) (hn x hx)
    refine (hT.bound (hc hu) (fun z hz => mul_nonneg (by linarith [(hw' z hz).2])
      (hn' z hz))).trans ?_
    refine (circleAverage_mono ((hc hu).circleIntegrable hs.le)
      ((hj hu).1.circleIntegrable hs.le) ?_).trans_eq (hj hu).2
    rw [abs_of_pos hs]
    exact fun z hz => mul_le_of_le_one_left (hn' z hz) (sub_le_self _ (hw' z hz).1)

private def incoming (r : ℕ → ℝ) (w : ℕ → Trace) : ℕ → Trace → ℝ
  | 0 => fun u => circleAverage u 0 (r 0)
  | n + 1 => fun u => incoming r w n (fun z => (1 - w n z) * P (r (n + 1)) u z)

private structure Stops (r : ℕ → ℝ) (w : ℕ → Trace) (c : ℝ) : Prop where
  pos : ∀ n, 0 < r n
  inc : ∀ n, r n < r (n + 1)
  cont : ∀ n, Boundary (r n) (w n)
  range : ∀ n, ∀ z ∈ sphere (0 : ℂ) (r n), 0 ≤ w n z ∧ w n z ≤ 1 / 2
  initial : c ≤ circleAverage (w 0) 0 (r 0)
  lower : ∀ n, ∀ z ∈ sphere (0 : ℂ) (r n), c ≤ P (r (n + 1)) (w (n + 1)) z

variable {r : ℕ → ℝ} {w : ℕ → Trace} {c : ℝ}

private theorem Stops.control (h : Stops r w c) (n : ℕ) : Control (r n) (incoming r w n) := by
  induction n with
  | zero => exact start (h.pos 0)
  | succ n ih => exact next_control (h.pos n) (h.inc n) ih (h.cont n) (h.range n)

private theorem Stops.split (h : Stops r w c) (n : ℕ) :
    incoming r w (n + 1) 1 = incoming r w n 1 - incoming r w n (w n) := by
  rw [incoming]
  have ho : Boundary (r n) 1 := continuousOn_const
  have hc := (poisson_inner (h.pos n).le (h.inc n)
    ((show Boundary (r (n + 1)) 1 from continuousOn_const).circleIntegrable
      (h.pos (n + 1)).le)).1
  have he (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (r n)) : Complex.poissonIntegral 1 0 (r (n + 1)) z = 1 :=
    Complex.poissonIntegral_const 1 (closedBall_subset_ball (h.inc n) (sphere_subset_closedBall hz))
  have hu := (continuousOn_const (c := (1 : ℝ)) |>.fun_sub (h.cont n)).fun_mul hc
  have ht := (h.control n).compare (a := 1) (b := -1) hu ho (h.cont n) (by
    intro z hz
    rw [he z hz, Pi.one_apply]
    linarith)
  have ht' := (h.control n).compare (a := 1) (b := 1) ho hu (h.cont n) (by
    intro z hz
    rw [he z hz, Pi.one_apply]
    linarith)
  linarith

private theorem Stops.removed (h : Stops r w c) (n : ℕ) :
    c * incoming r w n 1 ≤ incoming r w n (w n) ∧
      incoming r w n (w n) ≤ (1 / 2) * incoming r w n 1 := by
  refine ⟨?_, (h.control n).le (h.cont n) (show Boundary (r n) 1 from continuousOn_const)
    (fun z hz => by simpa using (h.range n z hz).2)⟩
  cases n with
  | zero =>
    have h1 : incoming r w 0 1 = 1 := circleAverage_const (1 : ℝ) 0 (r 0)
    rw [h1, mul_one]
    exact h.initial
  | succ n =>
    have hc := (poisson_inner (h.pos n).le (h.inc n)
      ((h.cont (n + 1)).circleIntegrable (h.pos (n + 1)).le)).1
    have hu := (continuousOn_const (c := (1 : ℝ)) |>.fun_sub (h.cont n)).fun_mul hc
    have ht := (h.control n).compare (a := 2) (b := -c) hu hu
      (continuousOn_const (c := (1 : ℝ)) |>.fun_sub (h.cont n)) (by
        intro z hz
        linarith [mul_le_mul_of_nonneg_left (h.lower n z hz)
          (show 0 ≤ 1 - w n z by linarith [(h.range n z hz).2])])
    have ht' := (h.control n).compare (a := 1) (b := -1)
      (continuousOn_const (c := (1 : ℝ)) |>.fun_sub (h.cont n))
      (show Boundary (r n) 1 from continuousOn_const) (h.cont n)
      (fun z _ => by simp [sub_eq_add_neg])
    have ht'' := (h.control n).compare (a := 1) (b := 1)
      (show Boundary (r n) 1 from continuousOn_const)
      (continuousOn_const (c := (1 : ℝ)) |>.fun_sub (h.cont n)) (h.cont n)
      (fun z _ => by simp)
    have he : incoming r w n (fun z => 1 - w n z) = incoming r w (n + 1) 1 := by
      rw [h.split]
      linarith
    rw [he] at ht
    change c * incoming r w (n + 1) 1 ≤ incoming r w n
      (fun z => (1 - w n z) * Complex.poissonIntegral (w (n + 1)) 0 (r (n + 1)) z)
    linarith

private theorem Stops.masses (h : Stops r w c) (hc' : c ≤ 1) (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ incoming r w n 1 ∧ incoming r w n 1 ≤ (1 - c) ^ n := by
  induction n with
  | zero =>
    have h1 : incoming r w 0 1 = 1 := circleAverage_const (1 : ℝ) 0 (r 0)
    simp [h1]
  | succ n ih =>
    rw [h.split, pow_succ, pow_succ]
    obtain ⟨h₁, h₂⟩ := h.removed n
    constructor
    · linarith [ih.1]
    · linarith [mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr hc')]

private theorem Stops.telescope (h : Stops r w c) (p : Polynomial ℂ) {δ : ℝ} (hδ : 0 < δ)
    (N : ℕ) : capped p δ 0 ≤ (∑ n ∈ Finset.range N, incoming r w n (w n * capped p δ)) +
      incoming r w N (capped p δ) := by
  have hc := continuous_capped p hδ
  induction N with
  | zero =>
    simp only [sum_range_zero, zero_add, incoming]
    rw [← poisson_center (h.pos 0)]
    exact capped_le_poisson p hδ (mem_ball_self (h.pos 0))
  | succ n ih =>
    have hh := (poisson_inner (h.pos n).le (h.inc n)
      (hc.continuousOn.circleIntegrable (h.pos (n + 1)).le)).1
    have hle := (h.control n).compare (a := 1) (b := 1) hc.continuousOn
      ((h.cont n).mul hc.continuousOn)
      ((continuousOn_const (c := (1 : ℝ)) |>.fun_sub (h.cont n)).fun_mul hh) (by
        intro z hz
        have hh' : capped p δ z ≤ P (r (n + 1)) (capped p δ) z :=
          capped_le_poisson p hδ (closedBall_subset_ball (h.inc n) (sphere_subset_closedBall hz))
        simp only [Pi.mul_apply]
        linarith [mul_le_mul_of_nonneg_left hh'
          (show 0 ≤ 1 - w n z by linarith [(h.range n z hz).2])])
    simp only [sum_range_succ, incoming, P]
    linarith

private theorem Stops.estimate {f : ℂ → ℂ} {L : ℕ → ℝ} (h : Stops r w c)
    (hc : 0 < c) (hc' : c ≤ 1) (hr : ∀ n, r n < 1) (hf : ContinuousOn f (ball 0 1))
    (hp : ∀ n, ∀ z ∈ sphere (0 : ℂ) (r n), 0 < w n z → exp (L n) ≤ ‖f z‖) :
    ExitEstimate f r L (fun n => incoming r w n (w n)) := by
  intro p δ hδ
  have hu := continuous_capped p hδ
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hu.continuousOn
  refine ⟨fun n => incoming r w n (w n * capped p δ), fun n => |B| * (1 - c) ^ n,
    ?_, fun N => (h.telescope p hδ N).trans (add_le_add_right ?_ _), ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc')
      (sub_lt_self 1 hc)).const_mul |B|
  · refine ((h.control N).le (a := |B|) hu.continuousOn
      (show Boundary (r N) 1 from continuousOn_const) ?_).trans
      (mul_le_mul_of_nonneg_left (h.masses hc' N).2 (abs_nonneg _))
    intro z hz
    rw [Pi.one_apply, mul_one]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((hB z
      (ball_subset_closedBall (closedBall_subset_ball (hr N) (sphere_subset_closedBall hz)))).trans
        (le_abs_self B)))
  · intro n a d hd he
    have hg : Boundary (r n) (fun z => ‖p.eval z * f z - 1‖ ^ 2) :=
      ((p.differentiable.continuous.continuousOn.fun_mul (hf.mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball (hr n))))).fun_sub
          continuousOn_const).norm.pow 2
    refine ((h.control n).compare (a := a) (b := d) ((h.cont n).mul hu.continuousOn)
      (h.cont n) hg ?_).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left ((h.control n).bound hg fun _ _ => sq_nonneg _) hd) _)
    intro z hz
    rw [Pi.mul_apply]
    obtain ⟨hn, hn'⟩ := h.range n z hz
    rcases hn.eq_or_lt with hw | hw
    · rw [← hw, zero_mul, mul_zero, zero_add]
      positivity
    · have h₁ := mul_le_mul_of_nonneg_left (he z hz (hp n z hz hw)) hn
      have h₂ := mul_le_of_le_one_left (mul_nonneg hd (sq_nonneg (‖p.eval z * f z - 1‖)))
        (show w n z ≤ 1 by linarith)
      linarith

/-- Suppose positive radii increase strictly within the unit disc. At each radius let a
continuous weight between zero and one half vanish except where the continuous disc function
`f` has modulus at least `exp (L n)`. If the first mean and every subsequent Poisson average
on the previous circle are at least `0 < c ≤ 1`, there are exit masses between `c / 2^n`
and `(1 - c)^n` satisfying the finite exit estimate. -/
private theorem propagate {f : ℂ → ℂ} {L : ℕ → ℝ} {w : ℕ → ℂ → ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hr : ∀ n, r n < 1) (hf : ContinuousOn f (ball 0 1))
    (hpos : ∀ n, 0 < r n) (hinc : ∀ n, r n < r (n + 1))
    (hcont : ∀ n, ContinuousOn (w n) (sphere (0 : ℂ) (r n)))
    (hw : ∀ n, ∀ z ∈ sphere (0 : ℂ) (r n), 0 ≤ w n z ∧ w n z ≤ 1 / 2)
    (hi : c ≤ circleAverage (w 0) 0 (r 0))
    (hl : ∀ n, ∀ z ∈ sphere (0 : ℂ) (r n), c ≤ Complex.poissonIntegral (w (n + 1)) 0 (r (n + 1)) z)
    (hp : ∀ n, ∀ z ∈ sphere (0 : ℂ) (r n), 0 < w n z → exp (L n) ≤ ‖f z‖) :
    ∃ m : ℕ → ℝ, (∀ n, c * (1 / 2 : ℝ) ^ n ≤ m n) ∧ (∀ n, m n ≤ (1 - c) ^ n) ∧
      ExitEstimate f r L m := by
  have h : Stops r w c := ⟨hpos, hinc, hcont, hw, hi, hl⟩
  refine ⟨_, fun n => ?_, fun n => ?_, h.estimate hc hc' hr hf hp⟩
  · exact (mul_le_mul_of_nonneg_left (h.masses hc' n).1 hc.le).trans (h.removed n).1
  · have hx := (h.masses hc' n).2
    have hy := (h.removed n).2
    linarith [show 0 ≤ (1 - c) ^ n by exact pow_nonneg (sub_nonneg.mpr hc') _]

open InnerProductSpace

private theorem pullback {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {u : ℂ → ℝ} (hu : Continuous u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    P R (fun x => u ((x / R) ^ N)) z = P 1 u ((z / R) ^ N) := by
  let φ := fun x : ℂ => (x / R) ^ N
  let V := Complex.poissonExtension u 0 1
  have hn (x : ℂ) : ‖φ x‖ = (‖x‖ / R) ^ N := by
    simp [φ, abs_of_pos hR]
  have hφ : Set.MapsTo φ (ball 0 R) (ball 0 1) := by
    intro x hx
    rw [mem_ball_zero_iff, hn]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hR).mpr (mem_ball_zero_iff.mp hx)) hN.ne'
  have hh : HarmonicContOnCl (V ∘ φ) (ball 0 R) := by
    constructor
    · intro x hx
      have hi := hu.continuousOn.circleIntegrable (c := 0) (zero_le_one : (0 : ℝ) ≤ 1)
      have hoff (y : ℂ) (hy : y ∈ ball (0 : ℂ) R) : φ y ∉ sphere 0 |(1 : ℝ)| := by
        rw [abs_one]
        exact fun h => (mem_ball.mp (hφ hy)).ne (mem_sphere.mp h)
      have ha : AnalyticAt ℂ φ x := by unfold φ; fun_prop
      have hg := ((Complex.analyticOnNhd_herglotzIntegral hi _ (hoff x hx)).comp ha).harmonicAt_re
      refine (harmonicAt_congr_nhds ?_).mp hg
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact ((Complex.poissonExtension_eq_poissonIntegral_of_mem_ball (u := u) (hφ hy)).trans
        (Complex.poissonIntegral_eq_re_herglotzIntegral hi (hoff y hy))).symm
    · refine (Complex.continuousOn_poissonExtension zero_lt_one hu.continuousOn).comp
        (show ContinuousOn φ _ by unfold φ; fun_prop) ?_
      intro x hx
      rw [mem_closedBall_zero_iff, hn]
      exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr
        (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx)))
  refine Eq.trans ?_ ((hh.circleAverage_poissonKernel_smul hz).trans
    (Complex.poissonExtension_eq_poissonIntegral_of_mem_ball (hφ hz)))
  apply circleAverage_congr_sphere
  rw [abs_of_pos hR]
  intro x hx
  have hx' : φ x ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.mp hx, div_self hR.ne', one_pow]
  change poissonKernel 0 z x * u (φ x) = poissonKernel 0 z x * V (φ x)
  rw [show V (φ x) = u (φ x) from Complex.poissonExtension_eq_of_mem_sphere hx']

private theorem weight_lower {u : ℂ → ℝ} (hu : Continuous u)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ u z) {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    (1 / 3) * circleAverage u 0 1 ≤ P 1 u x := by
  have h₀ : x ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one, mem_sphere_zero_iff_norm]
    linarith
  refine (circleAverage_fun_smul (a := (1 / 3 : ℝ)) (f := u) (c := 0) (R := 1)).symm.trans_le ?_
  refine circleAverage_mono ((hu.const_mul _).continuousOn.circleIntegrable zero_le_one)
    (circleIntegrable_poissonKernel_smul hu.continuousOn h₀) ?_
  rw [abs_one]
  intro z hz
  have hz' := mem_sphere_zero_iff_norm.mp hz
  refine mul_le_mul_of_nonneg_right ?_ (hn z hz')
  rw [poissonKernel_eq_of_mem_sphere hz, sub_zero]
  have hd : 0 < ‖z - x‖ := by linarith [norm_sub_norm_le z x]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr hx,
    pow_le_pow_left₀ hd.le (show ‖z - x‖ ≤ 3 / 2 by linarith [norm_sub_le z x]) 2]

private theorem weight_mean {u : ℂ → ℝ} (hu : Continuous u)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ u z ∧ u z ≤ 1 / 2) (h₁ : 0 < u 1) :
    0 < circleAverage u 0 1 ∧ circleAverage u 0 1 ≤ 1 / 2 := by
  constructor
  · rw [circleAverage_def, smul_eq_mul]
    refine mul_pos (by positivity) (intervalIntegral.integral_pos two_pi_pos (by fun_prop)
      (fun x _ => (hn _ (by simp)).1) ⟨0, ⟨le_rfl, two_pi_pos.le⟩, ?_⟩)
    simpa [circleMap_zero] using h₁
  · apply circleAverage_mono_on_of_le_circle (hu.continuousOn.circleIntegrable zero_le_one)
    rw [abs_one]
    exact fun z hz => (hn z (mem_sphere_zero_iff_norm.mp hz)).2

/-- Let the positive radii increase strictly inside the unit disc, and let each ratio of
successive radii raised to the next positive frequency be at most one half. Suppose `u` is
continuous, lies in `[0,1/2]` on the unit circle, and is positive at one. If `f` is continuous
on the open disc and has modulus at least `exp (L n)` at `r n * y` whenever `‖y‖ = 1` and
`u (y ^ N n) > 0`, then the finite exit estimate holds for masses between `c / 2^n` and
`(1 - c)^n` for some `0 < c ≤ 1`. -/
public theorem power_exits {N : ℕ → ℕ} {u : ℂ → ℝ} {f : ℂ → ℂ} {L : ℕ → ℝ}
    (hr : ∀ n, r n < 1) (hf : ContinuousOn f (ball 0 1))
    (hpos : ∀ n, 0 < r n) (hinc : ∀ n, r n < r (n + 1)) (hN : ∀ n, 0 < N n)
    (hgap : ∀ n, (r n / r (n + 1)) ^ N (n + 1) ≤ 1 / 2)
    (hu : Continuous u) (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ u z ∧ u z ≤ 1 / 2) (h₁ : 0 < u 1)
    (hp : ∀ n, ∀ y : ℂ, ‖y‖ = 1 → 0 < u (y ^ N n) → exp (L n) ≤ ‖f (r n * y)‖) :
    ∃ (c : ℝ) (m : ℕ → ℝ), 0 < c ∧ c ≤ 1 ∧ (∀ n, c * (1 / 2 : ℝ) ^ n ≤ m n) ∧
      (∀ n, m n ≤ (1 - c) ^ n) ∧ ExitEstimate f r L m := by
  let w := fun n (z : ℂ) => u ((z / r n) ^ N n)
  obtain ⟨hi, hi'⟩ := weight_mean hu hn h₁
  have hc : 0 < (1 / 3) * circleAverage u 0 1 := by positivity
  have hc' : (1 / 3) * circleAverage u 0 1 ≤ 1 := by linarith
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (r n)) : ‖z / r n‖ = 1 := by
    rw [norm_div, mem_sphere_zero_iff_norm.mp hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hpos n), div_self (hpos n).ne']
  have low {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) := weight_lower hu (fun z hz => (hn z hz).1) hx
  suffices ∃ m : ℕ → ℝ, (∀ n, (1 / 3) * circleAverage u 0 1 * (1 / 2 : ℝ) ^ n ≤ m n) ∧
      (∀ n, m n ≤ (1 - (1 / 3) * circleAverage u 0 1) ^ n) ∧ ExitEstimate f r L m by
    obtain ⟨m, hm⟩ := this
    exact ⟨_, m, hc, hc', hm⟩
  apply propagate (w := w) hc hc' hr hf hpos hinc
  · intro n
    unfold w
    fun_prop
  · exact fun n z hz => hn _ (by rw [norm_pow, hd n z hz, one_pow])
  · rw [← poisson_center (hpos 0)]
    refine le_trans ?_ (pullback (hpos 0) (hN 0) hu (mem_ball_self (hpos 0))).ge
    exact low (by simp [zero_pow (hN 0).ne'])
  · intro n z hz
    have hz' := closedBall_subset_ball (hinc n) (sphere_subset_closedBall hz)
    refine le_trans ?_ (pullback (hpos (n + 1)) (hN (n + 1)) hu hz').ge
    apply low
    rw [norm_pow, norm_div, mem_sphere_zero_iff_norm.mp hz, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hpos _)]
    exact hgap n
  · intro n z hz hw
    have he := hp n _ (hd n z hz) hw
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hpos n).ne')] at he

end MathlibExt.Analysis.BergmanPlateaux
