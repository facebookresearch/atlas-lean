/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathlibExt.Analysis.ODE.TravelingAdvection

/-!
# The CFL condition for explicit advection schemes

A radius-`r` explicit stencil cannot see beyond `r * n` cells after `n` steps.
For advection at speed `a`, fix the positive ratio `ratio = Δt / Δx` while refining.
If `r < |a| * ratio`, at each fixed positive observation time the reachable physical
interval stays a positive distance from the foot of the exact characteristic. Thus two
smooth initial profiles can give identical numerical values but different exact values
at the origin. The same argument applies to aligned periodic lifts at sufficiently
short observation times. At a general point `(x, t)` with `t > 0`, adding to any initial profile
a smooth bump that is zero outside a closed interval disjoint from the numerical interval
`[x - r * t / ratio, x + r * t / ratio]` leaves the computed value at each nearest grid point of
every fine enough grid unchanged.

## References

* R. Courant, K. Friedrichs, and H. Lewy, “Über die partiellen Differenzengleichungen
  der mathematischen Physik”, *Mathematische Annalen* 100 (1928), 32–74.
  <https://doi.org/10.1007/BF01448839>
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University
  Press (2002), §4.4. <https://doi.org/10.1017/CBO9780511791253>
* R. J. LeVeque, *Conservation Laws and Finite Volume Methods*, AMath 574, lecture 5,
  slides “Numerical domain of dependence” and “The CFL Condition”.
  <https://faculty.washington.edu/rjl/classes/hyperbolic2013/am574w2011/am574lecture5nup3.pdf>
-/

open Filter Topology
open scoped ContDiff

namespace MathlibExt.Numerical.CFL

variable {ι V : Type*}

/-- A stencil of radius `r` only uses entries at shifts `k` with `|k| ≤ r` from the output
site. An integer shift can be taken on the integer grid or on a periodic grid. -/
@[expose] public def IsLocalStencil (shift : ι → ℤ → ι) (r : ℕ)
    (step : (ι → V) → ι → V) : Prop :=
  ∀ (u v : ι → V) (j : ι),
    (∀ k : ℤ, |k| ≤ (r : ℤ) → u (shift j k) = v (shift j k)) → step u j = step v j

/-- Apply the updates at times `0, …, n - 1` in chronological order. -/
@[expose] public def advance (step : ℕ → (ι → V) → ι → V) : ℕ → (ι → V) → ι → V
  | 0, u => u
  | n + 1, u => step n (advance step n u)

/-- **Stencil influence lemma.** Assume the integer shifts satisfy `shift j 0 = j` and
`shift (shift j k) l = shift j (k + l)`, as on the integer grid or with periodic wraparound.
After `n` radius-`r` updates, agreement of the initial data at every `shift j k` with
`|k| ≤ r * n`, including the centre site `j`, suffices for agreement at `j`. -/
public theorem advance_eq_of_agree (shift : ι → ℤ → ι) (r : ℕ)
    (shift_zero : ∀ j, shift j 0 = j)
    (shift_add : ∀ j k l, shift (shift j k) l = shift j (k + l))
    (step : ℕ → (ι → V) → ι → V) (locality : ∀ m, IsLocalStencil shift r (step m))
    (u v : ι → V) (n : ℕ) (j : ι)
    (agree : ∀ k : ℤ, |k| ≤ (r : ℤ) * (n : ℤ) → u (shift j k) = v (shift j k)) :
    advance step n u j = advance step n v j := by
  induction n generalizing j with
  | zero => simpa only [advance, shift_zero] using agree 0 (by simp)
  | succ n ih =>
    apply locality n _ _ j
    intro k hk
    apply ih (shift j k)
    intro l hl
    rw [shift_add]
    apply agree
    calc
      |k + l| ≤ |k| + |l| := abs_add_le k l
      _ ≤ (r : ℤ) + (r : ℤ) * (n : ℤ) := add_le_add hk hl
      _ = (r : ℤ) * ((n + 1 : ℕ) : ℤ) := by simp [mul_add, add_comm]

/-- The value at the origin after `n+1` steps on the grid with spacing
`time / (ratio * (n+1))`, sampling the initial profile pointwise. The time step is
`time / (n+1)`, so the time-to-space ratio stays fixed. On a periodic grid the states and
updates can be lifted to integer indices. -/
@[expose] public noncomputable def refinedValue (ratio time : ℝ)
    (step : ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  advance (step n) (n + 1)
    (fun k => f ((k : ℝ) * (time / (ratio * ((n : ℝ) + 1))))) 0

private theorem refinedValue_eq_of_agree (r : ℕ) {ratio time : ℝ}
    (hRatio : 0 < ratio) (hTime : 0 < time) {step : ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ}
    (locality : ∀ n m, IsLocalStencil (fun j k : ℤ => j + k) r (step n m))
    {f g : ℝ → ℝ} (agree : ∀ y, |y| ≤ (r : ℝ) * time / ratio → f y = g y) (n : ℕ) :
    refinedValue ratio time step f n = refinedValue ratio time step g n := by
  apply advance_eq_of_agree (fun j k : ℤ => j + k) r (fun j => add_zero j) add_assoc
    (step n) (locality n)
  intro k hk
  simp only [zero_add]
  apply agree
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hm : |(k : ℝ)| ≤ (r : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hk
  rw [abs_mul, abs_of_pos (div_pos hTime (mul_pos hRatio hn))]
  calc
    _ ≤ (r : ℝ) * ((n : ℝ) + 1) * (time / (ratio * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (r : ℝ) * time / ratio := by field_simp

private theorem window_lt_foot (r : ℕ) {a ratio time : ℝ} (hRatio : 0 < ratio)
    (hTime : 0 < time) (hCFL : (r : ℝ) < |a| * ratio) :
    (r : ℝ) * time / ratio < |-(a * time)| := by
  rw [div_lt_iff₀ hRatio, abs_neg, abs_mul, abs_of_pos hTime]
  simpa only [mul_right_comm] using mul_lt_mul_of_pos_right hCFL hTime

private theorem exists_bump_at (c δ : ℝ) (hd : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f c = 1 ∧ ∀ y, δ ≤ dist y c → f y = 0 := by
  let B : ContDiffBump c := ⟨δ / 2, δ, by positivity, by linarith⟩
  refine ⟨B, B.contDiff, B.one_of_mem_closedBall ?_, fun y h => B.zero_of_le_dist h⟩
  rw [Metric.mem_closedBall, dist_self]
  exact B.rIn_pos.le

private theorem dist_bounds {y c w : ℝ} (hy : |y| ≤ w) :
    |c| - w ≤ |y - c| ∧ |y - c| ≤ w + |c| := by
  have h₁ : |c| ≤ |c - y| + |y| := by simpa only [sub_add_cancel] using abs_add_le (c - y) y
  have h₂ : |y - c| ≤ |y| + |c| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le y (-c)
  rw [abs_sub_comm c y] at h₁
  exact ⟨by linarith, by linarith⟩

private theorem exists_periodic_bump {c w p : ℝ} (hw : 0 ≤ w) (hc : w < |c|)
    (hp : 0 < p) (short : w + |c| ≤ p / 2) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f p ∧ f c = 1 ∧
      ∀ y, |y| ≤ w → f y = 0 := by
  let freq := 2 * Real.pi / p
  let d := |c| - w
  let b := freq * d
  have hfreq : 0 < freq := by dsimp [freq]; positivity
  have hd : 0 < d := sub_pos.mpr hc
  have hb : 0 < b := mul_pos hfreq hd
  have hπ : freq * (p / 2) = Real.pi := by dsimp [freq]; field_simp
  have hupper (u : ℝ) (hu : u ≤ w + |c|) : freq * u ≤ Real.pi := by
    rw [← hπ]
    exact mul_le_mul_of_nonneg_left (hu.trans short) hfreq.le
  have hB : b ∈ Set.Icc 0 Real.pi := ⟨hb.le, hupper d (by dsimp [d]; linarith)⟩
  have hcos : Real.cos b < 1 := by
    have hz : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos hz hB hb
  obtain ⟨B, hBdiff, hB₁, hB₀⟩ := exists_bump_at 1 (1 - Real.cos b) (sub_pos.mpr hcos)
  let G : ℝ → ℝ := fun y => Real.cos (freq * (y - c))
  have hG : ContDiff ℝ ∞ G := Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨B ∘ G, hBdiff.comp hG, ?_, ?_, ?_⟩
  · intro y
    have he : freq * p = 2 * Real.pi := by dsimp [freq]; field_simp
    have ht : freq * (y + p - c) = freq * (y - c) + 2 * Real.pi := by
      rw [← he]; ring
    simp only [Function.comp_apply, G, ht, Real.cos_add_two_pi]
  · simpa only [Function.comp_apply, G, sub_self, mul_zero, Real.cos_zero] using hB₁
  · intro y hy
    obtain ⟨hl, hu⟩ := dist_bounds (c := c) hy
    have hy' : freq * |y - c| ∈ Set.Icc 0 Real.pi :=
      ⟨mul_nonneg hfreq.le (abs_nonneg _), hupper _ hu⟩
    have hle : b ≤ freq * |y - c| := mul_le_mul_of_nonneg_left hl hfreq.le
    have hcy : Real.cos (freq * |y - c|) ≤ Real.cos b :=
      Real.strictAntiOn_cos.antitoneOn hB hy' hle
    have hGle : G y ≤ Real.cos b := by
      have heq : |freq * (y - c)| = freq * |y - c| := by rw [abs_mul, abs_of_pos hfreq]
      rw [← heq, Real.cos_abs] at hcy
      exact hcy
    apply hB₀
    rw [Real.dist_eq, abs_of_nonpos (by linarith : G y - 1 ≤ 0)]
    linarith

private theorem equal_limits_of_agree (r : ℕ) {ratio time : ℝ} (hRatio : 0 < ratio)
    (hTime : 0 < time) {step : ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ}
    (locality : ∀ n m, IsLocalStencil (fun j k : ℤ => j + k) r (step n m))
    {f g : ℝ → ℝ} (agree : ∀ y, |y| ≤ (r : ℝ) * time / ratio → f y = g y)
    {F G : ℝ} (hf : Tendsto (refinedValue ratio time step f) atTop (𝓝 F))
    (hg : Tendsto (refinedValue ratio time step g) atTop (𝓝 G)) : F = G := by
  rw [show refinedValue ratio time step f = refinedValue ratio time step g from
    funext (refinedValue_eq_of_agree r hRatio hTime locality agree)] at hf
  exact tendsto_nhds_unique hf hg

/-- **Necessity of the CFL bound on the line.** Let `a` be the advection speed, `time > 0`
the observation time, and `ratio > 0` the fixed ratio of time step to grid spacing. At
refinement `n`, apply `n + 1` radius-`r` stencils on the integer grid to pointwise samples
with spacing `time / (ratio * (n + 1))`. If `r < |a| * ratio`, there is a smooth initial
profile `f` for which the computed values at the origin at time `time` do not tend to
`f (-(a * time))`. The shifted profile `f (x - a * t)` solves the advection PDE. -/
public theorem exists_nonconvergent_advection (r : ℕ) {a ratio time : ℝ}
    (hRatio : 0 < ratio) (hTime : 0 < time) (hCFL : (r : ℝ) < |a| * ratio)
    (step : ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ)
    (locality : ∀ n m, IsLocalStencil (fun j k : ℤ => j + k) r (step n m)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ t x, deriv (fun t' => f (x - a * t')) t + a * deriv (fun x' => f (x' - a * t)) x = 0) ∧
      ¬ Tendsto (refinedValue ratio time step f) atTop (𝓝 (f (-(a * time)))) := by
  let c := -(a * time)
  let w := (r : ℝ) * time / ratio
  have hwc : w < |c| := window_lt_foot r hRatio hTime hCFL
  obtain ⟨f, hfd, hfc, hfb⟩ := exists_bump_at c (|c| - w) (sub_pos.mpr hwc)
  have hnone : ¬ ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
      Tendsto (refinedValue ratio time step g) atTop (𝓝 (g c)) := by
    intro h
    have he := equal_limits_of_agree r hRatio hTime locality
      (fun y hy => hfb y (by rw [Real.dist_eq]; exact (dist_bounds hy).1))
      (h f hfd) (h (fun _ => 0) contDiff_const)
    rw [hfc] at he
    exact one_ne_zero he
  push Not at hnone
  obtain ⟨g, hg, hn⟩ := hnone
  refine ⟨g, hg, ?_, hn⟩
  intro t x
  exact EarthScience.traveling_profile_solves_advection
    (fun s => ((hg.differentiable (by simp)) s).hasDerivAt) a t x

private theorem periodic_refined_samples {ratio time p : ℝ} (hRatio : 0 < ratio)
    {cells : ℕ} (align : time * (cells : ℝ) = ratio * p) {f : ℝ → ℝ}
    (periodic : Function.Periodic f p) (n : ℕ) :
    Function.Periodic (fun k : ℤ => f ((k : ℝ) * (time / (ratio * ((n : ℝ) + 1)))))
      ((cells : ℤ) * (n + 1)) := by
  intro k
  let dx := time / (ratio * ((n : ℝ) + 1))
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have span : (cells : ℝ) * ((n : ℝ) + 1) * dx = p := by
    calc
      _ = time * (cells : ℝ) / ratio := by dsimp [dx]; field_simp
      _ = p := (div_eq_iff hRatio.ne').mpr (align.trans (mul_comm ratio p))
  change f (((k + (cells : ℤ) * ((n : ℤ) + 1) : ℤ) : ℝ) * dx) = f ((k : ℝ) * dx)
  push_cast
  rw [add_mul, span]
  exact periodic ((k : ℝ) * dx)

/-- **Periodic CFL obstruction.** Let `a` be the advection speed and let `ratio`, `time`,
and the period `p` be positive, with `ratio` the ratio of time step to grid spacing.
At level `n`, take `n + 1` radius-`r` stencil steps on the integer grid (which may lift
updates on a periodic grid), with spacing `time / (ratio * (n + 1))`.
Suppose `r < |a| * ratio`, `time * cells = ratio * p`, and
`r * time / ratio + |a * time| ≤ p / 2`, so that the whole numerical interval
`[-r * time / ratio, r * time / ratio]` lies within a half-period of the exact foot.
Then some smooth `p`-periodic profile `f`, whose samples have integer period
`cells * (n + 1)` at each level, gives numerical values at the origin at time `time`
that do not tend to the exact value `f (-(a * time))`. -/
public theorem exists_periodic_nonconvergent_advection (r cells : ℕ) {a ratio time p : ℝ}
    (hRatio : 0 < ratio) (hTime : 0 < time) (hp : 0 < p) (hCFL : (r : ℝ) < |a| * ratio)
    (align : time * (cells : ℝ) = ratio * p)
    (short : (r : ℝ) * time / ratio + |-(a * time)| ≤ p / 2)
    (step : ℕ → ℕ → (ℤ → ℝ) → ℤ → ℝ)
    (locality : ∀ n m, IsLocalStencil (fun j k : ℤ => j + k) r (step n m)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f p ∧
      (∀ n : ℕ, Function.Periodic
        (fun k : ℤ => f ((k : ℝ) * (time / (ratio * ((n : ℝ) + 1)))))
        ((cells : ℤ) * (n + 1))) ∧
      ¬ Tendsto (refinedValue ratio time step f) atTop (𝓝 (f (-(a * time)))) := by
  let c := -(a * time)
  obtain ⟨f, hfd, hfp, hfc, hfb⟩ := exists_periodic_bump
    (show 0 ≤ (r : ℝ) * time / ratio by positivity) (window_lt_foot r hRatio hTime hCFL) hp short
  by_contra! all
  have he := equal_limits_of_agree r hRatio hTime locality hfb
    (all f hfd hfp (periodic_refined_samples hRatio align hfp))
    (all (fun _ => 0) contDiff_const (fun _ => rfl) (fun _ _ => rfl))
  rw [hfc] at he
  exact one_ne_zero he

/-- A grid point `(j * dx, n * (ratio * dx))` nearest to `(x, t)` lies within half a cell of
`x` in space, and at most half a time step after `t`. -/
private theorem half_cell_of_nearest {ratio dx x t : ℝ} (hRatio : 0 < ratio) (hdx : 0 < dx)
    (hTime : 0 < t) {j : ℤ} {n : ℕ}
    (nearest : ∀ (j' : ℤ) (n' : ℕ), ((j : ℝ) * dx - x) ^ 2 + ((n : ℝ) * (ratio * dx) - t) ^ 2 ≤
      ((j' : ℝ) * dx - x) ^ 2 + ((n' : ℝ) * (ratio * dx) - t) ^ 2) :
    |(j : ℝ) * dx - x| ≤ dx / 2 ∧ (n : ℝ) * (ratio * dx) ≤ t + ratio * dx / 2 := by
  have hh : 0 < ratio * dx := mul_pos hRatio hdx
  have hup := nearest (j + 1) n
  have hdown := nearest (j - 1) n
  push_cast at hup hdown
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_mul]
    linarith
  · have hprev := nearest j m
    push_cast at hprev ⊢
    nlinarith

/-- **Invisible bumps at the nearest grid point when the CFL bound fails.** Let `a` be the
advection speed, `ratio > 0` the fixed ratio `Δt / Δx` of time step to grid spacing, `r` the
stencil radius with `r < |a| * ratio`, that is `|a| * Δt / Δx > r`, and `(x, t)` a point with
`t > 0`. For each real `dx` and each step `m` (only `dx > 0` is used), let `step dx m` map real
sequences `(u k)` indexed by `k : ℤ` to real sequences, with stencil radius `r`: its entry at
index `j` depends only on the entries `u (j + k)` with `|k| ≤ r`. The maps need not be linear,
and they may depend on `dx` and on `m`. On the grid with spacing `dx` and time step
`ratio * dx`, the computed value at index `j` after `n` steps from an initial profile `f` applies
`step dx 0, …, step dx (n - 1)` in this order to the pointwise samples `f (k * dx)` and takes
the entry at index `j`. The grid point `(j * dx, n * (ratio * dx))`, with `j : ℤ` and `n : ℕ`,
is nearest to `(x, t)` when its squared Euclidean distance to `(x, t)` is at most that of every
grid point `(j' * dx, n' * (ratio * dx))` with `j' : ℤ` and `n' : ℕ`. Let `q₀` be infinitely
differentiable. Then:

1. some infinitely differentiable `φ` is zero outside a closed interval `[α, β]` disjoint from
   `[x - r * t / ratio, x + r * t / ratio]` and satisfies `φ (x - a * t) ≠ 0`;
2. the function `(y, s) ↦ q₀ (y - a * s)` satisfies `q_s + a * q_y = 0` at every point of `ℝ²`,
   with the derivatives taken along lines;
3. for every infinitely differentiable `φ` that is zero outside a closed interval `[α, β]`
   disjoint from `[x - r * t / ratio, x + r * t / ratio]` and satisfies `φ (x - a * t) ≠ 0`:
   - there is `δ > 0` such that for every `dx` with `0 < dx < δ`, at every grid point nearest
     to `(x, t)`, the computed values from `q₀` and from `q₀ + φ` are equal;
   - the function `(y, s) ↦ q₀ (y - a * s) + φ (y - a * s)` satisfies `q_s + a * q_y = 0` at
     every point of `ℝ²`, with the derivatives taken along lines;
   - for every sequence of grid spacings `dx k > 0` tending to `0` and every choice of grid
     points `(j k * dx k, n k * (ratio * dx k))` nearest to `(x, t)`, the computed values from
     `q₀` and from `q₀ + φ` do not both converge to the exact values `q₀ (x - a * t)` and
     `q₀ (x - a * t) + φ (x - a * t)`.

Sources:
- [R. J. LeVeque, *Conservation Laws and Finite Volume Methods*, AMath 574 slides of
  19 January 2011 (the two slides titled "The CFL Condition" and the slide "Numerical domain of
  dependence", p. 9 of the PDF)][leveque2011amath574lecture5], for the CFL condition as a
  necessary condition for convergence and, for advection with a 3-point method, for the
  observation that, when the condition fails, the exact value comes from initial data at
  `x - a * t`, a point the scheme never reads however fine the grid, with `Δt / Δx` fixed. The
  radius-`r` form, the bump `φ`, the threshold `δ` and the proof are derived here; the
  Euclidean notion of nearest grid point is this statement's choice.
- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems* (§4.4)
  (not read; unverified)][leveque2002finite], for the CFL condition as a necessary condition for
  convergence.

Source claims: For consistent linear advection discretisations under the usual hypotheses by which
stability implies convergence, the CFL condition is necessary for stability; the locality bound
alone does not guarantee stability (first slide titled "The CFL Condition", p. 9 of the PDF of
[R. J. LeVeque, *Conservation Laws and Finite Volume Methods*, AMath 574 slides of
19 January 2011][leveque2011amath574lecture5]). -/
public theorem bump_invisible_at_nearest_of_cfl_violation (r : ℕ) {a ratio x t : ℝ}
    (hRatio : 0 < ratio) (hTime : 0 < t) (hCFL : (r : ℝ) < |a| * ratio)
    (step : ℝ → ℕ → (ℤ → ℝ) → ℤ → ℝ)
    (locality : ∀ dx m, IsLocalStencil (fun j k : ℤ => j + k) r (step dx m))
    {q₀ : ℝ → ℝ} (hq₀ : ContDiff ℝ ∞ q₀) :
    (∃ (φ : ℝ → ℝ) (α β : ℝ), ContDiff ℝ ∞ φ ∧ (∀ y, y ∉ Set.Icc α β → φ y = 0) ∧
      Disjoint (Set.Icc α β) (Set.Icc (x - r * t / ratio) (x + r * t / ratio)) ∧
      φ (x - a * t) ≠ 0) ∧
    (∀ s y, deriv (fun s' => q₀ (y - a * s')) s + a * deriv (fun y' => q₀ (y' - a * s)) y = 0) ∧
    ∀ (φ : ℝ → ℝ) (α β : ℝ), ContDiff ℝ ∞ φ → (∀ y, y ∉ Set.Icc α β → φ y = 0) →
      Disjoint (Set.Icc α β) (Set.Icc (x - r * t / ratio) (x + r * t / ratio)) →
      φ (x - a * t) ≠ 0 →
    (∃ δ > 0, ∀ dx, 0 < dx → dx < δ → ∀ (j : ℤ) (n : ℕ),
      (∀ (j' : ℤ) (n' : ℕ), ((j : ℝ) * dx - x) ^ 2 + ((n : ℝ) * (ratio * dx) - t) ^ 2 ≤
        ((j' : ℝ) * dx - x) ^ 2 + ((n' : ℝ) * (ratio * dx) - t) ^ 2) →
      advance (step dx) n (fun k => q₀ (k * dx)) j =
        advance (step dx) n (fun k => q₀ (k * dx) + φ (k * dx)) j) ∧
    (∀ s y, deriv (fun s' => q₀ (y - a * s') + φ (y - a * s')) s +
      a * deriv (fun y' => q₀ (y' - a * s) + φ (y' - a * s)) y = 0) ∧
    (∀ (dx : ℕ → ℝ) (j : ℕ → ℤ) (n : ℕ → ℕ), (∀ k, 0 < dx k) → Tendsto dx atTop (𝓝 0) →
      (∀ k (j' : ℤ) (n' : ℕ), ((j k : ℝ) * dx k - x) ^ 2 + ((n k : ℝ) * (ratio * dx k) - t) ^ 2 ≤
        ((j' : ℝ) * dx k - x) ^ 2 + ((n' : ℝ) * (ratio * dx k) - t) ^ 2) →
      ¬ (Tendsto (fun k => advance (step (dx k)) (n k) (fun i => q₀ (i * dx k)) (j k)) atTop
            (𝓝 (q₀ (x - a * t))) ∧
          Tendsto (fun k => advance (step (dx k)) (n k)
              (fun i => q₀ (i * dx k) + φ (i * dx k)) (j k)) atTop
            (𝓝 (q₀ (x - a * t) + φ (x - a * t))))) := by
  set w := (r : ℝ) * t / ratio with hw_def
  have hw : 0 ≤ w := by positivity
  set c := x - a * t with hc_def
  refine ⟨?_, fun s y => EarthScience.traveling_profile_solves_advection
    (fun z => ((hq₀.differentiable (by simp)) z).hasDerivAt) a s y, ?_⟩
  · set g := |a| * t - w with hg_def
    have hfoot : w < |c - x| := by
      have := window_lt_foot r hRatio hTime hCFL
      rwa [hc_def, show x - a * t - x = -(a * t) by ring]
    have hg : 0 < g := by
      rw [hg_def]
      have : |c - x| = |a| * t := by
        rw [hc_def, show x - a * t - x = -(a * t) by ring, abs_neg, abs_mul, abs_of_pos hTime]
      linarith
    obtain ⟨φ, hφd, hφc, hφ0⟩ := exists_bump_at c (g / 2) (by positivity)
    refine ⟨φ, c - g / 2, c + g / 2, hφd, fun y hy => hφ0 y ?_, ?_, by rw [hφc]; exact one_ne_zero⟩
    · rw [Real.dist_eq]
      by_contra hlt
      push Not at hlt
      exact hy ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    · rw [Set.disjoint_left]
      rintro y ⟨hy₁, hy₂⟩ ⟨hy₃, hy₄⟩
      have hcx : |c - x| = |a| * t := by
        rw [hc_def, show x - a * t - x = -(a * t) by ring, abs_neg, abs_mul, abs_of_pos hTime]
      have : |c - x| ≤ w + g / 2 := by
        rw [abs_le]; constructor <;> linarith
      linarith
  · intro φ α β hφ support disjoint foot
    -- The foot of the characteristic lies in `[α, β]`, so `[α, β]` keeps a positive distance
    -- `D` from the numerical window.
    have hcI : c ∈ Set.Icc α β := by
      by_contra h
      exact foot (support c h)
    obtain ⟨D, hD, hfar⟩ : ∃ D > 0, ∀ y ∈ Set.Icc α β, w + D ≤ |y - x| := by
      by_cases hleft : β < x - w
      · refine ⟨x - w - β, by linarith, fun y hy => ?_⟩
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.2]
      · by_cases hright : x + w < α
        · refine ⟨α - x - w, by linarith, fun y hy => ?_⟩
          rw [abs_of_nonneg (by linarith [hy.1])]
          linarith [hy.1]
        · exfalso
          push Not at hleft hright
          have hαβ : α ≤ β := hcI.1.trans hcI.2
          have hm₁ : max α (x - w) ∈ Set.Icc α β := ⟨le_max_left _ _, max_le hαβ hleft⟩
          have hm₂ : max α (x - w) ∈ Set.Icc (x - w) (x + w) :=
            ⟨le_max_right _ _, max_le hright (by linarith)⟩
          exact Set.disjoint_left.mp disjoint hm₁ hm₂
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    -- Part 1: the threshold `δ = D / (r + 1)`.
    have part1 : ∀ dx, 0 < dx → dx < D / (r + 1) → ∀ (j : ℤ) (n : ℕ),
        (∀ (j' : ℤ) (n' : ℕ), ((j : ℝ) * dx - x) ^ 2 + ((n : ℝ) * (ratio * dx) - t) ^ 2 ≤
          ((j' : ℝ) * dx - x) ^ 2 + ((n' : ℝ) * (ratio * dx) - t) ^ 2) →
        advance (step dx) n (fun k => q₀ (k * dx)) j =
          advance (step dx) n (fun k => q₀ (k * dx) + φ (k * dx)) j := by
      intro dx hdx hδ j n nearest
      obtain ⟨hj, hn⟩ := half_cell_of_nearest hRatio hdx hTime nearest
      apply advance_eq_of_agree (fun j k : ℤ => j + k) r (fun j => add_zero j) add_assoc
        (step dx) (locality dx)
      intro k hk
      have hφ0 : φ (((j + k : ℤ) : ℝ) * dx) = 0 := by
        apply support
        intro hmem
        have hfar' := hfar _ hmem
        have hkr : |(k : ℝ)| ≤ (r : ℝ) * n := by exact_mod_cast hk
        have hndx : (n : ℝ) * dx ≤ t / ratio + dx / 2 := by
          rw [div_add' _ _ _ hRatio.ne', le_div_iff₀ hRatio]
          nlinarith
        have hsplit : ((j + k : ℤ) : ℝ) * dx - x = (k : ℝ) * dx + ((j : ℝ) * dx - x) := by
          push_cast; ring
        have hbound : |((j + k : ℤ) : ℝ) * dx - x| ≤ w + (r + 1) * dx / 2 := by
          rw [hsplit]
          calc
            _ ≤ |(k : ℝ) * dx| + |(j : ℝ) * dx - x| := abs_add_le _ _
            _ ≤ (r : ℝ) * n * dx + dx / 2 := by
              rw [abs_mul, abs_of_pos hdx]
              exact add_le_add (mul_le_mul_of_nonneg_right hkr hdx.le) hj
            _ ≤ (r : ℝ) * (t / ratio + dx / 2) + dx / 2 := by
              have := mul_le_mul_of_nonneg_left hndx (Nat.cast_nonneg r)
              nlinarith
            _ = w + (r + 1) * dx / 2 := by rw [hw_def]; ring
        have hsmall : (r + 1) * dx / 2 < D := by
          rw [lt_div_iff₀ hr1] at hδ
          nlinarith
        linarith
      simp only [hφ0, add_zero]
    refine ⟨⟨D / (r + 1), by positivity, part1⟩, ?_, ?_⟩
    · exact fun s y => EarthScience.traveling_profile_solves_advection
        (f := fun z => q₀ z + φ z)
        (fun z => (((hq₀.add hφ).differentiable (by simp)) z).hasDerivAt) a s y
    · intro dx j n hdx hlim nearest ⟨h₁, h₂⟩
      have hev : ∀ᶠ k in atTop, dx k < D / (r + 1) :=
        hlim.eventually (gt_mem_nhds (by positivity))
      have heq : (fun k => advance (step (dx k)) (n k) (fun i => q₀ (i * dx k)) (j k)) =ᶠ[atTop]
          fun k => advance (step (dx k)) (n k) (fun i => q₀ (i * dx k) + φ (i * dx k)) (j k) :=
        hev.mono fun k hk => part1 (dx k) (hdx k) hk (j k) (n k) (nearest k)
      have := tendsto_nhds_unique (h₁.congr' heq) h₂
      exact foot (by linarith)

end MathlibExt.Numerical.CFL
