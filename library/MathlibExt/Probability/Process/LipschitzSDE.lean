/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.ItoIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.Floor
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Probability.SDE.LipschitzIntegrands
import MathlibExt.Probability.SDE.SchemeOrder
import MathlibExt.Probability.SDE.TimeIntegrals

/-!
# Strong solutions of SDEs with Lipschitz coefficients

Itô's theorem on stochastic differential equations `dX_t = σ(X_t) dB_t + b(X_t) dt` with
Lipschitz coefficients: strong existence and pathwise uniqueness. The stochastic integral is the
repository's `L²` Itô integral `ProbabilityTheory.itoIntegral`, so the solution class is restricted
to continuous adapted processes with `E ∫_0^t X_s² ds < ∞`. The filtration need not be complete:
the solution is adapted to the given filtration, and every one of its paths is continuous. The
repository already solves one linear SDE explicitly: the Langevin equation of the
Ornstein–Uhlenbeck process (`MathlibExt.Probability.OrnsteinUhlenbeckSDE`).

## Main result

* `MathlibExt.Probability.LipschitzSDEWanted.sde_lipschitz_existsUnique`: strong existence and
  pathwise uniqueness.

## References

* J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in
  Mathematics 274, Springer, 2016, Chapter 8,
  section "The Lipschitz case".
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer,
  1991, Section 5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExt.Probability.LipschitzSDEWanted

/-! ### The flow of a scalar Lipschitz field -/

/-- `φ y z` is the value at time `z` of the solution of `u' = σ u` started from `y`. -/
private structure IsFlow (σ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  zero : ∀ y, φ y 0 = y
  deriv : ∀ y z, HasDerivAt (φ y) (σ (φ y z)) z

private theorem exists_isFlow {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    ∃ φ, IsFlow σ φ := by
  have h := fun y ↦
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ ↦ σ) 0 y K (hσ.continuous.comp continuous_snd) (fun _ ↦ hσ)).exists
  choose φ hφ using h
  exact ⟨φ, fun y ↦ (hφ y).1, fun y ↦ (hφ y).2⟩

namespace IsFlow

variable {σ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}

private theorem neg (h : IsFlow σ φ) : IsFlow (fun y ↦ -σ y) (fun y z ↦ φ y (-z)) where
  zero y := by simpa using h.zero y
  deriv y z := by
    simpa [Function.comp_def] using (h.deriv y (-z)).scomp z (hasDerivAt_neg z)

private theorem comp (hσ : LipschitzWith K σ) (h : IsFlow σ φ) (y z z' : ℝ) :
    φ (φ y z) z' = φ y (z + z') := by
  have hu := ODE_solution_unique_univ (v := fun _ ↦ σ) (s := fun _ ↦ univ) (K := K) (t₀ := 0)
    (f := φ (φ y z)) (g := fun t ↦ φ y (z + t)) (fun _ ↦ hσ.lipschitzOnWith)
    (fun t ↦ ⟨h.deriv _ t, mem_univ _⟩)
    (fun t ↦ ⟨by simpa using (h.deriv y (z + t)).comp_const_add z t, mem_univ _⟩)
    (by simp [h.zero])
  exact congrFun hu z'

private theorem continuous_right (h : IsFlow σ φ) (y : ℝ) : Continuous (φ y) :=
  continuous_iff_continuousAt.2 fun z ↦ (h.deriv y z).continuousAt

private theorem abs_sub_le_aux (hσ : LipschitzWith K σ) (h : IsFlow σ φ) (y y' : ℝ) {z : ℝ}
    (hz : 0 ≤ z) : |φ y z - φ y' z| ≤ |y - y'| * Real.exp (K * z) := by
  have := dist_le_of_trajectories_ODE (v := fun _ ↦ σ) (f := φ y) (g := φ y') (a := 0) (b := z)
    (δ := |y - y'|) (fun _ ↦ hσ) (h.continuous_right y).continuousOn
    (fun t _ ↦ (h.deriv y t).hasDerivWithinAt) (h.continuous_right y').continuousOn
    (fun t _ ↦ (h.deriv y' t).hasDerivWithinAt) (by simp [h.zero, Real.dist_eq]) z ⟨hz, le_rfl⟩
  simpa [Real.dist_eq] using this

/-- Two trajectories separate at most exponentially. -/
private theorem abs_sub_le (hσ : LipschitzWith K σ) (h : IsFlow σ φ) (y y' z : ℝ) :
    |φ y z - φ y' z| ≤ |y - y'| * Real.exp (K * |z|) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact abs_sub_le_aux hσ h y y' hz
  · have := abs_sub_le_aux (K := K) (LipschitzWith.neg hσ) h.neg y y' (neg_nonneg.2 hz)
    rwa [neg_neg, ← abs_of_nonpos hz] at this

/-- The speed of a trajectory grows at most exponentially. -/
private theorem abs_apply_le (hσ : LipschitzWith K σ) (h : IsFlow σ φ) (y z : ℝ) :
    |σ (φ y z)| ≤ |σ y| * Real.exp (K * |z|) := by
  have h1 := (h.deriv y z).tendsto_slope_zero.abs
  have h2 := (h.deriv y 0).tendsto_slope_zero.abs.mul_const (Real.exp (K * |z|))
  rw [h.zero] at h2
  refine le_of_tendsto_of_tendsto' h1 h2 fun t ↦ ?_
  rw [zero_add, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, mul_assoc, add_comm z, ← h.comp hσ]
  gcongr
  exact h.abs_sub_le hσ (φ y t) y z

/-- The displacement of a trajectory is linear in time, up to an exponential factor. -/
private theorem abs_sub_self_le (hσ : LipschitzWith K σ) (h : IsFlow σ φ) (y z : ℝ) :
    |φ y z - y| ≤ |σ y| * |z| * Real.exp (K * |z|) := by
  have := (convex_uIcc 0 z).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ y)
    (C := |σ y| * Real.exp (K * |z|)) (fun u _ ↦ (h.deriv y u).hasDerivWithinAt)
    (fun u hu ↦ (h.abs_apply_le hσ y u).trans (by
      have hu' : |u| ≤ |z| := by simpa using abs_sub_left_of_mem_uIcc hu
      gcongr)) left_mem_uIcc right_mem_uIcc
  rwa [h.zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm] at this

/-- The first-order expansion of the flow in time, with a quadratic remainder. -/
private theorem abs_sub_sub_le (hσ : LipschitzWith K σ) (h : IsFlow σ φ) (y z : ℝ) :
    |φ y z - y - σ y * z| ≤ K * |σ y| * (z ^ 2 * Real.exp (K * |z|)) := by
  have hd : ∀ u ∈ uIcc 0 z, HasDerivWithinAt (fun u ↦ φ y u - σ y * u) (σ (φ y u) - σ y)
      (uIcc 0 z) u := fun u _ ↦ by
    simpa using ((h.deriv y u).fun_sub ((hasDerivAt_id u).const_mul (σ y))).hasDerivWithinAt
  have hb : ∀ u ∈ uIcc 0 z, ‖σ (φ y u) - σ y‖ ≤ K * (|σ y| * |z| * Real.exp (K * |z|)) := by
    intro u hu
    have hu' : |u| ≤ |z| := by simpa using abs_sub_left_of_mem_uIcc hu
    refine (hσ.dist_le_mul (φ y u) y).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    refine (h.abs_sub_self_le hσ y u).trans ?_
    gcongr
  have := (convex_uIcc 0 z).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb left_mem_uIcc
    right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h.zero, sub_zero] at this
  calc |φ y z - y - σ y * z| = |φ y z - σ y * z - (y - σ y * 0)| := by congr 1; ring
    _ ≤ K * (|σ y| * |z| * Real.exp (K * |z|)) * |z| := this
    _ = K * |σ y| * (z ^ 2 * Real.exp (K * |z|)) := by rw [← sq_abs z]; ring

private theorem measurable_uncurry (hσ : LipschitzWith K σ) (h : IsFlow σ φ) :
    Measurable (Function.uncurry φ) := by
  have hc : ∀ z, Continuous fun y ↦ φ y z := fun z ↦ by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp (K * |z|), (Real.exp_pos _).le⟩)
      fun y y' ↦ ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, mul_comm]
    exact abs_sub_le hσ h y y' z
  exact (measurable_uncurry_of_continuous_of_measurable (u := fun z y ↦ φ y z)
    (fun y ↦ h.continuous_right y) fun z ↦ (hc z).measurable).comp measurable_swap

end IsFlow

/-! ### Pathwise bounds for the one-step scheme -/

/-- A Lipschitz function has linear growth. -/
private theorem abs_le_growth {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (y : ℝ) :
    |f y| ≤ (K + |f 0|) * (1 + |y|) := by
  have h1 := hf.dist_le_mul y 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
  have h2 : |f y| ≤ |f y - f 0| + |f 0| := by simpa using abs_add_le (f y - f 0) (f 0)
  have h3 : 0 ≤ (K : ℝ) := K.2
  nlinarith [abs_nonneg y, abs_nonneg (f 0), mul_nonneg (abs_nonneg (f 0)) (abs_nonneg y)]

/-- A common quadratic growth bound for the squares of two Lipschitz functions. -/
private theorem exists_growth {σ b : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (hb : LipschitzWith K b) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ y, σ y ^ 2 ≤ L * (1 + y ^ 2)) ∧ ∀ y, b y ^ 2 ≤ L * (1 + y ^ 2) := by
  have key : ∀ {f : ℝ → ℝ}, LipschitzWith K f → ∀ y,
      f y ^ 2 ≤ 2 * (K + |f 0|) ^ 2 * (1 + y ^ 2) := by
    intro f hf y
    calc f y ^ 2 ≤ ((K + |f 0|) * (1 + |y|)) ^ 2 := by
          rw [← sq_abs (f y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_growth hf y) 2
      _ ≤ _ := by
          rw [mul_pow, mul_comm 2, mul_assoc]
          gcongr
          nlinarith [sq_nonneg (1 - |y|), sq_abs y]
  refine ⟨2 * (K + |σ 0|) ^ 2 + 2 * (K + |b 0|) ^ 2, by positivity, fun y ↦ (key hσ y).trans ?_,
    fun y ↦ (key hb y).trans ?_⟩ <;>
  · gcongr
    simp [sq_nonneg]

/-- Bounds for the scheme `u (k + 1) = φ (u k) (w (k + 1) - w k) + A (u k)` that depend on the
driving values `w k` only through a bound `R` for them and on the step `s` only through the
time horizon `T`. -/
private theorem exists_chain_bound {σ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (h : IsFlow σ φ) {a : ℝ} (ha : 0 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    (T x : ℝ) :
    ∃ C : ℝ, ∀ (s : ℝ) (A : ℝ → ℝ) (w u : ℕ → ℝ) (N : ℕ), 0 ≤ s → N * s ≤ T →
      (∀ y, |A y| ≤ a * (1 + |y|) * s) → (∀ k ≤ N, |w k| ≤ R) → u 0 = x →
      (∀ k < N, u (k + 1) = φ (u k) (w (k + 1) - w k) + A (u k)) →
      (∀ k ≤ N, |u k| ≤ C) ∧
        ∀ j k, j ≤ k → k ≤ N → |u k - u j| ≤ C * ((k * s - j * s) + |w k - w j|) := by
  -- the flow over times bounded by `2 * R`
  obtain ⟨D, hD1, hDexp, hDsub, hDabs⟩ : ∃ D : ℝ, 1 ≤ D ∧
      (∀ z, |z| ≤ 2 * R → Real.exp (K * |z|) ≤ D) ∧
      (∀ y z, |z| ≤ 2 * R → |φ y z - y| ≤ D * (1 + |y|) * |z|) ∧
      ∀ y z, |z| ≤ 2 * R → 1 + |φ y z| ≤ D * (1 + |y|) := by
    set L := K + |σ 0|
    set E := Real.exp (K * (2 * R))
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    have hexp : ∀ z, |z| ≤ 2 * R → Real.exp (K * |z|) ≤ E := fun z hz ↦
      Real.exp_le_exp.2 (by gcongr)
    have hsub : ∀ y z, |z| ≤ 2 * R → |φ y z - y| ≤ L * E * (1 + |y|) * |z| := fun y z hz ↦
      calc |φ y z - y| ≤ |σ y| * |z| * Real.exp (K * |z|) := h.abs_sub_self_le hσ y z
        _ ≤ L * (1 + |y|) * |z| * E := by
            gcongr
            exacts [abs_le_growth hσ y, hexp z hz]
        _ = _ := by ring
    have h1 : 0 ≤ L * (1 + 2 * R) := by positivity
    refine ⟨(1 + L * (1 + 2 * R)) * E, one_le_mul_of_one_le_of_one_le (by linarith) hE,
      fun z hz ↦ (hexp z hz).trans (le_mul_of_one_le_left (by positivity) (by linarith)),
      fun y z hz ↦ (hsub y z hz).trans ?_, fun y z hz ↦ ?_⟩
    · gcongr
      nlinarith [mul_nonneg (by positivity : 0 ≤ L) hR]
    · have h2 : |φ y z| ≤ |φ y z - y| + |y| := by simpa using abs_add_le (φ y z - y) y
      have h3 : L * E * (1 + |y|) * |z| ≤ L * E * (1 + |y|) * (2 * R) := by gcongr
      have h4 : 1 + |y| ≤ E * (1 + |y|) := le_mul_of_one_le_left (by positivity) hE
      have h5 : 0 ≤ L * E * (1 + |y|) := by positivity
      linarith [hsub y z hz]
  set G := D * a * D
  set H := D * (1 + |x|) * Real.exp (G * T)
  refine ⟨D * (G * H) + D * (D * H), fun s A w u N hs hNT hA hw hu0 hu ↦ ?_⟩
  have hwn : ∀ k ≤ N, |-w k| ≤ 2 * R := fun k hk ↦ by linarith [abs_neg (w k), hw k hk]
  have hw' : ∀ k ≤ N, |w k| ≤ 2 * R := fun k hk ↦ by linarith [hw k hk]
  set y : ℕ → ℝ := fun k ↦ φ (u k) (-w k) with hy
  have huy : ∀ k, φ (y k) (w k) = u k := fun k ↦ by rw [hy, h.comp hσ, neg_add_cancel, h.zero]
  have hyw : ∀ j v, φ (y j) v = φ (u j) (v - w j) := fun j v ↦ by
    rw [hy, h.comp hσ, neg_add_eq_sub]
  have huD : ∀ k ≤ N, 1 + |u k| ≤ D * (1 + |y k|) := fun k hk ↦ by
    simpa only [huy] using hDabs (y k) (w k) (hw' k hk)
  have hstep : ∀ k < N, |y (k + 1) - y k| ≤ G * (1 + |y k|) * s := by
    intro k hk
    have h1 : y k = φ (φ (u k) (w (k + 1) - w k)) (-w (k + 1)) := by
      rw [h.comp hσ]
      exact congrArg (φ (u k)) (by ring)
    calc |y (k + 1) - y k| ≤ |A (u k)| * Real.exp (K * |-w (k + 1)|) := by
          rw [h1]
          refine (h.abs_sub_le hσ _ _ _).trans_eq ?_
          rw [hu k hk, add_sub_cancel_left]
      _ ≤ a * (D * (1 + |y k|)) * s * D := by
          gcongr
          exacts [(hA _).trans (by gcongr; exact huD k hk.le), hDexp _ (hwn _ hk)]
      _ = G * (1 + |y k|) * s := by ring
  have hyH : ∀ k ≤ N, 1 + |y k| ≤ D * (1 + |x|) * Real.exp (G * (k * s)) := by
    intro k
    induction k with
    | zero => intro _; simpa [hy, hu0] using hDabs (u 0) (-w 0) (hwn 0 (Nat.zero_le _))
    | succ k ih =>
      intro hk
      have h1 : |y (k + 1)| ≤ |y (k + 1) - y k| + |y k| := by
        simpa using abs_add_le (y (k + 1) - y k) (y k)
      calc 1 + |y (k + 1)| ≤ (1 + |y k|) * (G * s + 1) := by linarith [hstep k hk]
        _ ≤ D * (1 + |x|) * Real.exp (G * (k * s)) * Real.exp (G * s) := by
            gcongr
            exacts [ih (Nat.le_of_succ_le hk), Real.add_one_le_exp _]
        _ = D * (1 + |x|) * Real.exp (G * ((k + 1 : ℕ) * s)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring
  replace hyH : ∀ k ≤ N, 1 + |y k| ≤ H := fun k hk ↦ (hyH k hk).trans (by
    have : (k : ℝ) * s ≤ T := le_trans (by gcongr) hNT
    simp only [H]
    gcongr)
  have hydiff : ∀ j k, j ≤ k → k ≤ N → |y k - y j| ≤ G * H * (k * s - j * s) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; simp
    | succ k hjk ih =>
      intro hk
      have h1 : G * (1 + |y k|) * s ≤ G * H * s := by
        gcongr
        exact hyH k (Nat.le_of_succ_le hk)
      push_cast
      linarith [hstep k hk, ih (Nat.le_of_succ_le hk), abs_sub_le (y (k + 1)) (y k) (y j)]
  have huH : ∀ k ≤ N, 1 + |u k| ≤ D * H := fun k hk ↦
    (huD k hk).trans (by gcongr; exact hyH k hk)
  refine ⟨fun k hk ↦ ?_, fun j k hjk hk ↦ ?_⟩
  · have h1 : D * H ≤ D * (D * H) := le_mul_of_one_le_left (by positivity) hD1
    have h2 : 0 ≤ D * (G * H) := by positivity
    linarith [huH k hk]
  · have hj : j ≤ N := hjk.trans hk
    have hwd : |w k - w j| ≤ 2 * R := by linarith [abs_sub (w k) (w j), hw k hk, hw j hj]
    have hδ : 0 ≤ (k : ℝ) * s - j * s := sub_nonneg.2 (by gcongr)
    calc |u k - u j| ≤ |φ (y k) (w k) - φ (y j) (w k)| + |φ (u j) (w k - w j) - u j| := by
          rw [← hyw, huy]
          exact abs_sub_le _ _ _
      _ ≤ G * H * (k * s - j * s) * D + D * (D * H) * |w k - w j| := by
          refine add_le_add ((h.abs_sub_le hσ _ _ _).trans ?_) ((hDsub _ _ hwd).trans ?_)
          · gcongr
            exacts [hydiff j k hjk hk, hDexp _ (hw' k hk)]
          · gcongr
            exact huH j hj
      _ ≤ _ := by
          have h1 : 0 ≤ D * (G * H) * |w k - w j| := by positivity
          have h2 : 0 ≤ D * (D * H) * (k * s - j * s) := by positivity
          linarith

/-! ### Gaussian averages of the flow -/

/-- Moments with an exponential weight of a centred Gaussian law of variance at most `1`. -/
private theorem gaussian_moment_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) {s : ℝ≥0} (hs : 0 < s)
    (hs1 : s ≤ 1) :
    Integrable (fun z ↦ z ^ (2 * m) * Real.exp (a * |z|)) (gaussianReal 0 s) ∧
      ∫ z, z ^ (2 * m) * Real.exp (a * |z|) ∂(gaussianReal 0 s) ≤
        2 * (2 * m).factorial * Real.exp ((a + 1) ^ 2 / 2) * (s : ℝ) ^ m := by
  set r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 (by exact_mod_cast hs1)
  have hr2 : r ^ 2 = s := Real.sq_sqrt s.coe_nonneg
  set c := a + 1 / r with hc
  have hexp : ∀ d, ∫ z, Real.exp (d * z) ∂(gaussianReal 0 s) = Real.exp (s * d ^ 2 / 2) :=
    fun d ↦ by simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := s)) d
  have hi := fun d ↦ integrable_exp_mul_gaussianReal (μ := 0) (v := s) d
  have hdom : Integrable (fun z ↦ (2 * m).factorial * (s : ℝ) ^ m *
      (Real.exp (c * z) + Real.exp (-c * z))) (gaussianReal 0 s) :=
    ((hi c).add (hi (-c))).const_mul _
  have hle : ∀ z : ℝ, z ^ (2 * m) * Real.exp (a * |z|) ≤
      (2 * m).factorial * (s : ℝ) ^ m * (Real.exp (c * z) + Real.exp (-c * z)) := by
    intro z
    have h1 : z ^ (2 * m) ≤ (2 * m).factorial * (s : ℝ) ^ m * Real.exp (|z| / r) := by
      have := Real.pow_div_factorial_le_exp (|z| / r) (by positivity) (2 * m)
      rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity), pow_mul, sq_abs,
        ← pow_mul, pow_mul r, hr2] at this
      linarith
    have h2 : Real.exp (c * |z|) ≤ Real.exp (c * z) + Real.exp (-c * z) := by
      rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.exp_pos (-c * z)]
      · rw [mul_neg, ← neg_mul]
        linarith [Real.exp_pos (c * z)]
    calc _ ≤ (2 * m).factorial * (s : ℝ) ^ m * Real.exp (|z| / r) * Real.exp (a * |z|) := by gcongr
      _ = (2 * m).factorial * (s : ℝ) ^ m * Real.exp (c * |z|) := by
          rw [mul_assoc, ← Real.exp_add, hc]
          congr 2
          ring
      _ ≤ _ := by gcongr
  have hint : Integrable (fun z ↦ z ^ (2 * m) * Real.exp (a * |z|)) (gaussianReal 0 s) :=
    hdom.mono' (by fun_prop) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le)]
      exact hle z)
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  have hsc : (s : ℝ) * c ^ 2 ≤ (a + 1) ^ 2 := by
    rw [← hr2, ← mul_pow, show r * c = a * r + 1 by rw [hc]; field_simp]
    have : a * r ≤ a * 1 := by gcongr
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [integral_const_mul, integral_add (hi c) (hi (-c)), hexp, hexp, neg_sq]
  calc _ ≤ (2 * m).factorial * (s : ℝ) ^ m *
        (Real.exp ((a + 1) ^ 2 / 2) + Real.exp ((a + 1) ^ 2 / 2)) := by gcongr
    _ = _ := by ring

/-- The mean of `φ y` under the centred Gaussian law of variance `s`. -/
private noncomputable def avg (φ : ℝ → ℝ → ℝ) (s : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ z, φ y z ∂(gaussianReal 0 s)

private theorem measurable_avg {σ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (h : IsFlow σ φ) (s : ℝ≥0) : Measurable (avg φ s) :=
  ((h.measurable_uncurry hσ).stronglyMeasurable.integral_prod_right (ν := gaussianReal 0 s)
    (f := φ)).measurable

/-- Over a centred Gaussian time of variance `s`, the flow moves the mean by `O(s)`, and its
centred increments, with and without their linear part, have second moments `O(s)` and
`O(s ^ 2)`. -/
private theorem exists_increment_bound {σ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (h : IsFlow σ φ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℝ≥0, 0 < s → s ≤ 1 → ∀ y,
      MemLp (φ y) 2 (gaussianReal 0 s) ∧ |avg φ s y - y| ≤ c * |σ y| * s ∧
      ∫ z, (φ y z - avg φ s y) ^ 2 ∂(gaussianReal 0 s) ≤ c * s * σ y ^ 2 ∧
      ∫ z, (φ y z - avg φ s y - σ y * z) ^ 2 ∂(gaussianReal 0 s) ≤
        c * (s : ℝ) ^ 2 * σ y ^ 2 := by
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  set c₁ : ℝ := 2 * (2 * 1).factorial * Real.exp ((2 * K + 1) ^ 2 / 2)
  set c₂ : ℝ := 2 * (2 * 2).factorial * Real.exp ((2 * K + 1) ^ 2 / 2)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  refine ⟨K * c₁ + c₁ + K ^ 2 * c₂, by positivity, fun s hs hs1 y ↦ ?_⟩
  obtain ⟨hi₁, hI₁⟩ := gaussian_moment_le (a := 2 * K) (by positivity) 1 hs hs1
  obtain ⟨hi₂, hI₂⟩ := gaussian_moment_le (a := 2 * K) (by positivity) 2 hs hs1
  set γ := gaussianReal 0 s with hγ
  have hφ := h.continuous_right y
  -- centring does not increase the second moment
  have key : ∀ {f p : ℝ → ℝ} {a : ℝ}, Continuous f → Integrable p γ →
      (∀ z, f z ^ 2 ≤ a * p z) →
      MemLp f 2 γ ∧ ∫ z, (f z - ∫ w, f w ∂γ) ^ 2 ∂γ ≤ a * ∫ z, p z ∂γ := by
    intro f p a hf hp hfp
    have h1 : Integrable (fun z ↦ f z ^ 2) γ := (hp.const_mul a).mono'
      (hf.pow 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ by simpa using hfp z)
    refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h1, ?_⟩
    rw [← variance_eq_integral hf.aemeasurable, ← integral_const_mul]
    exact (variance_le_expectation_sq hf.aestronglyMeasurable).trans
      (integral_mono h1 (hp.const_mul a) hfp)
  have hexp : ∀ z : ℝ, Real.exp (2 * K * |z|) = Real.exp (K * |z|) ^ 2 := fun z ↦ by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hsub : ∀ z, |φ y z - y - σ y * z| ≤ K * |σ y| * (z ^ 2 * Real.exp (K * |z|)) :=
    h.abs_sub_sub_le hσ y
  obtain ⟨hD, hDV⟩ := key (f := fun z ↦ φ y z - y) (a := σ y ^ 2) (by fun_prop) hi₁ fun z ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h.abs_sub_self_le hσ y z) 2
    rw [sq_abs] at h1
    refine h1.trans_eq ?_
    rw [hexp, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  obtain ⟨hR, hRV⟩ := key (f := fun z ↦ φ y z - y - σ y * z) (a := K ^ 2 * σ y ^ 2)
    (by fun_prop) hi₂ fun z ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hsub z) 2
    rw [sq_abs] at h1
    refine h1.trans_eq ?_
    rw [hexp, mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  have hφL : MemLp (φ y) 2 γ := by simpa [Pi.add_def] using hD.add (memLp_const y)
  have hz : Integrable (fun z ↦ σ y * z) γ :=
    ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two).const_mul _
  have hmD : ∫ z, (φ y z - y) ∂γ = avg φ s y - y := by
    rw [integral_sub (hφL.integrable one_le_two) (integrable_const y)]
    simp [avg, hγ]
  have hmR : ∫ z, (φ y z - y - σ y * z) ∂γ = avg φ s y - y := by
    rw [integral_sub (hD.integrable one_le_two) hz, hmD, integral_const_mul,
      integral_id_gaussianReal, mul_zero, sub_zero]
  rw [hmD] at hDV
  rw [hmR] at hRV
  have hs0 := s.coe_nonneg
  refine ⟨hφL, ?_, ?_, ?_⟩
  · have h1 : ∀ z, |φ y z - y - σ y * z| ≤
        K * |σ y| * (z ^ (2 * 1) * Real.exp (2 * K * |z|)) := fun z ↦ (hsub z).trans (by
      gcongr
      linarith)
    calc |avg φ s y - y| ≤ ∫ z, |φ y z - y - σ y * z| ∂γ := by
          rw [← hmR]
          exact abs_integral_le_integral_abs
      _ ≤ K * |σ y| * (c₁ * (s : ℝ) ^ 1) := by
          refine (integral_mono (hR.integrable one_le_two).abs (hi₁.const_mul _) h1).trans ?_
          rw [integral_const_mul]
          gcongr
      _ = K * c₁ * |σ y| * s := by ring
      _ ≤ _ := by
          gcongr
          nlinarith [mul_nonneg (sq_nonneg (K : ℝ)) hc₂]
  · calc _ = ∫ z, (φ y z - y - (avg φ s y - y)) ^ 2 ∂γ := by simp only [sub_sub_sub_cancel_right]
      _ ≤ σ y ^ 2 * (c₁ * (s : ℝ) ^ 1) := hDV.trans (by gcongr)
      _ = c₁ * s * σ y ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          nlinarith [mul_nonneg hK hc₁, mul_nonneg (sq_nonneg (K : ℝ)) hc₂]
  · calc _ = ∫ z, (φ y z - y - σ y * z - (avg φ s y - y)) ^ 2 ∂γ := by
          congr 1 with z
          ring
      _ ≤ K ^ 2 * σ y ^ 2 * (c₂ * (s : ℝ) ^ 2) := hRV.trans (by gcongr)
      _ = K ^ 2 * c₂ * (s : ℝ) ^ 2 * σ y ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          nlinarith [mul_nonneg hK hc₁]

/-! ### Second moments along the scheme -/

section Scheme

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {σ b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}

/-- For `U` and `V` known at time `t`, an independent `Z` and functions `g y` centred under the
law of `Z`, the second moment of `U + g V Z` is at most that of `U` plus the mean of the
variances of `g y` at `y = V`. -/
private theorem lintegral_add_centred_le {t : ℝ≥0} {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : HasLaw Z γ P)
    (hind : Indep (MeasurableSpace.comap Z inferInstance) (F t) P) {U V : Ω → ℝ}
    (hU : Measurable[F t] U) (hV : Measurable[F t] V) {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg2 : ∀ y, MemLp (g y) 2 γ)
    (hg0 : ∀ y, ∫ z, g y z ∂γ = 0) {v : ℝ → ℝ} (hv : Measurable v)
    (hgv : ∀ y, ∫ z, g y z ^ 2 ∂γ ≤ v y) {β : ℝ} (hβ : 0 ≤ β) :
    ∫⁻ ω, ENNReal.ofReal (β + (U ω + g (V ω) (Z ω)) ^ 2) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (β + (U ω ^ 2 + v (V ω))) ∂P := by
  have hUV : Measurable fun ω ↦ (U ω, V ω) :=
    (hU.mono (F.le t) le_rfl).prodMk (hV.mono (F.le t) le_rfl)
  have hI : IndepFun (fun ω ↦ (U ω, V ω)) Z P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind.symm (hU.prodMk hV).comap_le
  have hlaw : P.map (fun ω ↦ ((U ω, V ω), Z ω)) = (P.map fun ω ↦ (U ω, V ω)).prod γ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hUV.aemeasurable hZm.aemeasurable).1 hI, hZ.map_eq]
  have hG : Measurable fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (β + (p.1.1 + g p.1.2 p.2) ^ 2) :=
    (((measurable_fst.comp measurable_fst).add (hg.comp ((measurable_snd.comp
      measurable_fst).prodMk measurable_snd))).pow_const 2).const_add β |>.ennreal_ofReal
  have hH : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (β + (p.1 ^ 2 + v p.2)) := by fun_prop
  calc _ = ∫⁻ p, ENNReal.ofReal (β + (p.1.1 + g p.1.2 p.2) ^ 2)
          ∂(P.map fun ω ↦ ((U ω, V ω), Z ω)) := (lintegral_map hG (hUV.prodMk hZm)).symm
    _ = ∫⁻ p, ∫⁻ z, ENNReal.ofReal (β + (p.1 + g p.2 z) ^ 2) ∂γ ∂(P.map fun ω ↦ (U ω, V ω)) := by
        rw [hlaw, lintegral_prod _ hG.aemeasurable]
    _ ≤ ∫⁻ p, ENNReal.ofReal (β + (p.1 ^ 2 + v p.2)) ∂(P.map fun ω ↦ (U ω, V ω)) := by
        refine lintegral_mono fun p ↦ ?_
        have h1 : Integrable (g p.2) γ := (hg2 p.2).integrable one_le_two
        have h2 : Integrable (fun z ↦ g p.2 z ^ 2) γ := (hg2 p.2).integrable_sq
        have h3 : ∀ z, β + (p.1 + g p.2 z) ^ 2 = β + p.1 ^ 2 + (2 * p.1 * g p.2 z + g p.2 z ^ 2) :=
          fun z ↦ by ring
        have h4 : Integrable (fun z ↦ 2 * p.1 * g p.2 z + g p.2 z ^ 2) γ := (h1.const_mul _).add h2
        rw [← ofReal_integral_eq_lintegral_ofReal
          (by simp_rw [h3]; exact (integrable_const _).add h4)
          (Eventually.of_forall fun z ↦ by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp_rw [h3]
        rw [integral_add (integrable_const _) h4, integral_add (h1.const_mul _) h2,
          integral_const_mul, hg0]
        simpa [add_assoc] using hgv p.2
    _ = _ := lintegral_map hH hUV

/-- The part of one step of the scheme that does not depend on the driving increment. -/
private noncomputable def corr (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (s : ℝ≥0) (y : ℝ) : ℝ :=
  y - avg φ s y + b y * s

/-- The scheme with time step `s`: follow the flow `φ` for the increment of `B`, then add the
centring and the drift. -/
private noncomputable def chain (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (x : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) : ℕ → Ω → ℝ
  | 0, _ => x
  | k + 1, ω => φ (chain φ b x B s k ω) (B ((k + 1 : ℕ) * s) ω - B ((k : ℕ) * s) ω) +
      corr φ b s (chain φ b x B s k ω)

/-- The difference between the scheme and its Euler sums. -/
private noncomputable def remainder (σ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (x : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  chain φ b x B s k ω - x - ∑ j ∈ Finset.range k,
    (σ (chain φ b x B s j ω) * (B ((j + 1 : ℕ) * s) ω - B ((j : ℕ) * s) ω) +
      b (chain φ b x B s j ω) * s)

private theorem measurable_chain (hBF : Adapted F B) (hσ : LipschitzWith K σ)
    (hb : LipschitzWith K b) (h : IsFlow σ φ) (x : ℝ) (s : ℝ≥0) (k : ℕ) :
    Measurable[F ((k : ℕ) * s)] (chain φ b x B s k) := by
  have hcorr : Measurable (corr φ b s) :=
    (measurable_id.sub (measurable_avg hσ h s)).add (hb.continuous.measurable.mul_const _)
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hle : ((k : ℕ) : ℝ≥0) * s ≤ ((k + 1 : ℕ) : ℝ≥0) * s := by gcongr; simp
    have h1 := ih.mono (F.mono hle) le_rfl
    exact ((h.measurable_uncurry hσ).comp (h1.prodMk ((hBF _).sub
      ((hBF _).mono (F.mono hle) le_rfl)))).add (hcorr.comp h1)

private theorem measurable_remainder (hBF : Adapted F B) (hσ : LipschitzWith K σ)
    (hb : LipschitzWith K b) (h : IsFlow σ φ) (x : ℝ) (s : ℝ≥0) (k : ℕ) :
    Measurable[F ((k : ℕ) * s)] (remainder σ φ b x B s k) := by
  have hle : ∀ j ≤ k, ((j : ℕ) : ℝ≥0) * s ≤ ((k : ℕ) : ℝ≥0) * s := fun j hj ↦ by gcongr
  refine ((measurable_chain hBF hσ hb h x s k).sub_const x).sub
    (Finset.measurable_fun_sum _ fun j hj ↦ ?_)
  have hj' : j + 1 ≤ k := Finset.mem_range.1 hj
  have h1 := (measurable_chain hBF hσ hb h x s j).mono (F.mono (hle j (by omega))) le_rfl
  exact ((hσ.continuous.measurable.comp h1).mul (((hBF _).mono (F.mono (hle _ hj')) le_rfl).sub
    ((hBF _).mono (F.mono (hle j (by omega))) le_rfl))).add
      ((hb.continuous.measurable.comp h1).mul_const _)

omit [IsProbabilityMeasure P] in
private theorem hasLaw_increment (hB : IsPreBrownianReal B P) (s : ℝ≥0) (k : ℕ) :
    HasLaw (fun ω ↦ B ((k + 1 : ℕ) * s) ω - B ((k : ℕ) * s) ω) (gaussianReal 0 s) P := by
  convert hB.hasLaw_sub (((k + 1 : ℕ) : ℝ≥0) * s) (((k : ℕ) : ℝ≥0) * s) using 2
  refine NNReal.eq ?_
  change (s : ℝ) = |((((k + 1 : ℕ) : ℝ≥0) * s : ℝ≥0) : ℝ) - ((((k : ℕ) : ℝ≥0) * s : ℝ≥0) : ℝ)|
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast, ← sub_mul,
    Nat.cast_succ, add_sub_cancel_left, one_mul, abs_of_nonneg s.coe_nonneg]

/-- Second-moment bounds for the scheme and its remainder up to the time `T`, uniform in the
time step. -/
private theorem exists_chain_moments (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hσ : LipschitzWith K σ) (hb : LipschitzWith K b) (h : IsFlow σ φ) (x : ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, 0 < s → s ≤ 1 → ∀ k : ℕ, (k : ℝ) * s ≤ T →
      ∫⁻ ω, ENNReal.ofReal (1 + chain φ b x B s k ω ^ 2) ∂P ≤ ENNReal.ofReal C ∧
      ∫⁻ ω, ENNReal.ofReal (remainder σ φ b x B s k ω ^ 2) ∂P ≤ ENNReal.ofReal (C * s) := by
  obtain ⟨c, hc, hinc⟩ := exists_increment_bound hσ h
  obtain ⟨L, hL, hσL, hbL⟩ := exists_growth hσ hb
  set c' : ℝ := 1 + 2 * L + c * L with hc'
  set C₀ : ℝ := (1 + x ^ 2) * Real.exp (c' * T) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨C₀ + c * L * C₀ * T, by positivity, fun s hs hs1 k hk ↦ ?_⟩
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hφm := h.measurable_uncurry hσ
  have havgm := measurable_avg hσ h s
  have hσm := hσ.continuous.measurable
  have hbm := hb.continuous.measurable
  have hBm : ∀ u, Measurable (B u) := fun u ↦ (hBF u).mono (F.le u) le_rfl
  have hXm := measurable_chain hBF hσ hb h x s
  have hXm' := fun k ↦ (hXm k).mono (F.le _) le_rfl
  have hle : ∀ k : ℕ, ((k : ℕ) : ℝ≥0) * s ≤ ((k + 1 : ℕ) : ℝ≥0) * s := fun k ↦ by gcongr; simp
  have hcen : ∀ y, ∫ z, (φ y z - avg φ s y) ∂(gaussianReal 0 s) = 0 := fun y ↦ by
    rw [integral_sub ((hinc s hs hs1 y).1.integrable one_le_two) (integrable_const _)]
    simp [avg]
  have hid : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 s) := memLp_id_gaussianReal' 2 (by simp)
  have hφ2 : ∀ y, MemLp (fun z ↦ φ y z - avg φ s y) 2 (gaussianReal 0 s) := fun y ↦
    (hinc s hs hs1 y).1.sub (memLp_const _)
  -- the scheme
  have hX : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (1 + chain φ b x B s k ω ^ 2) ∂P ≤
      ENNReal.ofReal ((1 + x ^ 2) * Real.exp (c' * (k * s))) := by
    intro k
    induction k with
    | zero => simp [chain]
    | succ k ih =>
      have hfun : ∀ ω, chain φ b x B s (k + 1) ω =
          (chain φ b x B s k ω + b (chain φ b x B s k ω) * s) +
            (φ (chain φ b x B s k ω) (B ((k + 1 : ℕ) * s) ω - B ((k : ℕ) * s) ω) -
              avg φ s (chain φ b x B s k ω)) := fun ω ↦ by
        simp only [chain, corr]
        ring
      have hpt : ∀ y : ℝ, 1 + ((y + b y * s) ^ 2 + c * s * σ y ^ 2) ≤
          Real.exp (c' * s) * (1 + y ^ 2) := by
        intro y
        have h1 : (y + b y * s) ^ 2 ≤ y ^ 2 + s * (y ^ 2 + 2 * b y ^ 2) := by
          have h2 : (s : ℝ) * (2 * y * b y) ≤ s * (y ^ 2 + b y ^ 2) := by
            gcongr
            nlinarith [sq_nonneg (y - b y)]
          have h3 : (s : ℝ) * (s * b y ^ 2) ≤ s * (1 * b y ^ 2) := by gcongr
          nlinarith
        have h4 : (s : ℝ) * (y ^ 2 + 2 * b y ^ 2) ≤ s * (y ^ 2 + 2 * (L * (1 + y ^ 2))) := by
          gcongr
          exact hbL y
        have h5 : c * s * σ y ^ 2 ≤ c * s * (L * (1 + y ^ 2)) := by
          gcongr
          exact hσL y
        have h6 : (c' * s + 1) * (1 + y ^ 2) ≤ Real.exp (c' * s) * (1 + y ^ 2) := by
          gcongr
          exact Real.add_one_le_exp _
        refine le_trans ?_ h6
        rw [hc']
        nlinarith
      calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 + ((chain φ b x B s k ω + b (chain φ b x B s k ω) * s) ^ 2 +
            c * s * σ (chain φ b x B s k ω) ^ 2)) ∂P := by
            simp_rw [hfun]
            exact lintegral_add_centred_le ((hBm _).sub (hBm _)) (hasLaw_increment hB s k)
              (hInd _ _ (hle k)) ((hXm k).add ((hbm.comp (hXm k)).mul_const _)) (hXm k)
              (g := fun y z ↦ φ y z - avg φ s y) (hφm.sub (havgm.comp measurable_fst)) hφ2 hcen
              (v := fun y ↦ c * s * σ y ^ 2) (by fun_prop)
              (fun y ↦ (hinc s hs hs1 y).2.2.1) zero_le_one
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c' * s)) *
            ENNReal.ofReal (1 + chain φ b x B s k ω ^ 2) ∂P := lintegral_mono fun ω ↦ by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (hpt _)
        _ ≤ ENNReal.ofReal (Real.exp (c' * s)) *
            ENNReal.ofReal ((1 + x ^ 2) * Real.exp (c' * (k * s))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
            congr 3
            push_cast
            ring
  have hXC : ∀ k : ℕ, (k : ℝ) * s ≤ T →
      ∫⁻ ω, ENNReal.ofReal (1 + chain φ b x B s k ω ^ 2) ∂P ≤ ENNReal.ofReal C₀ := fun k hk ↦
    (hX k).trans (ENNReal.ofReal_le_ofReal (by rw [hC₀]; gcongr))
  -- the remainder
  have hM : ∀ k : ℕ, (k : ℝ) * s ≤ T → ∫⁻ ω, ENNReal.ofReal (remainder σ φ b x B s k ω ^ 2) ∂P ≤
      ENNReal.ofReal (k * (c * (s : ℝ) ^ 2 * L * C₀)) := by
    intro k
    induction k with
    | zero => intro _; simp [remainder, chain]
    | succ k ih =>
      intro hk'
      have hk : (k : ℝ) * s ≤ T := le_trans (by push_cast; nlinarith) hk'
      have hfun : ∀ ω, 0 + remainder σ φ b x B s (k + 1) ω ^ 2 =
          0 + (remainder σ φ b x B s k ω +
            (φ (chain φ b x B s k ω) (B ((k + 1 : ℕ) * s) ω - B ((k : ℕ) * s) ω) -
                avg φ s (chain φ b x B s k ω) -
              σ (chain φ b x B s k ω) * (B ((k + 1 : ℕ) * s) ω - B ((k : ℕ) * s) ω))) ^ 2 :=
        fun ω ↦ by
          simp only [remainder, Finset.sum_range_succ, chain, corr]
          ring
      calc _ = ∫⁻ ω, ENNReal.ofReal (0 + remainder σ φ b x B s (k + 1) ω ^ 2) ∂P := by
            simp_rw [zero_add]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (0 + (remainder σ φ b x B s k ω ^ 2 +
            c * (s : ℝ) ^ 2 * σ (chain φ b x B s k ω) ^ 2)) ∂P := by
            simp_rw [hfun]
            exact lintegral_add_centred_le ((hBm _).sub (hBm _)) (hasLaw_increment hB s k)
              (hInd _ _ (hle k)) (measurable_remainder hBF hσ hb h x s k) (hXm k)
              (g := fun y z ↦ φ y z - avg φ s y - σ y * z)
              ((hφm.sub (havgm.comp measurable_fst)).sub
                ((hσm.comp measurable_fst).mul measurable_snd))
              (fun y ↦ (hφ2 y).sub (hid.const_mul _))
              (fun y ↦ by
                rw [integral_sub ((hφ2 y).integrable one_le_two)
                  ((hid.integrable one_le_two).const_mul _), hcen, integral_const_mul,
                  integral_id_gaussianReal, mul_zero, sub_zero])
              (v := fun y ↦ c * (s : ℝ) ^ 2 * σ y ^ 2) (by fun_prop)
              (fun y ↦ (hinc s hs hs1 y).2.2.2) le_rfl
        _ ≤ ∫⁻ ω, (ENNReal.ofReal (remainder σ φ b x B s k ω ^ 2) +
            ENNReal.ofReal (c * (s : ℝ) ^ 2 * L) *
              ENNReal.ofReal (1 + chain φ b x B s k ω ^ 2)) ∂P := lintegral_mono fun ω ↦ by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _)
              (by positivity), zero_add, mul_assoc _ L]
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr
            exact hσL _
        _ ≤ ENNReal.ofReal (k * (c * (s : ℝ) ^ 2 * L * C₀)) +
            ENNReal.ofReal (c * (s : ℝ) ^ 2 * L) * ENNReal.ofReal C₀ := by
            rw [lintegral_add_right _ (((hXm' k).pow_const 2).const_add 1
              |>.ennreal_ofReal.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            · exact ih hk
            · exact hXC k hk
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            congr 1
            push_cast
            ring
  refine ⟨(hXC k hk).trans (ENNReal.ofReal_le_ofReal ?_),
    (hM k hk).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have : 0 ≤ c * L * C₀ * T := by positivity
    linarith
  · calc (k : ℝ) * (c * (s : ℝ) ^ 2 * L * C₀) = c * L * C₀ * (k * s) * s := by ring
      _ ≤ c * L * C₀ * T * s := by gcongr
      _ ≤ (C₀ + c * L * C₀ * T) * s := by gcongr; linarith

end Scheme

/-! ### Step processes and their integrals -/

section Step

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}

/-- The index `k` of the interval `(k s, (k + 1) s]` containing `u`. -/
private noncomputable def cell (s u : ℝ≥0) : ℕ := ⌈u / s⌉₊ - 1

private theorem cell_mul_le (s u : ℝ≥0) : (cell s u : ℝ≥0) * s ≤ u := by
  rcases eq_zero_or_pos s with rfl | hs
  · simp
  rw [← le_div_iff₀ hs]
  rcases Nat.eq_zero_or_pos ⌈u / s⌉₊ with h0 | h0
  · simp [cell, h0]
  · have h1 : cell s u < ⌈u / s⌉₊ := Nat.sub_lt h0 one_pos
    exact (Nat.lt_ceil.1 h1).le

private theorem le_cell_add_one_mul {s : ℝ≥0} (hs : 0 < s) (u : ℝ≥0) :
    u ≤ ((cell s u + 1 : ℕ) : ℝ≥0) * s := by
  rw [← div_le_iff₀ hs]
  exact (Nat.le_ceil _).trans (by exact_mod_cast (by unfold cell; omega))

private theorem cell_mul_lt {s u : ℝ≥0} (hs : 0 < s) (hu : 0 < u) : (cell s u : ℝ≥0) * s < u := by
  rw [← lt_div_iff₀ hs]
  have h0 : 0 < ⌈u / s⌉₊ := Nat.ceil_pos.2 (div_pos hu hs)
  exact Nat.lt_ceil.1 (Nat.sub_lt h0 one_pos)

private theorem cell_eq {s u : ℝ≥0} (hs : 0 < s) {k : ℕ} (h1 : (k : ℝ≥0) * s < u)
    (h2 : u ≤ ((k + 1 : ℕ) : ℝ≥0) * s) : cell s u = k := by
  have : ⌈u / s⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k), Nat.succ_sub_one, lt_div_iff₀ hs, div_le_iff₀ hs]
    exact ⟨h1, h2⟩
  simp [cell, this]

private theorem measurable_cell (s : ℝ≥0) : Measurable (cell s) :=
  (measurable_from_nat (f := fun n : ℕ ↦ n - 1)).comp (measurable_id.div_const s).nat_ceil

/-- The process equal to `ξ k` on `(k s, (k + 1) s]`, and to `ξ 0` at time `0`. -/
private noncomputable def stepProcess (ξ : ℕ → Ω → ℝ) (s u : ℝ≥0) (ω : Ω) : ℝ :=
  ξ (cell s u) ω

private theorem isProgressive_stepProcess {ξ : ℕ → Ω → ℝ} {s : ℝ≥0}
    (hξ : ∀ k : ℕ, Measurable[F ((k : ℕ) * s)] (ξ k)) : IsProgressive F (stepProcess ξ s) := by
  intro t
  let := F t
  let η : ℕ → Ω → ℝ := fun k ↦ if (k : ℝ≥0) * s ≤ t then ξ k else 0
  have hη : ∀ k, Measurable (η k) := fun k ↦ by
    by_cases hk : (k : ℝ≥0) * s ≤ t
    · simp only [η, hk, ↓reduceIte]
      exact (hξ k).mono (F.mono hk) le_rfl
    · simp only [η, hk, ↓reduceIte]
      exact measurable_const
  have h1 : Measurable fun p : ℕ × Ω ↦ η p.1 p.2 := measurable_from_prod_countable_right hη
  have h2 : Measurable fun p : Set.Iic t × Ω ↦ (cell s p.1, p.2) :=
    ((measurable_cell s).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
  convert h1.comp h2 using 1
  funext p
  have hp : ((cell s p.1 : ℕ) : ℝ≥0) * s ≤ t := (cell_mul_le s p.1).trans p.1.2
  simp [η, stepProcess, hp]

/-- The elementary integrand with the values of `ξ`, truncated at level `M`, on the first `N`
intervals of length `s`. -/
private noncomputable def stepElementary {ξ : ℕ → Ω → ℝ} {s : ℝ≥0}
    (hξ : ∀ k : ℕ, Measurable[F ((k : ℕ) * s)] (ξ k)) (N : ℕ) (M : ℝ) :
    ElementaryIntegrand F where
  n := N
  time := fun i ↦ ((i : ℕ) : ℝ≥0) * s
  monotone_time := fun i j hij ↦ by
    dsimp only
    gcongr
    exact_mod_cast hij
  coeff := fun i ↦ truncation (ξ i) M
  measurable_coeff := fun i ↦ (measurable_id.indicator measurableSet_Ioc).comp (hξ i)
  bound := |M|
  abs_coeff_le := fun i ω ↦ abs_truncation_le_bound _ M ω

private theorem toProcess_stepElementary {ξ : ℕ → Ω → ℝ} {s : ℝ≥0} (hs : 0 < s)
    (hξ : ∀ k : ℕ, Measurable[F ((k : ℕ) * s)] (ξ k)) {N : ℕ} (M : ℝ) {u : ℝ≥0} (hu : 0 < u)
    (huN : u ≤ N * s) (ω : Ω) :
    (stepElementary hξ N M).toProcess u ω = truncation (stepProcess ξ s u) M ω := by
  have hk : cell s u < N := by
    have h1 := (cell_mul_lt hs hu).trans_le huN
    exact_mod_cast lt_of_mul_lt_mul_right h1 s.2
  exact ElementaryIntegrand.toProcess_eq_of_mem (stepElementary hξ N M) (i := ⟨cell s u, hk⟩)
    ⟨cell_mul_lt hs hu, le_cell_add_one_mul hs u⟩ ω

/-- The Itô integral of a step process with square-integrable values is the corresponding sum. -/
private theorem itoIntegral_stepProcess {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) {ξ : ℕ → Ω → ℝ} {s : ℝ≥0} (hs : 0 < s)
    (hξ : ∀ k : ℕ, Measurable[F ((k : ℕ) * s)] (ξ k)) {t : ℝ≥0}
    (hE : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖stepProcess ξ s u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) {N : ℕ}
    (hN : t ≤ N * s) :
    itoIntegral P F B (stepProcess ξ s) t =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range N,
      ξ j ω * (B (min ((j + 1 : ℕ) * s) t) ω - B (min ((j : ℕ) * s) t) ω) := by
  have hHm := IsProgressive.measurable_toNNReal (isProgressive_stepProcess (F := F) hξ)
  let A : ℕ → ElementaryIntegrand F := fun M ↦ stepElementary hξ N M
  have hA : Tendsto (fun M ↦ integrandDist P (A M).toProcess (stepProcess ξ s) t) atTop (𝓝 0) := by
    refine (tendsto_integrandDist_truncation hHm t hE).congr fun M ↦ ?_
    refine lintegral_congr fun ω ↦ setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have h1 : 0 < u.toNNReal := Real.toNNReal_pos.2 hu.1
    have h2 : u.toNNReal ≤ N * s := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hN
    simp only [A, toProcess_stepElementary hs hξ (M : ℝ) h1 h2 ω]
  have hlim := tendsto_toL2_itoIntegral hB hBF hInd (measurable_restrictIoc hHm t) hA
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hrep : ∀ M, (toL2 P ((A M).itoIntegral B t) : Ω → ℝ) =ᵐ[P] (A M).itoIntegral B t :=
    fun M ↦ by
      have hm := (A M).memLp_itoIntegral hB t
      simp only [toL2, hm, ↓reduceDIte]
      exact hm.coeFn_toLp
  filter_upwards [hae, ae_all_iff.2 hrep, itoIntegral_ae_eq P F B (stepProcess ξ s) t]
    with ω h1 h2 h3
  rw [h3]
  refine tendsto_nhds_unique (h1.congr fun n ↦ h2 (ns n))
    (Tendsto.comp (g := fun M ↦ (A M).itoIntegral B t ω) ?_ hns.tendsto_atTop)
  have hsum : ∀ M, (A M).itoIntegral B t ω = ∑ j ∈ Finset.range N, truncation (ξ j) M ω *
      (B (min ((j + 1 : ℕ) * s) t) ω - B (min ((j : ℕ) * s) t) ω) := fun M ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ truncation (ξ j) M ω *
      (B (min ((j + 1 : ℕ) * s) t) ω - B (min ((j : ℕ) * s) t) ω)) N
  simp only [hsum]
  refine tendsto_finsetSum _ fun j _ ↦ Tendsto.mul_const _ ?_
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt |ξ j ω|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop M₀] with M hM
  exact (truncation_eq_self (hM₀.trans_le (by exact_mod_cast hM))).symm

/-- The time integral of a step function. -/
private theorem integral_cell (f : ℕ → ℝ) {s t : ℝ≥0} (hs : 0 < s) {k : ℕ}
    (hk : (k : ℝ≥0) * s ≤ t) (hk' : t ≤ ((k + 1 : ℕ) : ℝ≥0) * s) :
    ∫ u in (0 : ℝ)..t, f (cell s u.toNNReal) =
      ∑ j ∈ Finset.range k, f j * s + f k * (t - k * s) := by
  have hstep : ∀ j : ℕ, (j : ℝ) * s ≤ (j + 1 : ℕ) * s := fun j ↦ by gcongr; simp
  -- on one interval
  have hone : ∀ (j : ℕ) (v : ℝ), (j : ℝ) * s ≤ v → v ≤ (j + 1 : ℕ) * s →
      IntervalIntegrable (fun u : ℝ ↦ f (cell s u.toNNReal)) volume (j * s) v ∧
        ∫ u in (j * s : ℝ)..v, f (cell s u.toNNReal) = f j * (v - j * s) := by
    intro j v h1 h2
    have hEq : EqOn (fun _ : ℝ ↦ f j) (fun u : ℝ ↦ f (cell s u.toNNReal)) (uIoc (j * s : ℝ) v) := by
      intro u hu
      rw [uIoc_of_le h1] at hu
      have hu0 : 0 ≤ u := le_trans (by positivity) hu.1.le
      have : cell s u.toNNReal = j := by
        refine cell_eq hs ?_ ?_
        · rw [Real.lt_toNNReal_iff_coe_lt]
          exact_mod_cast hu.1
        · rw [Real.toNNReal_le_iff_le_coe]
          exact_mod_cast hu.2.trans h2
      simp only [this]
    refine ⟨(intervalIntegrable_const (c := f j)).congr hEq, ?_⟩
    rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ hEq hu),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun u : ℝ ↦ f (cell s u.toNNReal)) (a := fun j : ℕ ↦ (j : ℝ) * s) (n := k)
    fun j _ ↦ (hone j _ (hstep _) le_rfl).1
  have hint : ∀ n : ℕ, IntervalIntegrable (fun u : ℝ ↦ f (cell s u.toNNReal)) volume 0 (n * s) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hone n _ (hstep _) le_rfl).1
  have hlast := hone k t (by exact_mod_cast hk) (by exact_mod_cast hk')
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint k) hlast.1, hlast.2]
  congr 1
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hone j _ (hstep _) le_rfl).2]
  push_cast
  ring

end Step

/-! ### Mean-square estimates for the equation -/

section MeanSquare

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private theorem eNorm_sq_eq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The mean-square triangle inequality. -/
private theorem lintegral_sub_sq_le {f g h : Ω → ℝ} (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) :
    ∫⁻ ω, ‖f ω - h ω‖ₑ ^ 2 ∂P ≤
      2 * (∫⁻ ω, ‖f ω - g ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖h ω - g ω‖ₑ ^ 2 ∂P) := by
  simpa using SDEScheme.lintegral_eNorm_lipschitz_sub_sq_le (Z := h) hg hf LipschitzWith.id

private theorem integrandDist_eq_lintegral [SFinite P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Measurable fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
    (hY : Measurable fun p : ℝ × Ω ↦ Y p.1.toNNReal p.2) (t : ℝ≥0) :
    integrandDist P X Y t =
      ∫⁻ u in Ioc (0 : ℝ) t, (∫⁻ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2 ∂P) :=
  lintegral_lintegral_swap
    (((hX.sub hY).eNorm.pow_const 2).comp measurable_swap).aemeasurable

private theorem integrandDist_le_mul [SFinite P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Measurable fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
    (hY : Measurable fun p : ℝ × Ω ↦ Y p.1.toNNReal p.2) {t : ℝ≥0} {c : ℝ≥0∞}
    (h : ∀ u ≤ t, ∫⁻ ω, ‖X u ω - Y u ω‖ₑ ^ 2 ∂P ≤ c) : integrandDist P X Y t ≤ c * t := by
  rw [integrandDist_eq_lintegral hX hY]
  calc _ ≤ ∫⁻ _u in Ioc (0 : ℝ) t, c := setLIntegral_mono measurable_const fun u hu ↦
        h _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
    _ = c * t := by simp

private theorem integrandDist_zero_ne_top [SFinite P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable fun p : ℝ × Ω ↦ X p.1.toNNReal p.2) {t : ℝ≥0} {C : ℝ}
    (h : ∀ u ≤ t, ∫⁻ ω, ‖X u ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C) :
    integrandDist P X (fun _ _ ↦ 0) t ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    (integrandDist_le_mul hX measurable_const (c := ENNReal.ofReal C)
      fun u hu ↦ by simpa using h u hu)

/-- **Gronwall's inequality for the mean-square distance** of two jointly measurable
processes. -/
private theorem lintegral_sub_sq_le_of_gronwall [SFinite P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Measurable fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
    (hY : Measurable fun p : ℝ × Ω ↦ Y p.1.toNNReal p.2) {T : ℝ≥0}
    (hfin : integrandDist P X Y T ≠ ∞) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hle : ∀ t ≤ T, ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal ε + ENNReal.ofReal C * integrandDist P X Y t) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (ε * Real.exp (C * T)) := by
  set f : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2 ∂P with hf
  have hfm : Measurable f := Measurable.lintegral_prod_right'
    (f := fun p : ℝ × Ω ↦ ‖X p.1.toNNReal p.2 - Y p.1.toNNReal p.2‖ₑ ^ 2)
    ((hX.sub hY).eNorm.pow_const 2)
  have hD : ∀ r : ℝ≥0, integrandDist P X Y r = ∫⁻ u in Ioc (0 : ℝ) r, f u := fun r ↦
    integrandDist_eq_lintegral hX hY r
  have hDmono : ∀ r ≤ T, ∫⁻ u in Ioc (0 : ℝ) r, f u ≤ ∫⁻ u in Ioc (0 : ℝ) T, f u := fun r hr ↦
    lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hr))
  have hDfin : ∀ r ≤ T, ∫⁻ u in Ioc (0 : ℝ) r, f u ≠ ∞ := fun r hr ↦
    ne_top_of_le_ne_top (hD T ▸ hfin) (hDmono r hr)
  have hffin : ∀ u ∈ Icc (0 : ℝ) T, f u ≠ ∞ := fun u hu ↦ by
    have h1 : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    refine ne_top_of_le_ne_top ?_ (hle _ h1)
    rw [hD]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDfin _ h1)⟩
  have hint : IntegrableOn (fun u ↦ (f u).toReal) (Icc (0 : ℝ) T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrable_toReal_of_lintegral_ne_top hfm.aemeasurable (hDfin T le_rfl)
  have hineq : ∀ r ∈ Icc (0 : ℝ) T, (f r).toReal ≤ ε + C * ∫ u in (0 : ℝ)..r, (f u).toReal := by
    intro r hr
    have h1 : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h2 : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr.1
    have h3 := hle _ h1
    rw [hD, h2] at h3
    have h4 := hDfin _ h1
    rw [h2] at h4
    have h5 : ∫ u in (0 : ℝ)..r, (f u).toReal = (∫⁻ u in Ioc (0 : ℝ) r, f u).toReal := by
      rw [intervalIntegral.integral_of_le hr.1, integral_toReal hfm.aemeasurable]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (hffin u ⟨hu.1.le, hu.2.trans hr.2⟩).lt_top
    rw [h5]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h4⟩) h3).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h4),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ENNReal.toReal_ofReal hC]
  have htT : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have h := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hC hint
    (fun _ _ ↦ ENNReal.toReal_nonneg) hineq t htT
  have h2 : f t = ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ 2 ∂P := by rw [hf]; simp
  rw [← h2, ← ENNReal.ofReal_toReal (hffin _ htT)]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  gcongr

private theorem sq_lintegral_Ioc_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    (∫⁻ u in Ioc (0 : ℝ) t, f u) ^ 2 ≤ t * ∫⁻ u in Ioc (0 : ℝ) t, f u ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) t))
    Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have h1 : ∫⁻ u in Ioc (0 : ℝ) t, f u ≤
      (∫⁻ u in Ioc (0 : ℝ) t, f u ^ 2) ^ (1 / (2 : ℝ)) * (t : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
    simpa using h
  refine (pow_le_pow_left' h1 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num
  rw [mul_comm]

/-- Time integrals of Lipschitz images of square-integrable functions. -/
private theorem eNorm_integral_comp_sub_sq_le {b : ℝ → ℝ} {K : ℝ≥0} (hb : LipschitzWith K b)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {t : ℝ≥0}
    (hf2 : ∫⁻ u in Ioc (0 : ℝ) t, ‖f u‖ₑ ^ 2 ≠ ∞) (hg2 : ∫⁻ u in Ioc (0 : ℝ) t, ‖g u‖ₑ ^ 2 ≠ ∞) :
    ‖(∫ u in (0 : ℝ)..t, b (f u)) - ∫ u in (0 : ℝ)..t, b (g u)‖ₑ ^ 2 ≤
      (t : ℝ≥0∞) * ((K : ℝ≥0∞) ^ 2 * ∫⁻ u in Ioc (0 : ℝ) t, ‖f u - g u‖ₑ ^ 2) := by
  have hi : ∀ {f : ℝ → ℝ}, Measurable f → ∫⁻ u in Ioc (0 : ℝ) t, ‖f u‖ₑ ^ 2 ≠ ∞ →
      IntegrableOn (fun u ↦ b (f u)) (Ioc (0 : ℝ) t) := by
    intro f hf hf2
    have h1 : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) t)) := by
      refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hf.aestronglyMeasurable).2 ?_
      simpa using hf2.lt_top
    have h2 : Integrable f (volume.restrict (Ioc (0 : ℝ) t)) := h1.integrable one_le_two
    refine Integrable.mono' (((integrable_const 1).add h2.abs).const_mul (K + |b 0|))
      (hb.continuous.measurable.comp hf).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_growth hb (f u)
  rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg,
    ← integral_sub (hi hf hf2) (hi hg hg2)]
  have h1 : ‖∫ u in Ioc (0 : ℝ) t, (b (f u) - b (g u))‖ₑ ≤
      ∫⁻ u in Ioc (0 : ℝ) t, K * ‖f u - g u‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ ?_)
    simpa only [eDist_eq_eNorm_sub] using hb.edist_le_mul (f u) (g u)
  refine (pow_le_pow_left' h1 2).trans ?_
  refine (sq_lintegral_Ioc_le ((hf.sub hg).eNorm.const_mul _) t).trans_eq ?_
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (by simp)]
  rfl

variable {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {σ b : ℝ → ℝ} {K : ℝ≥0}

/-- The right-hand side of the equation. -/
private noncomputable def rhs (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (σ b : ℝ → ℝ) (x : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + itoIntegral P F B (fun u ω ↦ σ (X u ω)) t ω + ∫ u in (0 : ℝ)..t, b (X u.toNNReal ω)

private theorem aemeasurable_rhs (hb : LipschitzWith K b) (x : ℝ) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsProgressive F X) (t : ℝ≥0) : AEMeasurable (rhs P F B σ b x X t) P := by
  have h1 : IsProgressive F fun u ω ↦ b (X u ω) := fun u ↦ hb.continuous.measurable.comp (hX u)
  exact ((memLp_itoIntegral P F B _ t).aestronglyMeasurable.aemeasurable.const_add x).add
    ((IsProgressive.adapted_timeIntegral h1 t).mono (F.le t) le_rfl).aemeasurable

/-- The right-hand side of the equation is Lipschitz in mean square. -/
private theorem lintegral_rhs_sub_sq_le (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hσ : LipschitzWith K σ) (hb : LipschitzWith K b) (x : ℝ) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsProgressive F X) (hY : IsProgressive F Y) {t : ℝ≥0}
    (hX2 : integrandDist P X (fun _ _ ↦ 0) t ≠ ∞) (hY2 : integrandDist P Y (fun _ _ ↦ 0) t ≠ ∞) :
    ∫⁻ ω, ‖rhs P F B σ b x X t ω - rhs P F B σ b x Y t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (2 * K ^ 2 * (1 + t)) * integrandDist P X Y t := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hXm := IsProgressive.measurable_toNNReal hX
  have hYm := IsProgressive.measurable_toNNReal hY
  have hI := lintegral_itoIntegral_sub_comp_lipschitz_le hB hBF hInd hX hY hσ t hX2 hY2
  have hfin : ∀ {Z : ℝ≥0 → Ω → ℝ}, (Measurable fun p : ℝ × Ω ↦ Z p.1.toNNReal p.2) →
      integrandDist P Z (fun _ _ ↦ 0) t ≠ ∞ →
      ∀ᵐ ω ∂P, ∫⁻ u in Ioc (0 : ℝ) t, ‖Z u.toNNReal ω‖ₑ ^ 2 ≠ ∞ := by
    intro Z hZ hZ2
    have h1 : Measurable fun ω ↦ ∫⁻ u in Ioc (0 : ℝ) t, ‖Z u.toNNReal ω‖ₑ ^ 2 :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
        (f := fun p : Ω × ℝ ↦ ‖Z p.2.toNNReal p.1‖ₑ ^ 2)
        ((hZ.comp measurable_swap).eNorm.pow_const 2)
    simp only [integrandDist, sub_zero] at hZ2
    filter_upwards [ae_lt_top h1 hZ2] with ω hω using hω.ne
  have hJ : ∫⁻ ω, ‖(∫ u in (0 : ℝ)..t, b (Y u.toNNReal ω)) -
      ∫ u in (0 : ℝ)..t, b (X u.toNNReal ω)‖ₑ ^ 2 ∂P ≤
        (t : ℝ≥0∞) * ((K : ℝ≥0∞) ^ 2 * integrandDist P X Y t) := by
    calc _ ≤ ∫⁻ ω, (t : ℝ≥0∞) * ((K : ℝ≥0∞) ^ 2 *
          ∫⁻ u in Ioc (0 : ℝ) t, ‖X u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfin hXm hX2, hfin hYm hY2] with ω h1 h2
          rw [eNorm_sub_rev]
          exact eNorm_integral_comp_sub_sq_le hb (hXm.comp (measurable_id.prodMk measurable_const))
            (hYm.comp (measurable_id.prodMk measurable_const)) h1 h2
      _ = _ := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
          rfl
  have h1 := lintegral_sub_sq_le (g := fun _ ↦ 0) (h := fun ω ↦
    (∫ u in (0 : ℝ)..t, b (Y u.toNNReal ω)) - ∫ u in (0 : ℝ)..t, b (X u.toNNReal ω))
    ((memLp_itoIntegral P F B (fun u ω ↦ σ (X u ω)) t).sub
      (memLp_itoIntegral P F B (fun u ω ↦ σ (Y u ω)) t)).aestronglyMeasurable.aemeasurable
    aemeasurable_const
  simp only [Pi.sub_apply, sub_zero] at h1
  calc _ ≤ 2 * ((K : ℝ≥0∞) ^ 2 * integrandDist P X Y t +
        (t : ℝ≥0∞) * ((K : ℝ≥0∞) ^ 2 * integrandDist P X Y t)) := by
        refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (h1.trans (by gcongr))
        congr 2
        simp only [rhs]
        ring
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add (by norm_num) t.coe_nonneg, ENNReal.ofReal_pow K.coe_nonneg]
        simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one]
        ring

end MeanSquare

/-! ### Comparison of two approximate solutions -/

section Comparison

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {σ b : ℝ → ℝ} {K : ℝ≥0}

private theorem ae_eq_of_lintegral_sub_sq_eq_zero {f g : Ω → ℝ} (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) (h : ∫⁻ ω, ‖f ω - g ω‖ₑ ^ 2 ∂P = 0) : ∀ᵐ ω ∂P, f ω = g ω := by
  have hm : AEMeasurable (fun ω ↦ ‖f ω - g ω‖ₑ ^ 2) P := (hf.sub hg).eNorm.pow_const 2
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with ω hω
  simpa [sub_eq_zero] using hω

private theorem aemeasurable_apply {X : ℝ≥0 → Ω → ℝ} (hX : IsProgressive F X) (t : ℝ≥0) :
    AEMeasurable (X t) P := ((hX.adapted t).mono (F.le t) le_rfl).aemeasurable

/-- Two processes that solve the equation up to small mean-square residuals are close in mean
square. -/
private theorem lintegral_sub_sq_le_of_residual (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hσ : LipschitzWith K σ) (hb : LipschitzWith K b) (x : ℝ) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsProgressive F X) (hY : IsProgressive F Y) {T : ℝ≥0}
    (hX2 : integrandDist P X (fun _ _ ↦ 0) T ≠ ∞) (hY2 : integrandDist P Y (fun _ _ ↦ 0) T ≠ ∞)
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hXε : ∀ t ≤ T, ∫⁻ ω, ‖X t ω - rhs P F B σ b x X t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ε)
    (hYε : ∀ t ≤ T, ∫⁻ ω, ‖Y t ω - rhs P F B σ b x Y t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ε') {t : ℝ≥0}
    (ht : t ≤ T) :
    ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (4 * (ε + ε') * Real.exp (8 * K ^ 2 * (1 + T) * T)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hXm := IsProgressive.measurable_toNNReal hX
  have hYm := IsProgressive.measurable_toNNReal hY
  have hmono : ∀ {Z : ℝ≥0 → Ω → ℝ} {r : ℝ≥0}, r ≤ T → integrandDist P Z (fun _ _ ↦ 0) T ≠ ∞ →
      integrandDist P Z (fun _ _ ↦ 0) r ≠ ∞ := fun hr hZ ↦ ne_top_of_le_ne_top hZ
    (lintegral_mono fun _ ↦ lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hr)))
  have hfin : integrandDist P X Y T ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hX2, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hY2⟩)
    (integrandDist_le hXm hYm measurable_const T)
  refine lintegral_sub_sq_le_of_gronwall hXm hYm hfin (by positivity) (by positivity)
    (fun r hr ↦ ?_) ht
  have hrT : (r : ℝ) ≤ T := by exact_mod_cast hr
  have hconst : ENNReal.ofReal (8 * K ^ 2 * (1 + T)) =
      4 * ENNReal.ofReal (2 * K ^ 2 * (1 + T)) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc ∫⁻ ω, ‖X r ω - Y r ω‖ₑ ^ 2 ∂P
      ≤ 2 * (ENNReal.ofReal ε + 2 * (ENNReal.ofReal ε' +
          ENNReal.ofReal (2 * K ^ 2 * (1 + r)) * integrandDist P X Y r)) := by
        refine (lintegral_sub_sq_le (aemeasurable_apply hX r)
          (aemeasurable_rhs (B := B) (σ := σ) hb x hX r)).trans ?_
        gcongr
        · exact hXε r hr
        · refine (lintegral_sub_sq_le (aemeasurable_apply hY r)
            (aemeasurable_rhs (B := B) (σ := σ) hb x hY r)).trans ?_
          gcongr
          · exact hYε r hr
          · exact lintegral_rhs_sub_sq_le hB hBF hInd hσ hb x hX hY (hmono hr hX2) (hmono hr hY2)
    _ ≤ 2 * (2 * ENNReal.ofReal ε + 2 * (ENNReal.ofReal ε' +
          ENNReal.ofReal (2 * K ^ 2 * (1 + T)) * integrandDist P X Y r)) := by
        gcongr
        exact le_mul_of_one_le_left zero_le one_le_two
    _ = _ := by
        rw [hconst, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_add hε hε',
          ENNReal.ofReal_ofNat]
        ring

/-- A continuous adapted process is progressive. -/
private theorem isProgressive_of_continuous {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) : IsProgressive F X :=
  (hX.stronglyAdapted.isStronglyProgressive_of_continuous hc).isProgressive

/-- Pathwise uniqueness. -/
private theorem ae_eq_of_solution (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hσ : LipschitzWith K σ) (hb : LipschitzWith K b) (x : ℝ) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Adapted F X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hX2 : ∀ t, integrandDist P X (fun _ _ ↦ 0) t ≠ ∞)
    (hXe : ∀ t, ∀ᵐ ω ∂P, X t ω = rhs P F B σ b x X t ω)
    (hY : Adapted F Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hY2 : ∀ t, integrandDist P Y (fun _ _ ↦ 0) t ≠ ∞)
    (hYe : ∀ t, ∀ᵐ ω ∂P, Y t ω = rhs P F B σ b x Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hXp := isProgressive_of_continuous hX hXc
  have hYp := isProgressive_of_continuous hY hYc
  have hres : ∀ {Z : ℝ≥0 → Ω → ℝ}, (∀ t, ∀ᵐ ω ∂P, Z t ω = rhs P F B σ b x Z t ω) → ∀ t,
      ∫⁻ ω, ‖Z t ω - rhs P F B σ b x Z t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal 0 := by
    intro Z hZ t
    rw [ENNReal.ofReal_zero, le_zero_iff]
    rw [lintegral_congr_ae (g := fun _ ↦ 0)]
    · simp
    · filter_upwards [hZ t] with ω hω
      simp [← hω]
  have hone : ∀ t, ∀ᵐ ω ∂P, X t ω = Y t ω := by
    intro t
    have h1 := lintegral_sub_sq_le_of_residual hB hBF hInd hσ hb x hXp hYp (hX2 t) (hY2 t)
      le_rfl le_rfl (fun r _ ↦ hres hXe r) (fun r _ ↦ hres hYe r) le_rfl
    rw [add_zero, mul_zero, zero_mul, ENNReal.ofReal_zero, le_zero_iff] at h1
    exact ae_eq_of_lintegral_sub_sq_eq_zero (aemeasurable_apply hXp t) (aemeasurable_apply hYp t)
      h1
  filter_upwards [ae_all_iff.2 fun n ↦ hone (TopologicalSpace.denseSeq ℝ≥0 n)] with ω hω t
  exact congrFun ((hXc ω).ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (hYc ω)
    (by rintro _ ⟨n, rfl⟩; exact hω n)) t

end Comparison

/-! ### Bounds for the scheme, uniform in the time step -/

section SchemeBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {σ b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}

/-- The step process of the scheme is bounded in mean square and solves the equation up to a
mean-square residual of the order of the time step. -/
private theorem exists_scheme_bounds (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hσ : LipschitzWith K σ) (hb : LipschitzWith K b) (h : IsFlow σ φ) (x : ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, 0 < s → s ≤ 1 → ∀ t ≤ T,
      ∫⁻ ω, ‖stepProcess (chain φ b x B s) s t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C ∧
      ∫⁻ ω, ‖stepProcess (chain φ b x B s) s t ω -
        rhs P F B σ b x (stepProcess (chain φ b x B s) s) t ω‖ₑ ^ 2 ∂P ≤
          ENNReal.ofReal (C * s) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C₀, hC₀, hmom⟩ := exists_chain_moments hB hBF hInd hσ hb h x T
  obtain ⟨L, hL, hσL, hbL⟩ := exists_growth hσ hb
  refine ⟨(2 + 3 * L) * C₀, by positivity, fun s hs hs1 t ht ↦ ?_⟩
  set Z := stepProcess (chain φ b x B s) s with hZ
  have hs0 := s.coe_nonneg
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hZb : ∀ r ≤ T, ∫⁻ ω, ‖Z r ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C₀ := fun r hr ↦
    (lintegral_mono fun ω ↦ by
      rw [eNorm_sq_eq]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)).trans
      (hmom s hs hs1 (cell s r) (by exact_mod_cast (cell_mul_le s r).trans hr)).1
  have hξ := measurable_chain hBF hσ hb h x s
  have hZp : IsProgressive F Z := isProgressive_stepProcess hξ
  have hZ2 := integrandDist_zero_ne_top (IsProgressive.measurable_toNNReal hZp)
    fun u hu ↦ hZb u (hu.trans ht)
  refine ⟨(hZb t ht).trans (ENNReal.ofReal_le_ofReal (by nlinarith)), ?_⟩
  set k := cell s t with hk
  obtain ⟨hXC, hMC⟩ := hmom s hs hs1 k (by exact_mod_cast (cell_mul_le s t).trans ht)
  have hkt : (k : ℝ≥0) * s ≤ t := cell_mul_le s t
  have hkt' : t ≤ ((k + 1 : ℕ) : ℝ≥0) * s := le_cell_add_one_mul hs t
  have hδ0 : (0 : ℝ) ≤ t - k * s := sub_nonneg.2 (by exact_mod_cast hkt)
  have hδs : (t : ℝ) - k * s ≤ s := by
    have : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * s := by exact_mod_cast hkt'
    push_cast at this
    linarith
  -- the two integrals of the step process
  have hσZ2 := integrandDist_comp_zero_ne_top hZp hσ t hZ2
  simp only [integrandDist, sub_zero] at hσZ2
  have hI := itoIntegral_stepProcess hB hBF hInd hs
    (ξ := fun j ω ↦ σ (chain φ b x B s j ω)) (fun j ↦ hσ.continuous.measurable.comp (hξ j))
    hσZ2 hkt'
  have hJ : ∀ ω, ∫ u in (0 : ℝ)..t, b (Z u.toNNReal ω) =
      ∑ j ∈ Finset.range k, b (chain φ b x B s j ω) * s +
        b (chain φ b x B s k ω) * (t - k * s) := fun ω ↦
    integral_cell (fun j ↦ b (chain φ b x B s j ω)) hs hkt hkt'
  have hres : ∀ᵐ ω ∂P, Z t ω - rhs P F B σ b x Z t ω =
      (remainder σ φ b x B s k ω - b (chain φ b x B s k ω) * (t - k * s)) +
        -σ (chain φ b x B s k ω) * (B t ω - B ((k : ℕ) * s) ω) := by
    filter_upwards [hI] with ω hω
    change itoIntegral P F B (fun u ω ↦ σ (Z u ω)) t ω = _ at hω
    have hsum : ∑ j ∈ Finset.range (k + 1), σ (chain φ b x B s j ω) *
        (B (min ((j + 1 : ℕ) * s) t) ω - B (min ((j : ℕ) * s) t) ω) =
        ∑ j ∈ Finset.range k, σ (chain φ b x B s j ω) *
          (B ((j + 1 : ℕ) * s) ω - B ((j : ℕ) * s) ω) +
        σ (chain φ b x B s k ω) * (B t ω - B ((k : ℕ) * s) ω) := by
      rw [Finset.sum_range_succ, min_eq_right hkt', min_eq_left hkt]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j + 1 ≤ k := Finset.mem_range.1 hj
      have h1 : ((j + 1 : ℕ) : ℝ≥0) * s ≤ t := le_trans (by gcongr) hkt
      have h2 : ((j : ℕ) : ℝ≥0) * s ≤ t := le_trans (by gcongr; omega) hkt
      rw [min_eq_left h1, min_eq_left h2]
    rw [rhs, hω, hsum, hJ, show Z t ω = chain φ b x B s k ω from rfl, remainder,
      Finset.sum_add_distrib]
    ring
  -- its second moment
  have hBm : ∀ u, Measurable (B u) := fun u ↦ (hBF u).mono (F.le u) le_rfl
  have hσm := hσ.continuous.measurable
  have hlaw := hB.hasLaw_sub t ((k : ℝ≥0) * s)
  set v := nndist t.1 ((k : ℝ≥0) * s).1 with hv
  have hvs : (v : ℝ) ≤ s := by
    have h1 : (v : ℝ) = |(t : ℝ) - k * s| := by rw [hv, coe_nndist, Real.dist_eq]; simp
    rwa [h1, abs_of_nonneg hδ0]
  have hid : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have hqv : ∫ z, z ^ 2 ∂(gaussianReal 0 v) = v := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h1
    simpa using h1
  have hpt : ∀ ω, 0 + ((remainder σ φ b x B s k ω - b (chain φ b x B s k ω) * (t - k * s)) ^ 2 +
      s * σ (chain φ b x B s k ω) ^ 2) ≤
        2 * remainder σ φ b x B s k ω ^ 2 + 3 * s * L * (1 + chain φ b x B s k ω ^ 2) := by
    intro ω
    set m := remainder σ φ b x B s k ω
    set y := chain φ b x B s k ω
    set δ : ℝ := t - k * s
    have h1 : δ ^ 2 ≤ s := by nlinarith
    have h2 : b y ^ 2 * δ ^ 2 ≤ L * (1 + y ^ 2) * s := mul_le_mul (hbL y) h1 (by positivity)
      (by positivity)
    have h3 : (s : ℝ) * σ y ^ 2 ≤ s * (L * (1 + y ^ 2)) := by
      gcongr
      exact hσL y
    nlinarith [sq_nonneg (m + b y * δ)]
  calc _ = ∫⁻ ω, ENNReal.ofReal (0 +
          ((remainder σ φ b x B s k ω - b (chain φ b x B s k ω) * (t - k * s)) +
            -σ (chain φ b x B s k ω) * (B t ω - B ((k : ℕ) * s) ω)) ^ 2) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hres] with ω hω
        rw [hω, eNorm_sq_eq, zero_add]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (0 +
          ((remainder σ φ b x B s k ω - b (chain φ b x B s k ω) * (t - k * s)) ^ 2 +
            s * σ (chain φ b x B s k ω) ^ 2)) ∂P :=
        lintegral_add_centred_le ((hBm _).sub (hBm _)) hlaw (hInd _ _ hkt)
          ((measurable_remainder hBF hσ hb h x s k).sub
            ((hb.continuous.measurable.comp (hξ k)).mul_const _)) (hξ k)
          (g := fun y z ↦ -σ y * z) ((hσm.comp measurable_fst).neg.mul measurable_snd)
          (fun y ↦ hid.const_mul _)
          (fun y ↦ by rw [integral_const_mul, integral_id_gaussianReal, mul_zero])
          (v := fun y ↦ s * σ y ^ 2) (by fun_prop)
          (fun y ↦ by
            simp_rw [mul_pow, neg_sq]
            rw [integral_const_mul, hqv, mul_comm]
            gcongr) le_rfl
    _ ≤ ∫⁻ ω, (ENNReal.ofReal 2 * ENNReal.ofReal (remainder σ φ b x B s k ω ^ 2) +
          ENNReal.ofReal (3 * s * L) * ENNReal.ofReal (1 + chain φ b x B s k ω ^ 2)) ∂P :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C₀ * s) +
          ENNReal.ofReal (3 * s * L) * ENNReal.ofReal C₀ := by
        rw [lintegral_add_right _ ((((hξ k).mono (F.le _) le_rfl).pow_const 2).const_add 1
          |>.ennreal_ofReal.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- On a continuous path of the driving process, the step processes of the scheme are bounded,
and their oscillation is controlled by that of the path, uniformly in the time step. -/
private theorem exists_path_bound (hσ : LipschitzWith K σ) (hb : LipschitzWith K b)
    (h : IsFlow σ φ) (x : ℝ) {ω : Ω} (hc : Continuous fun t ↦ B t ω) (T : ℝ≥0) :
    ∃ C : ℝ, ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
      (∀ t ≤ T, |stepProcess (chain φ b x B s) s t ω| ≤ C) ∧
      ∀ t t', t ≤ t' → t' ≤ T →
        |stepProcess (chain φ b x B s) s t' ω - stepProcess (chain φ b x B s) s t ω| ≤
          C * (((cell s t' : ℝ) * s - cell s t * s) +
            |B ((cell s t' : ℕ) * s) ω - B ((cell s t : ℕ) * s) ω|) := by
  obtain ⟨c, hc0, hinc⟩ := exists_increment_bound hσ h
  have hK := K.coe_nonneg
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  have hR' : ∀ u ≤ T, |B u ω| ≤ max R 0 := fun u hu ↦
    (hR u ⟨zero_le, hu⟩).trans (le_max_left _ _)
  obtain ⟨C, hchain⟩ := exists_chain_bound hσ h (a := c * (K + |σ 0|) + (K + |b 0|))
    (by positivity) (le_max_right R 0) T x
  refine ⟨C, fun s hs hs1 ↦ ?_⟩
  have hcorr : ∀ y, |corr φ b s y| ≤ (c * (K + |σ 0|) + (K + |b 0|)) * (1 + |y|) * s := fun y ↦ by
    have h1 := (hinc s hs hs1 y).2.1
    have h2 : |corr φ b s y| ≤ |avg φ s y - y| + |b y * s| := by
      rw [show corr φ b s y = b y * s - (avg φ s y - y) by rw [corr]; ring, add_comm]
      exact abs_sub _ _
    have h3 : |b y * s| = |b y| * s := by rw [abs_mul, abs_of_nonneg s.coe_nonneg]
    calc _ ≤ c * |σ y| * s + |b y| * s := by rw [← h3]; exact h2.trans (by gcongr)
      _ ≤ c * ((K + |σ 0|) * (1 + |y|)) * s + (K + |b 0|) * (1 + |y|) * s := by
          gcongr
          exacts [abs_le_growth hσ y, abs_le_growth hb y]
      _ = _ := by ring
  have hmono : ∀ {t t' : ℝ≥0}, t ≤ t' → cell s t ≤ cell s t' := fun htt' ↦
    Nat.sub_le_sub_right (Nat.ceil_mono (by gcongr)) 1
  obtain ⟨h1, h2⟩ := hchain s (corr φ b s) (fun k ↦ B ((k : ℕ) * s) ω)
    (fun k ↦ chain φ b x B s k ω) (cell s T) s.coe_nonneg
    (by exact_mod_cast cell_mul_le s T) hcorr
    (fun k hk ↦ hR' _ (le_trans (by gcongr) (cell_mul_le s T))) rfl fun k _ ↦ rfl
  exact ⟨fun t ht ↦ h1 _ (hmono ht), fun t t' htt' ht' ↦ h2 _ _ (hmono htt') (hmono ht')⟩

end SchemeBounds

/-! ### Existence -/

section Existence

private theorem abs_limsup_sub_limsup_le {a a' c : ℕ → ℝ} {M l : ℝ} (ha : ∀ n, |a n| ≤ M)
    (ha' : ∀ n, |a' n| ≤ M) (hc : ∀ n, |a n - a' n| ≤ c n) (hl : Tendsto c atTop (𝓝 l)) :
    |limsup a atTop - limsup a' atTop| ≤ l := by
  have key : ∀ {a a' : ℕ → ℝ}, (∀ n, |a n| ≤ M) → (∀ n, |a' n| ≤ M) →
      (∀ n, |a n - a' n| ≤ c n) → limsup a atTop ≤ limsup a' atTop + l := by
    intro a a' ha ha' hc
    have hbdd : ∀ {u : ℕ → ℝ}, (∀ n, |u n| ≤ M) → IsBoundedUnder (· ≤ ·) atTop u := fun hu ↦
      isBoundedUnder_of ⟨M, fun n ↦ (abs_le.1 (hu n)).2⟩
    have hcob : ∀ {u : ℕ → ℝ}, (∀ n, |u n| ≤ M) → IsCoboundedUnder (· ≤ ·) atTop u := fun hu ↦
      (isBoundedUnder_of ⟨-M, fun n ↦ (abs_le.1 (hu n)).1⟩ :
        IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [add_assoc, ← limsup_add_const atTop a' (l + ε) (hbdd ha') (hcob ha')]
    refine limsup_le_limsup ?_ (hcob ha) ?_
    · filter_upwards [hl.eventually (gt_mem_nhds (lt_add_of_pos_right l hε))] with n hn
      linarith [(abs_le.1 (hc n)).2]
    · exact isBoundedUnder_of ⟨M + (l + ε), fun n ↦ by
        linarith [(abs_le.1 (ha' n)).2]⟩
  rw [abs_le]
  have h1 := key ha ha' hc
  have h2 := key ha' ha fun n ↦ by rw [abs_sub_comm]; exact hc n
  constructor <;> linarith

private theorem tendsto_cell_mul {s : ℕ → ℝ≥0} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) (t : ℝ≥0) :
    Tendsto (fun n ↦ (cell (s n) t : ℝ≥0) * s n) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ t - s n) (h := fun _ ↦ t)
    (by simpa using (tendsto_const_nhds (x := t)).sub h0) tendsto_const_nhds (fun n ↦ ?_)
    fun n ↦ cell_mul_le _ _
  refine tsub_le_iff_right.2 ((le_cell_add_one_mul (hs n) t).trans_eq ?_)
  push_cast
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {σ b : ℝ → ℝ} {K : ℝ≥0}

private theorem eLpNorm_le_of_lintegral_sq_le {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {r : ℝ}
    (hr : 0 ≤ r) (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (r ^ 2)) :
    eLpNorm f 2 P ≤ ENNReal.ofReal r := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at h1
  rwa [← ENNReal.pow_le_pow_left_iff two_ne_zero, h1, ← ENNReal.ofReal_pow hr]

/-- The time steps of the approximations. -/
private noncomputable def mesh (n : ℕ) : ℝ≥0 := (1 / 4) ^ n

private theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

private theorem mesh_le_one (n : ℕ) : mesh n ≤ 1 :=
  pow_le_one₀ (by positivity) (by rw [div_le_one (by norm_num)]; norm_num)

private theorem mesh_anti : Antitone mesh :=
  pow_right_anti₀ (by positivity) (by rw [div_le_one (by norm_num)]; norm_num)

private theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by rw [div_lt_one (by norm_num)]; norm_num)

private theorem coe_mesh (n : ℕ) : (mesh n : ℝ) = ((1 / 2 : ℝ) ^ n) ^ 2 := by
  rw [mesh, ← pow_mul, mul_comm, pow_mul]
  push_cast
  norm_num

/-- The step processes of the scheme along the time steps `mesh n`. -/
private noncomputable def approx (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (x : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    ℝ≥0 → Ω → ℝ :=
  stepProcess (chain φ b x B (mesh n)) (mesh n)

/-- On a continuous path of the driving process, the upper limit of the approximations is
continuous in time. -/
private theorem continuous_limsup_approx {φ : ℝ → ℝ → ℝ} (hσ : LipschitzWith K σ)
    (hb : LipschitzWith K b) (h : IsFlow σ φ) (x : ℝ) {ω : Ω} (hc : Continuous fun t ↦ B t ω) :
    Continuous fun t ↦ limsup (fun n ↦ approx φ b x B n t ω) atTop := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  set X : ℝ≥0 → ℝ := fun t ↦ limsup (fun n ↦ approx φ b x B n t ω) atTop
  obtain ⟨C, hpath⟩ := exists_path_bound hσ hb h x hc (t₀ + 1)
  have hcell : ∀ r : ℝ≥0, Tendsto (fun n ↦ (cell (mesh n) r : ℝ≥0) * mesh n) atTop (𝓝 r) :=
    tendsto_cell_mul mesh_pos tendsto_mesh
  have hmod : ∀ t t', t ≤ t' → t' ≤ t₀ + 1 →
      |X t' - X t| ≤ C * (|(t' : ℝ) - t| + |B t' ω - B t ω|) := by
    intro t t' htt' ht'
    refine abs_limsup_sub_limsup_le (fun n ↦ (hpath _ (mesh_pos n) (mesh_le_one n)).1 t' ht')
      (fun n ↦ (hpath _ (mesh_pos n) (mesh_le_one n)).1 t (htt'.trans ht'))
      (fun n ↦ (hpath _ (mesh_pos n) (mesh_le_one n)).2 t t' htt' ht') ?_
    have h1 : ∀ r : ℝ≥0, Tendsto (fun n ↦ (cell (mesh n) r : ℝ) * mesh n) atTop (𝓝 r) := fun r ↦ by
      simpa [Function.comp_def] using (NNReal.continuous_coe.tendsto r).comp (hcell r)
    have h2 : ∀ r : ℝ≥0, Tendsto (fun n ↦ B ((cell (mesh n) r : ℕ) * mesh n) ω) atTop
        (𝓝 (B r ω)) := fun r ↦ (hc.tendsto r).comp (hcell r)
    rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast htt') : (0 : ℝ) ≤ t' - t)]
    exact (((h1 t').sub (h1 t)).add ((h2 t').sub (h2 t)).abs).const_mul C
  have hbd : Tendsto (fun t : ℝ≥0 ↦ C * (|(t : ℝ) - t₀| + |B t ω - B t₀ ω|)) (𝓝 t₀) (𝓝 0) := by
    have h1 : Continuous fun t : ℝ≥0 ↦ C * (|(t : ℝ) - t₀| + |B t ω - B t₀ ω|) := by fun_prop
    simpa using h1.tendsto t₀
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    dist_nonneg) ?_ hbd)
  filter_upwards [Iic_mem_nhds (lt_add_one t₀)] with t ht
  rw [Real.dist_eq]
  rcases le_total t t₀ with htt | htt
  · rw [abs_sub_comm, abs_sub_comm (t : ℝ), abs_sub_comm (B t ω)]
    exact hmod t t₀ htt (by simp)
  · exact hmod t₀ t htt ht

/-- Second moments pass to almost sure limits. -/
private theorem lintegral_sq_le_of_tendsto {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEMeasurable (f n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) {c : ℝ≥0∞}
    (hc : ∀ᶠ n in atTop, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ c) : ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P ≤ c :=
  calc ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = ∫⁻ ω, liminf (fun n ↦ ‖f n ω‖ₑ ^ 2) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact (((ENNReal.continuous_pow 2).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp hω)).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ (hf n).eNorm.pow_const 2
    _ ≤ c := liminf_le_of_frequently_le' hc.frequently

/-- Existence of an adapted solution all of whose paths are continuous. -/
private theorem exists_solution (hB : IsPreBrownianReal B P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hσ : LipschitzWith K σ) (hb : LipschitzWith K b) (x : ℝ) :
    ∃ X : ℝ≥0 → Ω → ℝ, Adapted F X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
      (∀ t, integrandDist P X (fun _ _ ↦ 0) t ≠ ∞) ∧
      ∀ t, ∀ᵐ ω ∂P, X t ω = rhs P F B σ b x X t ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨φ, h⟩ := exists_isFlow hσ
  set Z := approx φ b x B
  have hZp : ∀ n, IsProgressive F (Z n) := fun n ↦
    isProgressive_stepProcess (measurable_chain hBF hσ hb h x (mesh n))
  have hZm := fun n ↦ IsProgressive.measurable_toNNReal (hZp n)
  have hZt := fun n t ↦ aemeasurable_apply (P := P) (hZp n) t
  set X : ℝ≥0 → Ω → ℝ := fun t ω ↦ limsup (fun n ↦ Z n t ω) atTop
  have hXa : Adapted F X := fun t ↦ Measurable.limsup fun n ↦ (hZp n).adapted t
  have hXc : ∀ ω, Continuous fun t ↦ X t ω := fun ω ↦ continuous_limsup_approx hσ hb h x (hBc ω)
  have hXp := isProgressive_of_continuous hXa hXc
  have hXm := IsProgressive.measurable_toNNReal hXp
  -- the approximations are bounded, have small residuals and form a Cauchy sequence
  have hrate : ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ t ≤ T, ∫⁻ ω, ‖Z n t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C) ∧
      (∀ n, ∀ t ≤ T, ∫⁻ ω, ‖Z n t ω - rhs P F B σ b x (Z n) t ω‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (C * mesh n)) ∧
      ∀ N n m, N ≤ n → N ≤ m → ∀ t ≤ T,
        ∫⁻ ω, ‖Z n t ω - Z m t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * mesh N) := by
    intro T
    obtain ⟨C, hC, hsch⟩ := exists_scheme_bounds hB hBF hInd hσ hb h x T
    have h1 := fun n t ht ↦ (hsch _ (mesh_pos n) (mesh_le_one n) t ht).1
    have h2 := fun n t ht ↦ (hsch _ (mesh_pos n) (mesh_le_one n) t ht).2
    have hfin := fun n ↦ integrandDist_zero_ne_top (hZm n) (h1 n)
    set E := Real.exp (8 * K ^ 2 * (1 + T) * T)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    have hCE : C ≤ 8 * C * E := by nlinarith
    refine ⟨8 * C * E, by positivity, fun n t ht ↦ (h1 n t ht).trans
      (ENNReal.ofReal_le_ofReal hCE), fun n t ht ↦ (h2 n t ht).trans
      (ENNReal.ofReal_le_ofReal (by gcongr)), fun N n m hn hm t ht ↦ ?_⟩
    refine (lintegral_sub_sq_le_of_residual hB hBF hInd hσ hb x (hZp n) (hZp m) (hfin n) (hfin m)
      (by positivity) (by positivity) (h2 n) (h2 m) ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : (mesh n : ℝ) ≤ mesh N := by exact_mod_cast mesh_anti hn
    have h4 : (mesh m : ℝ) ≤ mesh N := by exact_mod_cast mesh_anti hm
    calc 4 * (C * mesh n + C * mesh m) * E ≤ 4 * (C * mesh N + C * mesh N) * E := by gcongr
      _ = 8 * C * E * mesh N := by ring
  -- almost sure convergence at each time
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n t ω) atTop (𝓝 (X t ω)) := by
    intro t
    obtain ⟨C, hC, -, -, hcau⟩ := hrate t
    have hsm := fun n ↦ (hZt n t).aestronglyMeasurable
    have h1 := Lp.ae_tendsto_of_cauchy_eLpNorm hsm one_le_two
      ((summable_geometric_two.mul_left (Real.sqrt C + 1)).tsum_ofReal_ne_top) fun N n m hn hm ↦ by
      refine (eLpNorm_le_of_lintegral_sq_le ((hsm n).sub (hsm m)) (r := Real.sqrt C *
        (1 / 2) ^ N) (by positivity) ?_).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; linarith))
      rw [mul_pow, Real.sq_sqrt hC, ← coe_mesh]
      exact hcau N n m hn hm t le_rfl
    filter_upwards [h1] with ω ⟨l, hl⟩
    rwa [show X t ω = l from hl.limsup_eq]
  have hXfin : ∀ t, integrandDist P X (fun _ _ ↦ 0) t ≠ ∞ := fun t ↦ by
    obtain ⟨C, -, h1, -⟩ := hrate t
    exact integrandDist_zero_ne_top hXm fun u hu ↦ lintegral_sq_le_of_tendsto (fun n ↦ hZt n u)
      (hlim u) (Eventually.of_forall fun n ↦ h1 n u hu)
  refine ⟨X, hXa, hXc, hXfin, fun t ↦ ?_⟩
  -- the equation, by passing to the limit
  obtain ⟨C, hC, h1, h2, h3⟩ := hrate t
  have hXZ : ∀ n, ∀ u ≤ t, ∫⁻ ω, ‖X u ω - Z n u ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * mesh n) :=
    fun n u hu ↦ lintegral_sq_le_of_tendsto (f := fun m ω ↦ Z m u ω - Z n u ω)
      (fun m ↦ (hZt m u).sub (hZt n u)) ((hlim u).mono fun ω hω ↦ hω.sub_const _)
      ((eventually_ge_atTop n).mono fun m hm ↦ h3 n m n hm le_rfl u hu)
  have hXt := aemeasurable_apply (P := P) hXp t
  have hrX := aemeasurable_rhs (P := P) (B := B) (σ := σ) hb x hXp t
  refine ae_eq_of_lintegral_sub_sq_eq_zero hXt hrX (le_zero_iff.1 ?_)
  set A : ℝ≥0∞ := 6 + 4 * (ENNReal.ofReal (2 * K ^ 2 * (1 + t)) * t)
  have hA : A ≠ ∞ := by finiteness
  have hbound : ∀ n, ∫⁻ ω, ‖X t ω - rhs P F B σ b x X t ω‖ₑ ^ 2 ∂P ≤
      A * ENNReal.ofReal (C * mesh n) := fun n ↦
    calc _ ≤ 2 * (ENNReal.ofReal (C * mesh n) + 2 * (ENNReal.ofReal (2 * K ^ 2 * (1 + t)) *
          (ENNReal.ofReal (C * mesh n) * t) + ENNReal.ofReal (C * mesh n))) := by
          refine (lintegral_sub_sq_le hXt (hZt n t)).trans ?_
          gcongr
          · exact hXZ n t le_rfl
          · refine (lintegral_sub_sq_le hrX
              (aemeasurable_rhs (B := B) (σ := σ) hb x (hZp n) t)).trans ?_
            gcongr
            · refine (lintegral_rhs_sub_sq_le hB hBF hInd hσ hb x hXp (hZp n) (hXfin t)
                (integrandDist_zero_ne_top (hZm n) (h1 n))).trans ?_
              gcongr
              exact integrandDist_le_mul hXm (hZm n) (hXZ n)
            · exact h2 n t le_rfl
      _ = A * ENNReal.ofReal (C * mesh n) := by ring
  have hzero : Tendsto (fun n ↦ A * ENNReal.ofReal (C * mesh n)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n ↦ C * (mesh n : ℝ)) atTop (𝓝 0) := by
      simpa using ((NNReal.continuous_coe.tendsto 0).comp tendsto_mesh).const_mul C
    simpa using ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto 0).comp h4)
      (Or.inr hA)
  exact ge_of_tendsto' hzero hbound

end Existence

/-- **Strong solutions of SDEs with Lipschitz coefficients.** Let `B` be a Brownian motion with
continuous paths for a filtration `F` (adapted, with increments independent of the past), and let
`σ, b : ℝ → ℝ` be Lipschitz. For every `x`, the equation
`X_t = x + ∫_0^t σ(X_s) dB_s + ∫_0^t b(X_s) ds` has a solution `X` that is adapted, has
continuous paths and satisfies `E ∫_0^t X_s² ds < ∞` for every `t`, and any two such solutions
are indistinguishable. The stochastic integral is the `L²` Itô integral
`ProbabilityTheory.itoIntegral` of the repository, whence the square-integrability condition on
the solution class. Le Gall, GTM 274, Chapter 8, section "The Lipschitz case" (pathwise uniqueness
and strong existence); I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*,
Section 5.2. -/
theorem sde_lipschitz_existsUnique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {σ b : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) (hb : LipschitzWith K b) (x : ℝ) :
    (∃ X : ℝ≥0 → Ω → ℝ, Adapted F X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
        (∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = x + itoIntegral P F B (fun u ω ↦ σ (X u ω)) t ω +
          ∫ u in (0 : ℝ)..t, b (X u.toNNReal ω)) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ,
        (Adapted F X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧
          (∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = x + itoIntegral P F B (fun u ω ↦ σ (X u ω)) t ω +
            ∫ u in (0 : ℝ)..t, b (X u.toNNReal ω)) →
        (Adapted F Y ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
          (∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖Y u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Y t ω = x + itoIntegral P F B (fun u ω ↦ σ (Y u ω)) t ω +
            ∫ u in (0 : ℝ)..t, b (Y u.toNNReal ω)) →
        ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hpre := hB.toIsPreBrownianReal
  constructor
  · obtain ⟨X, hXa, hXc, hX2, hXe⟩ := exists_solution hpre hBcont hBF hBindep hσ hb x
    exact ⟨X, hXa, hXc, by simpa only [integrandDist, sub_zero] using hX2, hXe⟩
  · rintro X Y ⟨hXa, hXc, hX2, hXe⟩ ⟨hYa, hYc, hY2, hYe⟩
    exact ae_eq_of_solution hpre hBF hBindep hσ hb x hXa hXc
      (by simpa only [integrandDist, sub_zero] using hX2) hXe hYa hYc
      (by simpa only [integrandDist, sub_zero] using hY2) hYe

end MathlibExt.Probability.LipschitzSDEWanted
