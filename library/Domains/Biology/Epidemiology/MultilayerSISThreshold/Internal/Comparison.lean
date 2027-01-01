/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.CooperativeComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Barriers for perturbed SIS dynamics

The infected fractions `q` of an SIS model with a changing environment satisfy
`q' = A(t) q - diag(q) C(t) q` up to a nonnegative input, where the infection matrix `C(t)` is
nonnegative and `A(t) - C(t)` has nonnegative off-diagonal entries (`IsPerturbed`).

On a finite nonempty index set, let `C₀ ≥ 0` have a positive diagonal and let `0 < w ≤ 1`
entrywise. Suppose that, from a time `T ≥ 0` on, `A(t)` and `C(t)` are `Close` to `A₀` and `C₀` and
the input is small. Then explicit exponential multiples `r(t) w` that are ordered with `q` at time
`T` stay ordered with it: they lie above `q` if `A₀ w ≤ ρ diag(w) C₀ w` with `ρ ≥ 0`, and below `q`
if `A₀ w ≥ diag(w) C₀ w`. The quadratic term dominates the perturbation.

## Main results

* `IsPerturbed`: the differential inequalities satisfied by the infected fractions.
* `exists_upper_barrier`, `exists_lower_barrier`: explicit exponential barriers.
* `IsPerturbed.abs_sub_le`: a bound on `q'(t)` minus the limiting field, where `q'(t)` is required
  to be the derivative only for `t > 0`.

The comparison with a barrier is `CooperativeComparison.nonneg_of_mulVec_le_deriv` for the
difference of the two, which satisfies a linear differential inequality with nonnegative
off-diagonal coefficients because the infected fractions are at most `1`.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal

open Set Filter Matrix
open scoped Topology

variable {S : Type*} [Fintype S]

/-- Infected fractions `q`, continuous with values in `[0, 1]` on `[0, ∞)` and with derivative `q'`
at positive times, such that for every `t ≥ 0` the vector `q'(t)` lies between
`A(t) q - diag(q) C(t) q` and the same field plus the input `e(t)`, and `C(t)` is nonnegative and at
most `A(t)` off the diagonal. -/
structure IsPerturbed (A C : ℝ → Matrix S S ℝ) (e : ℝ → S → ℝ) (q q' : ℝ → S → ℝ) : Prop where
  cont : ∀ a, ContinuousOn (fun t => q t a) (Ici 0)
  deriv : ∀ t, 0 < t → ∀ a, HasDerivAt (fun t => q t a) (q' t a) t
  box : ∀ t, 0 ≤ t → ∀ a, q t a ∈ Icc (0 : ℝ) 1
  nonneg : ∀ t, 0 ≤ t → ∀ a b, 0 ≤ C t a b
  off : ∀ t, 0 ≤ t → ∀ a b, a ≠ b → C t a b ≤ A t a b
  lower : ∀ t, 0 ≤ t → ∀ a, (A t *ᵥ q t) a - q t a * (C t *ᵥ q t) a ≤ q' t a
  upper : ∀ t, 0 ≤ t → ∀ a, q' t a ≤ (A t *ᵥ q t) a - q t a * (C t *ᵥ q t) a + e t a

/-- Entrywise, `A` and `C` are within `ε` of `A₀` and `C₀`, and the input `e` is at most `ε`. -/
def Close (A₀ C₀ A C : Matrix S S ℝ) (e : S → ℝ) (ε : ℝ) : Prop :=
  (∀ a b, |A a b - A₀ a b| ≤ ε) ∧ (∀ a b, |C a b - C₀ a b| ≤ ε) ∧ ∀ a, e a ≤ ε

variable {A C : ℝ → Matrix S S ℝ} {e : ℝ → S → ℝ} {q q' : ℝ → S → ℝ}

-- The Metzler matrix that governs the difference of two solutions of the quadratic system.
private def diffMatrix [DecidableEq S] (A C : Matrix S S ℝ) (q w : S → ℝ) : Matrix S S ℝ :=
  fun a b => A a b - q a * C a b - if a = b then (C *ᵥ w) a else 0

private theorem diffMatrix_mulVec [DecidableEq S] (A C : Matrix S S ℝ) (q w u : S → ℝ) (a : S) :
    (diffMatrix A C q w *ᵥ u) a =
      (A *ᵥ u) a - q a * (C *ᵥ u) a - (C *ᵥ w) a * u a := by
  simp only [diffMatrix, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

private theorem sum_diffMatrix [DecidableEq S] (A C : Matrix S S ℝ) (q w : S → ℝ) (a : S) :
    ∑ b, diffMatrix A C q w a b = ∑ b, A a b - q a * ∑ b, C a b - (C *ᵥ w) a := by
  simp only [diffMatrix, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum]

private theorem comparison (h : IsPerturbed A C e q q') {T : ℝ} (hT : 0 ≤ T) {K : ℝ}
    (hK : ∀ t, T ≤ t → ∀ a, ∑ b, A t a b ≤ K) {y : ℝ → S → ℝ} (hy : ∀ t, T ≤ t → ∀ a, 0 ≤ y t a)
    (u du : ℝ → S → ℝ) (hu : ∀ a, ContinuousOn (fun t => u t a) (Ici T))
    (hd : ∀ t, T < t → ∀ a, HasDerivAt (fun t => u t a) (du t a) t)
    (h0 : ∀ a, 0 ≤ u T a)
    (hle : ∀ t, T ≤ t → ∀ a,
      (A t *ᵥ u t) a - q t a * (C t *ᵥ u t) a - (C t *ᵥ y t) a * u t a ≤ du t a) :
    ∀ t, T ≤ t → ∀ a, 0 ≤ u t a := by
  classical
  intro t ht a
  have key := CooperativeComparison.nonneg_of_mulVec_le_deriv (b := t - T) (C := K)
    (fun s => diffMatrix (A (T + s)) (C (T + s)) (q (T + s)) (y (T + s)))
    (fun s => u (T + s)) (fun s => du (T + s))
    (fun i => (hu i).comp (continuous_const.add continuous_id).continuousOn
      fun s hs => by simpa using hs.1)
    (fun s hs i => by
      have := (hd (T + s) (by linarith [hs.1]) i).comp_const_add T s
      simpa using this)
    (fun i => by simpa using h0 i)
    (fun s hs i => by
      rw [diffMatrix_mulVec]
      exact hle _ (by linarith [hs.1]) i)
    (fun s hs i j hij => by
      have h1 := h.off (T + s) (by linarith [hs.1]) i j hij
      have h2 := h.box (T + s) (by linarith [hs.1]) i
      have h3 := h.nonneg (T + s) (by linarith [hs.1]) i j
      simp only [diffMatrix, hij, ite_false, sub_zero]
      nlinarith [h2.1, h2.2])
    (fun s hs i => by
      have hs0 : 0 ≤ T + s := by linarith [hs.1]
      rw [sum_diffMatrix]
      have h1 : 0 ≤ q (T + s) i * ∑ b, C (T + s) i b :=
        mul_nonneg (h.box _ hs0 i).1 (Finset.sum_nonneg fun b _ => h.nonneg _ hs0 i b)
      have h2 : 0 ≤ (C (T + s) *ᵥ y (T + s)) i :=
        Finset.sum_nonneg fun b _ => mul_nonneg (h.nonneg _ hs0 i b) (hy _ (by linarith [hs.1]) b)
      linarith [hK (T + s) (by linarith [hs.1]) i])
    (t - T) ⟨by linarith, le_rfl⟩ a
  simpa using key

-- If `r(t) w` is a supersolution from time `T` on and `q(T) ≤ r(T) w`, then `q(t) ≤ r(t) w` for
-- every `t ≥ T`.
private theorem IsPerturbed.le_of_super (h : IsPerturbed A C e q q') {T : ℝ} (hT : 0 ≤ T) {K : ℝ}
    (hK : ∀ t, T ≤ t → ∀ a, ∑ b, A t a b ≤ K) {r r' : ℝ → ℝ} {w : S → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hr0 : ∀ t, T ≤ t → 0 ≤ r t) (hr : ∀ t, T ≤ t → HasDerivAt r (r' t) t)
    (h0 : ∀ a, q T a ≤ r T * w a)
    (hsup : ∀ t, T ≤ t → ∀ a,
      r t * (A t *ᵥ w) a - r t ^ 2 * (w a * (C t *ᵥ w) a) + e t a ≤ r' t * w a) :
    ∀ t, T ≤ t → ∀ a, q t a ≤ r t * w a := by
  intro t ht a
  have := comparison h hT hK (y := fun t a => r t * w a)
    (fun t ht a => mul_nonneg (hr0 t ht) (hw a))
    (fun t a => r t * w a - q t a) (fun t a => r' t * w a - q' t a)
    (fun a t ht => (((hr t ht).continuousAt.continuousWithinAt).mul_const (w a)).sub
      (((h.cont a) t (hT.trans ht)).mono (Ici_subset_Ici.2 hT)))
    (fun t ht a => ((hr t ht.le).mul_const (w a)).sub (h.deriv t (hT.trans_lt ht) a))
    (fun a => sub_nonneg.2 (h0 a))
    (fun t ht a => by
      have h1 := hsup t ht a
      have h2 := h.upper t (hT.trans ht) a
      have e1 : (A t *ᵥ fun b => r t * w b - q t b) a = r t * (A t *ᵥ w) a - (A t *ᵥ q t) a := by
        have : (fun b => r t * w b - q t b) = r t • w - q t := by ext b; simp
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul]; simp
      have e2 : (C t *ᵥ fun b => r t * w b - q t b) a = r t * (C t *ᵥ w) a - (C t *ᵥ q t) a := by
        have : (fun b => r t * w b - q t b) = r t • w - q t := by ext b; simp
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul]; simp
      have e3 : (C t *ᵥ fun b => r t * w b) a = r t * (C t *ᵥ w) a := by
        have : (fun b => r t * w b) = r t • w := by ext b; simp
        rw [this, Matrix.mulVec_smul]; simp
      rw [e1, e2, e3]
      nlinarith)
    t ht a
  linarith

-- If `r(t) w` is a subsolution from time `T` on and `r(T) w ≤ q(T)`, then `r(t) w ≤ q(t)` for
-- every `t ≥ T`.
private theorem IsPerturbed.ge_of_sub (h : IsPerturbed A C e q q') {T : ℝ} (hT : 0 ≤ T) {K : ℝ}
    (hK : ∀ t, T ≤ t → ∀ a, ∑ b, A t a b ≤ K) {r r' : ℝ → ℝ} {w : S → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hr0 : ∀ t, T ≤ t → 0 ≤ r t) (hr : ∀ t, T ≤ t → HasDerivAt r (r' t) t)
    (h0 : ∀ a, r T * w a ≤ q T a)
    (hsub : ∀ t, T ≤ t → ∀ a,
      r' t * w a ≤ r t * (A t *ᵥ w) a - r t ^ 2 * (w a * (C t *ᵥ w) a)) :
    ∀ t, T ≤ t → ∀ a, r t * w a ≤ q t a := by
  intro t ht a
  have := comparison h hT hK (y := fun t a => r t * w a)
    (fun t ht a => mul_nonneg (hr0 t ht) (hw a))
    (fun t a => q t a - r t * w a) (fun t a => q' t a - r' t * w a)
    (fun a t ht => (((h.cont a) t (hT.trans ht)).mono (Ici_subset_Ici.2 hT)).sub
      (((hr t ht).continuousAt.continuousWithinAt).mul_const (w a)))
    (fun t ht a => (h.deriv t (hT.trans_lt ht) a).sub ((hr t ht.le).mul_const (w a)))
    (fun a => sub_nonneg.2 (h0 a))
    (fun t ht a => by
      have h1 := hsub t ht a
      have h2 := h.lower t (hT.trans ht) a
      have e1 : (A t *ᵥ fun b => q t b - r t * w b) a = (A t *ᵥ q t) a - r t * (A t *ᵥ w) a := by
        have : (fun b => q t b - r t * w b) = q t - r t • w := by ext b; simp
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul]; simp
      have e2 : (C t *ᵥ fun b => q t b - r t * w b) a = (C t *ᵥ q t) a - r t * (C t *ᵥ w) a := by
        have : (fun b => q t b - r t * w b) = q t - r t • w := by ext b; simp
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul]; simp
      have e3 : (C t *ᵥ fun b => r t * w b) a = r t * (C t *ᵥ w) a := by
        have : (fun b => r t * w b) = r t • w := by ext b; simp
        rw [this, Matrix.mulVec_smul]; simp
      rw [e1, e2, e3]
      nlinarith)
    t ht a
  linarith

/-! ### Closeness estimates -/

-- For `w ≥ 0` with sum `W`, moving a matrix by `ε` in each entry moves `M w` by at most `ε W`.
private theorem abs_mulVec_sub_le {M M₀ : Matrix S S ℝ} {ε : ℝ} (h : ∀ a b, |M a b - M₀ a b| ≤ ε)
    {w : S → ℝ} (hw : ∀ a, 0 ≤ w a) (a : S) : |(M *ᵥ w) a - (M₀ *ᵥ w) a| ≤ ε * ∑ b, w b := by
  have : (M *ᵥ w) a - (M₀ *ᵥ w) a = ∑ b, (M a b - M₀ a b) * w b := by
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [this, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw b)]
  exact mul_le_mul_of_nonneg_right (h a b) (hw b)

/-- At a time `t ≥ 0` with `Close A₀ C₀ (A t) (C t) (e t) ε`, each of the `n` coordinates of the
supplied vector `q'(t)` of a perturbed solution differs from that of `A₀ q - diag(q) C₀ q` by at
most `(2 n + 1) ε`. -/
theorem IsPerturbed.abs_sub_le (h : IsPerturbed A C e q q') {A₀ C₀ : Matrix S S ℝ} {t ε : ℝ}
    (ht : 0 ≤ t) (hclose : Close A₀ C₀ (A t) (C t) (e t) ε) (a : S) :
    |q' t a - ((A₀ *ᵥ q t) a - q t a * (C₀ *ᵥ q t) a)| ≤ (2 * Fintype.card S + 1) * ε := by
  have hq : ∀ b, 0 ≤ q t b := fun b => (h.box t ht b).1
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hclose.1 a a)
  have hsum : ∑ b, q t b ≤ Fintype.card S := by
    refine (Finset.sum_le_sum fun b _ => (h.box t ht b).2).trans ?_
    simp
  have hW : ε * ∑ b, q t b ≤ Fintype.card S * ε := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsum hε
  have h1 := abs_le.1 ((abs_mulVec_sub_le hclose.1 hq a).trans hW)
  have h2 := abs_le.1 ((abs_mulVec_sub_le hclose.2.1 hq a).trans hW)
  have h3 := h.lower t ht a
  have h4 := h.upper t ht a
  have h5 := hclose.2.2 a
  have h6 : |q t a * ((C t *ᵥ q t) a - (C₀ *ᵥ q t) a)| ≤ Fintype.card S * ε := by
    rw [abs_mul, abs_of_nonneg (hq a)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.box t ht a).2).trans (abs_le.2 h2)
  have h7 := abs_le.1 h6
  rw [mul_sub] at h7
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem sum_le_of_close {M M₀ : Matrix S S ℝ} {ε : ℝ} (h : ∀ a b, |M a b - M₀ a b| ≤ ε)
    (a : S) : ∑ b, M a b ≤ ∑ a, ∑ b, (|M₀ a b| + ε) := by
  have h1 : ∑ b, M a b ≤ ∑ b, (|M₀ a b| + ε) := Finset.sum_le_sum fun b _ => by
    have := (abs_le.1 (h a b)).2
    linarith [le_abs_self (M₀ a b)]
  refine h1.trans (Finset.single_le_sum (f := fun a => ∑ b, (|M₀ a b| + ε)) (fun c _ => ?_)
    (Finset.mem_univ a))
  exact Finset.sum_nonneg fun b _ =>
    add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (h c b))

omit [Fintype S] in
-- A finite nonempty family of positive reals has a positive lower bound.
private theorem exists_pos_forall_le [Finite S] [Nonempty S] {f : S → ℝ} (hf : ∀ a, 0 < f a) :
    ∃ c > 0, ∀ a, c ≤ f a := by
  obtain ⟨a, ha⟩ := Finite.exists_min f
  exact ⟨f a, hf a, ha⟩

private theorem mulVec_pos_of_diag {C₀ : Matrix S S ℝ} (hC₀ : ∀ a b, 0 ≤ C₀ a b)
    (hCd : ∀ a, 0 < C₀ a a) {w : S → ℝ} (hw : ∀ a, 0 < w a) (a : S) : 0 < (C₀ *ᵥ w) a :=
  Finset.sum_pos' (fun b _ => mul_nonneg (hC₀ a b) (hw b).le)
    ⟨a, Finset.mem_univ a, mul_pos (hCd a) (hw a)⟩

private theorem hasDerivAt_exp_barrier (c R κ T t : ℝ) :
    HasDerivAt (fun t => c + R * Real.exp (-(κ * (t - T))))
      (-(κ * (R * Real.exp (-(κ * (t - T)))))) t := by
  have h1 : HasDerivAt (fun t => -(κ * (t - T))) (-κ) t := by
    simpa using (((hasDerivAt_id' t).sub_const T).const_mul κ).fun_neg
  convert ((h1.exp.const_mul R).const_add c) using 1
  ring

private theorem exp_barrier_mem {κ T t : ℝ} (hκ : 0 < κ) (ht : T ≤ t) :
    0 < Real.exp (-(κ * (t - T))) ∧ Real.exp (-(κ * (t - T))) ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith)⟩

-- One coordinate of the upper barrier `r w` with `r = ρ + θ + u`: here `x`, `y`, `d` and `P` are
-- the coordinates of `A w`, `C w`, the input and `C₀ w`.
private theorem upper_barrier_coordinate {c θ u ρ r₁ ε W m v P x y d : ℝ} (hc : 0 ≤ c)
    (hθ : 0 ≤ θ) (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (hr : ρ + θ + u ≤ r₁) (hεW : 0 ≤ ε * W)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hmv : m ≤ v) (hP : c ≤ P) (hx : x ≤ ρ * (v * P) + ε * W)
    (hy : P - ε * W ≤ y) (hd : d ≤ ε)
    (hB : ε * (r₁ * W + r₁ ^ 2 * W + 1) = m * c * θ ^ 2) :
    (ρ + θ + u) * x - (ρ + θ + u) ^ 2 * (v * y) + d ≤ -(c * θ * u) * v := by
  have hr0 : 0 ≤ ρ + θ + u := add_nonneg (add_nonneg hρ hθ) hu
  have h1 : (ρ + θ + u) * x ≤ (ρ + θ + u) * (ρ * (v * P)) + r₁ * (ε * W) := by
    have h2 := mul_le_mul_of_nonneg_left hx hr0
    have h3 := mul_le_mul_of_nonneg_right hr hεW
    rw [mul_add] at h2
    linarith only [h2, h3]
  have h2 : (ρ + θ + u) ^ 2 * (v * P) - r₁ ^ 2 * (ε * W) ≤ (ρ + θ + u) ^ 2 * (v * y) := by
    have h3 := mul_le_mul_of_nonneg_left hy hv
    have h4 := mul_le_mul_of_nonneg_right hv1 hεW
    have h5 : v * P - ε * W ≤ v * y := by linarith only [h3, h4]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (ρ + θ + u))
    have h7 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr 2) hεW
    linarith only [h6, h7]
  -- the quadratic damping
  have h3 : c * θ * (θ + u) * v ≤ (ρ + θ + u) * (θ + u) * (v * P) := by
    have h4 : θ * (θ + u) ≤ (ρ + θ + u) * (θ + u) :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ, hu]) (add_nonneg hθ hu)
    have h5 : c * v ≤ v * P := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hP hv
    calc c * θ * (θ + u) * v = θ * (θ + u) * (c * v) := by ring
      _ ≤ (ρ + θ + u) * (θ + u) * (v * P) := mul_le_mul h4 h5 (mul_nonneg hc hv)
          (mul_nonneg hr0 (add_nonneg hθ hu))
  have h4 : m * c * θ ^ 2 ≤ c * θ ^ 2 * v := by
    have := mul_le_mul_of_nonneg_right hmv (mul_nonneg hc (sq_nonneg θ))
    linarith only [this]
  linarith only [h1, h2, h3, h4, hd, hB]

/-- **Exponential upper barrier.** On a finite nonempty index set, let `C₀ ≥ 0` have a positive
diagonal and let `w` have entries in `(0, 1]` and `A₀ w ≤ ρ diag(w) C₀ w` with `ρ ≥ 0`. For `θ > 0`
and `R ≥ 0` there are `ε, κ > 0` such that every perturbed solution that is `Close` to `A₀`, `C₀` up
to `ε` from a time `T ≥ 0` on and has `q(T) ≤ (ρ + θ + R) w` satisfies
`q(t) ≤ (ρ + θ + R e^{-κ (t - T)}) w` for `t ≥ T`. -/
theorem exists_upper_barrier [Nonempty S] {A₀ C₀ : Matrix S S ℝ} {w : S → ℝ} (hw : ∀ a, 0 < w a)
    (hw1 : ∀ a, w a ≤ 1) (hC₀ : ∀ a b, 0 ≤ C₀ a b) (hCd : ∀ a, 0 < C₀ a a) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ a, (A₀ *ᵥ w) a ≤ ρ * (w a * (C₀ *ᵥ w) a)) {θ : ℝ} (hθ : 0 < θ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ ε > 0, ∃ κ > 0, ∀ {A C : ℝ → Matrix S S ℝ} {e : ℝ → S → ℝ} {q q' : ℝ → S → ℝ},
      IsPerturbed A C e q q' → ∀ T, 0 ≤ T →
      (∀ t, T ≤ t → Close A₀ C₀ (A t) (C t) (e t) ε) →
      (∀ a, q T a ≤ (ρ + θ + R) * w a) →
      ∀ t, T ≤ t → ∀ a, q t a ≤ (ρ + θ + R * Real.exp (-(κ * (t - T)))) * w a := by
  obtain ⟨m, hm, hmw⟩ := exists_pos_forall_le hw
  obtain ⟨c, hc, hcw⟩ := exists_pos_forall_le (mulVec_pos_of_diag hC₀ hCd hw)
  have hW0 : 0 ≤ ∑ b, w b := Finset.sum_nonneg fun b _ => (hw b).le
  have hB0 : 0 < (ρ + θ + R) * ∑ b, w b + (ρ + θ + R) ^ 2 * ∑ b, w b + 1 := by positivity
  obtain ⟨ε, hε, hεB⟩ : ∃ ε > 0, ε * ((ρ + θ + R) * ∑ b, w b + (ρ + θ + R) ^ 2 * ∑ b, w b + 1) =
      m * c * θ ^ 2 := ⟨m * c * θ ^ 2 / _, div_pos (by positivity) hB0, div_mul_cancel₀ _ hB0.ne'⟩
  refine ⟨ε, hε, c * θ, mul_pos hc hθ, fun {A C e q q'} h T hT hclose h0 => ?_⟩
  have hexp := fun t ht => exp_barrier_mem (T := T) (t := t) (mul_pos hc hθ) ht
  refine h.le_of_super hT (fun t ht a => sum_le_of_close (hclose t ht).1 a) (fun a => (hw a).le)
    (fun t ht => add_nonneg (add_nonneg hρ hθ.le) (mul_nonneg hR (hexp t ht).1.le))
    (fun t _ => hasDerivAt_exp_barrier (ρ + θ) R (c * θ) T t) (fun a => by simpa using h0 a) ?_
  intro t ht a
  have h1 := (abs_le.1 (abs_mulVec_sub_le (hclose t ht).1 (fun a => (hw a).le) a)).2
  have h2 := (abs_le.1 (abs_mulVec_sub_le (hclose t ht).2.1 (fun a => (hw a).le) a)).1
  refine upper_barrier_coordinate hc.le hθ.le (mul_nonneg hR (hexp t ht).1.le) hρ
    (add_le_add le_rfl (mul_le_of_le_one_right hR (hexp t ht).2)) (mul_nonneg hε.le hW0) (hw a).le
    (hw1 a) (hmw a) (hcw a) ?_ ?_ ((hclose t ht).2.2 a) hεB
  · linarith only [h1, hA a]
  · linarith only [h2]

-- One coordinate of the lower barrier `r w` with `r = 1 - θ - u`: here `x`, `y` and `P` are the
-- coordinates of `A w`, `C w` and `C₀ w`.
private theorem lower_barrier_coordinate {c θ u r₀ ε W m v P x y : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hu : 0 ≤ u) (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ 1 - θ - u) (hεW : 0 ≤ ε * W) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (hmv : m ≤ v) (hP : c ≤ P) (hx : v * P - ε * W ≤ x) (hy : y ≤ P + ε * W)
    (hB : ε * (2 * W) ≤ m * c * θ) :
    c * r₀ * u * v ≤ (1 - θ - u) * x - (1 - θ - u) ^ 2 * (v * y) := by
  obtain ⟨r, hrdef⟩ : ∃ r, r = 1 - θ - u := ⟨_, rfl⟩
  rw [← hrdef] at hr ⊢
  have hr0 : 0 ≤ r := hr₀.trans hr
  have hr1 : 0 ≤ 1 - r := by linarith only [hrdef, hθ, hu]
  have h1 := mul_le_mul_of_nonneg_left hx hr0
  have h2 : r ^ 2 * (v * y) ≤ r ^ 2 * (v * P) + r * (ε * W) := by
    have h3 := mul_le_mul_of_nonneg_left hy hv
    have h4 := mul_le_mul_of_nonneg_right hv1 hεW
    have h5 : v * y ≤ v * P + ε * W := by linarith only [h3, h4]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg r)
    have h7 : r ^ 2 * (ε * W) ≤ r * (ε * W) := by
      refine mul_le_mul_of_nonneg_right ?_ hεW
      have := mul_nonneg hr0 hr1
      linarith only [this]
    linarith only [h6, h7]
  -- the logistic growth outweighs the perturbation
  have h3 : r * (1 - r) * (c * v) ≤ r * (1 - r) * (v * P) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr0 hr1)
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hP hv
  have h4 : r * (ε * (2 * W)) ≤ r * (c * θ * v) := by
    refine mul_le_mul_of_nonneg_left (hB.trans ?_) hr0
    have := mul_le_mul_of_nonneg_right hmv (mul_nonneg hc hθ)
    linarith only [this]
  have h5 : r₀ * (c * u * v) ≤ r * (c * u * v) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (mul_nonneg hc hu) hv)
  have h6 : r * (1 - r) * (c * v) - r * (c * θ * v) = r * (c * u * v) := by
    have : 1 - r = θ + u := by linarith only [hrdef]
    rw [this]
    ring
  linarith only [h1, h2, h3, h4, h5, h6]

/-- **Exponential lower barrier.** On a finite nonempty index set, let `C₀ ≥ 0` have a positive
diagonal and let `w` have entries in `(0, 1]` and `A₀ w ≥ diag(w) C₀ w`. For `θ > 0` there is
`ε > 0` such that, for every `r₀ ∈ (0, 1 - θ]` and some `κ > 0` depending on it, every perturbed
solution that is `Close` to `A₀`, `C₀` up to `ε` from a time `T ≥ 0` on and has `q(T) ≥ r₀ w`
satisfies `q(t) ≥ (1 - θ - (1 - θ - r₀) e^{-κ (t - T)}) w` for `t ≥ T`. -/
theorem exists_lower_barrier [Nonempty S] {A₀ C₀ : Matrix S S ℝ} {w : S → ℝ} (hw : ∀ a, 0 < w a)
    (hw1 : ∀ a, w a ≤ 1) (hC₀ : ∀ a b, 0 ≤ C₀ a b) (hCd : ∀ a, 0 < C₀ a a)
    (hA : ∀ a, w a * (C₀ *ᵥ w) a ≤ (A₀ *ᵥ w) a) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, ∀ r₀, 0 < r₀ → r₀ ≤ 1 - θ → ∃ κ > 0,
      ∀ {A C : ℝ → Matrix S S ℝ} {e : ℝ → S → ℝ} {q q' : ℝ → S → ℝ},
      IsPerturbed A C e q q' → ∀ T, 0 ≤ T →
      (∀ t, T ≤ t → Close A₀ C₀ (A t) (C t) (e t) ε) →
      (∀ a, r₀ * w a ≤ q T a) →
      ∀ t, T ≤ t → ∀ a,
        (1 - θ - (1 - θ - r₀) * Real.exp (-(κ * (t - T)))) * w a ≤ q t a := by
  obtain ⟨m, hm, hmw⟩ := exists_pos_forall_le hw
  obtain ⟨c, hc, hcw⟩ := exists_pos_forall_le (mulVec_pos_of_diag hC₀ hCd hw)
  have hW0 : 0 ≤ ∑ b, w b := Finset.sum_nonneg fun b _ => (hw b).le
  have hB0 : 0 < 2 * ∑ b, w b + 1 := by positivity
  obtain ⟨ε, hε, hεB⟩ : ∃ ε > 0, ε * (2 * ∑ b, w b) ≤ m * c * θ := by
    refine ⟨m * c * θ / (2 * ∑ b, w b + 1), div_pos (by positivity) hB0, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hB0]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  refine ⟨ε, hε, fun r₀ hr₀ hr₀1 => ⟨c * r₀, mul_pos hc hr₀, ?_⟩⟩
  intro A C e q q' h T hT hclose h0
  have hR : 0 ≤ 1 - θ - r₀ := sub_nonneg.2 hr₀1
  have hexp := fun t ht => exp_barrier_mem (T := T) (t := t) (mul_pos hc hr₀) ht
  have hr : ∀ t, T ≤ t →
      r₀ ≤ 1 - θ - (1 - θ - r₀) * Real.exp (-(c * r₀ * (t - T))) := fun t ht => by
    linarith only [mul_le_of_le_one_right hR (hexp t ht).2]
  refine h.ge_of_sub hT (r := fun t => 1 - θ - (1 - θ - r₀) * Real.exp (-(c * r₀ * (t - T))))
    (r' := fun t => c * r₀ * ((1 - θ - r₀) * Real.exp (-(c * r₀ * (t - T)))))
    (fun t ht a => sum_le_of_close (hclose t ht).1 a) (fun a => (hw a).le)
    (fun t ht => hr₀.le.trans (hr t ht)) (fun t _ => ?_) (fun a => by simpa using h0 a) ?_
  · have h1 := hasDerivAt_exp_barrier (1 - θ) (-(1 - θ - r₀)) (c * r₀) T t
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    ring
  · intro t ht a
    have h1 := (abs_le.1 (abs_mulVec_sub_le (hclose t ht).1 (fun a => (hw a).le) a)).1
    have h2 := (abs_le.1 (abs_mulVec_sub_le (hclose t ht).2.1 (fun a => (hw a).le) a)).2
    refine lower_barrier_coordinate hc.le hθ.le (mul_nonneg hR (hexp t ht).1.le) hr₀.le (hr t ht)
      (mul_nonneg hε.le hW0) (hw a).le (hw1 a) (hmw a) (hcw a) ?_ ?_ hεB
    · linarith only [h1, hA a]
    · linarith only [h2]

end Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal
