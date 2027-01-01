/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Newton systems with angle and length safeguards

For a finite-dimensional real inner product space and an angle threshold `0 ≤ θ < 1`, an
operator-norm bound ensures that sufficiently large shifts give a unique linear solve with the
required descent angle. For a nonzero operator `H`, searching the nonnegative shift grid therefore
terminates, even if some systems on the grid are singular. The threshold `θ = 1` is excluded: for
`H = diag(1, 2)` and `g = (1, 1)` no shift gives a solution exactly antiparallel to `g`.
This supplies Step 2 of Martínez–Andreani–Martínez, BMC Bioinformatics 8 (2007), 306,
Methods (2)–(4), doi:10.1186/1471-2105-8-306. The zero-operator case uses the steepest descent
solve with shift one because the source grid collapses. Scaling a short direction enforces
the stated length inequality, rather than reproducing the printed rescaling formula.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Optimization.ShiftedNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shifted operator `H + l I`. -/
def shifted (H : E →L[ℝ] E) (l : ℝ) : E →L[ℝ] E := H + l • ContinuousLinearMap.id ℝ E

@[simp] theorem shifted_apply (H : E →L[ℝ] E) (l : ℝ) (v : E) :
    shifted H l v = H v + l • v := rfl

/-- The inequality enforcing the angle with the negative gradient. -/
def DescentAngle (θ : ℝ) (g d : E) : Prop := ⟪g, d⟫ ≤ -θ * ‖g‖ * ‖d‖

/-- The candidate shift `k * ‖H‖ / 10` from Algorithm A1, including zero at `k = 0`. -/
noncomputable def shiftGrid (H : E →L[ℝ] E) (k : ℕ) : ℝ := (k : ℝ) * ‖H‖ / 10

/-- A valid shift has no null space and its actual solution satisfies the angle inequality.
An inconsistent or singular system is not a successful trial. -/
def ShiftWorks (H : E →L[ℝ] E) (g : E) (θ l : ℝ) : Prop :=
  Function.Injective (shifted H l) ∧ ∃ d, shifted H l d = -g ∧ DescentAngle θ g d

private theorem neg_opNorm_mul_sq_le_inner (H : E →L[ℝ] E) (d : E) :
    -(‖H‖ * ‖d‖ ^ 2) ≤ ⟪H d, d⟫ := by
  have h := (abs_real_inner_le_norm (H d) d).trans
    (mul_le_mul_of_nonneg_right (H.le_opNorm d) (norm_nonneg d))
  rw [mul_assoc, ← pow_two] at h
  linarith [neg_le_abs ⟪H d, d⟫]

private theorem shifted_quadratic_lower (H : E →L[ℝ] E) (l : ℝ) (d : E) :
    (l - ‖H‖) * ‖d‖ ^ 2 ≤ ⟪shifted H l d, d⟫ := by
  rw [shifted_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [neg_opNorm_mul_sq_le_inner H d]

/-- If the shift strictly exceeds the operator norm, the shifted linear map is injective. -/
theorem shifted_injective_of_norm_lt (H : E →L[ℝ] E) {l : ℝ} (hl : ‖H‖ < l) :
    Function.Injective (shifted H l) := by
  intro d e he
  apply sub_eq_zero.mp
  by_contra hn
  have hz : shifted H l (d - e) = 0 := by rw [map_sub, he, sub_self]
  have h : (l - ‖H‖) * ‖d - e‖ ^ 2 ≤ 0 := by
    simpa [hz] using shifted_quadratic_lower H l (d - e)
  exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hl) (sq_pos_of_pos (norm_pos_iff.mpr hn)))

/-- For `θ ≥ 0`, a shift `l > ‖H‖` with `θ (‖H‖ + l) ≤ l - ‖H‖` yields a unique solve and the
prescribed descent angle. For `0 ≤ θ < 1` every large enough `l` meets these bounds. -/
theorem shiftWorks_of_large [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (g : E)
    {θ l : ℝ} (hθ : 0 ≤ θ) (hl : ‖H‖ < l) (hc : θ * (‖H‖ + l) ≤ l - ‖H‖) :
    ShiftWorks H g θ l := by
  have hi := shifted_injective_of_norm_lt H hl
  have hsurj : Function.Surjective (shifted H l) :=
    (LinearMap.injective_iff_surjective (f := (shifted H l).toLinearMap)).mp hi
  obtain ⟨d, hd⟩ := hsurj (-g)
  refine ⟨hi, d, hd, ?_⟩
  have hl₀ := (norm_nonneg H).trans_lt hl
  have hg : ‖g‖ ≤ (‖H‖ + l) * ‖d‖ := by
    calc
      ‖g‖ = ‖shifted H l d‖ := by rw [hd, norm_neg]
      _ ≤ ‖H d‖ + ‖l • d‖ := by rw [shifted_apply]; exact norm_add_le _ _
      _ = ‖H d‖ + l * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hl₀.le]
      _ ≤ (‖H‖ + l) * ‖d‖ := by rw [add_mul]; exact add_le_add (H.le_opNorm d) le_rfl
  have hq := shifted_quadratic_lower H l d
  rw [hd, inner_neg_left] at hq
  unfold DescentAngle
  calc
    ⟪g, d⟫ ≤ -((l - ‖H‖) * ‖d‖ ^ 2) := by linarith
    _ ≤ -(θ * (‖H‖ + l) * ‖d‖ ^ 2) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    _ ≤ -θ * ‖g‖ * ‖d‖ := by
      have h := mul_le_mul_of_nonneg_left hg (mul_nonneg hθ (norm_nonneg d))
      nlinarith

/-- With nonzero `H` and `0 ≤ θ < 1`, the source's unbounded shift grid contains a successful
shift. The proof bounds the solve, rather than using an inverse of a possibly singular operator. -/
theorem exists_shiftGrid_works [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (g : E) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hH : H ≠ 0) : ∃ k, ShiftWorks H g θ (shiftGrid H k) := by
  let L := ((1 + θ) * ‖H‖ + 1) / (1 - θ)
  have hB : 0 < ‖H‖ := norm_pos_iff.mpr hH
  obtain ⟨k, hk⟩ := exists_nat_gt (10 * max ‖H‖ L / ‖H‖)
  have h := (div_lt_iff₀ hB).mp hk
  have hmax : max ‖H‖ L < shiftGrid H k := by
    unfold shiftGrid
    exact (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  refine ⟨k, shiftWorks_of_large H g hθ ((le_max_left _ _).trans_lt hmax) ?_⟩
  have hL : L < shiftGrid H k := (le_max_right _ _).trans_lt hmax
  have h' := (div_lt_iff₀ (sub_pos.mpr hθ₁)).mp hL
  linarith

/-- Select the least acceptable grid index, rejecting singular or misaligned candidates. -/
noncomputable def firstShiftIndex [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (g : E) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hH : H ≠ 0) : ℕ := by
  classical
  exact Nat.find (exists_shiftGrid_works H g hθ hθ₁ hH)

/-- The first shift works, and no earlier candidate works. -/
theorem firstShiftIndex_spec [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (g : E) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hH : H ≠ 0) :
    let k := firstShiftIndex H g hθ hθ₁ hH
    ShiftWorks H g θ (shiftGrid H k) ∧ ∀ j < k, ¬ ShiftWorks H g θ (shiftGrid H j) := by
  classical
  unfold firstShiftIndex
  let w := exists_shiftGrid_works H g hθ hθ₁ hH
  exact ⟨Nat.find_spec w, fun _ h => Nat.find_min w h⟩

/-- Return the shift and the unique raw direction solving the shifted equation. If `H = 0`,
use the exact solution `-g` at shift one instead of retrying the zero grid forever. -/
noncomputable def shiftedSolve [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (g : E) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) : ℝ × E := by
  classical
  exact if hH : H = 0 then (1, -g) else
    let k := firstShiftIndex H g hθ hθ₁ hH
    (shiftGrid H k, ((firstShiftIndex_spec H g hθ hθ₁ hH).1.2).choose)

/-- The solve at the zero operator is the ordinary negative gradient. -/
theorem shiftedSolve_zero [FiniteDimensional ℝ E] (g : E) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1) :
    shiftedSolve 0 g hθ hθ₁ = (1, -g) := by simp [shiftedSolve]

/-- The returned raw direction is the unique solution at the returned shift and satisfies the
angle test. Nonzero gradients cannot yield a zero raw direction. -/
theorem shiftedSolve_spec [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (g : E) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) :
    let z := shiftedSolve H g hθ hθ₁
    Function.Injective (shifted H z.1) ∧ shifted H z.1 z.2 = -g ∧ DescentAngle θ g z.2 := by
  classical
  by_cases hH : H = 0
  · subst H
    simp only [shiftedSolve_zero, shifted, zero_add, one_smul, ContinuousLinearMap.id_apply]
    refine ⟨fun _ _ h => h, trivial, ?_⟩
    rw [DescentAngle, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    have h := mul_le_mul_of_nonneg_right hθ₁.le (sq_nonneg ‖g‖)
    nlinarith
  · simp only [shiftedSolve, dite_eq_right hH]
    have h := (firstShiftIndex_spec H g hθ hθ₁ hH).1
    exact ⟨h.1, h.2.choose_spec⟩

/-- Rescale a nonzero direction only when it is shorter than `β ‖g‖`. The unscaled solve is
retained separately; after rescaling the direction need not solve the linear system. -/
noncomputable def safeguardLength (β : ℝ) (g d : E) : E := max 1 (β * ‖g‖ / ‖d‖) • d

/-- Rescaling a nonzero direction preserves the angle and gives the required lower bound on step
length. The zero direction stays zero, below that bound when `β ‖g‖ > 0`. -/
theorem safeguardLength_spec {θ β : ℝ} {g d : E} (hd : d ≠ 0) (ha : DescentAngle θ g d) :
    DescentAngle θ g (safeguardLength β g d) ∧ β * ‖g‖ ≤ ‖safeguardLength β g d‖ := by
  let s := max 1 (β * ‖g‖ / ‖d‖)
  have hs : 0 ≤ s := zero_le_one.trans (le_max_left _ _)
  have hnorm : ‖s • d‖ = s * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  have hd₀ := norm_pos_iff.mpr hd
  change DescentAngle θ g (s • d) ∧ β * ‖g‖ ≤ ‖s • d‖
  constructor
  · rw [DescentAngle, real_inner_smul_right, hnorm]
    have h := mul_le_mul_of_nonneg_left ha hs
    linarith
  · rw [hnorm, mul_comm s]
    simpa only [mul_comm ‖d‖ s] using (div_le_iff₀ hd₀).mp (le_max_right (1 : ℝ) _)

/-- An angle bound with `θ > 0` gives a strictly negative directional derivative for
nonzero `g` and `d`. -/
theorem DescentAngle.inner_neg {θ : ℝ} {g d : E} (ha : DescentAngle θ g d)
    (hθ : 0 < θ) (hg : g ≠ 0) (hd : d ≠ 0) : ⟪g, d⟫ < 0 :=
  ha.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ)
    (norm_pos_iff.mpr hg)) (norm_pos_iff.mpr hd))

end MathlibExt.Analysis.Optimization.ShiftedNewton
