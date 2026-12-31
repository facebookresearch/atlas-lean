/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EquivariantPeriod.System
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The invariant line for the equivariant center

Writing `W = X + iY` transforms the nonlinear multiplier into a quadratic
system. Its coordinate `U = 1 + Y / a` satisfies a scalar linear equation.
On the line `U = 0` the other coordinate increases strictly, so no point
of that line can return. This puts the full period annulus on the side
`U > 0` by connectedness.
-/

open MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

namespace MathlibExt.Dynamics.EquivariantPeriod

variable {n k : ℕ} {x : ℝ → ℂ} {z : ℂ}

-- The derivative of a power stays in factored form even at a zero of the solution.
private lemma pow_deriv {f : ℝ → ℂ} {t : ℝ} {c : ℂ}
    (h : HasDerivAt f (f t * c) t) (j : ℕ) :
    HasDerivAt (fun s => f s ^ j) (f t ^ j * (j * c)) t := by
  apply (h.fun_pow j).congr_deriv
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

/-- A solution evolves by multiplying its current position by `W + i`.
This version separates radial growth and angular velocity. -/
public lemma solution_deriv (hx : IsSolution n k x) (t : ℝ) :
    HasDerivAt x (x t * (((W n k (x t)).re : ℂ) +
      Complex.I * ↑(1 + (W n k (x t)).im : ℝ))) t := by
  have he (w : ℂ) : (w.re : ℂ) + Complex.I * ↑(1 + w.im : ℝ) = w + Complex.I := by
    rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one,
      mul_comm Complex.I (w.im : ℂ), ← add_assoc, add_right_comm, Complex.re_add_im]
  rw [he]
  apply (hx t).congr_deriv
  unfold field W
  ring

-- The real and imaginary coordinates obey a closed quadratic system.
private lemma W_deriv (hx : IsSolution n k x) (t : ℝ) :
    HasDerivAt (fun s => W n k (x s))
      (W n k (x t) * ((m n k : ℂ) * (W n k (x t)).re +
        k * Complex.I * ↑(1 + (W n k (x t)).im : ℝ))) t := by
  let X := (W n k (x t)).re
  let V := 1 + (W n k (x t)).im
  have h : HasDerivAt x (x t * (↑X + Complex.I * ↑V)) t := solution_deriv hx t
  have hs : HasDerivAt (fun s => starRingEnd ℂ (x s))
      (starRingEnd ℂ (x t * (↑X + Complex.I * ↑V))) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  have hp : HasDerivAt (fun s => x s * starRingEnd ℂ (x s))
      (x t * starRingEnd ℂ (x t) * (2 * ↑X)) t := by
    apply (h.mul hs).congr_deriv
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    ring
  apply ((pow_deriv hp n).mul (pow_deriv h k)).congr_deriv
  change _ = ((x t * starRingEnd ℂ (x t)) ^ n * x t ^ k) *
    ((m n k : ℂ) * ↑X + k * Complex.I * ↑V)
  unfold m
  push_cast
  ring

private lemma X_deriv (hx : IsSolution n k x) (t : ℝ) :
    HasDerivAt (fun s => (W n k (x s)).re)
      ((m n k : ℝ) * (W n k (x t)).re ^ 2 -
        k * (W n k (x t)).im * (1 + (W n k (x t)).im)) t := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (W_deriv hx t)).congr_deriv
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma U_deriv (hn : 0 < n) (hk : 0 < k) (hx : IsSolution n k x) (t : ℝ) :
    HasDerivAt (fun s => U n k (x s))
      (U n k (x t) * (((m n k : ℝ) + k) * (W n k (x t)).re)) t := by
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (W_deriv hx t)
  apply ((hi.div_const (a n k)).const_add 1).congr_deriv
  simp only [Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im]
  have ha := (a_pos hn hk).ne'
  have hs : a n k * ((m n k : ℝ) + k) = k := by
    have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hpos).ne'
  unfold U
  field_simp
  linear_combination -(W n k (x t)).re * hs

/-- Along a global solution with positive indices, the level coordinate evolves by
a positive exponential factor. This also applies on the invariant line itself. -/
public lemma U_along_solution (hn : 0 < n) (hk : 0 < k) (hx : IsSolution n k x) (t : ℝ) :
    U n k (x t) = U n k (x 0) *
      Real.exp (((m n k : ℝ) + k) * ∫ s in (0 : ℝ)..t, (W n k (x s)).re) := by
  let p (s : ℝ) := (W n k (x s)).re
  let M (u : ℝ) := ((m n k : ℝ) + k) * ∫ s in (0 : ℝ)..u, p s
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun s =>
    (X_deriv hx s).continuousAt
  have hM (u : ℝ) : HasDerivAt M (((m n k : ℝ) + k) * p u) u :=
    (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 u)
      hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_mul _
  let H (u : ℝ) := U n k (x u) * Real.exp (-M u)
  have hH (u : ℝ) : HasDerivAt H 0 u := by
    apply ((U_deriv hn hk hx u).mul (hM u).neg.exp).congr_deriv
    unfold p
    ring
  have hc := is_const_of_deriv_eq_zero (f := H)
    (fun u => (hH u).differentiableAt) (fun u => (hH u).deriv) t 0
  have hzero : M 0 = 0 := by simp [M]
  unfold H at hc
  rw [hzero, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv,
    div_eq_iff (Real.exp_pos _).ne'] at hc
  exact hc

private lemma U_ne_zero_of_period (hn : 0 < n) (hk : 0 < k) {T : ℝ}
    (hz : HasPeriod n k z T) : U n k z ≠ 0 := by
  rintro he
  obtain ⟨hT, x, hx, h0, hreturn, _⟩ := hz
  have ha := a_pos hn hk
  have ha' : 0 < 1 - a n k := by linarith only [a_lt_half hn hk]
  have hY (t : ℝ) : (W n k (x t)).im = -a n k := by
    have hu := U_along_solution hn hk hx t
    rw [h0, he, zero_mul] at hu
    unfold U at hu
    have heq : (W n k (x t)).im / a n k = -1 := by linarith only [hu]
    simpa only [neg_one_mul] using (div_eq_iff ha.ne').mp heq
  have hmono : StrictMono (fun t => (W n k (x t)).re) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(X_deriv hx t).deriv, hY, ← sub_eq_add_neg]
    have hpos := mul_pos (mul_pos (show (0 : ℝ) < k from Nat.cast_pos.mpr hk) ha) ha'
    have hnonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m n k)) (sq_nonneg (W n k (x t)).re)
    linarith only [hpos, hnonneg]
  have hlt : (W n k (x 0)).re < (W n k (x T)).re := hmono hT
  rw [h0, hreturn] at hlt
  exact lt_irrefl _ hlt

/-- The period annulus of the origin stays on the positive side of the invariant line
for positive radial and angular indices. -/
public lemma U_pos_of_mem_periodAnnulus (hn : 0 < n) (hk : 0 < k)
    (hz : z ∈ periodAnnulus n k) : 0 < U n k z := by
  let S := {w : ℂ | w = 0 ∨ ∃ T, HasPeriod n k w T}
  have hz' : z ∈ connectedComponentIn S 0 := hz.1
  have h0 : (0 : ℂ) ∈ connectedComponentIn S 0 :=
    mem_connectedComponentIn (show (0 : ℂ) ∈ S from Or.inl rfl)
  apply lt_of_not_ge
  intro h
  have hle : 0 ≤ U n k 0 := by rw [U_zero n hk]; exact zero_le_one
  obtain ⟨w, hw, he⟩ := isPreconnected_connectedComponentIn.intermediate_value hz' h0
    (continuous_U n k).continuousOn (show (0 : ℝ) ∈ Set.Icc (U n k z) (U n k 0) from ⟨h, hle⟩)
  rcases connectedComponentIn_subset S 0 hw with rfl | ⟨T, hT⟩
  · exact one_ne_zero ((U_zero n hk).symm.trans he)
  · exact U_ne_zero_of_period hn hk hT he

end MathlibExt.Dynamics.EquivariantPeriod
