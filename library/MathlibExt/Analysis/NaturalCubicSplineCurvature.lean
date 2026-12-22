/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Interpolation.NaturalCubicSpline
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The natural cubic spline minimizes curvature

A natural cubic spline has the least integral of the squared second derivative
among twice continuously differentiable interpolants of the same knot data.

## Main results

- `MathlibExt.Interpolation.integral_sq_iteratedDerivWithin_le_of_isNaturalCubicSpline`:
  the curvature bound.

## References

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.2,
Theorem 3.22 and its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf.
-/

@[expose] public section

namespace MathlibExt.Interpolation

open Polynomial MeasureTheory
open scoped Topology

/-- Polynomial evaluation is twice continuously differentiable. -/
private theorem contDiff_poly_two (p : ℝ[X]) :
    ContDiff ℝ 2 (fun x : ℝ => p.eval x) := by
  simpa using Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) p 2

/-- Polynomial evaluation is continuously differentiable. -/
private theorem contDiff_poly_one (p : ℝ[X]) :
    ContDiff ℝ 1 (fun x : ℝ => p.eval x) := by
  simpa using Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) p 1

/-- The second iterated derivative of polynomial evaluation. -/
private theorem iteratedDeriv_two_poly_eval (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv 2 (fun x => p.eval x) x = (p.derivative.derivative).eval x := by
  have h1 : deriv (fun x => p.eval x) = fun x => p.derivative.eval x :=
    funext fun y => Polynomial.deriv p
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1]
  exact Polynomial.deriv p.derivative

/-- For a cubic piece, the third derivative is constant. -/
private theorem poly_third_deriv_eq_coeff {p : ℝ[X]} (hd : p.natDegree ≤ 3) (x : ℝ) :
    (p.derivative.derivative.derivative).eval x
      = (p.derivative.derivative.derivative).coeff 0 := by
  have h1 : p.derivative.natDegree ≤ 2 := by
    have h := Polynomial.natDegree_derivative_le p
    omega
  have h2 : p.derivative.derivative.natDegree ≤ 1 := by
    have h := Polynomial.natDegree_derivative_le p.derivative
    omega
  have h3 : p.derivative.derivative.derivative.natDegree = 0 := by
    have h := Polynomial.natDegree_derivative_le p.derivative.derivative
    omega
  nth_rewrite 1 [Polynomial.eq_C_of_natDegree_eq_zero h3]
  exact Polynomial.eval_C

/-- The interpolation error is `C^2` on each closed piece interval. -/
private theorem contDiffOn_err_piece {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (ht : StrictMono t)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (i : Fin (n + 1)) :
    ContDiffOn ℝ 2 (fun x => f x - s x) (Set.Icc (t i.castSucc) (t i.succ)) := by
  have hsub : Set.Icc (t i.castSucc) (t i.succ)
      ⊆ Set.Icc (t 0) (t (Fin.last (n + 1))) :=
    Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  have hfs : ContDiffOn ℝ 2 s (Set.Icc (t i.castSucc) (t i.succ)) :=
    (contDiff_poly_two (p i)).contDiffOn.congr (fun x hx => hps i hx)
  exact (hf.mono hsub).sub hfs

/-- The interpolation error vanishes at every knot. -/
private theorem err_eq_zero_at_knots {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    (hy : ∀ j, s (t j) = f (t j)) (j : Fin (n + 2)) :
    (fun x => f x - s x) (t j) = 0 := by
  change f (t j) - s (t j) = 0
  rw [hy j, sub_self]

/-- On one piece, the cross term integrates to boundary data. -/
private theorem piece_cross_integral {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (i : Fin (n + 1))
    (hαβ : t i.castSucc < t i.succ)
    (hd : (p i).natDegree ≤ 3)
    (he : ContDiffOn ℝ 2 (fun x => f x - s x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (heα : (fun x => f x - s x) (t i.castSucc) = 0)
    (heβ : (fun x => f x - s x) (t i.succ) = 0) :
    (∫ x in (t i.castSucc)..(t i.succ),
      (p i).derivative.derivative.eval x
        * iteratedDerivWithin 2 (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) x)
    = (p i).derivative.derivative.eval (t i.succ)
        * derivWithin (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) (t i.succ)
      - (p i).derivative.derivative.eval (t i.castSucc)
        * derivWithin (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) (t i.castSucc) := by
  set J : Set ℝ := Set.Icc (t i.castSucc) (t i.succ) with hJdef
  set Q : ℝ[X] := (p i).derivative.derivative with hQdef
  set P : ℝ → ℝ := fun x => Q.eval x with hPdef
  set D : ℝ → ℝ := derivWithin (fun x => f x - s x) J with hDdef
  set E : ℝ → ℝ := iteratedDerivWithin 2 (fun x => f x - s x) J with hEdef
  set c : ℝ := Q.derivative.coeff 0 with hcdef
  set g : ℝ → ℝ := fun x => P x * D x with hgdef
  change (∫ x in (t i.castSucc)..(t i.succ), P x * E x)
    = P (t i.succ) * D (t i.succ) - P (t i.castSucc) * D (t i.castSucc)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hαβ
  have hD1 : ContDiffOn ℝ 1 D J := he.derivWithin hJ (m := 1) (by decide)
  have hP1 : ContDiffOn ℝ 1 P J := (contDiff_poly_one Q).contDiffOn
  have hg1 : ContDiffOn ℝ 1 g J := hP1.mul hD1
  have hED : E = derivWithin D J := by
    rw [hEdef, hDdef, show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
      iteratedDerivWithin_one]
  have hderiv : ∀ x ∈ J, derivWithin g J x = c * D x + P x * E x := by
    intro x hx
    have hP : DifferentiableWithinAt ℝ P J x := Q.differentiableWithinAt
    have hD : DifferentiableWithinAt ℝ D J x :=
      (hD1.differentiableOn (by decide)) x hx
    have hmul := derivWithin_fun_mul hP hD
    have hPx : derivWithin P J x = Q.derivative.eval x :=
      Q.derivWithin (hJ.uniqueDiffWithinAt hx)
    have hcx : Q.derivative.eval x = c := poly_third_deriv_eq_coeff hd x
    have hDx : derivWithin D J x = E x := (congrFun hED x).symm
    rw [hgdef, hmul, hPx, hcx, hDx]
  have hDcont : ContinuousOn D J := hD1.continuousOn
  have hIntD : IntervalIntegrable D volume (t i.castSucc) (t i.succ) :=
    hDcont.intervalIntegrable_of_Icc hαβ.le
  have hIntcD : IntervalIntegrable (fun x => c * D x) volume (t i.castSucc)
      (t i.succ) :=
    hIntD.const_mul c
  have hEcont : ContinuousOn E J :=
    he.continuousOn_iteratedDerivWithin (m := 2) (by decide) hJ
  have hPEcont : ContinuousOn (fun x => P x * E x) J :=
    (Q.continuous.continuousOn).mul hEcont
  have hIntPE : IntervalIntegrable (fun x => P x * E x) volume (t i.castSucc)
      (t i.succ) :=
    hPEcont.intervalIntegrable_of_Icc hαβ.le
  have hFTCg : (∫ x in (t i.castSucc)..(t i.succ), derivWithin g J x)
      = g (t i.succ) - g (t i.castSucc) :=
    intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hg1 hαβ.le
  have hsplit : (∫ x in (t i.castSucc)..(t i.succ), derivWithin g J x)
      = (∫ x in (t i.castSucc)..(t i.succ), c * D x)
        + ∫ x in (t i.castSucc)..(t i.succ), P x * E x := by
    rw [← intervalIntegral.integral_add hIntcD hIntPE]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le hαβ.le] at hx
    exact hderiv x ⟨hx.1.le, hx.2⟩
  have hFTCe : (∫ x in (t i.castSucc)..(t i.succ), D x)
      = (fun x => f x - s x) (t i.succ) - (fun x => f x - s x) (t i.castSucc) :=
    intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc (he.of_le (by decide))
      hαβ.le
  have hcD : (∫ x in (t i.castSucc)..(t i.succ), c * D x) = 0 := by
    rw [intervalIntegral.integral_const_mul, hFTCe, heβ, heα, sub_zero, mul_zero]
  have hmain : (∫ x in (t i.castSucc)..(t i.succ), P x * E x)
      = g (t i.succ) - g (t i.castSucc) := by
    linarith [hFTCg, hsplit, hcD]
  rw [hgdef] at hmain
  exact hmain

/-- The outer knots are strictly ordered. -/
private theorem knots_lt_endpoints {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : StrictMono t) :
    t 0 < t (Fin.last (n + 1)) := ht Fin.last_pos

/-- Points of an open piece lie strictly inside the outer interval. -/
private theorem open_piece_mem_interior {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : StrictMono t)
    (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    t 0 < x ∧ x < t (Fin.last (n + 1)) := by
  have ha : t 0 ≤ t i.castSucc := ht.monotone (Fin.zero_le _)
  have hb : t i.succ ≤ t (Fin.last (n + 1)) := ht.monotone (Fin.le_last _)
  exact ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩

/-- On the open piece, the spline's second derivative is the polynomial's. -/
private theorem spline_second_on_open_piece {n : ℕ} {t : Fin (n + 2) → ℝ} {s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (ht : StrictMono t)
    (hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
      = (p i).derivative.derivative.eval x := by
  obtain ⟨hax, hxb⟩ := open_piece_mem_interior ht i hx
  have hxI : x ∈ Set.Icc (t 0) (t (Fin.last (n + 1))) := ⟨hax.le, hxb.le⟩
  have hmem : Set.Icc (t i.castSucc) (t i.succ) ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have h_eq : s =ᶠ[𝓝 x] fun x => (p i).eval x :=
    (hps i).eventuallyEq_of_mem hmem
  have hs_at : ContDiffAt ℝ 2 s x :=
    (contDiff_poly_two (p i)).contDiffAt.congr_of_eventuallyEq h_eq
  have hUI : UniqueDiffOn ℝ (Set.Icc (t 0) (t (Fin.last (n + 1)))) :=
    uniqueDiffOn_Icc (knots_lt_endpoints ht)
  have hiter : iteratedDeriv 2 s x = iteratedDeriv 2 (fun x => (p i).eval x) x :=
    (h_eq.iteratedDeriv 2).eq_of_nhds
  calc iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
      = iteratedDeriv 2 s x := iteratedDerivWithin_eq_iteratedDeriv hUI hs_at hxI
    _ = iteratedDeriv 2 (fun x => (p i).eval x) x := hiter
    _ = (p i).derivative.derivative.eval x := iteratedDeriv_two_poly_eval (p i) x

/-- On the open piece, the error's second derivative splits. -/
private theorem err_second_on_open_piece {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (ht : StrictMono t)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    iteratedDerivWithin 2 (fun x => f x - s x)
        (Set.Icc (t i.castSucc) (t i.succ)) x
      = iteratedDeriv 2 f x - (p i).derivative.derivative.eval x := by
  obtain ⟨hax, hxb⟩ := open_piece_mem_interior ht i hx
  have hmem : Set.Icc (t i.castSucc) (t i.succ) ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hf_at : ContDiffAt ℝ 2 f x :=
    hf.contDiffAt (Icc_mem_nhds hax hxb)
  have h_ee : (fun x => f x - s x) =ᶠ[𝓝 x] fun x => f x - (p i).eval x :=
    Filter.eventuallyEq_of_mem hmem (fun y hy => by
      rw [hps i hy])
  have he_at : ContDiffAt ℝ 2 (fun x => f x - s x) x :=
    (hf_at.sub (contDiff_poly_two (p i)).contDiffAt).congr_of_eventuallyEq h_ee
  have hUJ : UniqueDiffOn ℝ (Set.Icc (t i.castSucc) (t i.succ)) :=
    uniqueDiffOn_Icc (ht (Fin.castSucc_lt_succ (i := i)))
  have hxJ : x ∈ Set.Icc (t i.castSucc) (t i.succ) := ⟨hx.1.le, hx.2.le⟩
  have hiter : iteratedDeriv 2 (fun x => f x - s x) x
      = iteratedDeriv 2 (fun x => f x - (p i).eval x) x :=
    (h_ee.iteratedDeriv 2).eq_of_nhds
  have hsub : iteratedDeriv 2 (fun x => f x - (p i).eval x) x
      = iteratedDeriv 2 f x - iteratedDeriv 2 (fun x => (p i).eval x) x :=
    iteratedDeriv_fun_sub hf_at (contDiff_poly_two (p i)).contDiffAt
  calc iteratedDerivWithin 2 (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) x
      = iteratedDeriv 2 (fun x => f x - s x) x :=
        iteratedDerivWithin_eq_iteratedDeriv hUJ he_at hxJ
    _ = iteratedDeriv 2 (fun x => f x - (p i).eval x) x := hiter
    _ = iteratedDeriv 2 f x - iteratedDeriv 2 (fun x => (p i).eval x) x := hsub
    _ = iteratedDeriv 2 f x - (p i).derivative.derivative.eval x := by
        rw [iteratedDeriv_two_poly_eval]

/-- On the open piece, `f`'s within second derivative is the global one. -/
private theorem func_second_on_open_piece {n : ℕ} {t : Fin (n + 2) → ℝ} {f : ℝ → ℝ}
    (ht : StrictMono t)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (i : Fin (n + 1)) {x : ℝ} (_hx : x ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
      = iteratedDeriv 2 f x := by
  obtain ⟨hax, hxb⟩ := open_piece_mem_interior ht i _hx
  have hxI : x ∈ Set.Icc (t 0) (t (Fin.last (n + 1))) := ⟨hax.le, hxb.le⟩
  have hUI : UniqueDiffOn ℝ (Set.Icc (t 0) (t (Fin.last (n + 1)))) :=
    uniqueDiffOn_Icc (knots_lt_endpoints ht)
  exact iteratedDerivWithin_eq_iteratedDeriv hUI
    (hf.contDiffAt (Icc_mem_nhds hax hxb)) hxI

/-- Each piece integral of the cross term equals its boundary data. -/
private theorem piece_integral_eq_boundary {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (ht : StrictMono t)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hd : ∀ i, (p i).natDegree ≤ 3)
    (hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (hy : ∀ j, s (t j) = f (t j))
    (i : Fin (n + 1)) :
    (∫ x in (t i.castSucc)..(t i.succ),
      iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
        * (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
          - iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x))
    = (p i).derivative.derivative.eval (t i.succ)
        * derivWithin (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) (t i.succ)
      - (p i).derivative.derivative.eval (t i.castSucc)
        * derivWithin (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) (t i.castSucc) := by
  have hαβ : t i.castSucc < t i.succ := ht (Fin.castSucc_lt_succ (i := i))
  have he : ContDiffOn ℝ 2 (fun x => f x - s x)
      (Set.Icc (t i.castSucc) (t i.succ)) :=
    contDiffOn_err_piece ht hf hps i
  have heα : (fun x => f x - s x) (t i.castSucc) = 0 :=
    err_eq_zero_at_knots hy i.castSucc
  have heβ : (fun x => f x - s x) (t i.succ) = 0 :=
    err_eq_zero_at_knots hy i.succ
  have hcongr : Set.EqOn
      (fun x => iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
        * (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
          - iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x))
      (fun x => (p i).derivative.derivative.eval x
        * iteratedDerivWithin 2 (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) x)
      (Set.Ioo (t i.castSucc) (t i.succ)) := by
    intro x hx
    have hS := spline_second_on_open_piece ht hps i hx
    have hE := err_second_on_open_piece ht hf hps i hx
    have hF := func_second_on_open_piece ht hf i hx
    change _ * _ = _ * _
    rw [hS]
    congr 1
    rw [hF]
    exact hE.symm
  rw [intervalIntegral.integral_congr_Ioo_of_le hαβ.le hcongr]
  exact piece_cross_integral i hαβ (hd i) he heα heβ

/-- The global integrands are integrable on each piece. -/
private theorem piece_integrable {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (ht : StrictMono t)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (i : Fin (n + 1)) :
    IntervalIntegrable
      (fun x => iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
        * (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
          - iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x))
      volume (t i.castSucc) (t i.succ)
    ∧ IntervalIntegrable
      (fun x => (iteratedDerivWithin 2 s
        (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2)
      volume (t i.castSucc) (t i.succ)
    ∧ IntervalIntegrable
      (fun x => (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
        - iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2)
      volume (t i.castSucc) (t i.succ) := by
  have hαβ : t i.castSucc < t i.succ := ht (Fin.castSucc_lt_succ (i := i))
  have he : ContDiffOn ℝ 2 (fun x => f x - s x)
      (Set.Icc (t i.castSucc) (t i.succ)) :=
    contDiffOn_err_piece ht hf hps i
  have hEcont : ContinuousOn
      (iteratedDerivWithin 2 (fun x => f x - s x)
        (Set.Icc (t i.castSucc) (t i.succ)))
      (Set.Icc (t i.castSucc) (t i.succ)) :=
    he.continuousOn_iteratedDerivWithin (m := 2) (by decide)
      (uniqueDiffOn_Icc hαβ)
  have hPcont : ContinuousOn (fun x => (p i).derivative.derivative.eval x)
      (Set.Icc (t i.castSucc) (t i.succ)) :=
    ((p i).derivative.derivative).continuous.continuousOn
  have hdiff : ∀ x ∈ Set.Ioo (t i.castSucc) (t i.succ),
      iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
        - iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
      = iteratedDerivWithin 2 (fun x => f x - s x)
        (Set.Icc (t i.castSucc) (t i.succ)) x := by
    intro x hx
    have hS := spline_second_on_open_piece ht hps i hx
    have hE := err_second_on_open_piece ht hf hps i hx
    have hF := func_second_on_open_piece ht hf i hx
    rw [hF, hS]
    exact hE.symm
  have hSU : Set.EqOn
      (fun x => iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
        * (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
          - iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x))
      (fun x => (p i).derivative.derivative.eval x
        * iteratedDerivWithin 2 (fun x => f x - s x)
          (Set.Icc (t i.castSucc) (t i.succ)) x)
      (Set.Ioo (t i.castSucc) (t i.succ)) := by
    intro x hx
    change _ * _ = _ * _
    rw [hdiff x hx, spline_second_on_open_piece ht hps i hx]
  have hS2 : Set.EqOn
      (fun x => (iteratedDerivWithin 2 s
        (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2)
      (fun x => ((p i).derivative.derivative.eval x) ^ 2)
      (Set.Ioo (t i.castSucc) (t i.succ)) := by
    intro x hx
    change _ ^ 2 = _ ^ 2
    rw [spline_second_on_open_piece ht hps i hx]
  have hG2 : Set.EqOn
      (fun x => (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x
        - iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2)
      (fun x => (iteratedDerivWithin 2 (fun x => f x - s x)
        (Set.Icc (t i.castSucc) (t i.succ)) x) ^ 2)
      (Set.Ioo (t i.castSucc) (t i.succ)) := by
    intro x hx
    change _ ^ 2 = _ ^ 2
    rw [hdiff x hx]
  have huIoo : Set.uIoo (t i.castSucc) (t i.succ)
      = Set.Ioo (t i.castSucc) (t i.succ) :=
    Set.uIoo_of_le hαβ.le
  refine ⟨?_, ?_, ?_⟩
  · exact ((hPcont.mul hEcont).intervalIntegrable_of_Icc hαβ.le).congr_uIoo
      (fun x hx => by rw [huIoo] at hx; exact (hSU hx).symm)
  · exact ((hPcont.pow 2).intervalIntegrable_of_Icc hαβ.le).congr_uIoo
      (fun x hx => by rw [huIoo] at hx; exact (hS2 hx).symm)
  · exact ((hEcont.pow 2).intervalIntegrable_of_Icc hαβ.le).congr_uIoo
      (fun x hx => by rw [huIoo] at hx; exact (hG2 hx).symm)

/-- Telescoping over the pieces via `Finset.sum_range_sub`. -/
private theorem telescope_range {m : ℕ} (R L : Fin (m + 1) → ℝ)
    (hmatch : ∀ j : Fin m, R j.castSucc = L j.succ) :
    ∑ j : Fin (m + 1), (R j - L j) = R (Fin.last m) - L 0 := by
  set F : ℕ → ℝ := fun k => if h : k < m + 1 then L ⟨k, h⟩ else R (Fin.last m) with hF
  have hF_at : ∀ k (hk : k < m + 1), F k = L ⟨k, hk⟩ := by
    intro k hk
    simp only [hF]
    rw [dite_eq_left hk]
  have hF0 : F 0 = L 0 := by
    rw [hF_at 0 (Nat.zero_lt_succ m)]
    congr 1
  have hFN : F (m + 1) = R (Fin.last m) := by
    simp only [hF]
    rw [dite_eq_right (lt_irrefl (m + 1))]
  have hper : ∀ i : Fin (m + 1), R i - L i = F (↑i + 1) - F ↑i := by
    intro i
    by_cases hi : ↑i < m
    · have hlt : ↑i + 1 < m + 1 := Nat.succ_lt_succ hi
      have hFi : F ↑i = L i := by
        rw [hF_at ↑i i.isLt]
      have hFi1 : F (↑i + 1) = L (⟨↑i, hi⟩ : Fin m).succ := by
        rw [hF_at (↑i + 1) hlt]
        congr 1
      have ecast : (⟨↑i, hi⟩ : Fin m).castSucc = i := by
        rw [Fin.castSucc_mk]
      have hR : R i = L (⟨↑i, hi⟩ : Fin m).succ := by
        have h := hmatch ⟨↑i, hi⟩
        rwa [ecast] at h
      rw [hFi1, hFi, hR]
    · have hlast : i = Fin.last m := Fin.eq_last_of_not_lt hi
      have hval : ↑i = m := by
        have hlt := i.isLt
        omega
      have hFi : F ↑i = L i := by
        rw [hF_at ↑i i.isLt]
      have hFi1 : F (↑i + 1) = R i := by
        have e : ↑i + 1 = m + 1 := by omega
        rw [e, hFN, hlast]
      rw [hFi1, hFi]
  have hcongr : (∑ j : Fin (m + 1), (R j - L j))
      = ∑ j : Fin (m + 1), (F (↑j + 1) - F ↑j) :=
    Finset.sum_congr rfl (fun j _ => hper j)
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k => F (k + 1) - F k) _,
    Finset.sum_range_sub, hFN, hF0]

/-- Splitting the integral over the pieces via adjacent-interval lemmas. -/
private theorem split_integral_range {n : ℕ} {t : Fin (n + 2) → ℝ} {g : ℝ → ℝ}
    (h : ∀ j : Fin (n + 1), IntervalIntegrable g volume (t j.castSucc) (t j.succ)) :
    IntervalIntegrable g volume (t 0) (t (Fin.last (n + 1))) ∧
    (∫ x in (t 0)..(t (Fin.last (n + 1))), g x)
      = ∑ j : Fin (n + 1), ∫ x in (t j.castSucc)..(t j.succ), g x := by
  set a : ℕ → ℝ := fun k => t ⟨min k (n + 1), by omega⟩ with ha
  have e0 : (⟨min 0 (n + 1), by omega⟩ : Fin (n + 2)) = 0 := by
    apply Fin.ext_iff.mpr
    change min 0 (n + 1) = (0 : Fin (n + 2)).val
    have h0 : (0 : Fin (n + 2)).val = 0 := Fin.val_zero _
    rw [h0]
    omega
  have eN : (⟨min (n + 1) (n + 1), by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
    apply Fin.ext_iff.mpr
    change min (n + 1) (n + 1) = (Fin.last (n + 1)).val
    have hlast : (Fin.last (n + 1)).val = n + 1 := Fin.val_last _
    rw [hlast]
    omega
  have ecast : ∀ k (hk : k < n + 1),
      (⟨min k (n + 1), by omega⟩ : Fin (n + 2)) = (⟨k, hk⟩ : Fin (n + 1)).castSucc := by
    intro k hk
    apply Fin.ext_iff.mpr
    change min k (n + 1) = ((⟨k, hk⟩ : Fin (n + 1)).castSucc).val
    rw [Fin.val_castSucc]
    change min k (n + 1) = k
    omega
  have esucc : ∀ k (hk : k < n + 1),
      (⟨min (k + 1) (n + 1), by omega⟩ : Fin (n + 2)) = (⟨k, hk⟩ : Fin (n + 1)).succ := by
    intro k hk
    apply Fin.ext_iff.mpr
    change min (k + 1) (n + 1) = ((⟨k, hk⟩ : Fin (n + 1)).succ).val
    rw [Fin.val_succ]
    change min (k + 1) (n + 1) = k + 1
    omega
  have ha0 : a 0 = t 0 := by
    simp only [ha]
    rw [e0]
  have haN : a (n + 1) = t (Fin.last (n + 1)) := by
    simp only [ha]
    rw [eN]
  have hak : ∀ k (hk : k < n + 1), a k = t (⟨k, hk⟩ : Fin (n + 1)).castSucc := by
    intro k hk
    simp only [ha]
    rw [ecast k hk]
  have hak1 : ∀ k (hk : k < n + 1), a (k + 1) = t (⟨k, hk⟩ : Fin (n + 1)).succ := by
    intro k hk
    simp only [ha]
    rw [esucc k hk]
  have hpiece : ∀ k < n + 1, IntervalIntegrable g volume (a k) (a (k + 1)) := by
    intro k hk
    rw [hak k hk, hak1 k hk]
    exact h ⟨k, hk⟩
  have hInt : IntervalIntegrable g volume (a 0) (a (n + 1)) :=
    IntervalIntegrable.trans_iterate hpiece
  have hsum : ∑ k ∈ Finset.range (n + 1), ∫ x in (a k)..(a (k + 1)), g x
      = ∫ x in (a 0)..(a (n + 1)), g x :=
    intervalIntegral.sum_integral_adjacent_intervals hpiece
  rw [ha0, haN] at hInt hsum
  refine ⟨hInt, ?_⟩
  have hcongr : (∑ j : Fin (n + 1), ∫ x in (t j.castSucc)..(t j.succ), g x)
      = ∑ k ∈ Finset.range (n + 1), ∫ x in (a k)..(a (k + 1)), g x := by
    have h1 : ∀ j : Fin (n + 1),
        (∫ x in (t j.castSucc)..(t j.succ), g x)
          = (fun k => ∫ x in (a k)..(a (k + 1)), g x) ↑j := by
      intro j
      change (∫ x in (t j.castSucc)..(t j.succ), g x)
        = ∫ x in (a ↑j)..(a (↑j + 1)), g x
      rw [hak ↑j j.isLt, hak1 ↑j j.isLt]
    calc (∑ j : Fin (n + 1), ∫ x in (t j.castSucc)..(t j.succ), g x)
        = ∑ j : Fin (n + 1), (fun k => ∫ x in (a k)..(a (k + 1)), g x) ↑j :=
          Finset.sum_congr rfl (fun j _ => h1 j)
      _ = ∑ k ∈ Finset.range (n + 1), ∫ x in (a k)..(a (k + 1)), g x :=
          Fin.sum_univ_eq_sum_range (fun k => ∫ x in (a k)..(a (k + 1)), g x) (n + 1)
  rw [hcongr]
  exact hsum.symm

/-- The one-sided derivative of the error within a closed piece, at a point of the
piece strictly inside the outer interval, is `f' x - (p i)' x`. -/
private theorem err_derivWithin_eq {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (ht : StrictMono t)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (i : Fin (n + 1)) (x : ℝ)
    (hx : x ∈ Set.Icc (t i.castSucc) (t i.succ))
    (hax : t 0 < x) (hxb : x < t (Fin.last (n + 1))) :
    derivWithin (fun x => f x - s x) (Set.Icc (t i.castSucc) (t i.succ)) x
      = deriv f x - (p i).derivative.eval x := by
  have hJ : UniqueDiffOn ℝ (Set.Icc (t i.castSucc) (t i.succ)) :=
    uniqueDiffOn_Icc (ht (Fin.castSucc_lt_succ (i := i)))
  have hsub : Set.Icc (t i.castSucc) (t i.succ)
      ⊆ Set.Icc (t 0) (t (Fin.last (n + 1))) :=
    Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  have hfD : DifferentiableWithinAt ℝ f (Set.Icc (t i.castSucc) (t i.succ)) x :=
    ((hf.mono hsub).differentiableOn (by decide)) x hx
  have hsC : ContDiffOn ℝ 2 s (Set.Icc (t i.castSucc) (t i.succ)) :=
    (contDiff_poly_two (p i)).contDiffOn.congr (fun y hy => hps i hy)
  have hsD : DifferentiableWithinAt ℝ s (Set.Icc (t i.castSucc) (t i.succ)) x :=
    (hsC.differentiableOn (by decide)) x hx
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (Icc_mem_nhds hax hxb)).differentiableAt (by decide)
  rw [derivWithin_fun_sub hfD hsD]
  congr 1
  · exact DifferentiableAt.derivWithin hdiff (hJ.uniqueDiffWithinAt hx)
  · have hcongr : derivWithin s (Set.Icc (t i.castSucc) (t i.succ)) x
        = derivWithin (fun x => (p i).eval x)
          (Set.Icc (t i.castSucc) (t i.succ)) x :=
      derivWithin_congr (hps i) (hps i hx)
    rw [hcongr]
    exact (p i).derivWithin (hJ.uniqueDiffWithinAt hx)

/-- Boundary data match at interior knots. -/
private theorem boundary_match {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    {p : Fin (n + 1) → ℝ[X]} (ht : StrictMono t)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)))
    (hj : ∀ i : Fin n,
      (p i.castSucc).derivative.eval (t i.succ.castSucc)
        = (p i.succ).derivative.eval (t i.succ.castSucc)
      ∧ (p i.castSucc).derivative.derivative.eval (t i.succ.castSucc)
        = (p i.succ).derivative.derivative.eval (t i.succ.castSucc))
    (j : Fin n) :
    (p j.castSucc).derivative.derivative.eval (t j.castSucc.succ)
        * derivWithin (fun x => f x - s x)
          (Set.Icc (t j.castSucc.castSucc) (t j.castSucc.succ)) (t j.castSucc.succ)
      = (p j.succ).derivative.derivative.eval (t j.succ.castSucc)
        * derivWithin (fun x => f x - s x)
          (Set.Icc (t j.succ.castSucc) (t j.succ.succ)) (t j.succ.castSucc) := by
  have hidx : j.castSucc.succ = j.succ.castSucc := Fin.succ_castSucc j
  have hxEq : t j.castSucc.succ = t j.succ.castSucc := congrArg t hidx
  have hxL_mem : t j.castSucc.succ
      ∈ Set.Icc (t j.castSucc.castSucc) (t j.castSucc.succ) :=
    ⟨ht.monotone (Fin.castSucc_lt_succ (i := j.castSucc)).le, le_rfl⟩
  have hxR_mem : t j.succ.castSucc
      ∈ Set.Icc (t j.succ.castSucc) (t j.succ.succ) :=
    ⟨le_rfl, ht.monotone (Fin.castSucc_lt_succ (i := j.succ)).le⟩
  have h0ltL : (0 : Fin (n + 2)) < j.castSucc.succ :=
    lt_of_le_of_lt (Fin.zero_le _) (Fin.castSucc_lt_succ (i := j.castSucc))
  have h0ltR : (0 : Fin (n + 2)) < j.succ.castSucc := by
    have h := Fin.castSucc_lt_succ (i := j.castSucc)
    rw [Fin.succ_castSucc j] at h
    exact lt_of_le_of_lt (Fin.zero_le _) h
  have hltL : j.castSucc.succ < Fin.last (n + 1) := by
    rw [hidx]
    exact lt_of_lt_of_le (Fin.castSucc_lt_succ (i := j.succ)) (Fin.le_last _)
  have hltR : j.succ.castSucc < Fin.last (n + 1) :=
    lt_of_lt_of_le (Fin.castSucc_lt_succ (i := j.succ)) (Fin.le_last _)
  have hDl := err_derivWithin_eq ht hf hps j.castSucc (t j.castSucc.succ)
    hxL_mem (ht h0ltL) (ht hltL)
  have hDr := err_derivWithin_eq ht hf hps j.succ (t j.succ.castSucc)
    hxR_mem (ht h0ltR) (ht hltR)
  have hcEq : (p j.castSucc).derivative.eval (t j.succ.castSucc)
      = (p j.succ).derivative.eval (t j.succ.castSucc) := (hj j).1
  have hPEq : (p j.castSucc).derivative.derivative.eval (t j.succ.castSucc)
      = (p j.succ).derivative.derivative.eval (t j.succ.castSucc) := (hj j).2
  rw [hDl, hDr, hxEq, hcEq, hPEq]

/-- **The natural cubic spline minimizes curvature.** If `f` is twice continuously
differentiable on the closed interval from the first to the last knot and `s` is
a natural cubic spline interpolating `f` at the strictly increasing knots `t`,
then the integral of the squared second derivative of `s` is at most that of `f`.
Both second derivatives are taken within this interval, so the endpoint derivatives
are one-sided and no regularity outside the interval is required.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.2,
Theorem 3.22 and its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem integral_sq_iteratedDerivWithin_le_of_isNaturalCubicSpline
    {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hs : IsNaturalCubicSpline t (fun j => f (t j)) s) :
    (∫ x in (t 0)..(t (Fin.last (n + 1))),
      (iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2) ≤
    ∫ x in (t 0)..(t (Fin.last (n + 1))),
      (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2 := by
  rw [isNaturalCubicSpline_iff] at hs
  obtain ⟨ht, p, hp, hy, hj, hl, hr⟩ := hs
  have hd : ∀ i, (p i).natDegree ≤ 3 := fun i => (hp i).1
  have hps : ∀ i, Set.EqOn s (fun x => (p i).eval x)
      (Set.Icc (t i.castSucc) (t i.succ)) := fun i => (hp i).2
  have hy' : ∀ j, s (t j) = f (t j) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hle : (Fin.last n).castSucc ≤ Fin.last (n + 1) := by
        rw [← Fin.succ_last n]
        exact (Fin.castSucc_lt_succ (i := Fin.last n)).le
      have heq : t (Fin.last (n + 1)) = t (Fin.last n).succ :=
        congrArg t (Fin.succ_last n).symm
      have hmem : t (Fin.last (n + 1))
          ∈ Set.Icc (t (Fin.last n).castSucc) (t (Fin.last n).succ) :=
        ⟨ht.monotone hle, heq.le⟩
      calc s (t (Fin.last (n + 1)))
          = (p (Fin.last n)).eval (t (Fin.last (n + 1))) := (hp (Fin.last n)).2 hmem
        _ = (p (Fin.last n)).eval (t (Fin.last n).succ) := by rw [heq]
        _ = f (t (Fin.last n).succ) := (hy (Fin.last n)).2
        _ = f (t (Fin.last (n + 1))) := by rw [heq]
    · calc s (t i.castSucc) = (p i).eval (t i.castSucc) :=
            (hp i).2 ⟨le_rfl, ht.monotone (Fin.castSucc_lt_succ (i := i)).le⟩
        _ = f (t i.castSucc) := (hy i).1
  have hj' : ∀ i : Fin n,
      (p i.castSucc).derivative.eval (t i.succ.castSucc)
        = (p i.succ).derivative.eval (t i.succ.castSucc)
      ∧ (p i.castSucc).derivative.derivative.eval (t i.succ.castSucc)
        = (p i.succ).derivative.derivative.eval (t i.succ.castSucc) :=
    fun i => hj i
  set S : ℝ → ℝ :=
    iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) with hSdef
  set F : ℝ → ℝ :=
    iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) with hFdef
  set U : ℝ → ℝ := fun x => S x * (F x - S x) with hUdef
  set R : Fin (n + 1) → ℝ := fun i =>
    (p i).derivative.derivative.eval (t i.succ)
      * derivWithin (fun x => f x - s x)
        (Set.Icc (t i.castSucc) (t i.succ)) (t i.succ) with hRdef
  set L : Fin (n + 1) → ℝ := fun i =>
    (p i).derivative.derivative.eval (t i.castSucc)
      * derivWithin (fun x => f x - s x)
        (Set.Icc (t i.castSucc) (t i.succ)) (t i.castSucc) with hLdef
  have hpiece : ∀ i : Fin (n + 1),
      (∫ x in (t i.castSucc)..(t i.succ), U x) = R i - L i :=
    fun i => piece_integral_eq_boundary ht hf hd hps hy' i
  have hmatch : ∀ j : Fin n, R j.castSucc = L j.succ :=
    fun j => boundary_match ht hf hps hj' j
  have htele := telescope_range R L hmatch
  have hL0 : L 0 = 0 := by
    have h0c : (0 : Fin (n + 1)).castSucc = 0 := Fin.castSucc_zero
    change (p 0).derivative.derivative.eval (t (0 : Fin (n + 1)).castSucc) * _ = 0
    rw [h0c, hl, zero_mul]
  have hRn : R (Fin.last n) = 0 := by
    have hls : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    change (p (Fin.last n)).derivative.derivative.eval (t (Fin.last n).succ) * _ = 0
    rw [hls, hr, zero_mul]
  have hcross_zero : (∫ x in (t 0)..(t (Fin.last (n + 1))), U x) = 0 := by
    have hsplit := (split_integral_range
      (fun i => (piece_integrable ht hf hps i).1)).2
    rw [hsplit]
    rw [show (∑ i : Fin (n + 1), ∫ x in (t i.castSucc)..(t i.succ), U x)
      = ∑ i : Fin (n + 1), (R i - L i) from
      Finset.sum_congr rfl (fun i _ => hpiece i)]
    rw [htele, hRn, hL0, sub_zero]
  have hS2_int : IntervalIntegrable (fun x => (S x) ^ 2) volume (t 0)
      (t (Fin.last (n + 1))) :=
    (split_integral_range
      (fun i => (piece_integrable ht hf hps i).2.1)).1
  have hG2_int : IntervalIntegrable (fun x => (F x - S x) ^ 2) volume (t 0)
      (t (Fin.last (n + 1))) :=
    (split_integral_range
      (fun i => (piece_integrable ht hf hps i).2.2)).1
  have hU_int : IntervalIntegrable U volume (t 0) (t (Fin.last (n + 1))) :=
    (split_integral_range
      (fun i => (piece_integrable ht hf hps i).1)).1
  have hdecomp : (∫ x in (t 0)..(t (Fin.last (n + 1))), (F x) ^ 2)
      = (∫ x in (t 0)..(t (Fin.last (n + 1))), (S x) ^ 2)
        + (∫ x in (t 0)..(t (Fin.last (n + 1))), (F x - S x) ^ 2)
        + 2 * ∫ x in (t 0)..(t (Fin.last (n + 1))), U x := by
    have hpt : ∀ x : ℝ, (F x) ^ 2 = (S x) ^ 2 + ((F x - S x) ^ 2 + 2 * U x) :=
      fun x => by
        change (F x) ^ 2 = (S x) ^ 2 + ((F x - S x) ^ 2 + 2 * (S x * (F x - S x)))
        ring
    have hcongr : (∫ x in (t 0)..(t (Fin.last (n + 1))), (F x) ^ 2)
        = ∫ x in (t 0)..(t (Fin.last (n + 1))),
          ((S x) ^ 2 + ((F x - S x) ^ 2 + 2 * U x)) :=
      intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall (fun x _ => hpt x))
    have h2U : (∫ x in (t 0)..(t (Fin.last (n + 1))), 2 * U x)
        = 2 * ∫ x in (t 0)..(t (Fin.last (n + 1))), U x :=
      intervalIntegral.integral_const_mul 2 U
    have hG2U_int : IntervalIntegrable (fun x => (F x - S x) ^ 2 + 2 * U x) volume
        (t 0) (t (Fin.last (n + 1))) :=
      hG2_int.add (hU_int.const_mul 2)
    rw [hcongr, intervalIntegral.integral_add hS2_int hG2U_int,
      intervalIntegral.integral_add hG2_int (hU_int.const_mul 2), h2U, add_assoc]
  have hnonneg : 0 ≤ ∫ x in (t 0)..(t (Fin.last (n + 1))), (F x - S x) ^ 2 :=
    intervalIntegral.integral_nonneg (knots_lt_endpoints ht).le
      (fun u _ => sq_nonneg _)
  rw [hdecomp, hcross_zero, mul_zero, add_zero]
  linarith [hnonneg]

end MathlibExt.Interpolation
