/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.McKendrickVonFoerster
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the McKendrick–von Foerster equation along characteristics
-/

namespace DomainsTest.Biology.Epidemiology.McKendrickVonFoerster

open MeasureTheory Set
open Domains.Biology.Epidemiology.McKendrickVonFoerster

/-- The characteristic integral of a constant balance term `c` over a segment of duration `h` is
`c h`. -/
example (c t a h : ℝ) : charIntegral (fun _ _ => c) t a h = c * h := by
  simp [charIntegral, mul_comm]

/-- The characteristic integral reads the balance term along the line `a' - t' = a - t`: for
`f(s, x) = x - s`, constant on that line, it is `(a - t) h`. -/
example (t a h : ℝ) : charIntegral (fun s x => x - s) t a h = (a - t) * h := by
  simp only [charIntegral, show ∀ s, a - t + s - s = a - t from fun s => by ring]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Every balance term that is constant in time and age is integrable along characteristics, so
the explicit formula is a solution: a non-vacuity witness for `IsSolution`. -/
example (T c : ℝ) (u₀ b : ℝ → ℝ) :
    IsSolution T (fun _ _ => c) u₀ b (charSolution (fun _ _ => c) u₀ b) :=
  isSolution_charSolution fun _ _ _ _ _ => intervalIntegrable_const

/-- With a constant balance term `c`, the solution is `u₀(a - t) + c t` below the diagonal and
`b(t - a) + c a` above it. -/
example (T c : ℝ) (u₀ b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (hu : IsSolution T (fun _ _ => c) u₀ b u)
    (t a : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) (ha : 0 ≤ a) :
    u t a = if t ≤ a then u₀ (a - t) + c * t else b (t - a) + c * a := by
  rw [hu.eq_charSolution ht hT ha]
  simp [charSolution, charIntegral, mul_comm]

/-- Pure transport (`f = 0`) of the initial profile `1` with no inflow: a solution is `1` on and
below the diagonal `a = t` and `0` above it. -/
example (T : ℝ) (u : ℝ → ℝ → ℝ) (hu : IsSolution T (fun _ _ => 0) (fun _ => 1) (fun _ => 0) u)
    (t a : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) (ha : 0 ≤ a) :
    u t a = if t ≤ a then 1 else 0 := by
  rw [hu.eq_charSolution ht hT ha]
  simp [charSolution, charIntegral]

/-- No compatibility condition at the corner: the initial profile `1` and the inflow `0` disagree
at `(0, 0)`, and the transport problem still has a solution, `1` along the diagonal. -/
example (T : ℝ) (t : ℝ) :
    charSolution (fun _ _ => 0) (fun _ => 1) (fun _ => 0) t t = 1 ∧
      IsSolution T (fun _ _ => 0) (fun _ => (1 : ℝ)) (fun _ => 0)
        (charSolution (fun _ _ => 0) (fun _ => 1) (fun _ => 0)) := by
  refine ⟨by simp [charSolution, charIntegral], ?_⟩
  exact isSolution_charSolution fun _ _ _ _ _ => intervalIntegrable_const

/-- Uniqueness: two solutions with the same data agree on `[0, T] × [0, ∞)`, even when the
balance term is not integrable away from the quadrant. -/
example (T : ℝ) (f : ℝ → ℝ → ℝ) (u₀ b : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : IsSolution T f u₀ b u) (hv : IsSolution T f u₀ b v) (t a : ℝ) (ht : 0 ≤ t)
    (hT : t ≤ T) (ha : 0 ≤ a) : u t a = v t a :=
  hu.eq_of_isSolution hv ht hT ha

/-- The characteristic identity relates the values at two points of one characteristic: for the
constant balance term `1`, `u(t, a) - u(t - h, a - h) = h`. -/
example (T : ℝ) (u₀ b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (hu : IsSolution T (fun _ _ => 1) u₀ b u)
    (t a h : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) (ha : 0 ≤ a) (hh : 0 ≤ h) (hht : h ≤ min t a) :
    u t a - u (t - h) (a - h) = h := by
  rw [hu.characteristic t a h ht hT ha hh hht]
  simp [charIntegral]

/-! ### A balance term built from the solution: constant mortality -/

/-- Mortality at a constant rate `μ`: `u₀(a - t) e^{-μ t}` below the diagonal and
`b(t - a) e^{-μ a}` above it. -/
noncomputable def decay (μ : ℝ) (u₀ b : ℝ → ℝ) (t a : ℝ) : ℝ :=
  if t ≤ a then u₀ (a - t) * Real.exp (-μ * t) else b (t - a) * Real.exp (-μ * a)

-- `∫_x^y -μ c e^{-μ s} ds = c e^{-μ y} - c e^{-μ x}`.
theorem integral_neg_mul_exp (μ c x y : ℝ) :
    ∫ s in x..y, -μ * (c * Real.exp (-μ * s)) =
      c * Real.exp (-μ * y) - c * Real.exp (-μ * x) := by
  have hd : ∀ s ∈ uIcc x y, HasDerivAt (fun s => c * Real.exp (-μ * s))
      (-μ * (c * Real.exp (-μ * s))) s := by
    intro s _
    have := ((hasDerivAt_id s).const_mul (-μ)).exp.const_mul c
    convert this using 1
    · funext y; simp only [id_eq]
    · simp only [id_eq, mul_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  exact (by fun_prop : Continuous fun s => -μ * (c * Real.exp (-μ * s))).intervalIntegrable _ _

/-- With the balance term `-μ u` built from the solution itself, the densities that decay at the
rate `μ` along characteristics solve the McKendrick–von Foerster equation, for every horizon,
initial profile and inflow. -/
theorem isSolution_decay (T μ : ℝ) (u₀ b : ℝ → ℝ) :
    IsSolution T (fun t a => -μ * decay μ u₀ b t a) u₀ b (decay μ u₀ b) where
  initial a ha := by simp [decay, ha]
  boundary t ht _ := by simp [decay, not_le.2 ht]
  integrable t a _ _ _ := by
    by_cases hta : t ≤ a
    · have : (fun s => -μ * decay μ u₀ b s (a - t + s)) =
          fun s => -μ * (u₀ (a - t) * Real.exp (-μ * s)) := by
        funext s
        simp only [decay, show s ≤ a - t + s by linarith, ↓reduceIte,
          show a - t + s - s = a - t by ring]
      rw [this]
      exact (by fun_prop : Continuous fun s =>
        -μ * (u₀ (a - t) * Real.exp (-μ * s))).intervalIntegrable _ _
    · have : (fun s => -μ * decay μ u₀ b s (a - t + s)) =
          fun s => -μ * (b (t - a) * Real.exp (-μ * (a - t + s))) := by
        funext s
        simp only [decay, show ¬ s ≤ a - t + s by intro h; exact hta (by linarith), ↓reduceIte,
          show s - (a - t + s) = t - a by ring]
      rw [this]
      exact (by fun_prop : Continuous fun s =>
        -μ * (b (t - a) * Real.exp (-μ * (a - t + s)))).intervalIntegrable _ _
  characteristic t a h _ _ _ _ _ := by
    unfold charIntegral
    by_cases hta : t ≤ a
    · have : (fun s => -μ * decay μ u₀ b s (a - t + s)) =
          fun s => -μ * (u₀ (a - t) * Real.exp (-μ * s)) := by
        funext s
        simp only [decay, show s ≤ a - t + s by linarith, ↓reduceIte,
          show a - t + s - s = a - t by ring]
      rw [this, integral_neg_mul_exp]
      simp only [decay, hta, show t - h ≤ a - h by linarith, ↓reduceIte,
        show a - h - (t - h) = a - t by ring]
      ring
    · have : (fun s => -μ * decay μ u₀ b s (a - t + s)) =
          fun s => -μ * ((b (t - a) * Real.exp (-μ * (a - t))) * Real.exp (-μ * s)) := by
        funext s
        simp only [decay, show ¬ s ≤ a - t + s by intro h; exact hta (by linarith), ↓reduceIte,
          show s - (a - t + s) = t - a by ring]
        rw [show -μ * (a - t + s) = -μ * (a - t) + -μ * s by ring, Real.exp_add]
        ring
      rw [this, integral_neg_mul_exp]
      simp only [decay, hta, show ¬ t - h ≤ a - h by intro h'; exact hta (by linarith),
        ↓reduceIte, show t - h - (a - h) = t - a by ring]
      rw [show -μ * (a - h) = -μ * (a - t) + -μ * (t - h) by ring,
        show -μ * a = -μ * (a - t) + -μ * t by ring, Real.exp_add, Real.exp_add]
      ring

/-- Uniqueness for a balance term built from the solution: every solution of
`∂ₜ u + ∂ₐ u = -μ decay` with the same data is the decaying density. -/
example (T μ : ℝ) (u₀ b : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (hu : IsSolution T (fun t a => -μ * decay μ u₀ b t a) u₀ b u) (t a : ℝ) (ht : 0 ≤ t)
    (hT : t ≤ T) (ha : 0 ≤ a) : u t a = decay μ u₀ b t a :=
  hu.eq_of_isSolution (isSolution_decay T μ u₀ b) ht hT ha

end DomainsTest.Biology.Epidemiology.McKendrickVonFoerster
