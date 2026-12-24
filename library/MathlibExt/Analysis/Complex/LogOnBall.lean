/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Holomorphic logarithms on a ball

A holomorphic function without zeros on an open ball has a holomorphic logarithm there, with any
prescribed value of the logarithm at the center: integrate the logarithmic derivative
`deriv g / g` on the ball and check that `exp (-L) * g` is constant.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex

/-- **Holomorphic logarithm on a ball.** Let $c \in \mathbb{C}$ and $R > 0$, so that the open ball
$B(c, R)$ contains its center, and let $g$ be holomorphic and nowhere zero on $B(c, R)$. If
$a \in \mathbb{C}$ satisfies $e^{a} = g(c)$, then there is a function $L$, holomorphic on
$B(c, R)$, with $L(c) = a$ and $e^{L(z)} = g(z)$ for every $z \in B(c, R)$.

Source: derived here. -/
theorem exists_log_of_ne_zero_on_ball
    (c : ℂ) (R : ℝ) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, g z ≠ 0)
    (a : ℂ) (ha : Complex.exp a = g c)
    (hmem : c ∈ Metric.ball c R) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball c R) ∧ L c = a ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (L z) = g z := by
  have hopen : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  have hR : 0 < R := by
    rw [Metric.mem_ball, dist_self] at hmem
    exact hmem
  have hg' : DifferentiableOn ℂ (deriv g) (Metric.ball c R) :=
    hg.deriv hopen
  have hlog : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball c R) :=
    hg'.div hg hne
  have hexact : Complex.IsExactOn (fun z => deriv g z / g z) (Metric.ball c R) :=
    hlog.isExactOn_ball
  obtain ⟨L, hLc, hL⟩ := hexact.with_val_at c a
  refine ⟨L, ?_, hLc, ?_⟩
  · exact (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt)
  · have hE : ∀ z ∈ Metric.ball c R, Complex.exp (-L z) * g z = 1 := by
      have hEderiv : ∀ z ∈ Metric.ball c R,
          HasDerivAt (fun w => Complex.exp (-L w) * g w) 0 z := by
        intro z hz
        have h1 : HasDerivAt L (deriv g z / g z) z := hL z hz
        have hexp : HasDerivAt (fun w => Complex.exp (-L w))
            (-Complex.exp (-L z) * (deriv g z / g z)) z := by
          have hneg : HasDerivAt (fun w => -L w) (-(deriv g z / g z)) z :=
            h1.neg
          have := hneg.cexp
          simpa [mul_comm] using this
        have hg1 : HasDerivAt g (deriv g z) z :=
          hg.hasDerivAt (hopen.mem_nhds hz)
        have hmul := hexp.mul hg1
        have hgz : g z ≠ 0 := hne z hz
        have hzero : -Complex.exp (-L z) * (deriv g z / g z) * g z +
            Complex.exp (-L z) * deriv g z = 0 := by
          field_simp
          ring
        have hfun : ((fun w => Complex.exp (-L w)) * g) =
            (fun w => Complex.exp (-L w) * g w) := rfl
        rw [hfun] at hmul
        rw [hzero] at hmul
        exact hmul
      have hEdiff :
          DifferentiableOn ℂ (fun w => Complex.exp (-L w) * g w) (Metric.ball c R) :=
        fun z hz => (hEderiv z hz).differentiableAt.differentiableWithinAt
      have hEqOn :
          Set.EqOn (deriv (fun w => Complex.exp (-L w) * g w)) 0 (Metric.ball c R) := by
        intro w hw
        have h := (hEderiv w hw).deriv
        simpa using h
      have hconst : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R,
          (fun w => Complex.exp (-L w) * g w) x = (fun w => Complex.exp (-L w) * g w) y := by
        intro x hx y hy
        exact hopen.is_const_of_deriv_eq_zero
          (convex_ball c R |>.isPreconnected) hEdiff hEqOn hx hy
      have hEc : Complex.exp (-L c) * g c = 1 := by
        rw [← ha]
        rw [← Complex.exp_add]
        simp [hLc]
      intro z hz
      have hcc := hconst z hz c hmem
      simpa [hEc] using hcc
    intro z hz
    have h1 := hE z hz
    have hexp0 : Complex.exp (-L z) ≠ 0 := Complex.exp_ne_zero _
    have h2 : Complex.exp (-L z) * g z = Complex.exp (-L z) * Complex.exp (L z) := by
      rw [h1]
      rw [← Complex.exp_add]
      simp
    have h3 : g z = Complex.exp (L z) := (mul_left_cancel₀ hexp0 h2)
    exact h3.symm

end MathlibExt.Analysis.Complex
