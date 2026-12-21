/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Affine solutions lost in separating a quadratic equation

For the equation $y'(x) = (x - y(x) + 1)^2$, the substitution $v = x - y + 1$ turns it into
$v' = 1 - v^2$, and separating variables gives the family $y(x) = x + \frac{2}{1 - D e^{2x}}$
where $1 - D e^{2x} \ne 0$: every member solves the equation, and every solution on an open
interval on which $v$ avoids $1$ and $-1$ is a member there. Separation divides by $1 - v^2$, so
the constant solutions $v = 1$ and $v = -1$, that is, the affine solutions $y = x$ and
$y = x + 2$, need a separate check: $D = 0$ gives $y = x + 2$, and no value of $D$ gives $y = x$.

## Main statements

* `MathlibExt.Analysis.ODE.affine_solutions_lost_in_separation`: these statements.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§1.5.1,
  p. 46)][lebl2026diffyqs] (not read; unverified)
-/

open Real Set

namespace MathlibExt.Analysis.ODE

/-- **Affine solutions lost in separating a quadratic equation.** Consider the equation
$y'(x) = (x - y(x) + 1)^2$ for real functions $y$.

1. For a function $y$ with derivative $d$ at $x$, the equation holds at $x$, $d = (x - y(x) + 1)^2$,
   if and only if $v = x - y + 1$ satisfies $v' = 1 - v^2$ at $x$.
2. For every real $D$ and every $x$ with $1 - D e^{2x} \ne 0$, the function
   $y(x) = x + \frac{2}{1 - D e^{2x}}$ satisfies the equation at $x$.
3. If $y$ satisfies the equation at every point of an open interval $(a, b)$ and
   $v = x - y + 1$ takes neither the value $1$ nor $-1$ there, then $y$ is a member of the family
   on $(a, b)$: for some real $D$, $1 - D e^{2x} \ne 0$ and $y(x) = x + \frac{2}{1 - D e^{2x}}$
   for every $x \in (a, b)$.
4. A constant $v = c$ satisfies $v' = 1 - v^2$ everywhere if and only if $c = 1$ or $c = -1$.
5. $v = x - y + 1$ is the constant $1$ exactly for $y(x) = x$, and the constant $-1$ exactly for
   $y(x) = x + 2$; and these two affine functions satisfy the equation everywhere.
6. For $D = 0$ the family gives $y(x) = x + 2$.
7. For every real $D$ and every $x$ with $1 - D e^{2x} \ne 0$, the family's value
   $x + \frac{2}{1 - D e^{2x}}$ is not $x$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§1.5.1,
p. 46)][lebl2026diffyqs] (not read; unverified). The proof is derived here. -/
public theorem affine_solutions_lost_in_separation :
    (∀ (y : ℝ → ℝ) (x d : ℝ), HasDerivAt y d x →
      (d = (x - y x + 1) ^ 2 ↔
        HasDerivAt (fun x => x - y x + 1) (1 - (x - y x + 1) ^ 2) x)) ∧
    (∀ D x : ℝ, 1 - D * exp (2 * x) ≠ 0 →
      HasDerivAt (fun x => x + 2 / (1 - D * exp (2 * x)))
        ((x - (x + 2 / (1 - D * exp (2 * x))) + 1) ^ 2) x) ∧
    (∀ (a b : ℝ) (y : ℝ → ℝ), (∀ x ∈ Ioo a b, HasDerivAt y ((x - y x + 1) ^ 2) x) →
      (∀ x ∈ Ioo a b, x - y x + 1 ≠ 1 ∧ x - y x + 1 ≠ -1) →
      ∃ D : ℝ, ∀ x ∈ Ioo a b,
        1 - D * exp (2 * x) ≠ 0 ∧ y x = x + 2 / (1 - D * exp (2 * x))) ∧
    (∀ c : ℝ, (∀ x : ℝ, HasDerivAt (fun _ : ℝ => c) (1 - c ^ 2) x) ↔ c = 1 ∨ c = -1) ∧
    (∀ y : ℝ → ℝ, ((∀ x, x - y x + 1 = 1) ↔ y = fun x => x) ∧
      ((∀ x, x - y x + 1 = -1) ↔ y = fun x => x + 2)) ∧
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => x) ((x - x + 1) ^ 2) x) ∧
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => x + 2) ((x - (x + 2) + 1) ^ 2) x) ∧
    (fun x : ℝ => x + 2 / (1 - 0 * exp (2 * x))) = (fun x => x + 2) ∧
    (∀ D x : ℝ, 1 - D * exp (2 * x) ≠ 0 → x + 2 / (1 - D * exp (2 * x)) ≠ x) := by
  refine ⟨fun y x d hy => ?_, fun D x hq => ?_, fun a b y hy hv => ?_, fun c => ?_,
    fun y => ⟨?_, ?_⟩, fun x => ?_, fun x => ?_, by funext x; simp, fun D x hq => ?_⟩
  · have hv : HasDerivAt (fun x => x - y x + 1) (1 - d) x :=
      ((hasDerivAt_id x).sub hy).add_const 1
    constructor
    · intro h
      rw [h] at hv
      exact hv
    · intro h
      have := hv.unique h
      linarith
  · have he : HasDerivAt (fun x => exp (2 * x)) (exp (2 * x) * 2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).exp
    have hq' : HasDerivAt (fun x => 1 - D * exp (2 * x)) (-(D * (exp (2 * x) * 2))) x := by
      simpa using (he.const_mul D).const_sub 1
    have h2 := ((hasDerivAt_const x (2 : ℝ)).div hq' hq)
    refine ((hasDerivAt_id' x).add h2).congr_deriv ?_
    field_simp
    ring
  · set v : ℝ → ℝ := fun x => x - y x + 1 with hvdef
    have hv' : ∀ x ∈ Ioo a b, HasDerivAt v (1 - v x ^ 2) x := fun x hx =>
      ((hasDerivAt_id x).sub (hy x hx)).add_const 1
    set w : ℝ → ℝ := fun x => (v x + 1) / (v x - 1) with hwdef
    have hw' : ∀ x ∈ Ioo a b, HasDerivAt w (2 * w x) x := by
      intro x hx
      have hne : v x - 1 ≠ 0 := sub_ne_zero.2 (hv x hx).1
      have h := ((hv' x hx).add_const 1).div ((hv' x hx).sub_const 1) hne
      refine h.congr_deriv ?_
      simp only [hwdef]
      field_simp
      ring
    set g : ℝ → ℝ := fun x => w x * exp (-(2 * x)) with hgdef
    have hg' : ∀ x ∈ Ioo a b, HasDerivAt g 0 x := by
      intro x hx
      have he : HasDerivAt (fun x => exp (-(2 * x))) (exp (-(2 * x)) * (-2)) x := by
        simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).neg.exp
      refine ((hw' x hx).mul he).congr_deriv ?_
      ring
    obtain ⟨D, hD⟩ := isOpen_Ioo.exists_is_const_of_fderiv_eq_zero isPreconnected_Ioo
      (fun x hx => (hg' x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by simp [(hg' x hx).hasFDerivAt.fderiv])
    refine ⟨D, fun x hx => ?_⟩
    have hne : v x - 1 ≠ 0 := sub_ne_zero.2 (hv x hx).1
    have hwx : w x = D * exp (2 * x) := by
      have := hD x hx
      simp only [hgdef] at this
      rw [← this, mul_assoc, ← exp_add]
      simp
    have h1w : 1 - D * exp (2 * x) = -2 / (v x - 1) := by
      rw [← hwx, hwdef]
      field_simp
      ring
    refine ⟨by rw [h1w]; exact div_ne_zero (by norm_num) hne, ?_⟩
    rw [h1w]
    simp only [hvdef] at hne ⊢
    field_simp
    ring
  · constructor
    · intro h
      have h0 := (h 0).unique (hasDerivAt_const 0 c)
      have : (c - 1) * (c + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) x <;> simpa using hasDerivAt_const x _
  · constructor
    · intro h; funext x; linarith [h x]
    · rintro rfl x; ring
  · constructor
    · intro h; funext x; linarith [h x]
    · rintro rfl x; ring
  · simpa using hasDerivAt_id' x
  · have h1 : ((x - (x + 2) + 1) ^ 2 : ℝ) = 1 := by ring
    rw [h1]
    exact (hasDerivAt_id' x).add_const 2
  · intro h
    have : 2 / (1 - D * exp (2 * x)) = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h1 | h1
    · norm_num at h1
    · exact hq h1

end MathlibExt.Analysis.ODE
