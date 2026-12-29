/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nullclines of the Leslie–Gower model with a predator Allee effect

The prey nullcline has a strict maximum in the fold regime. At the corresponding value of
$\delta$ the fold is an interior equilibrium. Membership in $R_1$ alone does not guarantee
an interior equilibrium. The equations and parameter conventions follow the ATLAS roadmap
page on canard explosion in this model.

## References

* [T. Saha and P. J. Pal, *Unveiling the dynamics of canard cycles and global behaviour in a
  singularly perturbed predator–prey system with Allee effect in predator* (model (2), fold
  point and parameter regions, numbering of arXiv:2306.13433)
  (not read; unverified)][saha2024canards].
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.LeslieGowerAllee

/-- **Leslie–Gower vector field with a predator Allee effect.** For real parameters and
state $(x,y)$, the prey rate is $x(1-x)-\alpha xy/(\beta+x+y)$ and the predator rate is
$\epsilon y(y/(y+\gamma)-y/(\delta+\theta x))$. Division by zero gives zero.
The population model uses positive parameters; $\epsilon=0$ gives the fast subsystem.

Source: [T. Saha and P. J. Pal, *Unveiling the dynamics of canard cycles and global behaviour
in a singularly perturbed predator–prey system with Allee effect in predator*
(model (2), numbering of arXiv:2306.13433) (not read; unverified)][saha2024canards]. -/
def field (α β γ δ θ ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1) - α * z.1 * z.2 / (β + z.1 + z.2),
    ε * z.2 * (z.2 / (z.2 + γ) - z.2 / (δ + θ * z.1)))

/-- **Leslie–Gower prey nullcline function.** For real $\alpha,\beta,x$, set
$\phi(x)=(1-x)(\beta+x)/(\alpha-1+x)$, with zero value at a zero denominator. -/
def preyNullcline (α β x : ℝ) : ℝ := (1 - x) * (β + x) / (α - 1 + x)

/-- **Leslie–Gower fold abscissa.** For real $\alpha,\beta$, set
$x_m=1-\alpha+\sqrt{\alpha(\alpha-1-\beta)}$, taking the square root of a negative
number to be zero. -/
def foldX (α β : ℝ) : ℝ := 1 - α + Real.sqrt (α * (α - 1 - β))

/-- **Leslie–Gower fold parameter.** For real $\alpha,\beta,\gamma,\theta$ and the fold
abscissa $x_m$, set $\delta_* = -(\theta+2)x_m+\gamma-\beta+1$. -/
def foldDelta (α β γ θ : ℝ) : ℝ := -(θ + 2) * foldX α β + γ - β + 1

/-- **Leslie–Gower region $R_1$.** The five real parameters are positive, $\beta<1$,
$\alpha>1/(1-\beta)$, $\delta>\gamma+\beta/(\alpha-1)$ and
$\theta(\alpha-1)+\alpha\beta/(\alpha-1)<1$. The discriminant
$(\alpha\theta+\delta-\gamma+\beta-\theta-1)^2-4(1+\theta)((\alpha-1)(\delta-\gamma)-\beta)$
is positive.

Source: [T. Saha and P. J. Pal, *Unveiling the dynamics of canard cycles and global behaviour
in a singularly perturbed predator–prey system with Allee effect in predator*
(parameter region R1) (not read; unverified)][saha2024canards]. -/
def InRegionOne (α β γ δ θ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < θ ∧ β < 1 ∧ 1 / (1 - β) < α ∧
    γ + β / (α - 1) < δ ∧ θ * (α - 1) + α * β / (α - 1) < 1 ∧
    0 < (α * θ + δ - γ + β - θ - 1) ^ 2 - 4 * (1 + θ) * ((α - 1) * (δ - γ) - β)

variable {α β γ δ θ ε x y : ℝ}

/-- **Leslie–Gower prey nullcline.** For positive $\alpha,\beta$, nonnegative $x,y$ and
arbitrary real $\gamma,\delta,\theta,\epsilon$, the prey rate vanishes exactly on the
prey-free axis or the graph $y=\phi(x)$ with $\alpha-1+x>0$. -/
theorem preyRate_eq_zero_iff (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (field α β γ δ θ ε (x, y)).1 = 0 ↔ x = 0 ∨ 0 < α - 1 + x ∧ y = preyNullcline α β x := by
  have hp : 0 < β + x + y := by positivity
  change x * (1 - x) - α * x * y / (β + x + y) = 0 ↔ _
  rw [sub_eq_zero, eq_div_iff hp.ne', ← sub_eq_zero,
    show x * (1 - x) * (β + x + y) - α * x * y =
      -x * (y * (α - 1 + x) - (1 - x) * (β + x)) by ring,
    mul_eq_zero, neg_eq_zero, sub_eq_zero, preyNullcline]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨hd, h⟩ => (eq_div_iff hd.ne').mp h⟩
  have hd : 0 < α - 1 + x := by
    by_contra! hn
    have hpos := mul_pos (show 0 < 1 - x by linarith) (add_pos_of_pos_of_nonneg hβ hx)
    exact hpos.not_ge (h ▸ mul_nonpos_of_nonneg_of_nonpos hy hn)
  exact ⟨hd, (eq_div_iff hd.ne').mpr h⟩

/-- **Leslie–Gower interior equilibrium criterion.** For $\alpha>1$, positive real
$\beta,\gamma,\delta,\theta,\epsilon$ and positive $x,y$, the vector field vanishes
exactly when $y=\phi(x)$ and $y+\gamma=\delta+\theta x$. -/
theorem field_eq_zero_iff (hα : 1 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hθ : 0 < θ) (hε : 0 < ε) (hx : 0 < x) (hy : 0 < y) :
    field α β γ δ θ ε (x, y) = 0 ↔ y = preyNullcline α β x ∧ y + γ = δ + θ * x := by
  rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    preyRate_eq_zero_iff (zero_lt_one.trans hα) hβ hx.le hy.le, or_iff_right hx.ne',
    and_iff_right (add_pos (sub_pos.mpr hα) hx)]
  have hc : 0 < δ + θ * x := by positivity
  change _ ∧ ε * y * (y / (y + γ) - y / (δ + θ * x)) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (mul_pos hε hy).ne', sub_eq_zero,
    div_eq_div_iff (add_pos hy hγ).ne' hc.ne', mul_right_inj' hy.ne', eq_comm (a := δ + θ * x)]

private theorem fold_parameters (hβ : 0 < β) (hβ₁ : β < 1) (hα : 1 / (1 - β) < α) :
    1 < α ∧ (α - 1) ^ 2 < α * (α - 1 - β) := by
  have ha : 0 < α := lt_trans (by have := sub_pos.mpr hβ₁; positivity) hα
  have h := (div_lt_iff₀ (sub_pos.mpr hβ₁)).mp hα
  constructor <;> nlinarith [mul_pos ha hβ]

/-- **Leslie–Gower fold coordinates.** For real $0<\beta<1$ and $\alpha>1/(1-\beta)$,
$0<x_m<1$ and $\phi(x_m)=1-\beta-2x_m>0$. -/
theorem fold_coordinates (hβ : 0 < β) (hβ₁ : β < 1) (hα : 1 / (1 - β) < α) :
    0 < foldX α β ∧ foldX α β < 1 ∧ 0 < preyNullcline α β (foldX α β) ∧
      preyNullcline α β (foldX α β) = 1 - β - 2 * foldX α β := by
  obtain ⟨ha, hs⟩ := fold_parameters hβ hβ₁ hα
  have hm : 0 < foldX α β := by unfold foldX; linarith [Real.lt_sqrt_of_sq_lt hs]
  have hu : foldX α β < 1 := by
    have ha₀ : 0 < α := by linarith
    have hr : Real.sqrt (α * (α - 1 - β)) < α :=
      (Real.sqrt_lt' ha₀).mpr (by nlinarith [mul_pos ha₀ hβ])
    unfold foldX
    linarith
  have hd := add_pos (sub_pos.mpr ha) hm
  refine ⟨hm, hu, div_pos (mul_pos (sub_pos.mpr hu) (add_pos hβ hm)) hd, ?_⟩
  rw [preyNullcline, div_eq_iff hd.ne']
  unfold foldX
  nlinarith only [Real.sq_sqrt ((sq_nonneg _).trans hs.le)]

/-- **Strict maximum of the Leslie–Gower prey nullcline.** For $0<\beta<1$ and
$\alpha>1/(1-\beta)$, every real $x\ge 0$ other than $x_m$ has $\phi(x)<\phi(x_m)$. -/
theorem preyNullcline_lt_fold (hβ : 0 < β) (hβ₁ : β < 1) (hα : 1 / (1 - β) < α)
    (hx : 0 ≤ x) (hne : x ≠ foldX α β) :
    preyNullcline α β x < preyNullcline α β (foldX α β) := by
  obtain ⟨ha, hs⟩ := fold_parameters hβ hβ₁ hα
  rw [(fold_coordinates hβ hβ₁ hα).2.2.2, preyNullcline,
    div_lt_iff₀ (add_pos_of_pos_of_nonneg (sub_pos.mpr ha) hx)]
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  unfold foldX at hsq ⊢
  nlinarith only [hsq, Real.sq_sqrt ((sq_nonneg _).trans hs.le)]

/-- **Leslie–Gower equilibrium at the fold.** For $0<\beta<1$ and $\alpha>1/(1-\beta)$,
the field at $(x_m,\phi(x_m))$ vanishes for $\delta=\delta_*$ and all real
$\gamma,\theta,\epsilon$. This identity does not assert $\delta_*>0$; division by zero
gives zero. -/
theorem field_fold_eq_zero (hβ : 0 < β) (hβ₁ : β < 1) (hα : 1 / (1 - β) < α)
    (γ θ ε : ℝ) :
    field α β γ (foldDelta α β γ θ) θ ε (foldX α β, preyNullcline α β (foldX α β)) = 0 := by
  obtain ⟨hx, _, hy, he⟩ := fold_coordinates hβ hβ₁ hα
  have hcap : foldDelta α β γ θ + θ * foldX α β = preyNullcline α β (foldX α β) + γ := by
    rw [he, foldDelta]
    ring
  have ha := (fold_parameters hβ hβ₁ hα).1
  refine Prod.ext ((preyRate_eq_zero_iff (zero_lt_one.trans ha) hβ hx.le hy.le).2
    (Or.inr ⟨add_pos (sub_pos.mpr ha) hx, rfl⟩)) ?_
  simp [field, hcap]

/-- **Region $R_1$ need not admit coexistence.** The real parameter tuple
$(\alpha,\beta,\gamma,\delta,\theta)=(3,1/10,1/10,10,1/100)$ belongs to $R_1$ but
has no equilibrium with both populations positive for any $\epsilon>0$. This is the
counterexample on the ATLAS roadmap page for the Leslie–Gower canard model. -/
theorem regionOne_counterexample :
    InRegionOne 3 (1 / 10) (1 / 10) 10 (1 / 100) ∧
      ∀ ε : ℝ, 0 < ε → ¬ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
        field 3 (1 / 10) (1 / 10) 10 (1 / 100) ε (x, y) = 0 := by
  refine ⟨by norm_num [InRegionOne], ?_⟩
  rintro ε hε ⟨x, y, hx, hy, h⟩
  obtain ⟨hprey, hpred⟩ := (field_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hε hx hy).mp h
  rw [preyNullcline, eq_div_iff (by linarith : (3 : ℝ) - 1 + x ≠ 0)] at hprey
  nlinarith [congrArg (fun z : ℝ => z * x) hpred]

end Domains.Biology.Ecology.LeslieGowerAllee
