/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Calculus.HigherPartials
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.ExponentialGrowth
import MathlibExt.Analysis.PDE.DilationCharacteristics

/-!
# Forced linear transport along dilation characteristics

The forced transport equation $u_t+xu_x=xt$ on the $(x,t)$-plane has the characteristics $x=se^t$,
with spatial label $s=xe^{-t}$; its $C^1$ solutions are exactly the functions
$u(x,t)=x(t-1)+F(xe^{-t})$ with $F\in C^1(\mathbb R)$, and the initial condition $u(x,0)=0$ gives
$u(x,t)=x(t-1+e^{-t})$.

## Main results

* `MathlibExt.Analysis.PDE.forced_transport_along_dilation_characteristics`: the characteristics
  and their labels, the general $C^1$ solution and the solution with zero initial values.

## Conventions

* A point $(x,t)$ of the plane is `![x, t] : Fin 2 → ℝ`.
* $u_x$ and $u_t$ are `MetaMathlibExt.partialDeriv u 0` and `MetaMathlibExt.partialDeriv u 1`.
* $C^1$, on the plane and on the line, is `ContDiffOn ℝ 1 · Set.univ`.
* A characteristic's spatial part $X$ satisfies `IsIntegralCurve X (fun _ x => x)`.

## References

* [Ivrii, *Partial Differential Equations* (§2.1.4, characteristic equations (2.1.6)–(2.1.7),
  p. 29, and Example 2.1.4, p. 30)][ivrii2021pde] (not read; unverified).
-/

public section

open MetaMathlibExt Real MathlibExt.Analysis.ODE.ExponentialGrowth

namespace MathlibExt.Analysis.PDE

/-- A $C^1$ solution of $u_t+xu_x=xt$ is $x(t-1)+F(xe^{-t})$ with $F(s)=u(s,0)+s$. -/
private lemma exists_eq_forced_of_pde {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u Set.univ)
    (hpde : ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = p 0 * p 1) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F Set.univ ∧
      ∀ x t : ℝ, u ![x, t] = x * (t - 1) + F (x * exp (-t)) := by
  have hd : Differentiable ℝ u := (contDiffOn_univ.mp hu).differentiable one_ne_zero
  have hslice : ContDiff ℝ 1 (fun s : ℝ => u ![s, 0]) :=
    (contDiffOn_univ.mp hu).comp (contDiff_pi.mpr (Fin.forall_fin_two.mpr
      ⟨by simp only [Matrix.cons_val_zero]; exact contDiff_id,
        by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact contDiff_const⟩))
  refine ⟨fun s => u ![s, 0] + s, contDiffOn_univ.mpr (hslice.add contDiff_id), fun x t => ?_⟩
  have key := eq_comp_dilation_zero (w := fun p => u p - p 0 * (p 1 - 1)) ?_ x t
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
    change u ![x, t] = x * (t - 1) + (u ![x * exp (-t), 0] + x * exp (-t))
    linear_combination key
  · intro s τ
    have hq : HasDerivAt (fun τ : ℝ => s * exp τ * (τ - 1))
        (s * exp τ * (τ - 1) + s * exp τ * 1) τ :=
      ((hasDerivAt_exp τ).const_mul s).fun_mul ((hasDerivAt_id' τ).sub_const 1)
    have hd' := (hasDerivAt_comp_dilation hd s τ).sub hq
    have hp := hpde ![s * exp τ, τ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
    convert hd' using 1
    linear_combination (-1 : ℝ) * hp

/-- The $x$-derivative of $x(t-1)+F(xe^{-t})$ at $(a,b)$, along the first coordinate. -/
private lemma hasDerivAt_forced_x {F : ℝ → ℝ} (hFd : Differentiable ℝ F) (a b : ℝ) :
    HasDerivAt (fun τ => (a + τ) * (b - 1) + F ((a + τ) * exp (-b)))
      ((b - 1) + deriv F (a * exp (-b)) * exp (-b)) 0 := by
  have hin : HasDerivAt (fun τ : ℝ => (a + τ) * exp (-b)) (exp (-b)) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add a).mul_const (exp (-b)) using 1
    ring
  have hlin : HasDerivAt (fun τ : ℝ => (a + τ) * (b - 1)) (b - 1) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add a).mul_const (b - 1) using 1
    ring
  have hc : HasDerivAt (fun τ : ℝ => F ((a + τ) * exp (-b)))
      (deriv F (a * exp (-b)) * exp (-b)) 0 :=
    HasDerivAt.comp_of_eq 0 (hFd (a * exp (-b))).hasDerivAt hin (by simp)
  exact hlin.add hc

/-- The $t$-derivative of $x(t-1)+F(xe^{-t})$ at $(a,b)$, along the second coordinate. -/
private lemma hasDerivAt_forced_t {F : ℝ → ℝ} (hFd : Differentiable ℝ F) (a b : ℝ) :
    HasDerivAt (fun τ => a * (b + τ - 1) + F (a * exp (-(b + τ))))
      (a + deriv F (a * exp (-b)) * (-(a * exp (-b)))) 0 := by
  have hb : HasDerivAt (fun τ : ℝ => a * exp (-(b + τ))) (-(a * exp (-b))) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_add b).neg.exp).const_mul a using 1
    simp
  have hlin : HasDerivAt (fun τ : ℝ => a * (b + τ - 1)) a 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_add b).sub_const 1).const_mul a using 1
    ring
  have hc : HasDerivAt (fun τ : ℝ => F (a * exp (-(b + τ))))
      (deriv F (a * exp (-b)) * (-(a * exp (-b)))) 0 :=
    HasDerivAt.comp_of_eq 0 (hFd (a * exp (-b))).hasDerivAt hb (by simp)
  exact hlin.add hc

/-- Each $x(t-1)+F(xe^{-t})$ with $F\in C^1$ is a $C^1$ solution of $u_t+xu_x=xt$. -/
private lemma pde_of_eq_forced {u : (Fin 2 → ℝ) → ℝ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Set.univ)
    (hu : ∀ x t : ℝ, u ![x, t] = x * (t - 1) + F (x * exp (-t))) :
    ContDiffOn ℝ 1 u Set.univ ∧ ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = p 0 * p 1 := by
  have hpt : ∀ p : Fin 2 → ℝ, p = ![p 0, p 1] := fun p => by
    ext i; fin_cases i <;> rfl
  have hF' : ContDiff ℝ 1 F := contDiffOn_univ.mp hF
  have hFd : Differentiable ℝ F := hF'.differentiable one_ne_zero
  have hue : u = fun p => p 0 * (p 1 - 1) + F (p 0 * exp (-(p 1))) := by
    funext p
    rw [hpt p, hu]
    simp
  subst hue
  have hc0 : ContDiff ℝ 1 (fun p : Fin 2 → ℝ => p 0) := by fun_prop
  have hc1 : ContDiff ℝ 1 (fun p : Fin 2 → ℝ => p 1) := by fun_prop
  have hcd : ContDiff ℝ 1 (fun p : Fin 2 → ℝ => p 0 * (p 1 - 1) + F (p 0 * exp (-(p 1)))) :=
    (hc0.mul (hc1.sub contDiff_const)).add (hF'.comp (hc0.mul (contDiff_exp.comp hc1.neg)))
  refine ⟨contDiffOn_univ.mpr hcd, fun p => ?_⟩
  have e0 : ∀ τ : ℝ, (p + τ • Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = p 0 + τ ∧
      (p + τ • Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = p 1 := fun τ => by simp
  have e1 : ∀ τ : ℝ, (p + τ • Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = p 0 ∧
      (p + τ • Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = p 1 + τ := fun τ => by simp
  rw [partialDeriv_spec, partialDeriv_spec]
  simp only [e0, e1]
  rw [(hasDerivAt_forced_t hFd (p 0) (p 1)).deriv, (hasDerivAt_forced_x hFd (p 0) (p 1)).deriv]
  ring

/-- **Forced linear transport along dilation characteristics.** On the whole $(x,t)$-plane,
consider $u_t+x u_x=xt$. Along a characteristic $x=se^t$ the spatial label is $s=xe^{-t}$. The
general real $C^1$ solution is

$$
u(x,t)=x(t-1)+F(xe^{-t}),\qquad F\in C^1(\mathbb R).
$$

For the initial condition $u(x,0)=0$ on $\mathbb R$, the solution is $u(x,t)=x(t-1+e^{-t})$.

Here a characteristic is a curve $t\mapsto(x(t),t)$ whose speed $x'(t)$ is the coefficient $x(t)$
of $u_x$, and its label is its value $s=x(0)$. A function is a $C^1$ solution exactly when it has
the displayed form, and a $C^1$ solution with $u(x,0)=0$ exactly when it is $x(t-1+e^{-t})$.

Source: [Ivrii, *Partial Differential Equations* (§2.1.4, characteristic equations (2.1.6)–(2.1.7),
p. 29, and Example 2.1.4, p. 30)][ivrii2021pde] (not read; unverified). -/
theorem forced_transport_along_dilation_characteristics :
    (∀ (X : ℝ → ℝ) (s : ℝ), (IsIntegralCurve X (fun _ x => x) ∧ X 0 = s) ↔ ∀ t, X t = s * exp t) ∧
    (∀ s t x : ℝ, x = s * exp t ↔ s = x * exp (-t)) ∧
    (∀ u : (Fin 2 → ℝ) → ℝ,
      (ContDiffOn ℝ 1 u Set.univ ∧
          ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = p 0 * p 1) ↔
        ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F Set.univ ∧
          ∀ x t : ℝ, u ![x, t] = x * (t - 1) + F (x * exp (-t))) ∧
    (∀ u : (Fin 2 → ℝ) → ℝ,
      (ContDiffOn ℝ 1 u Set.univ ∧
          (∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = p 0 * p 1) ∧
          ∀ x : ℝ, u ![x, 0] = 0) ↔
        ∀ x t : ℝ, u ![x, t] = x * (t - 1 + exp (-t))) := by
  refine ⟨fun X s => ?_, fun s t x => ?_,
    fun u => ⟨fun ⟨hu, hpde⟩ => exists_eq_forced_of_pde hu hpde,
      fun ⟨_, hF, hu⟩ => pde_of_eq_forced hF hu⟩, fun u => ?_⟩
  · change ((∀ t, HasDerivAt X (X t) t) ∧ X 0 = s) ↔ ∀ t, X t = s * exp t
    constructor
    · rintro ⟨hX, rfl⟩ t
      simpa [expGrowthPath] using
        eq_expGrowthPath_of_hasDerivAt (r := 1) (fun τ => by simpa using hX τ) t
    · intro hs
      obtain rfl : X = expGrowthPath s 1 := funext fun τ => by simp [expGrowthPath, hs]
      exact ⟨fun t => by simpa using expGrowthPath_hasDerivAt s 1 t, by simp [expGrowthPath]⟩
  · have hem : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    exact ⟨fun h => by rw [h]; linear_combination (-s) * hem,
      fun h => by rw [h]; linear_combination (-x) * hem⟩
  · constructor
    · rintro ⟨hu, hpde, hinit⟩ x t
      obtain ⟨F, -, hFu⟩ := exists_eq_forced_of_pde hu hpde
      have hF : F (x * exp (-t)) = x * exp (-t) := by
        have h0 := hFu (x * exp (-t)) 0
        rw [hinit, neg_zero, exp_zero, mul_one] at h0
        linarith
      rw [hFu, hF]
      ring
    · intro h
      obtain ⟨hu, hpde⟩ := pde_of_eq_forced (u := u) (F := fun s => s) contDiffOn_id
        (fun x t => by rw [h]; ring)
      exact ⟨hu, hpde, fun x => by rw [h]; simp⟩

end MathlibExt.Analysis.PDE
