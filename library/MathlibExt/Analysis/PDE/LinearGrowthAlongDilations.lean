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
# Linear growth along dilation characteristics

The transport equation $u_t+xu_x=u$ on the $(x,t)$-plane has the characteristics $x=se^t$; its
$C^1$ solutions are exactly the functions $u(x,t)=e^tF(xe^{-t})$ with $F\in C^1(\mathbb R)$, and the
initial values $u(x,0)=x^2$ give $u(x,t)=x^2e^{-t}$.

## Main results

* `MathlibExt.Analysis.PDE.linear_growth_along_dilation_characteristics`: the characteristics,
  the general $C^1$ solution and the solution with initial values $x^2$.

## Implementation notes

A point $(x,t)$ of the plane is a vector `![x, t] : Fin 2 → ℝ`, with $x$ the coordinate `0` and $t$
the coordinate `1`; $u_x$ and $u_t$ are main's `MetaMathlibExt.partialDeriv u 0` and
`MetaMathlibExt.partialDeriv u 1`, and $C^1$ is `ContDiffOn ℝ 1 · Set.univ`. The characteristics
are the integral curves of the field $x\mapsto x$, Mathlib's `IsIntegralCurve`. The proof uses the
two lemmas of `MathlibExt/Analysis/PDE/DilationCharacteristics.lean`.

## References

* [Ivrii, *Partial Differential Equations* (§2.1.5, Definition 2.1.2(b) and Example 2.1.5, p. 30;
  §2.1.4, (2.1.6)–(2.1.7), p. 29)][ivrii2021pde] (not read; unverified).
-/

public section

open MetaMathlibExt Real MathlibExt.Analysis.ODE.ExponentialGrowth

namespace MathlibExt.Analysis.PDE

/-- A $C^1$ solution of $u_t+xu_x=u$ is $e^tF(xe^{-t})$ with $F(s)=u(s,0)$. -/
private lemma exists_eq_exp_mul_of_linearGrowth {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u Set.univ)
    (hpde : ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = u p) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F Set.univ ∧ ∀ x t : ℝ, u ![x, t] = exp t * F (x * exp (-t)) := by
  have hu' : ContDiff ℝ 1 u := contDiffOn_univ.mp hu
  have hd : Differentiable ℝ u := hu'.differentiable one_ne_zero
  have he : (fun s : ℝ => (![s, 0] : Fin 2 → ℝ)) = fun s => s • (Pi.single 0 1 : Fin 2 → ℝ) := by
    funext s; ext i; fin_cases i <;> simp
  refine ⟨fun s => u ![s, 0], contDiffOn_univ.mpr ?_, fun x t => ?_⟩
  · have hc : ContDiff ℝ 1 (fun s : ℝ => (![s, 0] : Fin 2 → ℝ)) := by
      rw [he]; exact contDiff_id.smul contDiff_const
    exact hu'.comp hc
  have hw := eq_comp_dilation_zero (w := fun p => exp (-(p 1)) * u p) (fun s τ => by
      have h := (hasDerivAt_neg τ).exp.fun_mul (hasDerivAt_comp_dilation hd s τ)
      have hp := hpde ![s * exp τ, τ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
      convert h using 1
      linear_combination (-exp (-τ)) * hp) x t
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, exp_zero, one_mul] at hw
  have hem : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  change u ![x, t] = exp t * u ![x * exp (-t), 0]
  linear_combination exp t * hw - u ![x, t] * hem

/-- Each $e^tF(xe^{-t})$ with $F\in C^1$ is a $C^1$ solution of $u_t+xu_x=u$. -/
private lemma linearGrowth_of_eq_exp_mul {u : (Fin 2 → ℝ) → ℝ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Set.univ) (hu : ∀ x t : ℝ, u ![x, t] = exp t * F (x * exp (-t))) :
    ContDiffOn ℝ 1 u Set.univ ∧ ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = u p := by
  have hpt : ∀ p : Fin 2 → ℝ, p = ![p 0, p 1] := fun p => by
    ext i; fin_cases i <;> rfl
  have hexp : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => exp (-τ)) (-exp (-τ)) τ := fun τ => by
    simpa using (hasDerivAt_neg τ).exp
  have hF' : ContDiff ℝ 1 F := contDiffOn_univ.mp hF
  have hFd : Differentiable ℝ F := hF'.differentiable one_ne_zero
  have hue : u = fun p => exp (p 1) * F (p 0 * exp (-(p 1))) := by
    funext p
    rw [hpt p, hu]
    simp
  subst hue
  have hc0 : ContDiff ℝ 1 (fun p : Fin 2 → ℝ => p 0) := by fun_prop
  have hc1 : ContDiff ℝ 1 (fun p : Fin 2 → ℝ => p 1) := by fun_prop
  have hcd : ContDiff ℝ 1 (fun p : Fin 2 → ℝ => exp (p 1) * F (p 0 * exp (-(p 1)))) :=
    (contDiff_exp.comp hc1).mul (hF'.comp (hc0.mul (contDiff_exp.comp hc1.neg)))
  have hi : ∀ a b : ℝ, HasDerivAt (fun τ => exp b * F ((a + τ) * exp (-b)))
      (deriv F (a * exp (-b))) 0 := by
    intro a b
    have hin : HasDerivAt (fun τ : ℝ => (a + τ) * exp (-b)) (exp (-b)) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_add a).mul_const (exp (-b)) using 1
      ring
    have hF0 : HasDerivAt F (deriv F (a * exp (-b))) ((fun τ : ℝ => (a + τ) * exp (-b)) 0) := by
      change HasDerivAt F _ ((a + 0) * exp (-b))
      rw [add_zero]; exact (hFd _).hasDerivAt
    have h := (hF0.comp 0 hin).const_mul (exp b)
    simp only [Function.comp_def] at h
    convert h using 1
    have : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination (-deriv F (a * exp (-b))) * this
  have hii : ∀ a b : ℝ, HasDerivAt (fun τ => exp (b + τ) * F (a * exp (-(b + τ))))
      (exp b * F (a * exp (-b)) - a * deriv F (a * exp (-b))) 0 := by
    intro a b
    have ha : HasDerivAt (fun τ : ℝ => exp (b + τ)) (exp b) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_add b).exp using 1
      simp
    have hb : HasDerivAt (fun τ : ℝ => a * exp (-(b + τ))) (-(a * exp (-b))) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).const_add b).neg.exp).const_mul a using 1
      simp
    have hF0 : HasDerivAt F (deriv F (a * exp (-b)))
        ((fun τ : ℝ => a * exp (-(b + τ))) 0) := by
      change HasDerivAt F _ (a * exp (-(b + 0)))
      rw [add_zero]; exact (hFd _).hasDerivAt
    have h := ha.fun_mul (hF0.comp 0 hb)
    simp only [Function.comp_def, add_zero] at h
    convert h using 1
    have : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination (a * deriv F (a * exp (-b))) * this
  refine ⟨contDiffOn_univ.mpr hcd, fun p => ?_⟩
  have e0 : ∀ τ : ℝ, (p + τ • Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = p 0 + τ ∧
      (p + τ • Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = p 1 := fun τ => by simp
  have e1 : ∀ τ : ℝ, (p + τ • Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = p 0 ∧
      (p + τ • Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = p 1 + τ := fun τ => by simp
  rw [partialDeriv_spec, partialDeriv_spec]
  simp only [e0, e1]
  rw [(hii (p 0) (p 1)).deriv, (hi (p 0) (p 1)).deriv]
  ring

/-- **Linear growth along dilation characteristics.** For $(x,t)\in\mathbb R^2$, let $u$ satisfy
$u_t+x u_x=u$. The characteristics are $x=se^t$ for $s\in\mathbb R$, and the general real $C^1$
solution is

$$
u(x,t)=e^t F(xe^{-t}),\qquad F\in C^1(\mathbb R).
$$

With initial values $u(x,0)=x^2$ on $\mathbb R$, this gives $u(x,t)=x^2e^{-t}$.

Here a characteristic is a curve $t\mapsto(x(t),t)$ whose speed $x'(t)$ is the coefficient $x(t)$
of $u_x$. A function is a $C^1$ solution exactly when it has the displayed form, and a $C^1$
solution with these initial values exactly when it is $x^2e^{-t}$.

Source: [Ivrii, *Partial Differential Equations* (§2.1.5, Definition 2.1.2(b) and Example 2.1.5,
p. 30; §2.1.4, (2.1.6)–(2.1.7), p. 29)][ivrii2021pde] (not read; unverified). -/
theorem linear_growth_along_dilation_characteristics :
    (∀ X : ℝ → ℝ, IsIntegralCurve X (fun _ x => x) ↔ ∃ s : ℝ, ∀ t, X t = s * exp t) ∧
    (∀ u : (Fin 2 → ℝ) → ℝ,
      (ContDiffOn ℝ 1 u Set.univ ∧ ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = u p) ↔
        ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F Set.univ ∧
          ∀ x t : ℝ, u ![x, t] = exp t * F (x * exp (-t))) ∧
    (∀ u : (Fin 2 → ℝ) → ℝ,
      (ContDiffOn ℝ 1 u Set.univ ∧ (∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = u p) ∧
          ∀ x : ℝ, u ![x, 0] = x ^ 2) ↔
        ∀ x t : ℝ, u ![x, t] = x ^ 2 * exp (-t)) := by
  have hgen : ∀ u : (Fin 2 → ℝ) → ℝ,
      (ContDiffOn ℝ 1 u Set.univ ∧ ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = u p) ↔
        ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F Set.univ ∧
          ∀ x t : ℝ, u ![x, t] = exp t * F (x * exp (-t)) := fun u =>
    ⟨fun ⟨hu, hpde⟩ => exists_eq_exp_mul_of_linearGrowth hu hpde,
      fun ⟨_, hF, hu⟩ => linearGrowth_of_eq_exp_mul hF hu⟩
  refine ⟨fun X => ?_, hgen, fun u => ⟨?_, ?_⟩⟩
  · change (∀ t, HasDerivAt X (X t) t) ↔ ∃ s : ℝ, ∀ t, X t = s * exp t
    refine ⟨fun hX => ⟨X 0, fun t => ?_⟩, fun ⟨s, hs⟩ t => ?_⟩
    · have h := eq_expGrowthPath_of_hasDerivAt (r := 1) (fun τ => by simpa using hX τ) t
      simpa [expGrowthPath] using h
    · rw [show X = expGrowthPath s 1 from funext fun τ => by simp [expGrowthPath, hs]]
      simpa using expGrowthPath_hasDerivAt s 1 t
  · rintro ⟨hu, hpde, hinit⟩
    obtain ⟨F, -, hFu⟩ := (hgen u).mp ⟨hu, hpde⟩
    have hF0 : ∀ s, F s = s ^ 2 := fun s => by
      have h := hFu s 0
      simp only [exp_zero, neg_zero, mul_one, one_mul] at h
      rw [← h, hinit]
    intro x t
    rw [hFu, hF0]
    have : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination (x ^ 2 * exp (-t)) * this
  · intro h
    have hFu : ∀ x t : ℝ, u ![x, t] = exp t * (fun s : ℝ => s ^ 2) (x * exp (-t)) := by
      intro x t
      rw [h]
      have : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      linear_combination (-(x ^ 2 * exp (-t))) * this
    obtain ⟨hu, hpde⟩ := (hgen u).mpr ⟨fun s => s ^ 2, contDiffOn_univ.mpr (by fun_prop), hFu⟩
    exact ⟨hu, hpde, fun x => by rw [h]; simp⟩

end MathlibExt.Analysis.PDE
