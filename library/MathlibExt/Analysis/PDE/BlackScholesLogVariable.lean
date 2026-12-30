/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Black–Scholes equation in a logarithmic space variable

A function `V t S` of time and a positive price is written in the logarithmic space variable
`x = log S` as `v t x = V t (exp x)`. With `D = σ ^ 2 / 2`, the Black–Scholes operator
`V_t + D S ^ 2 V_SS + r S V_S - r V` at `S = exp x` equals the constant-coefficient operator
`v_t + D v_xx + (r - D) v_x - r v` at `x`: the second-order term contributes `- D v_x`, so the
first-order coefficient is `r - D`. The multiplier `exp (α x + β t)` with
`α = (r - D) / (2 D)` and `β = - r - (D - r) ^ 2 / (4 D)` then removes the first- and zeroth-order
terms: `w = exp (α x + β t) v` satisfies `w_t + D w_xx = 0`, the heat equation run in reverse time,
exactly where `v` satisfies the constant-coefficient equation.

Partial derivatives are derivatives of the one-variable sections, the other variable held fixed:
`V_t` is `deriv (fun τ => V τ S) t`, `V_S` is `deriv (V t) S` and `V_SS` is
`deriv (deriv (V t)) S`. The computations use the chain rule for `exp`
(`Real.hasDerivAt_exp`, `HasDerivAt.comp`) and the product rule; twice continuous
differentiability on `Set.Ioi 0` gives the derivatives through
`contDiffOn_succ_iff_deriv_of_isOpen`.
-/

@[expose] public section

open Real Set

namespace MathlibExt.Analysis.PDE.BlackScholesLogVariable

/-- **The Black–Scholes operator in the logarithmic space variable.** Let $V(t, S)$ be twice
continuously differentiable in $S > 0$ at a fixed time $t$, and put $v(t, x) = V(t, e^x)$. For
all real $D$, $r$ and $x$, with $S = e^x$,
$$v_t + D\,v_{xx} + (r - D)\,v_x - r\,v = V_t + D\,S^2\,V_{SS} + r\,S\,V_S - r\,V.$$

Source: derived here. -/
theorem operator_comp_exp {V : ℝ → ℝ → ℝ} {t : ℝ} (hVS : ContDiffOn ℝ 2 (V t) (Ioi 0))
    (D r x : ℝ) :
    deriv (fun τ => V τ (exp x)) t + D * deriv (deriv (fun y => V t (exp y))) x +
        (r - D) * deriv (fun y => V t (exp y)) x - r * V t (exp x) =
      deriv (fun τ => V τ (exp x)) t + D * exp x ^ 2 * deriv (deriv (V t)) (exp x) +
        r * exp x * deriv (V t) (exp x) - r * V t (exp x) := by
  have h2 : ContDiffOn ℝ (1 + 1) (V t) (Ioi 0) := by rw [one_add_one_eq_two]; exact hVS
  obtain ⟨hdiff, -, hd1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 h2
  have hdiff' : DifferentiableOn ℝ (deriv (V t)) (Ioi 0) := hd1.differentiableOn one_ne_zero
  have hat : ∀ y : ℝ, DifferentiableAt ℝ (V t) (exp y) := fun y =>
    hdiff.differentiableAt (isOpen_Ioi.mem_nhds (exp_pos y))
  have hat' : ∀ y : ℝ, DifferentiableAt ℝ (deriv (V t)) (exp y) := fun y =>
    hdiff'.differentiableAt (isOpen_Ioi.mem_nhds (exp_pos y))
  have hg1 : ∀ y, HasDerivAt (fun z => V t (exp z)) (deriv (V t) (exp y) * exp y) y := fun y =>
    (hat y).hasDerivAt.comp y (hasDerivAt_exp y)
  have hfun : deriv (fun y => V t (exp y)) = fun y => deriv (V t) (exp y) * exp y :=
    funext fun y => (hg1 y).deriv
  have hg2 : HasDerivAt (fun y => deriv (V t) (exp y) * exp y)
      (deriv (deriv (V t)) (exp x) * exp x * exp x + deriv (V t) (exp x) * exp x) x :=
    ((hat' x).hasDerivAt.comp x (hasDerivAt_exp x)).mul (hasDerivAt_exp x)
  rw [hfun, hg2.deriv]
  dsimp only
  ring

/-- **An exponential multiplier in the logarithmic space variable.** Let $V(t, S)$ be twice
continuously differentiable in $S > 0$ at a fixed time $t$ and differentiable in time at
$(t, e^x)$, and put $v(t, x) = V(t, e^x)$ and $w(t, x) = e^{\alpha x + \beta t}\,v(t, x)$. For all
real $D$, $\alpha$, $\beta$,
$$w_t + D\,w_{xx} = e^{\alpha x + \beta t}\left(v_t + D\,v_{xx} + 2\alpha D\,v_x
+ (\beta + D\alpha^2)\,v\right).$$

Source: derived here. -/
theorem exp_mul_operator {V : ℝ → ℝ → ℝ} {t : ℝ} (hVS : ContDiffOn ℝ 2 (V t) (Ioi 0))
    (D α β x : ℝ) (hVt : DifferentiableAt ℝ (fun τ => V τ (exp x)) t) :
    deriv (fun τ => exp (α * x + β * τ) * V τ (exp x)) t +
        D * deriv (deriv (fun y => exp (α * y + β * t) * V t (exp y))) x =
      exp (α * x + β * t) * (deriv (fun τ => V τ (exp x)) t +
        D * deriv (deriv (fun y => V t (exp y))) x +
        (2 * α * D) * deriv (fun y => V t (exp y)) x + (β + D * α ^ 2) * V t (exp x)) := by
  have h2 : ContDiffOn ℝ (1 + 1) (V t) (Ioi 0) := by rw [one_add_one_eq_two]; exact hVS
  obtain ⟨hdiff, -, hd1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 h2
  have hdiff' : DifferentiableOn ℝ (deriv (V t)) (Ioi 0) := hd1.differentiableOn one_ne_zero
  have hat : ∀ y : ℝ, DifferentiableAt ℝ (V t) (exp y) := fun y =>
    hdiff.differentiableAt (isOpen_Ioi.mem_nhds (exp_pos y))
  have hat' : ∀ y : ℝ, DifferentiableAt ℝ (deriv (V t)) (exp y) := fun y =>
    hdiff'.differentiableAt (isOpen_Ioi.mem_nhds (exp_pos y))
  have hE : ∀ y, HasDerivAt (fun z => exp (α * z + β * t)) (exp (α * y + β * t) * α) y := by
    intro y
    simpa using (((hasDerivAt_id' y).const_mul α).add_const (β * t)).exp
  have hg1 : ∀ y, HasDerivAt (fun z => V t (exp z)) (deriv (V t) (exp y) * exp y) y := fun y =>
    (hat y).hasDerivAt.comp y (hasDerivAt_exp y)
  have hfun : deriv (fun y => V t (exp y)) = fun y => deriv (V t) (exp y) * exp y :=
    funext fun y => (hg1 y).deriv
  have hg2 : HasDerivAt (fun y => deriv (V t) (exp y) * exp y)
      (deriv (deriv (V t)) (exp x) * exp x * exp x + deriv (V t) (exp x) * exp x) x :=
    ((hat' x).hasDerivAt.comp x (hasDerivAt_exp x)).mul (hasDerivAt_exp x)
  have hw1 : ∀ y, HasDerivAt (fun z => exp (α * z + β * t) * V t (exp z))
      (exp (α * y + β * t) * α * V t (exp y) +
        exp (α * y + β * t) * (deriv (V t) (exp y) * exp y)) y := fun y =>
    (hE y).mul (hg1 y)
  have hwfun : deriv (fun y => exp (α * y + β * t) * V t (exp y)) = fun y =>
      exp (α * y + β * t) * α * V t (exp y) +
        exp (α * y + β * t) * (deriv (V t) (exp y) * exp y) :=
    funext fun y => (hw1 y).deriv
  have hw2 : HasDerivAt (fun y => exp (α * y + β * t) * α * V t (exp y) +
        exp (α * y + β * t) * (deriv (V t) (exp y) * exp y))
      (exp (α * x + β * t) * α * α * V t (exp x) +
          exp (α * x + β * t) * α * (deriv (V t) (exp x) * exp x) +
        (exp (α * x + β * t) * α * (deriv (V t) (exp x) * exp x) +
          exp (α * x + β * t) * (deriv (deriv (V t)) (exp x) * exp x * exp x +
            deriv (V t) (exp x) * exp x))) x :=
    (((hE x).mul_const α).mul (hg1 x)).add ((hE x).mul hg2)
  have hT : HasDerivAt (fun τ => exp (α * x + β * τ) * V τ (exp x))
      (exp (α * x + β * t) * β * V t (exp x) +
        exp (α * x + β * t) * deriv (fun τ => V τ (exp x)) t) t := by
    have hEt : HasDerivAt (fun τ => exp (α * x + β * τ)) (exp (α * x + β * t) * β) t := by
      simpa using (((hasDerivAt_id' t).const_mul β).const_add (α * x)).exp
    exact hEt.mul hVt.hasDerivAt
  rw [hT.deriv, hwfun, hw2.deriv, hfun, hg2.deriv]
  dsimp only
  ring

/-- **The Black–Scholes equation in a logarithmic space variable.** Fix $\sigma > 0$, real $r$
and a terminal time $T$, and put $D = \sigma^2/2$. Let $V(t, S)$ be differentiable in $t$ and
twice continuously differentiable in $S$ for $t < T$ and $S > 0$, and let $K$ be a function on
$S > 0$, the terminal datum. With $x = \log S$, write $v(t, x) = V(t, e^x)$.

1. The terminal problem $V_t + D\,S^2\,V_{SS} + r\,S\,V_S - r\,V = 0$ for $t < T$, $S > 0$, with
   $V(T, S) = K(S)$, holds if and only if the constant-coefficient problem on the whole line
   $v_t + D\,v_{xx} + (r - D)\,v_x - r\,v = 0$ for $t < T$, with $v(T, x) = K(e^x)$, holds. In
   particular the coefficient of $v_x$ is $r - D$, not $r$.
2. With $\alpha = (r - D)/(2D)$ and $\beta = -r - (D - r)^2/(4D)$, put
   $w(t, x) = e^{\alpha x + \beta t}\,v(t, x)$. At every $t < T$ and $x$, the equation
   $v_t + D\,v_{xx} + (r - D)\,v_x - r\,v = 0$ holds if and only if $w_t + D\,w_{xx} = 0$, the
   heat equation run in reverse time, and $w(T, x) = e^{\alpha x + \beta T}\,K(e^x)$ when
   $v(T, x) = K(e^x)$.

The values of $\alpha$ and $\beta$ are derived here. Only differentiability in $t$ is assumed,
not continuous differentiability.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 3.D, (3.D.1)–(3.D.2) and the
logarithm and completed-square calculation, p. 119; (3.D.3)–(3.D.4), p. 120)][ivrii2021pde]
(not read; unverified). -/
theorem logarithmic_space_variable {σ r T : ℝ} (hσ : 0 < σ) {V : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    (hVt : ∀ t < T, ∀ S > 0, DifferentiableAt ℝ (fun τ => V τ S) t)
    (hVS : ∀ t < T, ContDiffOn ℝ 2 (V t) (Ioi 0)) :
    let D := σ ^ 2 / 2
    let v : ℝ → ℝ → ℝ := fun t x => V t (exp x)
    let α := (r - D) / (2 * D)
    let β := -r - (D - r) ^ 2 / (4 * D)
    let w : ℝ → ℝ → ℝ := fun t x => exp (α * x + β * t) * v t x
    (((∀ t < T, ∀ S > 0, deriv (fun τ => V τ S) t + D * S ^ 2 * deriv (deriv (V t)) S +
          r * S * deriv (V t) S - r * V t S = 0) ∧ ∀ S > 0, V T S = K S) ↔
      ((∀ t < T, ∀ x : ℝ, deriv (fun τ => v τ x) t + D * deriv (deriv (v t)) x +
          (r - D) * deriv (v t) x - r * v t x = 0) ∧ ∀ x : ℝ, v T x = K (exp x))) ∧
    (∀ t < T, ∀ x : ℝ, (deriv (fun τ => v τ x) t + D * deriv (deriv (v t)) x +
          (r - D) * deriv (v t) x - r * v t x = 0 ↔
        deriv (fun τ => w τ x) t + D * deriv (deriv (w t)) x = 0)) ∧
    ∀ x : ℝ, v T x = K (exp x) → w T x = exp (α * x + β * T) * K (exp x) := by
  intro D v α β w
  have hD : D ≠ 0 := by positivity
  refine ⟨?_, fun t ht x => ?_, fun x hx => by simp only [w, hx]⟩
  · have hpde : ∀ t < T, ∀ x : ℝ, (deriv (fun τ => v τ x) t + D * deriv (deriv (v t)) x +
        (r - D) * deriv (v t) x - r * v t x = 0 ↔
        deriv (fun τ => V τ (exp x)) t + D * exp x ^ 2 * deriv (deriv (V t)) (exp x) +
          r * exp x * deriv (V t) (exp x) - r * V t (exp x) = 0) := fun t ht x => by
      rw [show deriv (fun τ => v τ x) t + D * deriv (deriv (v t)) x +
          (r - D) * deriv (v t) x - r * v t x = _ from operator_comp_exp (hVS t ht) D r x]
    constructor
    · rintro ⟨hV, hK⟩
      exact ⟨fun t ht x => (hpde t ht x).2 (hV t ht (exp x) (exp_pos x)),
        fun x => hK (exp x) (exp_pos x)⟩
    · rintro ⟨hv, hK⟩
      refine ⟨fun t ht S hS => ?_, fun S hS => ?_⟩
      · have := (hpde t ht (log S)).1 (hv t ht (log S))
        rwa [exp_log hS] at this
      · have := hK (log S)
        simp only [v, exp_log hS] at this
        exact this
  · have hα : 2 * α * D = r - D := by
      simp only [α]
      field_simp
    have hβ : β + D * α ^ 2 = -r := by
      simp only [α, β]
      field_simp
      ring
    rw [show deriv (fun τ => w τ x) t + D * deriv (deriv (w t)) x = _ from
      exp_mul_operator (hVS t ht) D α β x (hVt t ht (exp x) (exp_pos x)), hα, hβ]
    constructor
    · intro h
      simp only [v] at h
      rw [show deriv (fun τ => V τ (exp x)) t + D * deriv (deriv (fun y => V t (exp y))) x +
          (r - D) * deriv (fun y => V t (exp y)) x + -r * V t (exp x) =
        deriv (fun τ => V τ (exp x)) t + D * deriv (deriv (fun y => V t (exp y))) x +
          (r - D) * deriv (fun y => V t (exp y)) x - r * V t (exp x) by ring, h, mul_zero]
    · intro h
      have hne : exp (α * x + β * t) ≠ 0 := (exp_pos _).ne'
      have h' := (mul_eq_zero.mp h).resolve_left hne
      simp only [v]
      linarith

end MathlibExt.Analysis.PDE.BlackScholesLogVariable
