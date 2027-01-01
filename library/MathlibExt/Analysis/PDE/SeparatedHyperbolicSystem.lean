/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Components of a separated first-order hyperbolic system

In characteristic coordinates the system considered here consists of scalar equations
`∂ₜVⱼ + λⱼ ∂ₓVⱼ + αⱼ Vⱼ = fⱼ`. The coefficients `λⱼ` and `αⱼ` are real constants.

* `SeparatedHyperbolicEquationsOn` records just these equations on a given set of points.
* `IsSeparatedHyperbolicSolutionOn` reads the transport term as a derivative along a line.
* `isSeparatedHyperbolicSolutionOn_iff` identifies the two formulations wherever the components
  are differentiable.
* `IsSeparatedHyperbolicSolutionOn.apply_eq_of_sub_mul_eq` proves constancy on a characteristic
  segment in the absence of damping and forcing. It needs no transverse derivatives.

## References

* [V. Ivrii, *Partial Differential Equations* (§2.1, pp. 27–29; §2.8.2, p. 94)][ivrii2021pde]
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.SeparatedHyperbolicSystem

open Set

variable {n : ℕ}

/-- **Components of a separated hyperbolic system.** For $n$ components in one space dimension,
let $V_j$ be the real characteristic variables (Riemann invariants), $f_j$ the real forcing
terms and $\lambda_j,\alpha_j$ real constants. Both $V_j$ and $f_j$ are functions of the point
$(x,t)$ in the plane, with space first and time second. On a set $\Omega\subseteq\mathbb R^2$
the separated equations are

$$
\partial_t V_j(x,t) + \lambda_j \partial_x V_j(x,t) + \alpha_j V_j(x,t) = f_j(x,t)
\qquad ((x,t)\in\Omega,\ 1\le j\le n).
$$

The characteristics of component $j$ are the lines $x-\lambda_jt=c$, $c\in\mathbb R$.
This predicate records the equations alone. It uses the ordinary derivative in each coordinate
with the other fixed, set to zero when that derivative does not exist. There are no conditions
if $n=0$ or $\Omega$ is empty.

Source: [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of
7 June 2021 (§2.8.2, (2.8.2)–(2.8.3) and Definition 2.8.1, p. 94)][ivrii2021pde]. -/
def SeparatedHyperbolicEquationsOn (lam α : Fin n → ℝ) (f V : Fin n → ℝ × ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ (j : Fin n) (x t : ℝ), (x, t) ∈ Ω →
    deriv (fun s ↦ V j (x, s)) t + lam j * deriv (fun y ↦ V j (y, t)) x +
      α j * V j (x, t) = f j (x, t)

/-- **Separated equations along characteristics.** Let $V_j,f_j$ be real functions of space
and time, $\lambda_j,\alpha_j$ real constants, and $\Omega\subseteq\mathbb R^2$. In the
characteristic formulation, for each of the $n$ components and each real $c$, the function
$r\mapsto V_j(c+\lambda_j r,r)$ has derivative $f_j(x,t)-\alpha_j V_j(x,t)$ at every time $t$
with $(x,t)=(c+\lambda_jt,t)\in\Omega$. These are ordinary derivatives, not derivatives within
$\Omega$. For $n=0$ or empty $\Omega$ there is no condition.

Source: [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of
7 June 2021 (§§2.1.1–2.1.2, (2.1.1)–(2.1.5), pp. 27–28; §2.1.4, (2.1.6)–(2.1.7), p. 29;
§2.8.2, (2.8.3) and Definition 2.8.1, p. 94)][ivrii2021pde]. -/
def IsSeparatedHyperbolicSolutionOn (lam α : Fin n → ℝ) (f V : Fin n → ℝ × ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ (j : Fin n) (c t : ℝ), (c + lam j * t, t) ∈ Ω →
    HasDerivAt (fun r ↦ V j (c + lam j * r, r))
      (f j (c + lam j * t, t) - α j * V j (c + lam j * t, t)) t

variable {lam α : Fin n → ℝ} {f V : Fin n → ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}

/-- **Characteristic and coordinate forms of the separated equations.** If each real component
$V_j$ is differentiable at every point of $\Omega\subseteq\mathbb R^2$, the equations
$\partial_t V_j+\lambda_j\partial_x V_j+\alpha_j V_j=f_j$ on $\Omega$ are equivalent to the
characteristic formulation: along every line $x=c+\lambda_jt$ the time derivative of the
component is $f_j-\alpha_j V_j$ at points in $\Omega$. Here $\lambda_j,\alpha_j$ are real
constants and $f_j$ is real-valued. The equivalence is derived here.

Source: [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of
7 June 2021 (§2.1.1, (2.1.1)–(2.1.2), p. 27; §2.8.2, (2.8.3), p. 94)][ivrii2021pde]. -/
theorem isSeparatedHyperbolicSolutionOn_iff (hd : ∀ j, ∀ p ∈ Ω, DifferentiableAt ℝ (V j) p) :
    IsSeparatedHyperbolicSolutionOn lam α f V Ω ↔ SeparatedHyperbolicEquationsOn lam α f V Ω := by
  have step (j : Fin n) (c t : ℝ) (hp : (c + lam j * t, t) ∈ Ω) :
      HasDerivAt (fun r ↦ V j (c + lam j * r, r))
        (f j (c + lam j * t, t) - α j * V j (c + lam j * t, t)) t ↔
      deriv (fun s ↦ V j (c + lam j * t, s)) t + lam j * deriv (fun y ↦ V j (y, t))
        (c + lam j * t) + α j * V j (c + lam j * t, t) = f j (c + lam j * t, t) := by
    let x := c + lam j * t
    let D := fderiv ℝ (V j) (x, t)
    have hD : HasFDerivAt (V j) D (x, t) := (hd j _ hp).hasFDerivAt
    have htime : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hspace : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have ht : deriv (fun s ↦ V j (x, s)) t = D (0, 1) :=
      (hD.comp_hasDerivAt t htime).deriv
    have hx : deriv (fun y ↦ V j (y, t)) x = D (1, 0) :=
      (hD.comp_hasDerivAt x hspace).deriv
    have hline : HasDerivAt (fun r : ℝ ↦ c + lam j * r) (lam j) t := by
      simpa using ((hasDerivAt_id t).const_mul (lam j)).const_add c
    have hpath : HasDerivAt (fun r : ℝ ↦ (c + lam j * r, r)) (lam j, (1 : ℝ)) t :=
      hline.prodMk (hasDerivAt_id t)
    have hv := hD.comp_hasDerivAt_of_eq t hpath rfl
    have hsplit : D (lam j, 1) = D (0, 1) + lam j * D (1, 0) := by
      rw [show (lam j, (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) + lam j • ((1 : ℝ), (0 : ℝ)) by
        ext <;> simp, map_add, map_smul, smul_eq_mul]
    rw [ht, hx, ← hsplit, ← eq_sub_iff_add_eq]
    exact ⟨fun h ↦ hv.unique h, fun h ↦ h ▸ hv⟩
  constructor
  · intro h j x t hp
    have hm : (x - lam j * t + lam j * t, t) ∈ Ω := by simpa using hp
    simpa using (step j _ _ hm).mp (h j _ _ hm)
  · exact fun h j c t hp ↦ (step j c t hp).mpr (h j _ _ hp)

/-- **Constancy along a characteristic segment.** Suppose the $n$ real components $V_j$ solve
in characteristic form on $\Omega\subseteq\mathbb R^2$, with real speeds $\lambda_j$, damping
coefficients $\alpha_j$ and forcing terms $f_j$. If $\alpha_j=0$ and $f_j$ vanishes on $\Omega$,
then $V_j(x,t)=V_j(y,s)$ whenever $x-\lambda_j t=y-\lambda_j s$ and the segment joining the two
points lies in $\Omega$. Either time may come first, and they may coincide.

Source: [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of
7 June 2021 (§2.8.2, Definition 2.8.1, p. 94; §2.1.2, (2.1.4)–(2.1.5), pp. 27–28)][ivrii2021pde]. -/
theorem IsSeparatedHyperbolicSolutionOn.apply_eq_of_sub_mul_eq
    (h : IsSeparatedHyperbolicSolutionOn lam α f V Ω) {j : Fin n} (hα : α j = 0)
    (hf : ∀ p ∈ Ω, f j p = 0) {x t y s : ℝ} (hc : x - lam j * t = y - lam j * s)
    (hseg : ∀ r ∈ Icc (min t s) (max t s), (x - lam j * t + lam j * r, r) ∈ Ω) :
    V j (x, t) = V j (y, s) := by
  let c := x - lam j * t
  let g := fun r ↦ V j (c + lam j * r, r)
  have hg : ∀ r ∈ Icc (min t s) (max t s), HasDerivAt g 0 r := by
    intro r hr
    have hv := h j c r (hseg r hr)
    rw [hf _ (hseg r hr), hα, zero_mul, sub_zero] at hv
    exact hv
  have heq : ∀ r ∈ Icc (min t s) (max t s), g r = g (min t s) :=
    constant_of_has_deriv_right_zero (fun r hr ↦ (hg r hr).continuousAt.continuousWithinAt)
      fun r hr ↦ (hg r (Ico_subset_Icc_self hr)).hasDerivWithinAt
  have ht := heq t ⟨min_le_left _ _, le_max_left _ _⟩
  have hs := heq s ⟨min_le_right _ _, le_max_right _ _⟩
  have hcs : c + lam j * s = y := by rw [show c = y - lam j * s from hc, sub_add_cancel]
  simpa only [g, hcs, show c + lam j * t = x from sub_add_cancel _ _] using ht.trans hs.symm

end MathlibExt.Analysis.PDE.SeparatedHyperbolicSystem
