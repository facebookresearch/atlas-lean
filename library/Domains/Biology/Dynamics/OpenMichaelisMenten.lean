/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue

/-!
# The open Michaelis–Menten mechanism with substrate inflow

Substrate $S$ flows in at a constant rate $k_0$ and is converted by an enzyme $E$ through a complex
$C$: $\varnothing \to S$ at rate $k_0$, $S + E \rightleftharpoons C$ with rate constants $k_1$ and
$k_{-1}$, and $C \to E + P$ with rate constant $k_2$. With the total enzyme $e_T = e + c$ conserved,
mass action gives the planar system

$$\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c,$$

written here with `openSubstrateRate` and the closed mechanism's `complexRate` at free enzyme
$e_T - c$. In Lean, `kb` stands for $k_{-1}$ and `eT` for $e_T$; each result states the signs of
the parameters it assumes.

## Main definitions

* `openSubstrateRate`, `IsSolution`: the substrate rate and the solutions on $[0, \infty)$.
* `stationaryPoint`, `jacobian`: the point $P_0$ and the Jacobian matrix of the system.
* `qssValue`, `qssCurve`: the quasi-steady-state value $w(s)$ and its graph over $s > 0$.
* `IsForwardInvariant`, `wedge`, `epsStar`: forward invariance of a set of states, the wedge $W_1$
  between the nullclines and the parameter $\varepsilon^*$.

## Main results

* `exists_isSolution`, `IsSolution.nonneg`: solutions exist for all $t \ge 0$ and never leave the
  closed first quadrant.
* `IsSolution.complex_le_of_le`, `IsSolution.exists_complex_le`: once in the strip $c \le e_T$, a
  solution stays there, and it gets there when $e_T > 0$ and $k_{-1} + k_2 > 0$;
  `IsSolution.complex_pos_of_eT_eq_zero`: at $e_T = 0$ a positive complex stays positive.
* `stationary_iff`, `stationaryPoint_nonneg_iff`, `stationaryPoint_neg_pos_iff`: under the
  genericity conditions $P_0$ is the unique equilibrium; it lies in the first quadrant exactly
  when $k_2e_T > k_0$ and in the second exactly when $k_2e_T < k_0$.
* `charpoly_jacobian_stationaryPoint_of_lt`, `charpoly_jacobian_stationaryPoint_of_gt`,
  `hasDerivAt_jacobian`: $P_0$ is an attracting node, respectively a saddle.
* `IsSolution.eq_of_periodic`: no non-constant periodic solution in the first quadrant.
* `IsSolution.tendsto_stationaryPoint`, `IsSolution.tendsto_atTop_of_lt`: convergence to $P_0$
  when $k_2e_T > k_0$; $s \to \infty$ and $c \to e_T$ when $k_2e_T < k_0$.
* `isForwardInvariant_qssCurve_iff`, `mem_qssCurve_iff_complexRate_eq_zero`, `qssCurve_zero_zero`,
  `not_isForwardInvariant_zero_zero`: the parameter values at which the QSS curve is invariant,
  and the reducible case $k_{-1} = k_2 = 0$.
* `isForwardInvariant_wedge`, `openSubstrateRate_nonneg_of_mem_wedge`,
  `IsSolution.sq_sub_qssValue_le`: solutions stay in the wedge $W_1$, and for a solution from
  $W_1$ the squared vertical distance $(c - w(s))^2$ to the QSS curve is at most
  $(c(0) - w(s(0)))^2e^{-(k_{-1} + k_2)t} + (\varepsilon^*)^2$.
* `qssValue_eq_qssComplex`, `openSubstrateRate_qssComplex`: $w$ is the closed mechanism's
  `qssComplex` for $k_1 \ne 0$, and the open standard QSSA is $\dot s = k_0 - k_2e_Ts/(K_M + s)$.

## Implementation notes

Real division is totalized. The quasi-steady-state value is the source's
$w(s) = k_1e_Ts/(k_1s + k_{-1} + k_2)$, which is $0$ at $k_1 = 0$, whereas the closed mechanism's
`qssComplex`, $e_Ts/(K_M + s)$, is $e_T$ there for $s \ne 0$ (Lean's $K_M = 0$); the two agree for
$k_1 \ne 0$ (`qssValue_eq_qssComplex`). The global-existence proof follows the one of
`MathlibExt.Biology.Dynamics.MichaelisMenten.exists_isSolution_nonneg` for the closed mechanism.

## References

* [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
  approximation in an open Michaelis–Menten reaction mechanism* (Sections 2–6)][eilertsen2021quasi]
-/

public section

open Filter Topology Set Real Polynomial
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant substrateRate complexRate
  qssComplex mmRate substrateRate_qss)

namespace Domains.Biology.Dynamics.OpenMichaelisMenten

/-! ### The model -/

/-- **Substrate rate of the open mechanism.** For an inflow rate $k_0$, rate constants $k_1$ and
$k_{-1}$ (`kb`), a total enzyme concentration $e_T$ (`eT`) and a state $(s, c)$, the rate
$k_0 - k_1(e_T - c)s + k_{-1}c$: the inflow $k_0$ plus the mass-action rate `substrateRate` of the
closed mechanism at free enzyme $e_T - c$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eq. (2.4))][eilertsen2021quasi]. -/
def openSubstrateRate (k₀ k₁ kb eT s c : ℝ) : ℝ :=
  k₀ + substrateRate k₁ kb s c (eT - c)

-- Unfolds `openSubstrateRate`.
theorem openSubstrateRate_def (k₀ k₁ kb eT s c : ℝ) :
    openSubstrateRate k₀ k₁ kb eT s c = k₀ - k₁ * (eT - c) * s + kb * c := by
  unfold openSubstrateRate substrateRate; ring

/-- **Solutions of the open mechanism.** For an inflow rate $k_0$, rate constants $k_1$, $k_{-1}$
(`kb`), $k_2$ and a total enzyme concentration $e_T$ (`eT`), a pair of real functions $(s, c)$ is a
solution on $[0, \infty)$ when at every time $t \ge 0$ both have two-sided derivatives with

$$s'(t) = k_0 - k_1(e_T - c(t))s(t) + k_{-1}c(t),$$

$$c'(t) = k_1(e_T - c(t))s(t) - (k_{-1} + k_2)c(t),$$

that is `openSubstrateRate` and the closed mechanism's `complexRate` at free enzyme $e_T - c(t)$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eq. (2.4))][eilertsen2021quasi]. -/
structure IsSolution (k₀ k₁ kb k₂ eT : ℝ) (s c : ℝ → ℝ) : Prop where
  hasDerivAt_substrate : ∀ t, 0 ≤ t → HasDerivAt s (openSubstrateRate k₀ k₁ kb eT (s t) (c t)) t
  hasDerivAt_complex : ∀ t, 0 ≤ t → HasDerivAt c (complexRate k₁ kb k₂ (s t) (c t) (eT - c t)) t

/-- **The point $P_0$.** For an inflow rate $k_0$, rate constants $k_1$, $k_{-1}$ (`kb`), $k_2$ and
a total enzyme concentration $e_T$ (`eT`), the point

$$P_0 = \left(\frac{(k_{-1} + k_2)k_0}{k_1(k_2e_T - k_0)}, \frac{k_0}{k_2}\right),$$

written with the Michaelis constant $K_M = (k_{-1} + k_2)/k_1$ (`michaelisConstant`) as
$(K_Mk_0/(k_2e_T - k_0), k_0/k_2)$; real division gives $0$ for a zero denominator.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eq. (3.2))][eilertsen2021quasi]. -/
noncomputable def stationaryPoint (k₀ k₁ kb k₂ eT : ℝ) : ℝ × ℝ :=
  (michaelisConstant k₁ kb k₂ * k₀ / (k₂ * eT - k₀), k₀ / k₂)

-- Unfolds `stationaryPoint`.
theorem stationaryPoint_def (k₀ k₁ kb k₂ eT : ℝ) :
    stationaryPoint k₀ k₁ kb k₂ eT = ((kb + k₂) * k₀ / (k₁ * (k₂ * eT - k₀)), k₀ / k₂) := by
  unfold stationaryPoint michaelisConstant
  rw [div_mul_eq_mul_div, div_div]

/-- **Jacobian matrix of the open system.** For rate constants $k_1$, $k_{-1}$ (`kb`), $k_2$, a
total enzyme concentration $e_T$ (`eT`) and a state $(s, c)$, the real $2 \times 2$ matrix with
first row $(-k_1(e_T - c), k_1s + k_{-1})$ and second row $(k_1(e_T - c), -(k_1s + k_{-1} + k_2))$.

Source: derived here from the system of [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On
the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism* (Eq.
(2.4))][eilertsen2021quasi]. -/
def jacobian (k₁ kb k₂ eT s c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(k₁ * (eT - c)), k₁ * s + kb; k₁ * (eT - c), -(k₁ * s + kb + k₂)]

/-- **Quasi-steady-state value of the complex.** For rate constants $k_1$, $k_{-1}$ (`kb`), $k_2$, a
total enzyme concentration $e_T$ (`eT`) and a substrate level $s$, the value
$w(s) = k_1e_Ts/(k_1s + k_{-1} + k_2)$; real division gives $w(s) = 0$ when
$k_1s + k_{-1} + k_2 = 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eq. (4.1))][eilertsen2021quasi]. -/
noncomputable def qssValue (k₁ kb k₂ eT s : ℝ) : ℝ :=
  k₁ * eT * s / (k₁ * s + kb + k₂)

/-- **QSS curve.** For rate constants $k_1$, $k_{-1}$ (`kb`), $k_2$ and a total enzyme concentration
$e_T$ (`eT`), the graph $\{(s, w(s)) : s > 0\}$ of the quasi-steady-state value
$w(s) = k_1e_Ts/(k_1s + k_{-1} + k_2)$ (`qssValue`) over the open half-line $s > 0$. At $s = 0$ the
formula is $0/0$ when $k_{-1} = k_2 = 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eqs.
(4.1)–(4.2))][eilertsen2021quasi]; the graph over $s > 0$ is the reading of the ATLAS roadmap page
*Open Michaelis–Menten mechanism with substrate inflow*. -/
def qssCurve (k₁ kb k₂ eT : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 = qssValue k₁ kb k₂ eT p.1}

-- Membership in `qssCurve`.
theorem mem_qssCurve_iff {k₁ kb k₂ eT : ℝ} {p : ℝ × ℝ} :
    p ∈ qssCurve k₁ kb k₂ eT ↔ 0 < p.1 ∧ p.2 = qssValue k₁ kb k₂ eT p.1 :=
  Iff.rfl

/-- **Forward invariance.** For an inflow rate $k_0$, rate constants $k_1$, $k_{-1}$ (`kb`), $k_2$
and a total enzyme concentration $e_T$ (`eT`), a set $A$ of states $(s, c)$ is forward invariant
when every solution $(s, c)$ of the open system on $[0, \infty)$ (`IsSolution`) with
$(s(0), c(0)) \in A$ has $(s(t), c(t)) \in A$ for all $t \ge 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(c), Lemma
3)][eilertsen2021quasi], where such sets are called positively invariant. -/
def IsForwardInvariant (k₀ k₁ kb k₂ eT : ℝ) (A : Set (ℝ × ℝ)) : Prop :=
  ∀ s c : ℝ → ℝ, IsSolution k₀ k₁ kb k₂ eT s c → (s 0, c 0) ∈ A → ∀ t, 0 ≤ t → (s t, c t) ∈ A

-- Unfolds `IsForwardInvariant`.
theorem isForwardInvariant_iff {k₀ k₁ kb k₂ eT : ℝ} {A : Set (ℝ × ℝ)} :
    IsForwardInvariant k₀ k₁ kb k₂ eT A ↔
      ∀ s c : ℝ → ℝ, IsSolution k₀ k₁ kb k₂ eT s c → (s 0, c 0) ∈ A →
        ∀ t, 0 ≤ t → (s t, c t) ∈ A :=
  Iff.rfl

/-- **The wedge $W_1$.** For an inflow rate $k_0$, rate constants $k_1$, $k_{-1}$ (`kb`), $k_2$ and
a total enzyme concentration $e_T$ (`eT`), the set of states $(s, c)$ with $s \ge 0$ and

$$\max\{0, (k_1e_Ts - k_0)/(k_1s + k_{-1})\} \le c \le k_1e_Ts/(k_1s + k_{-1} + k_2),$$

between the nullclines of $s$ and $c$; real division gives $0$ for a zero denominator.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 3 and Eqs.
(4.6)–(4.7))][eilertsen2021quasi]. -/
noncomputable def wedge (k₀ k₁ kb k₂ eT : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ max 0 ((k₁ * eT * p.1 - k₀) / (k₁ * p.1 + kb)) ≤ p.2 ∧
    p.2 ≤ k₁ * eT * p.1 / (k₁ * p.1 + kb + k₂)}

-- Membership in `wedge`.
theorem mem_wedge_iff {k₀ k₁ kb k₂ eT : ℝ} {p : ℝ × ℝ} :
    p ∈ wedge k₀ k₁ kb k₂ eT ↔ 0 ≤ p.1 ∧ max 0 ((k₁ * eT * p.1 - k₀) / (k₁ * p.1 + kb)) ≤ p.2 ∧
      p.2 ≤ k₁ * eT * p.1 / (k₁ * p.1 + kb + k₂) :=
  Iff.rfl

/-- **The parameter $\varepsilon^*$.** For an inflow rate $k_0$, rate constants $k_1$, $k_{-1}$
(`kb`), $k_2$ and a total enzyme concentration $e_T$ (`eT`),
$\varepsilon^* = k_0k_1e_T/(k_{-1} + k_2)^2$; real division gives $0$ when $k_{-1} + k_2 = 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eq. (4.16))][eilertsen2021quasi]. -/
noncomputable def epsStar (k₀ k₁ kb k₂ eT : ℝ) : ℝ :=
  k₀ * k₁ * eT / (kb + k₂) ^ 2

-- Unfolds `epsStar`.
theorem epsStar_def (k₀ k₁ kb k₂ eT : ℝ) :
    epsStar k₀ k₁ kb k₂ eT = k₀ * k₁ * eT / (kb + k₂) ^ 2 := by
  rw [epsStar]

-- Unfolds `qssValue`.
theorem qssValue_def (k₁ kb k₂ eT s : ℝ) :
    qssValue k₁ kb k₂ eT s = k₁ * eT * s / (k₁ * s + kb + k₂) := by
  rw [qssValue]

-- Unfolds `jacobian`.
theorem jacobian_def (k₁ kb k₂ eT s c : ℝ) :
    jacobian k₁ kb k₂ eT s c =
      !![-(k₁ * (eT - c)), k₁ * s + kb; k₁ * (eT - c), -(k₁ * s + kb + k₂)] := by
  rw [jacobian]

/-! ### Reuse of the closed mechanism -/

/-- **Link to the closed mechanism.** For rate constants $k_1 \ne 0$, $k_{-1}$, $k_2$, a total
enzyme concentration $e_T$ and every real $s$, the quasi-steady-state value
$w(s) = k_1e_Ts/(k_1s + k_{-1} + k_2)$ equals the closed mechanism's `qssComplex`, $e_Ts/(K_M + s)$
with $K_M = (k_{-1} + k_2)/k_1$ (both are $0$ where their denominators vanish).

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Section 4.2, Eq. (4.1) and the remark
after it)][eilertsen2021quasi]. -/
theorem qssValue_eq_qssComplex {k₁ kb k₂ eT : ℝ} (hk₁ : k₁ ≠ 0) (s : ℝ) :
    qssValue k₁ kb k₂ eT s = qssComplex k₁ kb k₂ eT s := by
  unfold qssValue qssComplex michaelisConstant
  rw [show (kb + k₂) / k₁ + s = (k₁ * s + kb + k₂) / k₁ by field_simp; ring, div_div_eq_mul_div]
  ring

/-- **Open standard QSSA.** Let $k_1 > 0$, let $k_0$, $k_{-1}$, $k_2$, $e_T$ be real numbers,
$K_M = (k_{-1} + k_2)/k_1$, and let $s$ satisfy $K_M + s \ne 0$. Replacing $c$ by $e_Ts/(K_M + s)$
(`qssComplex`) in the substrate rate $k_0 - k_1(e_T - c)s + k_{-1}c$ gives
$k_0 - k_2e_Ts/(K_M + s)$, the rate law `mmRate` with $V_{\max} = k_2e_T$ subtracted from the
inflow; a corollary of `substrateRate_qss`.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eqs. (2.6b) and
(2.8))][eilertsen2021quasi]. -/
theorem openSubstrateRate_qssComplex {k₀ k₁ kb k₂ eT s : ℝ} (hk₁ : 0 < k₁)
    (hs : michaelisConstant k₁ kb k₂ + s ≠ 0) :
    openSubstrateRate k₀ k₁ kb eT s (qssComplex k₁ kb k₂ eT s) =
      k₀ - mmRate (k₂ * eT) (michaelisConstant k₁ kb k₂) s := by
  rw [openSubstrateRate, substrateRate_qss hk₁ hs, sub_eq_add_neg]

/-! ### The stationary point -/

/-- **The stationary point.** Let $k_0$, $k_{-1}$, $e_T$ be real numbers and $k_1 \ne 0$,
$k_2 \ne 0$, $k_2e_T \ne k_0$ (the genericity conditions). A state $(s, c) \in \mathbb{R}^2$
satisfies $k_0 - k_1(e_T - c)s + k_{-1}c = 0$ and $k_1(e_T - c)s - (k_{-1} + k_2)c = 0$ if and only
if $(s, c) = P_0$ (`stationaryPoint`).

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(b), Eqs.
(3.1)–(3.2))][eilertsen2021quasi]. -/
theorem stationary_iff {k₀ k₁ kb k₂ eT : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hgen : k₂ * eT - k₀ ≠ 0) (s c : ℝ) :
    (openSubstrateRate k₀ k₁ kb eT s c = 0 ∧ complexRate k₁ kb k₂ s c (eT - c) = 0) ↔
      (s, c) = stationaryPoint k₀ k₁ kb k₂ eT := by
  rw [stationaryPoint_def, openSubstrateRate_def]
  unfold complexRate
  constructor
  · rintro ⟨h1, h2⟩
    have hc : c = k₀ / k₂ := by
      field_simp
      linarith
    have hden : eT - c ≠ 0 := by
      rw [hc]
      intro h
      apply hgen
      field_simp at h
      linarith
    refine Prod.ext ?_ hc
    simp only
    rw [eq_div_iff (mul_ne_zero hk₁ hgen)]
    have h3 : k₁ * (eT - c) * s = (kb + k₂) * c := by linarith
    have h4 : k₂ * eT - k₀ = k₂ * (eT - c) := by rw [hc]; field_simp
    rw [h4, hc]
    field_simp
    rw [hc] at h3
    field_simp at h3
    linear_combination h3
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hs, hc⟩ := h
    subst hs hc
    have key : k₁ * (eT - k₀ / k₂) * ((kb + k₂) * k₀ / (k₁ * (k₂ * eT - k₀))) =
        (kb + k₂) * (k₀ / k₂) := by
      rw [show eT - k₀ / k₂ = (k₂ * eT - k₀) / k₂ by field_simp]
      field_simp
    have hk : k₀ - k₂ * (k₀ / k₂) = 0 := by field_simp; ring
    constructor
    · linear_combination (-1 : ℝ) * key + hk
    · linear_combination key


/-- **Where $P_0$ lies: first quadrant.** Let $k_0, k_{-1}, e_T \ge 0$, $k_1, k_2 > 0$ and
$k_2e_T \ne k_0$ (the genericity conditions for nonnegative rate constants). The point $P_0$
(`stationaryPoint`) lies in the closed first quadrant $\{s \ge 0, c \ge 0\}$ exactly when
$k_2e_T > k_0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(b), Eq.
(3.3))][eilertsen2021quasi]. -/
theorem stationaryPoint_nonneg_iff {k₀ k₁ kb k₂ eT : ℝ} (hk₀ : 0 ≤ k₀) (hk₁ : 0 < k₁)
    (hkb : 0 ≤ kb) (hk₂ : 0 < k₂) (heT : 0 ≤ eT) (hgen : k₂ * eT - k₀ ≠ 0) :
    (0 ≤ (stationaryPoint k₀ k₁ kb k₂ eT).1 ∧ 0 ≤ (stationaryPoint k₀ k₁ kb k₂ eT).2) ↔
      k₀ < k₂ * eT := by
  rw [stationaryPoint_def]
  constructor
  · rintro ⟨h1, -⟩
    by_contra h
    have hneg : k₂ * eT - k₀ < 0 := lt_of_le_of_ne (by linarith) hgen
    have hk₀' : 0 < k₀ := by nlinarith
    have : (kb + k₂) * k₀ / (k₁ * (k₂ * eT - k₀)) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hk₁ hneg)
    exact absurd h1 (not_le.2 this)
  · intro h
    exact ⟨div_nonneg (by positivity) (mul_pos hk₁ (by linarith)).le, div_nonneg hk₀ hk₂.le⟩

/-- **Where $P_0$ lies: second quadrant.** Let $k_0, k_{-1}, e_T \ge 0$, $k_1, k_2 > 0$ and
$k_2e_T \ne k_0$ (the genericity conditions for nonnegative rate constants). The point $P_0$
(`stationaryPoint`) lies in the open second quadrant $\{s < 0 < c\}$ exactly when $k_2e_T < k_0$.
The second quadrant is taken open: for $k_0 = 0$, $P_0$ is the origin.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(b))][eilertsen2021quasi]. -/
theorem stationaryPoint_neg_pos_iff {k₀ k₁ kb k₂ eT : ℝ} (hk₀ : 0 ≤ k₀) (hk₁ : 0 < k₁)
    (hkb : 0 ≤ kb) (hk₂ : 0 < k₂) (heT : 0 ≤ eT) (hgen : k₂ * eT - k₀ ≠ 0) :
    ((stationaryPoint k₀ k₁ kb k₂ eT).1 < 0 ∧ 0 < (stationaryPoint k₀ k₁ kb k₂ eT).2) ↔
      k₂ * eT < k₀ := by
  constructor
  · rintro ⟨h1, -⟩
    by_contra h
    have hlt : k₀ < k₂ * eT := lt_of_le_of_ne (not_lt.1 h) (fun h' => hgen (by linarith))
    have := ((stationaryPoint_nonneg_iff hk₀ hk₁ hkb hk₂ heT hgen).2 hlt).1
    linarith
  · intro h
    rw [stationaryPoint_def]
    have hk₀' : 0 < k₀ := by nlinarith
    exact ⟨div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hk₁ (by linarith)),
      div_pos hk₀' hk₂⟩

/-- The trace and the determinant of `jacobian` at `P₀`, for `k₂ ≠ 0`. -/
private theorem jacobian_stationaryPoint_trace_det {k₀ k₁ kb k₂ eT : ℝ} (hk₂ : k₂ ≠ 0) :
    (jacobian k₁ kb k₂ eT (stationaryPoint k₀ k₁ kb k₂ eT).1
        (stationaryPoint k₀ k₁ kb k₂ eT).2).trace =
      -(k₁ * (eT - k₀ / k₂)) - (k₁ * (stationaryPoint k₀ k₁ kb k₂ eT).1 + kb + k₂) ∧
    (jacobian k₁ kb k₂ eT (stationaryPoint k₀ k₁ kb k₂ eT).1
        (stationaryPoint k₀ k₁ kb k₂ eT).2).det = k₁ * (k₂ * eT - k₀) := by
  have hc : (stationaryPoint k₀ k₁ kb k₂ eT).2 = k₀ / k₂ := by rw [stationaryPoint_def]
  rw [jacobian_def, Matrix.trace_fin_two, Matrix.det_fin_two_of, hc]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · ring
  · field_simp
    ring

/-- **$P_0$ is an attracting node.** Let $k_0, k_{-1} \ge 0$, $k_1, k_2 > 0$ and let $e_T$ satisfy
$k_2e_T > k_0$ (so the genericity conditions hold). The characteristic polynomial of the Jacobian
matrix (`jacobian`) at $P_0$ (`stationaryPoint`) is $(X - \mu_1)(X - \mu_2)$ for some real
$\mu_1 < 0$ and $\mu_2 < 0$: both eigenvalues are real and negative (an attracting node, improper
when $\mu_1 = \mu_2$).

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(b))][eilertsen2021quasi]. -/
theorem charpoly_jacobian_stationaryPoint_of_lt {k₀ k₁ kb k₂ eT : ℝ} (hk₀ : 0 ≤ k₀)
    (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂) (h : k₀ < k₂ * eT) :
    ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ μ₂ < 0 ∧
      (jacobian k₁ kb k₂ eT (stationaryPoint k₀ k₁ kb k₂ eT).1
        (stationaryPoint k₀ k₁ kb k₂ eT).2).charpoly = (X - C μ₁) * (X - C μ₂) := by
  obtain ⟨htr, hdet⟩ := jacobian_stationaryPoint_trace_det (k₀ := k₀) (k₁ := k₁) (kb := kb)
    (eT := eT) hk₂.ne'
  set J := jacobian k₁ kb k₂ eT (stationaryPoint k₀ k₁ kb k₂ eT).1
    (stationaryPoint k₀ k₁ kb k₂ eT).2
  set A := k₁ * (eT - k₀ / k₂) with hA
  set B := k₁ * (stationaryPoint k₀ k₁ kb k₂ eT).1 + kb with hB
  have hApos : 0 < A := by
    rw [hA]
    refine mul_pos hk₁ ?_
    rw [sub_pos, div_lt_iff₀ hk₂]
    linarith
  have hB0 : 0 ≤ B := by
    have := ((stationaryPoint_nonneg_iff hk₀ hk₁ hkb hk₂ (by nlinarith) (by linarith)).2 h).1
    rw [hB]
    positivity
  have hdetA : J.det = A * k₂ := by
    rw [hdet, hA]
    field_simp
  have htrAB : J.trace = -A - B - k₂ := by rw [htr, hB]; ring
  set D := J.trace ^ 2 - 4 * J.det with hD
  have hD0 : 0 ≤ D := by
    rw [hD, hdetA, htrAB]
    nlinarith [sq_nonneg (A - k₂), mul_nonneg hB0 hApos.le, mul_nonneg hB0 hk₂.le]
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
  have hlt : Real.sqrt D < -J.trace := by
    rw [htrAB]
    have h4 : D < (A + B + k₂) ^ 2 := by
      rw [hD, hdetA, htrAB]
      nlinarith [mul_pos hApos hk₂]
    calc Real.sqrt D < Real.sqrt ((A + B + k₂) ^ 2) := Real.sqrt_lt_sqrt hD0 h4
      _ = A + B + k₂ := Real.sqrt_sq (by positivity)
      _ = -(-A - B - k₂) := by ring
  refine ⟨(J.trace + Real.sqrt D) / 2, (J.trace - Real.sqrt D) / 2, by linarith,
    by linarith [Real.sqrt_nonneg D], ?_⟩
  have h1 : J.trace = (J.trace + Real.sqrt D) / 2 + (J.trace - Real.sqrt D) / 2 := by ring
  have h2 : J.det = (J.trace + Real.sqrt D) / 2 * ((J.trace - Real.sqrt D) / 2) := by
    have : (J.trace + Real.sqrt D) / 2 * ((J.trace - Real.sqrt D) / 2) =
        (J.trace ^ 2 - Real.sqrt D ^ 2) / 4 := by ring
    rw [this, hsq, hD]
    ring
  rw [Matrix.charpoly_fin_two]
  conv_lhs => rw [h1, h2]
  rw [C_add, C_mul]
  ring

/-- **$P_0$ is a saddle.** Let $k_1, k_2 > 0$, let $k_{-1}$ be real and let $k_0$, $e_T$ satisfy
$k_2e_T < k_0$ (so the genericity conditions hold). The characteristic polynomial of the Jacobian
matrix (`jacobian`) at $P_0$ (`stationaryPoint`) is $(X - \mu_1)(X - \mu_2)$ for some real
$\mu_1 < 0 < \mu_2$: the eigenvalues are real and of opposite signs (a saddle).

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(b))][eilertsen2021quasi]. -/
theorem charpoly_jacobian_stationaryPoint_of_gt {k₀ k₁ kb k₂ eT : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (h : k₂ * eT < k₀) :
    ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
      (jacobian k₁ kb k₂ eT (stationaryPoint k₀ k₁ kb k₂ eT).1
        (stationaryPoint k₀ k₁ kb k₂ eT).2).charpoly = (X - C μ₁) * (X - C μ₂) := by
  obtain ⟨-, hdet⟩ := jacobian_stationaryPoint_trace_det (k₀ := k₀) (k₁ := k₁) (kb := kb)
    (eT := eT) hk₂.ne'
  set J := jacobian k₁ kb k₂ eT (stationaryPoint k₀ k₁ kb k₂ eT).1
    (stationaryPoint k₀ k₁ kb k₂ eT).2
  have hdetneg : J.det < 0 := by rw [hdet]; exact mul_neg_of_pos_of_neg hk₁ (by linarith)
  set D := J.trace ^ 2 - 4 * J.det with hD
  have hD0 : 0 ≤ D := by rw [hD]; nlinarith [sq_nonneg J.trace]
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
  have habs : |J.trace| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hD]; linarith)
  have h3 := abs_lt.1 habs
  refine ⟨(J.trace - Real.sqrt D) / 2, (J.trace + Real.sqrt D) / 2, by linarith, by linarith, ?_⟩
  have h1 : J.trace = (J.trace - Real.sqrt D) / 2 + (J.trace + Real.sqrt D) / 2 := by ring
  have h2 : J.det = (J.trace - Real.sqrt D) / 2 * ((J.trace + Real.sqrt D) / 2) := by
    have : (J.trace - Real.sqrt D) / 2 * ((J.trace + Real.sqrt D) / 2) =
        (J.trace ^ 2 - Real.sqrt D ^ 2) / 4 := by ring
    rw [this, hsq, hD]
    ring
  rw [Matrix.charpoly_fin_two]
  conv_lhs => rw [h1, h2]
  rw [C_add, C_mul]
  ring

/-! ### Derivatives along curves -/

variable {k₀ k₁ kb k₂ eT : ℝ}

/-- Derivative of the substrate rate along a curve `(s, c)`. -/
private theorem hasDerivAt_openSubstrateRate {s c : ℝ → ℝ} {s' c' t : ℝ}
    (hs : HasDerivAt s s' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun τ => openSubstrateRate k₀ k₁ kb eT (s τ) (c τ))
      (-(k₁ * (eT - c t)) * s' + (k₁ * s t + kb) * c') t := by
  have h := ((((hc.const_sub eT).const_mul k₁).fun_mul hs).const_sub k₀).fun_add (hc.const_mul kb)
  convert h using 1
  · funext τ
    rw [openSubstrateRate_def]
  · ring

/-- Derivative of the complex rate along a curve `(s, c)`, at free enzyme `e_T - c`. -/
private theorem hasDerivAt_complexRate {s c : ℝ → ℝ} {s' c' t : ℝ}
    (hs : HasDerivAt s s' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun τ => complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ))
      (k₁ * (eT - c t) * s' - (k₁ * s t + kb + k₂) * c') t := by
  have h := (((hc.const_sub eT).const_mul k₁).fun_mul hs).fun_sub (hc.const_mul (kb + k₂))
  convert h using 1
  · funext τ
    unfold complexRate
    ring
  · ring

/-- **The Jacobian matrix holds the partial derivatives.** For all real $k_0$, $k_1$, $k_{-1}$,
$k_2$, $e_T$, $s$ and $c$, the entries of `jacobian` at $(s, c)$ are the derivatives of
$k_0 - k_1(e_T - c)s + k_{-1}c$ (first row) and of $k_1(e_T - c)s - (k_{-1} + k_2)c$ (second row)
with respect to $s$ (first column) and to $c$ (second column).

Source: derived here. -/
theorem hasDerivAt_jacobian (k₀ k₁ kb k₂ eT s c : ℝ) :
    HasDerivAt (fun x => openSubstrateRate k₀ k₁ kb eT x c) (jacobian k₁ kb k₂ eT s c 0 0) s ∧
    HasDerivAt (fun y => openSubstrateRate k₀ k₁ kb eT s y) (jacobian k₁ kb k₂ eT s c 0 1) c ∧
    HasDerivAt (fun x => complexRate k₁ kb k₂ x c (eT - c)) (jacobian k₁ kb k₂ eT s c 1 0) s ∧
    HasDerivAt (fun y => complexRate k₁ kb k₂ s y (eT - y)) (jacobian k₁ kb k₂ eT s c 1 1) c := by
  simp only [jacobian_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_openSubstrateRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (eT := eT)
      (hasDerivAt_id s) (hasDerivAt_const s c) using 1 <;> first | rfl | ring
  · convert hasDerivAt_openSubstrateRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (eT := eT)
      (hasDerivAt_const c s) (hasDerivAt_id c) using 1 <;> first | rfl | ring
  · convert hasDerivAt_complexRate (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT)
      (hasDerivAt_id s) (hasDerivAt_const s c) using 1 <;> first | rfl | ring
  · convert hasDerivAt_complexRate (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT)
      (hasDerivAt_const c s) (hasDerivAt_id c) using 1 <;> first | rfl | ring


/-! ### Monotonicity from the sign of a derivative -/

/-- A function with a nonnegative derivative at every point of a convex set is monotone there. -/
private theorem monotoneOn_of_hasDerivAt {D : Set ℝ} (hD : Convex ℝ D) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ D, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ D, 0 ≤ g' t) : MonotoneOn g D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hg' t (interior_subset ht))

/-- A function with a nonpositive derivative at every point of a convex set is antitone there. -/
private theorem antitoneOn_of_hasDerivAt {D : Set ℝ} (hD : Convex ℝ D) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ D, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ D, g' t ≤ 0) : AntitoneOn g D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hg' t (interior_subset ht))

/-! ### Existence and invariance -/

/-- The right-hand side of the open system on `Fin 2 → ℝ`, with `x 0 = s` and `x 1 = c`. -/
private def field (k₀ k₁ kb k₂ eT : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![openSubstrateRate k₀ k₁ kb eT (x 0) (x 1), complexRate k₁ kb k₂ (x 0) (x 1) (eT - x 1)]

-- Same pattern as `MathlibExt.Biology.Dynamics.MichaelisMenten.mmField_contDiff`.
private theorem field_contDiff : ContDiff ℝ 1 (field k₀ k₁ kb k₂ eT) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [field, openSubstrateRate_def, complexRate, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop

-- Same pattern as the private `mmField_boundary_nonneg` of
-- `Domains/Biology/Dynamics/MichaelisMenten/Trajectories.lean`.
private theorem field_boundary (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (heT : 0 ≤ eT)
    (y : Fin 2 → ℝ) (hy : ∀ i, 0 ≤ y i) (i : Fin 2) (hi : y i = 0) :
    0 ≤ field k₀ k₁ kb k₂ eT y i := by
  fin_cases i
  · change y 0 = 0 at hi
    simp only [field, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, openSubstrateRate_def, hi]
    nlinarith [mul_nonneg hkb (hy 1)]
  · change y 1 = 0 at hi
    simp only [field, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      complexRate, hi]
    nlinarith [mul_nonneg (mul_nonneg hk₁ heT) (hy 0)]

private theorem hasDerivAt_field_curve {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (fun τ => ![s τ, c τ]) (field k₀ k₁ kb k₂ eT ![s t, c t]) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [field] using h.hasDerivAt_substrate t ht
  · simpa [field] using h.hasDerivAt_complex t ht

/-- **Solutions stay in the first quadrant.** Let $k_0, k_1, k_{-1}, e_T \ge 0$ and let $k_2$ be
real. Every solution $(s, c)$ of the open system on $[0, \infty)$ (`IsSolution`) with $s(0) \ge 0$
and $c(0) \ge 0$ has $s(t) \ge 0$ and $c(t) \ge 0$ for all $t \ge 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(c))][eilertsen2021quasi]. -/
theorem IsSolution.nonneg (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (heT : 0 ≤ eT)
    {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c) (hs₀ : 0 ≤ s 0) (hc₀ : 0 ≤ c 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ s t ∧ 0 ≤ c t := by
  have := MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    (field_contDiff (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT)).locallyLipschitz
    (field_boundary hk₀ hk₁ hkb heT) (convex_Ici 0) (fun τ hτ => hasDerivAt_field_curve h hτ)
    self_mem_Ici (fun i => by fin_cases i <;> simpa) t ht ht
  exact ⟨by simpa using this 0, by simpa using this 1⟩

/-- **Global solutions.** Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$. For every $s_0 \ge 0$ and
$c_0 \ge 0$ there is a solution $(s, c)$ of the open system on $[0, \infty)$ (`IsSolution`) with
$s(0) = s_0$ and $c(0) = c_0$; it has $s(t) \ge 0$ and $c(t) \ge 0$ for all $t \ge 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(c))][eilertsen2021quasi]. -/
theorem exists_isSolution (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    (heT : 0 ≤ eT) {s₀ c₀ : ℝ} (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) :
    ∃ s c : ℝ → ℝ, IsSolution k₀ k₁ kb k₂ eT s c ∧ s 0 = s₀ ∧ c 0 = c₀ ∧
      ∀ t, 0 ≤ t → 0 ≤ s t ∧ 0 ≤ c t := by
  have hF := field_contDiff (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT)
  obtain ⟨J, α, hα0, -, h0J, hJc, hαd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun q : ℝ × (Fin 2 → ℝ) => field k₀ k₁ kb k₂ eT q.2) 0 ![s₀, c₀] isOpen_univ trivial
      (hF.continuous.comp continuous_snd).continuousOn fun p _ => by
        obtain ⟨C, u, hu, hC⟩ := hF.locallyLipschitz p.2
        exact ⟨C, univ ×ˢ u, prod_mem_nhds univ_mem hu, fun t x y hx hy =>
          hC.dist_le_mul x hx.1.2 y hy.1.2⟩
  have hd : ∀ T ∈ J, ∀ t ∈ Icc 0 T, HasDerivAt α (field k₀ k₁ kb k₂ eT (α t)) t :=
    fun T hT t ht => (hαd t (hJc 0 h0J T hT ht)).2
  have hcomp : ∀ T ∈ J, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun τ => α τ 0) (openSubstrateRate k₀ k₁ kb eT (α t 0) (α t 1)) t ∧
      HasDerivAt (fun τ => α τ 1) (complexRate k₁ kb k₂ (α t 0) (α t 1) (eT - α t 1)) t :=
    fun T hT t ht => ⟨by simpa [field] using hasDerivAt_pi.1 (hd T hT t ht) 0,
      by simpa [field] using hasDerivAt_pi.1 (hd T hT t ht) 1⟩
  have hnn : ∀ T ∈ J, ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ α t i := fun T hT t ht =>
    MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF.locallyLipschitz
      (field_boundary hk₀ hk₁ hkb heT) (convex_Icc 0 T) (hd T hT) ⟨le_rfl, ht.1.trans ht.2⟩
      (fun i => by fin_cases i <;> simp [hα0, hs₀, hc₀]) t ht ht.1
  have hsum : ∀ T ∈ J, ∀ t ∈ Icc 0 T, α t 0 + α t 1 ≤ s₀ + c₀ + k₀ * t := by
    intro T hT t ht
    have hmono : MonotoneOn (fun τ => s₀ + c₀ + k₀ * τ - α τ 0 - α τ 1) (Icc 0 T) :=
      monotoneOn_of_hasDerivAt (convex_Icc 0 T) (g' := fun τ => k₂ * α τ 1)
        (fun τ hτ => by
          have h1 := (((hasDerivAt_id τ).const_mul k₀).const_add (s₀ + c₀)).fun_sub
            (hcomp T hT τ hτ).1 |>.fun_sub (hcomp T hT τ hτ).2
          convert h1 using 1 <;>
            first | rfl | (rw [openSubstrateRate_def]; unfold complexRate; ring))
        (fun τ hτ => mul_nonneg hk₂ (hnn T hT τ hτ 1))
    have := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simp only [hα0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at this
    linarith
  have hglobal : Ici 0 ⊆ J := by
    intro T hT0
    by_contra hTJ
    obtain ⟨⟨c, hcJ, hc⟩, -⟩ := hexit
      (Icc 0 T ×ˢ Icc (0 : Fin 2 → ℝ) (fun _ => s₀ + c₀ + k₀ * T))
      (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    have htJ : max c 0 ∈ J := by rcases max_choice c 0 with h | h <;> rw [h] <;> assumption
    set t := max c 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have htT : t ≤ T := by
      by_contra h
      exact hTJ (hJc 0 h0J t htJ ⟨hT0, (not_le.1 h).le⟩)
    have hnt := hnn t htJ t ⟨ht0, le_rfl⟩
    have hst := hsum t htJ t ⟨ht0, le_rfl⟩
    have hkt : k₀ * t ≤ k₀ * T := mul_le_mul_of_nonneg_left htT hk₀
    refine hc t htJ (le_max_left _ _) ⟨⟨ht0, htT⟩, fun i => by simpa using hnt i, fun i => ?_⟩
    have h0 := hnt 0
    have h1 := hnt 1
    fin_cases i <;> simp <;> linarith
  refine ⟨fun t => α t 0, fun t => α t 1, ⟨fun t ht => ?_, fun t ht => ?_⟩, by simp [hα0],
    by simp [hα0], fun t ht => ⟨hnn t (hglobal ht) t ⟨ht, le_rfl⟩ 0,
      hnn t (hglobal ht) t ⟨ht, le_rfl⟩ 1⟩⟩
  · exact (hcomp t (hglobal ht) t ⟨ht, le_rfl⟩).1
  · exact (hcomp t (hglobal ht) t ⟨ht, le_rfl⟩).2

/-! ### A cooperative cone -/

/-- The right-hand side on `Fin 5 → ℝ` satisfied by `(s, c, e_T - c, σ s', σ c')` along a
solution, for every constant `σ`. -/
private def coneField (k₀ k₁ kb k₂ : ℝ) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![k₀ - k₁ * y 2 * y 0 + kb * y 1, k₁ * y 2 * y 0 - (kb + k₂) * y 1,
    -(k₁ * y 2 * y 0 - (kb + k₂) * y 1), -(k₁ * y 2) * y 3 + (k₁ * y 0 + kb) * y 4,
    k₁ * y 2 * y 3 - (k₁ * y 0 + kb + k₂) * y 4]

-- Same pattern as `MathlibExt.Biology.Dynamics.MichaelisMenten.mmField_contDiff`.
private theorem coneField_contDiff : ContDiff ℝ 1 (coneField k₀ k₁ kb k₂) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [coneField, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

-- Same pattern as the private `mmField_boundary_nonneg` of
-- `Domains/Biology/Dynamics/MichaelisMenten/Trajectories.lean`.
private theorem coneField_boundary (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    (y : Fin 5 → ℝ) (hy : ∀ i, 0 ≤ y i) (i : Fin 5) (hi : y i = 0) :
    0 ≤ coneField k₀ k₁ kb k₂ y i := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have h4 := hy 4
  fin_cases i <;> simp only [coneField, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢ <;> rw [hi]
  · nlinarith [mul_nonneg hkb h1]
  · nlinarith [mul_nonneg (mul_nonneg hk₁ h2) h0]
  · nlinarith [mul_nonneg (add_nonneg hkb hk₂) h1]
  · nlinarith [mul_nonneg (add_nonneg (mul_nonneg hk₁ h0) hkb) h4]
  · nlinarith [mul_nonneg (mul_nonneg hk₁ h2) h3]

/-- **Cone invariance.** For nonnegative rate constants, if at a time `t₀ ≥ 0` a solution has
`s, c ≥ 0`, `c ≤ e_T`, `σ s' ≥ 0` and `σ c' ≥ 0` (for a constant `σ`), then so it has at every
later time. -/
private theorem IsSolution.cone (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c) (σ : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h1 : 0 ≤ s t₀) (h2 : 0 ≤ c t₀) (h3 : c t₀ ≤ eT)
    (h4 : 0 ≤ σ * openSubstrateRate k₀ k₁ kb eT (s t₀) (c t₀))
    (h5 : 0 ≤ σ * complexRate k₁ kb k₂ (s t₀) (c t₀) (eT - c t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ s t ∧ 0 ≤ c t ∧ c t ≤ eT ∧ 0 ≤ σ * openSubstrateRate k₀ k₁ kb eT (s t) (c t) ∧
      0 ≤ σ * complexRate k₁ kb k₂ (s t) (c t) (eT - c t) := by
  have hd : ∀ τ ∈ Ici t₀, HasDerivAt (fun τ => ![s τ, c τ, eT - c τ,
      σ * openSubstrateRate k₀ k₁ kb eT (s τ) (c τ),
      σ * complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ)])
      (coneField k₀ k₁ kb k₂ ![s τ, c τ, eT - c τ,
        σ * openSubstrateRate k₀ k₁ kb eT (s τ) (c τ),
        σ * complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ)]) τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := ht₀.trans hτ
    have hs := h.hasDerivAt_substrate τ hτ0
    have hc := h.hasDerivAt_complex τ hτ0
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i <;> simp only [coneField, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simpa only [openSubstrateRate_def] using hs
    · simpa only [complexRate] using hc
    · convert hc.const_sub eT using 1
      unfold complexRate
      ring
    · convert (hasDerivAt_openSubstrateRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (eT := eT) hs
        hc).const_mul σ using 1
      rw [openSubstrateRate_def]
      unfold complexRate
      ring
    · convert (hasDerivAt_complexRate (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT) hs
        hc).const_mul σ using 1
      rw [openSubstrateRate_def]
      unfold complexRate
      ring
  have hY0 : ∀ i, 0 ≤ (![s t₀, c t₀, eT - c t₀, σ * openSubstrateRate k₀ k₁ kb eT (s t₀) (c t₀),
      σ * complexRate k₁ kb k₂ (s t₀) (c t₀) (eT - c t₀)] : Fin 5 → ℝ) i := by
    intro i
    fin_cases i <;> simp <;> linarith
  have := MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    (coneField_contDiff (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂)).locallyLipschitz
    (coneField_boundary hk₀ hk₁ hkb hk₂) (convex_Ici t₀) hd self_mem_Ici hY0 t ht ht
  have e2 : 0 ≤ eT - c t := by simpa using this 2
  exact ⟨by simpa using this 0, by simpa using this 1, by linarith, by simpa using this 3,
    by simpa using this 4⟩


/-- The two rates add up to `k₀ - k₂ c`. -/
private theorem openSubstrateRate_add_complexRate (s c : ℝ) :
    openSubstrateRate k₀ k₁ kb eT s c + complexRate k₁ kb k₂ s c (eT - c) = k₀ - k₂ * c := by
  rw [openSubstrateRate_def]
  unfold complexRate
  ring

/-- **Solutions stay in the strip $c \le e_T$.** Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$ and let
$(s, c)$ be a solution of the open system on $[0, \infty)$ (`IsSolution`) with $s(0) \ge 0$ and
$c(0) \ge 0$. If $c(t_0) \le e_T$ at a time $t_0 \ge 0$, then $c(t) \le e_T$ for every $t \ge t_0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(c))][eilertsen2021quasi]. -/
theorem IsSolution.complex_le_of_le (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    (heT : 0 ≤ eT) {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c) (hs₀ : 0 ≤ s 0)
    (hc₀ : 0 ≤ c 0) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : c t₀ ≤ eT) {t : ℝ} (ht : t₀ ≤ t) :
    c t ≤ eT :=
  have h0 := h.nonneg hk₀ hk₁ hkb heT hs₀ hc₀ ht₀
  (h.cone hk₀ hk₁ hkb hk₂ 0 ht₀ h0.1 h0.2 hle (by simp) (by simp) ht).2.2.1

/-- **Entering the strip.** Let $k_0, k_1, k_{-1}, k_2 \ge 0$ with $k_{-1} + k_2 > 0$, and
$e_T > 0$. Every solution $(s, c)$ of the open system on $[0, \infty)$ (`IsSolution`) with
$s(0) \ge 0$ and $c(0) \ge 0$ has a time $T > 0$ with $c(t) \le e_T$ for all $t \ge T$. The
hypothesis $e_T > 0$ is needed: for $e_T = 0$ and any rate constants, a solution with $c(0) > 0$
keeps $c(t) > 0 = e_T$ for all $t \ge 0$ (`IsSolution.complex_pos_of_eT_eq_zero`).

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(c))][eilertsen2021quasi], for
$e_T > 0$. -/
theorem IsSolution.exists_complex_le (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    (heT : 0 < eT) (hK : 0 < kb + k₂) {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c)
    (hs₀ : 0 ≤ s 0) (hc₀ : 0 ≤ c 0) : ∃ T, 0 < T ∧ ∀ t, T ≤ t → c t ≤ eT := by
  set δ := (kb + k₂) * eT with hδ
  have hδpos : 0 < δ := mul_pos hK heT
  set T₁ := max ((c 0 - eT) / δ) 0 + 1 with hT₁
  have hT₁pos : 0 < T₁ := by positivity
  have hex : ∃ τ ∈ Icc 0 T₁, c τ ≤ eT := by
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    have hanti : AntitoneOn (fun τ => c τ + δ * τ) (Icc 0 T₁) :=
      antitoneOn_of_hasDerivAt (convex_Icc 0 T₁)
        (g' := fun τ => complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ) + δ)
        (fun τ hτ => by
          have h1 := (h.hasDerivAt_complex τ hτ.1).fun_add ((hasDerivAt_id' τ).const_mul δ)
          convert h1 using 1
          ring)
        (fun τ hτ => by
          have hcτ := hno τ hτ
          have hsτ := (h.nonneg hk₀ hk₁ hkb heT.le hs₀ hc₀ hτ.1).1
          unfold complexRate
          rw [hδ]
          nlinarith [mul_nonneg (mul_nonneg hk₁ (by linarith : (0 : ℝ) ≤ c τ - eT)) hsτ,
            mul_le_mul_of_nonneg_left hcτ.le hK.le])
    have h1 := hanti ⟨le_rfl, hT₁pos.le⟩ ⟨hT₁pos.le, le_rfl⟩ hT₁pos.le
    simp only [mul_zero, add_zero] at h1
    have h2 := hno T₁ ⟨hT₁pos.le, le_rfl⟩
    have h3 : c 0 - eT + δ ≤ δ * T₁ := by
      rw [hT₁, mul_add, mul_one]
      have : δ * ((c 0 - eT) / δ) = c 0 - eT := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left ((c 0 - eT) / δ) 0) hδpos.le]
    linarith
  obtain ⟨τ, hτ, hcτ⟩ := hex
  exact ⟨τ + 1, by linarith [hτ.1], fun t ht =>
    h.complex_le_of_le hk₀ hk₁ hkb hk₂ heT.le hs₀ hc₀ hτ.1 hcτ (by linarith)⟩

/-- **No entry into the strip at $e_T = 0$.** Let $k_0$, $k_1$, $k_{-1}$, $k_2$ be real numbers and
$e_T = 0$. Every solution $(s, c)$ of the open system on $[0, \infty)$ (`IsSolution`) with
$c(0) > 0$ has $c(t) > 0$ for all $t \ge 0$.

Source: derived here. -/
theorem IsSolution.complex_pos_of_eT_eq_zero (heT : eT = 0) {s c : ℝ → ℝ}
    (h : IsSolution k₀ k₁ kb k₂ eT s c) (hc₀ : 0 < c 0) {t : ℝ} (ht : 0 ≤ t) : 0 < c t := by
  subst heT
  refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
    (g := fun τ => -(k₁ * s τ + kb + k₂)) (fun τ hτ => ?_) (fun τ hτ _ => ?_) hc₀ ht
  · convert h.hasDerivAt_complex τ hτ using 1
    unfold complexRate
    ring
  · exact (((h.hasDerivAt_substrate τ hτ).continuousAt.const_mul k₁).add_const kb |>.add_const
      k₂).neg.continuousWithinAt

/-- A solution from the first quadrant with `s(0) > 0` keeps `s > 0`. -/
private theorem IsSolution.substrate_pos (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb)
    (heT : 0 ≤ eT) {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c) (hs₀ : 0 < s 0)
    (hc₀ : 0 ≤ c 0) {t : ℝ} (ht : 0 ≤ t) : 0 < s t := by
  refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
    (k := k₁ * eT) (fun τ hτ => (h.hasDerivAt_substrate τ hτ).hasDerivWithinAt) (fun τ hτ => ?_)
    hs₀ ht
  have hnn := h.nonneg hk₀ hk₁ hkb heT hs₀.le hc₀ hτ
  rw [openSubstrateRate_def]
  nlinarith [mul_nonneg (mul_nonneg hk₁ hnn.2) hnn.1, mul_nonneg hkb hnn.2]

/-- A function with period `T ≥ 0` on `[0, ∞)` takes at `t + n T` its value at `t ≥ 0`. -/
private theorem eq_add_nat_mul_of_periodic {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hper : ∀ t, 0 ≤ t → f (t + T) = f t) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : f (t + n * T) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : t + ((n + 1 : ℕ) : ℝ) * T = (t + n * T) + T := by push_cast; ring
    rw [h1, hper _ (by positivity), ih]

/-- A function with period `T > 0` on `[0, ∞)` that is monotone or antitone on some `[t₀, ∞)` is
constant on `[0, ∞)`. -/
private theorem eq_of_periodic_of_monotoneOn {f : ℝ → ℝ} {T t₀ : ℝ} (hT : 0 < T)
    (hper : ∀ t, 0 ≤ t → f (t + T) = f t) (hmono : MonotoneOn f (Ici t₀) ∨ AntitoneOn f (Ici t₀))
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have hiter := eq_add_nat_mul_of_periodic hT.le hper
  obtain ⟨n, hn⟩ := exists_nat_ge (max t₀ 0 / T)
  obtain ⟨m, hm⟩ := exists_nat_ge (t / T)
  have hn' : max t₀ 0 ≤ n * T := by rwa [div_le_iff₀ hT] at hn
  have hm' : t ≤ m * T := by rwa [div_le_iff₀ hT] at hm
  have hx : f (n * T) = f 0 := by simpa using hiter n le_rfl
  have hy : f (t + n * T) = f t := hiter n ht
  have hz : f ((n * T) + m * T) = f 0 := by
    have := hiter m (show (0 : ℝ) ≤ n * T by positivity)
    rw [this, hx]
  have hxmem : (n : ℝ) * T ∈ Ici t₀ := (le_max_left _ _).trans hn'
  have hymem : t + n * T ∈ Ici t₀ := by
    have := le_max_left t₀ 0
    simp only [mem_Ici]
    linarith
  have hzmem : (n : ℝ) * T + m * T ∈ Ici t₀ := by
    have := le_max_left t₀ 0
    have : 0 ≤ (m : ℝ) * T := by positivity
    simp only [mem_Ici]
    linarith
  rcases hmono with hmono | hmono
  · have h1 := hmono hxmem hymem (by linarith)
    have h2 := hmono hymem hzmem (by linarith)
    linarith
  · have h1 := hmono hxmem hymem (by linarith)
    have h2 := hmono hymem hzmem (by linarith)
    linarith

/-- **No non-constant periodic solutions.** Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$ and let $(s, c)$
be a solution of the open system on $[0, \infty)$ (`IsSolution`) with $s(0) \ge 0$ and $c(0) \ge 0$.
If for some $T > 0$, $s(t + T) = s(t)$ and $c(t + T) = c(t)$ for all $t \ge 0$, then $s(t) = s(0)$
and $c(t) = c(0)$ for all $t \ge 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 1(d))][eilertsen2021quasi]. -/
theorem IsSolution.eq_of_periodic (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    (heT : 0 ≤ eT) {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c) (hs₀ : 0 ≤ s 0)
    (hc₀ : 0 ≤ c 0) {T : ℝ} (hT : 0 < T) (hper : ∀ t, 0 ≤ t → s (t + T) = s t ∧ c (t + T) = c t)
    {t : ℝ} (ht : 0 ≤ t) : s t = s 0 ∧ c t = c 0 := by
  have hps : ∀ t, 0 ≤ t → s (t + T) = s t := fun t ht => (hper t ht).1
  have hpc : ∀ t, 0 ≤ t → c (t + T) = c t := fun t ht => (hper t ht).2
  by_cases hA : ∃ t₁, 0 ≤ t₁ ∧ c t₁ ≤ eT
  · obtain ⟨t₁, ht₁, hct₁⟩ := hA
    have hstrip : ∀ τ, 0 ≤ τ → c τ ≤ eT := by
      intro τ hτ
      obtain ⟨n, hn⟩ := exists_nat_ge (t₁ / T)
      have hn' : t₁ ≤ n * T := by rwa [div_le_iff₀ hT] at hn
      rw [← eq_add_nat_mul_of_periodic hT.le hpc n hτ]
      exact h.complex_le_of_le hk₀ hk₁ hkb hk₂ heT hs₀ hc₀ ht₁ hct₁ (by linarith)
    obtain ⟨τ, hτ, hχ⟩ := exists_hasDerivAt_eq_zero hT
      (fun x hx => (h.hasDerivAt_substrate x hx.1).continuousAt.continuousWithinAt)
      (by simpa using (hps 0 le_rfl).symm) (fun x hx => h.hasDerivAt_substrate x hx.1.le)
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hnn := h.nonneg hk₀ hk₁ hkb heT hs₀ hc₀ hτ0
    rcases le_total 0 (complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ)) with hψ | hψ
    · have hcone := fun x (hx : x ∈ Ici τ) => h.cone hk₀ hk₁ hkb hk₂ 1 hτ0 hnn.1 hnn.2
        (hstrip τ hτ0) (by simp [hχ]) (by simpa using hψ) hx
      have hms : MonotoneOn s (Ici τ) := monotoneOn_of_hasDerivAt (convex_Ici τ)
        (fun x hx => h.hasDerivAt_substrate x (hτ0.trans hx))
        (fun x hx => by simpa using (hcone x hx).2.2.2.1)
      have hmc : MonotoneOn c (Ici τ) := monotoneOn_of_hasDerivAt (convex_Ici τ)
        (fun x hx => h.hasDerivAt_complex x (hτ0.trans hx))
        (fun x hx => by simpa using (hcone x hx).2.2.2.2)
      exact ⟨eq_of_periodic_of_monotoneOn hT hps (Or.inl hms) ht,
        eq_of_periodic_of_monotoneOn hT hpc (Or.inl hmc) ht⟩
    · have hcone := fun x (hx : x ∈ Ici τ) => h.cone hk₀ hk₁ hkb hk₂ (-1) hτ0 hnn.1 hnn.2
        (hstrip τ hτ0) (by simp [hχ]) (by simpa using hψ) hx
      have has : AntitoneOn s (Ici τ) := antitoneOn_of_hasDerivAt (convex_Ici τ)
        (fun x hx => h.hasDerivAt_substrate x (hτ0.trans hx))
        (fun x hx => by simpa using (hcone x hx).2.2.2.1)
      have hac : AntitoneOn c (Ici τ) := antitoneOn_of_hasDerivAt (convex_Ici τ)
        (fun x hx => h.hasDerivAt_complex x (hτ0.trans hx))
        (fun x hx => by simpa using (hcone x hx).2.2.2.2)
      exact ⟨eq_of_periodic_of_monotoneOn hT hps (Or.inr has) ht,
        eq_of_periodic_of_monotoneOn hT hpc (Or.inr hac) ht⟩
  · simp only [not_exists, not_and, not_le] at hA
    have hac : AntitoneOn c (Ici 0) := antitoneOn_of_hasDerivAt (convex_Ici 0)
      (fun x hx => h.hasDerivAt_complex x hx)
      (fun x hx => by
        have hcx := hA x hx
        have hsx := (h.nonneg hk₀ hk₁ hkb heT hs₀ hc₀ hx).1
        unfold complexRate
        nlinarith [mul_nonneg (mul_nonneg hk₁ (by linarith : (0 : ℝ) ≤ c x - eT)) hsx,
          mul_nonneg (add_nonneg hkb hk₂) (by linarith : (0 : ℝ) ≤ c x)])
    have hcc : ∀ τ, 0 ≤ τ → c τ = c 0 := fun τ hτ =>
      eq_of_periodic_of_monotoneOn hT hpc (Or.inr hac) hτ
    set κ := k₀ - k₂ * c 0 with hκ
    have hg : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt (fun τ => s τ + c τ - κ * τ) 0 τ := by
      intro τ hτ
      have h1 := ((h.hasDerivAt_substrate τ hτ).fun_add (h.hasDerivAt_complex τ hτ)).fun_sub
        ((hasDerivAt_id' τ).const_mul κ)
      convert h1 using 1
      rw [openSubstrateRate_add_complexRate, hcc τ hτ, hκ]
      ring
    -- `constant_of_has_deriv_right_zero`, applied as in the private `eq_of_hasDerivAt_zero` of
    -- `Domains/Biology/Dynamics/MichaelisMenten.lean`
    have hconst := constant_of_has_deriv_right_zero (a := 0) (b := max T t)
      (fun x hx => (hg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hg x hx.1).hasDerivWithinAt)
    have hgT := hconst T ⟨hT.le, le_max_left _ _⟩
    have hκ0 : κ = 0 := by
      simp only [mul_zero, sub_zero] at hgT
      have h1 := hps 0 le_rfl
      have h2 := hpc 0 le_rfl
      simp only [zero_add] at h1 h2
      rw [h1, h2] at hgT
      have : κ * T = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact h3
      · exact absurd h3 hT.ne'
    have hgt := hconst t ⟨ht, le_max_right _ _⟩
    simp only [mul_zero, sub_zero, hκ0, zero_mul] at hgt
    have hct := hcc t ht
    exact ⟨by linarith, hct⟩


/-! ### The wedge and the approach to the QSS curve -/

/-- Membership in the wedge through the signs of the rates. -/
private theorem mem_wedge_iff_rates (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hK : 0 < kb + k₂)
    (hk₀ : 0 ≤ k₀) (p : ℝ × ℝ) :
    p ∈ wedge k₀ k₁ kb k₂ eT ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ openSubstrateRate k₀ k₁ kb eT p.1 p.2 ∧
      0 ≤ complexRate k₁ kb k₂ p.1 p.2 (eT - p.2) := by
  rw [mem_wedge_iff, openSubstrateRate_def]
  unfold complexRate
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hc : 0 ≤ p.2 := le_trans (le_max_left _ _) h2
    have hNs := le_trans (le_max_right _ _) h2
    have hden : 0 < k₁ * p.1 + kb + k₂ := by nlinarith [mul_nonneg hk₁ h1]
    refine ⟨h1, hc, ?_, ?_⟩
    · rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hk₁ h1) hkb) with h0 | h0
      · have hk1p : k₁ * p.1 = 0 := by nlinarith [mul_nonneg hk₁ h1]
        have hkb0 : kb = 0 := by nlinarith [mul_nonneg hk₁ h1]
        have hprod : k₁ * (eT - p.2) * p.1 = (k₁ * p.1) * (eT - p.2) := by ring
        rw [hkb0, hprod, hk1p]
        linarith
      · rw [div_le_iff₀ h0] at hNs
        nlinarith
    · rw [le_div_iff₀ hden] at h3
      nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    have hden : 0 < k₁ * p.1 + kb + k₂ := by nlinarith [mul_nonneg hk₁ h1]
    refine ⟨h1, max_le h2 ?_, ?_⟩
    · rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hk₁ h1) hkb) with h0 | h0
      · rw [← h0, div_zero]
        exact h2
      · rw [div_le_iff₀ h0]
        nlinarith
    · rw [le_div_iff₀ hden]
      nlinarith

/-- **Solutions stay in the wedge.** Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$ with $k_{-1} + k_2 > 0$.
The wedge $W_1$ (`wedge`) is forward invariant for the open system (`IsForwardInvariant`).

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 3(b))][eilertsen2021quasi]. -/
theorem isForwardInvariant_wedge (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    (heT : 0 ≤ eT) (hK : 0 < kb + k₂) :
    IsForwardInvariant k₀ k₁ kb k₂ eT (wedge k₀ k₁ kb k₂ eT) := by
  intro s c h h0 t ht
  rw [mem_wedge_iff_rates hk₁ hkb hK hk₀] at h0 ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h0
  have hle : c 0 ≤ eT := by
    by_contra hlt
    rw [not_le] at hlt
    unfold complexRate at h4
    nlinarith [mul_nonneg (mul_nonneg hk₁ (by linarith : (0 : ℝ) ≤ c 0 - eT)) h1,
      mul_pos hK (by linarith : (0 : ℝ) < c 0)]
  have := h.cone hk₀ hk₁ hkb hk₂ 1 le_rfl h1 h2 hle (by simpa using h3) (by simpa using h4) ht
  exact ⟨this.1, this.2.1, by simpa using this.2.2.2.1, by simpa using this.2.2.2.2⟩

/-- **The substrate grows on the wedge.** Let $k_0, k_1, k_{-1} \ge 0$ and let $k_2$, $e_T$ be real.
At every state $(s, c)$ of the wedge $W_1$ (`wedge`), the substrate rate
$k_0 - k_1(e_T - c)s + k_{-1}c$ is nonnegative.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 3(b))][eilertsen2021quasi]. -/
theorem openSubstrateRate_nonneg_of_mem_wedge (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb)
    {p : ℝ × ℝ} (hp : p ∈ wedge k₀ k₁ kb k₂ eT) :
    0 ≤ openSubstrateRate k₀ k₁ kb eT p.1 p.2 := by
  rw [mem_wedge_iff] at hp
  obtain ⟨h1, h2, -⟩ := hp
  have hc : 0 ≤ p.2 := le_trans (le_max_left _ _) h2
  have hNs := le_trans (le_max_right _ _) h2
  rw [openSubstrateRate_def]
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hk₁ h1) hkb) with h0 | h0
  · have hk1p : k₁ * p.1 = 0 := by nlinarith [mul_nonneg hk₁ h1]
    have hkb0 : kb = 0 := by nlinarith [mul_nonneg hk₁ h1]
    have hprod : k₁ * (eT - p.2) * p.1 = (k₁ * p.1) * (eT - p.2) := by ring
    rw [hkb0, hprod, hk1p]
    linarith
  · rw [div_le_iff₀ h0] at hNs
    nlinarith

/-- Derivative of `w = qssValue` where its denominator does not vanish. -/
private theorem hasDerivAt_qssValue {x : ℝ} (hD : k₁ * x + kb + k₂ ≠ 0) :
    HasDerivAt (qssValue k₁ kb k₂ eT) (k₁ * eT * (kb + k₂) / (k₁ * x + kb + k₂) ^ 2) x := by
  have h := ((hasDerivAt_id' x).const_mul (k₁ * eT)).div
    ((((hasDerivAt_id' x).const_mul k₁).add_const kb).add_const k₂) hD
  convert h using 1
  · funext y
    rw [qssValue_def]
    rfl
  · field_simp
    ring

/-- **Approach to the QSS curve.** Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$ with $k_{-1} + k_2 > 0$,
let $w(s) = k_1e_Ts/(k_1s + k_{-1} + k_2)$ (`qssValue`) and
$\varepsilon^* = k_0k_1e_T/(k_{-1} + k_2)^2$ (`epsStar`). Every solution $(s, c)$ of the open system
on $[0, \infty)$ (`IsSolution`) with $(s(0), c(0))$ in the wedge $W_1$ (`wedge`) satisfies, for all
$t \ge 0$,

$$(c(t) - w(s(t)))^2 \le (c(0) - w(s(0)))^2e^{-(k_{-1} + k_2)t} + (\varepsilon^*)^2.$$

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Proposition 1, Eqs. (4.15b) and
(4.16))][eilertsen2021quasi]. -/
theorem IsSolution.sq_sub_qssValue_le (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 ≤ k₂) (heT : 0 ≤ eT) (hK : 0 < kb + k₂) {s c : ℝ → ℝ}
    (h : IsSolution k₀ k₁ kb k₂ eT s c) (h0 : (s 0, c 0) ∈ wedge k₀ k₁ kb k₂ eT) {t : ℝ}
    (ht : 0 ≤ t) :
    (c t - qssValue k₁ kb k₂ eT (s t)) ^ 2 ≤
      (c 0 - qssValue k₁ kb k₂ eT (s 0)) ^ 2 * exp (-((kb + k₂) * t)) +
        epsStar k₀ k₁ kb k₂ eT ^ 2 := by
  have hW : ∀ τ, 0 ≤ τ → 0 ≤ s τ ∧ 0 ≤ c τ ∧ 0 ≤ openSubstrateRate k₀ k₁ kb eT (s τ) (c τ) ∧
      0 ≤ complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ) := fun τ hτ =>
    (mem_wedge_iff_rates hk₁ hkb hK hk₀ _).1
      (isForwardInvariant_wedge hk₀ hk₁ hkb hk₂ heT hK s c h h0 τ hτ)
  set τ₀ := kb + k₂ with hτ₀
  set P := k₁ * eT * k₀ / τ₀ with hP
  set B := epsStar k₀ k₁ kb k₂ eT ^ 2 with hB
  have hP0 : 0 ≤ P := by positivity
  have hBP : τ₀ ^ 2 * B = P ^ 2 := by
    rw [hB, hP, epsStar_def, ← hτ₀]
    field_simp
  set L : ℝ → ℝ := fun τ => c τ - qssValue k₁ kb k₂ eT (s τ) with hL
  set w' : ℝ → ℝ := fun τ => k₁ * eT * (kb + k₂) / (k₁ * s τ + kb + k₂) ^ 2 with hw'
  have hD : ∀ τ, 0 ≤ τ → τ₀ ≤ k₁ * s τ + kb + k₂ := fun τ hτ => by
    have := (hW τ hτ).1
    rw [hτ₀]
    nlinarith [mul_nonneg hk₁ this]
  have hLd : ∀ τ, 0 ≤ τ → HasDerivAt L (complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ) -
      w' τ * openSubstrateRate k₀ k₁ kb eT (s τ) (c τ)) τ := fun τ hτ =>
    (h.hasDerivAt_complex τ hτ).fun_sub ((hasDerivAt_qssValue (k₁ := k₁) (kb := kb) (k₂ := k₂)
      (eT := eT) (by linarith [hD τ hτ])).comp τ (h.hasDerivAt_substrate τ hτ))
  have hψ : ∀ τ, 0 ≤ τ → complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ) =
      -((k₁ * s τ + kb + k₂) * L τ) := fun τ hτ => by
    have hne : k₁ * s τ + kb + k₂ ≠ 0 := by linarith [hD τ hτ]
    rw [hL]
    simp only
    rw [qssValue_def]
    unfold complexRate
    field_simp
    ring
  have hφ : AntitoneOn (fun τ => (L τ ^ 2 - B) * exp (τ₀ * τ)) (Ici 0) := by
    refine antitoneOn_of_hasDerivAt (convex_Ici 0)
      (g' := fun τ => (2 * L τ * (complexRate k₁ kb k₂ (s τ) (c τ) (eT - c τ) -
        w' τ * openSubstrateRate k₀ k₁ kb eT (s τ) (c τ)) + τ₀ * (L τ ^ 2 - B)) *
          exp (τ₀ * τ)) (fun τ hτ => ?_) (fun τ hτ => ?_)
    · have h1 := (((hLd τ hτ).fun_pow 2).sub_const B).fun_mul
        (((hasDerivAt_id' τ).const_mul τ₀).exp)
      convert h1 using 1
      simp only [Nat.cast_ofNat]
      ring
    · obtain ⟨hs, hc, hχ, hψ0⟩ := hW τ hτ
      have hDτ := hD τ hτ
      have hτ0pos : 0 < τ₀ := hK
      have hDpos : 0 < k₁ * s τ + kb + k₂ := lt_of_lt_of_le hτ0pos hDτ
      have hw'0 : 0 ≤ w' τ := by rw [hw']; positivity
      have hw'le : w' τ ≤ k₁ * eT / τ₀ := by
        rw [hw', div_le_div_iff₀ (by positivity) hτ0pos, ← hτ₀]
        have : τ₀ ^ 2 ≤ (k₁ * s τ + kb + k₂) ^ 2 := pow_le_pow_left₀ hτ0pos.le hDτ 2
        nlinarith [mul_nonneg hk₁ heT]
      have hχle : openSubstrateRate k₀ k₁ kb eT (s τ) (c τ) ≤ k₀ := by
        have := openSubstrateRate_add_complexRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂)
          (eT := eT) (s τ) (c τ)
        nlinarith [mul_nonneg hk₂ hc]
      set q := w' τ * openSubstrateRate k₀ k₁ kb eT (s τ) (c τ) with hq
      have hq0 : 0 ≤ q := mul_nonneg hw'0 hχ
      have hqP : q ≤ P := by
        rw [hq, hP]
        calc w' τ * openSubstrateRate k₀ k₁ kb eT (s τ) (c τ) ≤ k₁ * eT / τ₀ * k₀ :=
              mul_le_mul hw'le hχle hχ (by positivity)
          _ = k₁ * eT * k₀ / τ₀ := by ring
      rw [hψ τ hτ]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
      have hkey :
          τ₀ * (2 * L τ * (-((k₁ * s τ + kb + k₂) * L τ) - q) + τ₀ * (L τ ^ 2 - B)) ≤ 0 := by
        have hDL : τ₀ * (k₁ * s τ + kb + k₂) * L τ ^ 2 ≥ τ₀ * τ₀ * L τ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hDτ hτ0pos.le
          nlinarith [sq_nonneg (L τ)]
        nlinarith [sq_nonneg (τ₀ * L τ + q), mul_le_mul hqP hqP hq0 hP0]
      by_contra hpos
      rw [not_le] at hpos
      have := mul_pos hτ0pos hpos
      linarith
  have h1 := hφ self_mem_Ici ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  have hexp : exp (τ₀ * t) * exp (-(τ₀ * t)) = 1 := by rw [← Real.exp_add]; simp
  have hepos : 0 < exp (-(τ₀ * t)) := exp_pos _
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h2 : L t ^ 2 - B ≤ (L 0 ^ 2 - B) * exp (-(τ₀ * t)) := by
    have := mul_le_mul_of_nonneg_right h1 hepos.le
    rwa [mul_assoc, hexp, mul_one] at this
  have h3 : L t ^ 2 ≤ L 0 ^ 2 * exp (-(τ₀ * t)) + B := by nlinarith
  simpa [hL] using h3


/-! ### QSS parameter values -/

/-- A function with derivative `f'` at `0` that vanishes on `[0, ∞)` has `f' = 0`. -/
private theorem eq_zero_of_hasDerivAt_of_eq_zero {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (h0 : ∀ t, 0 ≤ t → f t = 0) : f' = 0 :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) hf.hasDerivWithinAt
    ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr (fun t ht => h0 t ht) (h0 0 le_rfl))

/-- Where its denominator does not vanish, `ψ = (k₁ s + k₋₁ + k₂) (w(s) - c)`. -/
private theorem complexRate_eq_mul_qssValue_sub {s c : ℝ} (hD : k₁ * s + kb + k₂ ≠ 0) :
    complexRate k₁ kb k₂ s c (eT - c) = (k₁ * s + kb + k₂) * (qssValue k₁ kb k₂ eT s - c) := by
  rw [qssValue_def]
  unfold complexRate
  field_simp
  ring

/-- **The QSS curve as a zero set.** For rate constants $k_1$, $k_{-1}$ (`kb`), $k_2$, a total
enzyme concentration $e_T$ (`eT`) and a state $(s, c)$ with $k_1s + k_{-1} + k_2 \ne 0$, the state
lies on the QSS curve (`qssCurve`) if and only if $s > 0$ and
$\psi(s, c) = k_1(e_T - c)s - (k_{-1} + k_2)c = 0$ (`complexRate` at free enzyme $e_T - c$).

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Eqs.
(4.1)–(4.2))][eilertsen2021quasi]. -/
theorem mem_qssCurve_iff_complexRate_eq_zero {p : ℝ × ℝ} (hD : k₁ * p.1 + kb + k₂ ≠ 0) :
    p ∈ qssCurve k₁ kb k₂ eT ↔ 0 < p.1 ∧ complexRate k₁ kb k₂ p.1 p.2 (eT - p.2) = 0 := by
  rw [mem_qssCurve_iff, complexRate_eq_mul_qssValue_sub hD, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inr h2.symm⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h2 hD
    · exact ⟨h1, h2.symm⟩

/-- **QSS parameter values.** Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$. The QSS curve
$\{(s, w(s)) : s > 0\}$ (`qssCurve`) is forward invariant for the open system (`IsForwardInvariant`)
if and only if $e_T = 0$, or $k_1 = 0$, or $k_0 = k_2 = 0$, or $k_{-1} = k_2 = 0$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Lemma 2 and Eqs.
(4.1)–(4.4))][eilertsen2021quasi], which treats the invariance of the QSS variety $\psi = 0$; read
here forward in time, for nonnegative parameters, with the QSS curve as the graph over $s > 0$, as
the ATLAS roadmap page *Open Michaelis–Menten mechanism with substrate inflow* does. -/
theorem isForwardInvariant_qssCurve_iff (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 ≤ k₂) (heT : 0 ≤ eT) :
    IsForwardInvariant k₀ k₁ kb k₂ eT (qssCurve k₁ kb k₂ eT) ↔
      eT = 0 ∨ k₁ = 0 ∨ (k₀ = 0 ∧ k₂ = 0) ∨ (kb = 0 ∧ k₂ = 0) := by
  constructor
  · intro hinv
    by_contra hno
    simp only [not_or, not_and_or] at hno
    obtain ⟨heT0, hk₁0, h0or, hbor⟩ := hno
    have heTpos : 0 < eT := lt_of_le_of_ne heT (Ne.symm heT0)
    have hk₁pos : 0 < k₁ := lt_of_le_of_ne hk₁ (Ne.symm hk₁0)
    have hK : 0 < kb + k₂ := by
      rcases hbor with h' | h'
      · have : 0 < kb := lt_of_le_of_ne hkb (Ne.symm h')
        linarith
      · have : 0 < k₂ := lt_of_le_of_ne hk₂ (Ne.symm h')
        linarith
    -- a point of the curve where `k₀ - k₂ w(s) ≠ 0`
    have hw : ∀ x, 0 < x → qssValue k₁ kb k₂ eT x < eT := fun x hx => by
      rw [qssValue_def, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos heTpos hK]
    have hex : ∃ x, 0 < x ∧ k₀ - k₂ * qssValue k₁ kb k₂ eT x ≠ 0 := by
      by_cases hk₂0 : k₂ = 0
      · rcases h0or with h' | h'
        · exact ⟨1, one_pos, by simpa [hk₂0] using h'⟩
        · exact absurd hk₂0 h'
      · have hk₂pos : 0 < k₂ := lt_of_le_of_ne hk₂ (Ne.symm hk₂0)
        have hne : qssValue k₁ kb k₂ eT 1 ≠ qssValue k₁ kb k₂ eT 2 := by
          rw [qssValue_def, qssValue_def]
          intro heq
          rw [div_eq_div_iff (by positivity) (by positivity)] at heq
          nlinarith [mul_pos (mul_pos hk₁pos heTpos) hK]
        by_cases h1 : k₀ - k₂ * qssValue k₁ kb k₂ eT 1 = 0
        · refine ⟨2, two_pos, fun h2 => hne ?_⟩
          have : k₂ * qssValue k₁ kb k₂ eT 1 = k₂ * qssValue k₁ kb k₂ eT 2 := by linarith
          exact mul_left_cancel₀ hk₂0 this
        · exact ⟨1, one_pos, h1⟩
    obtain ⟨x, hx, hxne⟩ := hex
    have hw0 : 0 ≤ qssValue k₁ kb k₂ eT x := by rw [qssValue_def]; positivity
    obtain ⟨s, c, h, hs0, hc0, -⟩ := exists_isSolution hk₀ hk₁ hkb hk₂ heT hx.le hw0
    have hon : ∀ t, 0 ≤ t → complexRate k₁ kb k₂ (s t) (c t) (eT - c t) = 0 := by
      intro t ht
      have hmem := hinv s c h (by rw [mem_qssCurve_iff]; simp [hs0, hc0, hx]) t ht
      rw [mem_qssCurve_iff] at hmem
      rw [complexRate_eq_mul_qssValue_sub (by nlinarith [mul_pos hk₁pos hmem.1]), ← hmem.2,
        sub_self, mul_zero]
    have hd := hasDerivAt_complexRate (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT)
      (h.hasDerivAt_substrate 0 le_rfl) (h.hasDerivAt_complex 0 le_rfl)
    have h0 := eq_zero_of_hasDerivAt_of_eq_zero hd hon
    rw [hon 0 le_rfl, mul_zero, sub_zero] at h0
    have hχ : openSubstrateRate k₀ k₁ kb eT (s 0) (c 0) = k₀ - k₂ * c 0 := by
      have := openSubstrateRate_add_complexRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂)
        (eT := eT) (s 0) (c 0)
      rw [hon 0 le_rfl] at this
      linarith
    rw [hχ, hc0] at h0
    have hlt := hw x hx
    have : k₁ * (eT - qssValue k₁ kb k₂ eT x) * (k₀ - k₂ * qssValue k₁ kb k₂ eT x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hk₁pos.ne' (by linarith)) hxne
    exact this h0
  · intro hcase s c h hstart t ht
    rw [mem_qssCurve_iff] at hstart ⊢
    obtain ⟨hs0, hc0⟩ := hstart
    simp only at hs0 hc0 ⊢
    have hc0nn : 0 ≤ c 0 := by rw [hc0, qssValue_def]; positivity
    have hst : 0 < s t := h.substrate_pos hk₀ hk₁ hkb heT hs0 hc0nn ht
    refine ⟨hst, ?_⟩
    have hnn := fun τ (hτ : 0 ≤ τ) => h.nonneg hk₀ hk₁ hkb heT hs0.le hc0nn hτ
    by_cases hk₁0 : k₁ = 0
    · -- `w = 0` and `c' = -(k₋₁ + k₂) c`
      have hw : ∀ x, qssValue k₁ kb k₂ eT x = 0 := fun x => by rw [qssValue_def, hk₁0]; simp
      rw [hw] at hc0 ⊢
      have hac : AntitoneOn c (Ici 0) := antitoneOn_of_hasDerivAt (convex_Ici 0)
        (fun τ hτ => h.hasDerivAt_complex τ hτ) (fun τ hτ => by
          unfold complexRate
          rw [hk₁0]
          nlinarith [mul_nonneg (add_nonneg hkb hk₂) (hnn τ hτ).2])
      have := hac self_mem_Ici ht ht
      linarith [(hnn t ht).2]
    have hk₁pos : 0 < k₁ := lt_of_le_of_ne hk₁ (Ne.symm hk₁0)
    rcases hcase with heT0 | hk₁0' | ⟨hk₀0, hk₂0⟩ | ⟨hkb0, hk₂0⟩
    · -- `e_T = 0`: `w = 0` and `c` is antitone
      have hw : ∀ x, qssValue k₁ kb k₂ eT x = 0 := fun x => by rw [qssValue_def, heT0]; simp
      rw [hw] at hc0 ⊢
      have hac : AntitoneOn c (Ici 0) := antitoneOn_of_hasDerivAt (convex_Ici 0)
        (fun τ hτ => h.hasDerivAt_complex τ hτ) (fun τ hτ => by
          unfold complexRate
          rw [heT0]
          nlinarith [mul_nonneg (mul_nonneg hk₁ (hnn τ hτ).2) (hnn τ hτ).1,
            mul_nonneg (add_nonneg hkb hk₂) (hnn τ hτ).2])
      have := hac self_mem_Ici ht ht
      linarith [(hnn t ht).2]
    · exact absurd hk₁0' hk₁0
    · -- `k₀ = k₂ = 0`: both cones from `ψ(0) = 0`, `s'(0) = 0`
      have hψ0 : complexRate k₁ kb k₂ (s 0) (c 0) (eT - c 0) = 0 := by
        rw [complexRate_eq_mul_qssValue_sub (by nlinarith [mul_pos hk₁pos hs0]), ← hc0, sub_self,
          mul_zero]
      have hχ0 : openSubstrateRate k₀ k₁ kb eT (s 0) (c 0) = 0 := by
        have := openSubstrateRate_add_complexRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂)
          (eT := eT) (s 0) (c 0)
        have hk2c : k₂ * c 0 = 0 := by rw [hk₂0, zero_mul]
        linarith
      have hle : c 0 ≤ eT := by
        by_contra hlt
        rw [not_le] at hlt
        unfold complexRate at hψ0
        nlinarith [mul_pos (mul_pos hk₁pos (by linarith : (0 : ℝ) < c 0 - eT)) hs0,
          mul_nonneg (add_nonneg hkb hk₂) hc0nn]
      have h1 := h.cone hk₀ hk₁ hkb hk₂ 1 le_rfl hs0.le hc0nn hle (by simp [hχ0])
        (by simp [hψ0]) ht
      have h2 := h.cone hk₀ hk₁ hkb hk₂ (-1) le_rfl hs0.le hc0nn hle (by simp [hχ0])
        (by simp [hψ0]) ht
      have hψt : complexRate k₁ kb k₂ (s t) (c t) (eT - c t) = 0 := by
        have a := h1.2.2.2.2
        have b := h2.2.2.2.2
        simp only [one_mul, neg_mul, neg_nonneg] at a b
        linarith
      have hD : k₁ * s t + kb + k₂ ≠ 0 := by nlinarith [mul_pos hk₁pos hst]
      rw [complexRate_eq_mul_qssValue_sub hD] at hψt
      rcases mul_eq_zero.1 hψt with h' | h'
      · exact absurd h' hD
      · linarith
    · -- `k₋₁ = k₂ = 0`: `w = e_T` on `s > 0` and `c` is monotone below `e_T`
      have hw : ∀ x, 0 < x → qssValue k₁ kb k₂ eT x = eT := fun x hx => by
        rw [qssValue_def, hkb0, hk₂0]
        field_simp
        ring
      rw [hw (s t) hst]
      rw [hw (s 0) hs0] at hc0
      have hle : ∀ τ, 0 ≤ τ → c τ ≤ eT := fun τ hτ =>
        h.complex_le_of_le hk₀ hk₁ hkb hk₂ heT hs0.le hc0nn le_rfl hc0.le hτ
      have hmc : MonotoneOn c (Ici 0) := monotoneOn_of_hasDerivAt (convex_Ici 0)
        (fun τ hτ => h.hasDerivAt_complex τ hτ) (fun τ hτ => by
          unfold complexRate
          rw [hkb0, hk₂0]
          nlinarith [mul_nonneg (mul_nonneg hk₁ (by linarith [hle τ hτ] : (0 : ℝ) ≤ eT - c τ))
            (hnn τ hτ).1])
      have := hmc self_mem_Ici ht ht
      linarith [hle t ht]

/-- **The QSS curve for $k_{-1} = k_2 = 0$.** For $k_1 > 0$ and a total enzyme concentration $e_T$,
the QSS curve with $k_{-1} = k_2 = 0$ (`qssCurve`) is the half-line $\{(s, e_T) : s > 0\}$,
contained in the component $c = e_T$ of the zero set of $k_1(e_T - c)s$.

Source: the ATLAS roadmap page *Open Michaelis–Menten mechanism with substrate inflow*, item 3;
derived here. -/
theorem qssCurve_zero_zero {k₁ eT : ℝ} (hk₁ : 0 < k₁) :
    qssCurve k₁ 0 0 eT = {p | 0 < p.1 ∧ p.2 = eT} := by
  ext p
  rw [mem_qssCurve_iff, qssValue_def]
  change _ ↔ 0 < p.1 ∧ p.2 = eT
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨hp, ?_⟩
    rw [hq]
    field_simp
    ring
  · rintro ⟨hp, hq⟩
    refine ⟨hp, ?_⟩
    rw [hq]
    field_simp
    ring

/-- **The other component is not invariant.** Let $k_0, k_1, e_T \ge 0$ with $k_0k_1e_T \ne 0$, and
$k_{-1} = k_2 = 0$. Neither the line $\{s = 0\}$ nor the zero set $\{(s, c) : k_1(e_T - c)s = 0\}$
is forward invariant for the open system (`IsForwardInvariant`).

Source: the ATLAS roadmap page *Open Michaelis–Menten mechanism with substrate inflow*, item 3;
derived here. -/
theorem not_isForwardInvariant_zero_zero {k₀ k₁ eT : ℝ} (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (heT : 0 ≤ eT) (hne : k₀ * k₁ * eT ≠ 0) :
    ¬ IsForwardInvariant k₀ k₁ 0 0 eT {p | p.1 = 0} ∧
      ¬ IsForwardInvariant k₀ k₁ 0 0 eT {p | complexRate k₁ 0 0 p.1 p.2 (eT - p.2) = 0} := by
  obtain ⟨s, c, h, hs0, hc0, -⟩ := exists_isSolution hk₀ hk₁ le_rfl le_rfl heT le_rfl le_rfl
  have hk₀pos : k₀ ≠ 0 := fun h' => hne (by rw [h']; ring)
  constructor
  · intro hinv
    have hzero : ∀ t, 0 ≤ t → s t = 0 := fun t ht => hinv s c h (by simp [hs0]) t ht
    have h0 := eq_zero_of_hasDerivAt_of_eq_zero (h.hasDerivAt_substrate 0 le_rfl) hzero
    rw [openSubstrateRate_def, hs0, hc0] at h0
    simp only [sub_zero, mul_zero, add_zero] at h0
    exact hk₀pos h0
  · intro hinv
    have hzero : ∀ t, 0 ≤ t → complexRate k₁ 0 0 (s t) (c t) (eT - c t) = 0 := fun t ht =>
      hinv s c h (by simp [hs0, hc0, complexRate]) t ht
    have hd := hasDerivAt_complexRate (k₁ := k₁) (kb := 0) (k₂ := 0) (eT := eT)
      (h.hasDerivAt_substrate 0 le_rfl) (h.hasDerivAt_complex 0 le_rfl)
    have h0 := eq_zero_of_hasDerivAt_of_eq_zero hd hzero
    rw [openSubstrateRate_def, hs0, hc0] at h0
    unfold complexRate at h0
    exact hne (by linear_combination h0)


/-! ### Global dynamics -/

/-- A continuous function on `[a, ∞)` without zeros there has constant sign; a corollary of
`IsPreconnected.sign_eq_of_continuousOn`. -/
private theorem pos_or_neg_of_ne_zero {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Ici a))
    (h0 : ∀ t ∈ Ici a, f t ≠ 0) : (∀ t ∈ Ici a, 0 < f t) ∨ (∀ t ∈ Ici a, f t < 0) := by
  have hs := fun t (ht : t ∈ Ici a) =>
    isPreconnected_Ici.sign_eq_of_continuousOn hf h0 ht (self_mem_Ici (a := a))
  rcases lt_or_gt_of_ne (h0 a self_mem_Ici) with ha | ha
  · exact Or.inr fun t ht => sign_eq_neg_one_iff.1 ((hs t ht).trans (sign_neg ha))
  · exact Or.inl fun t ht => sign_eq_one_iff.1 ((hs t ht).trans (sign_pos ha))

/-- A function monotone or antitone on `[a, ∞)` and bounded there converges at `∞`. -/
-- Same construction as the private `exists_tendsto_of_monotoneOn` (with its antitone companion) of
-- `MathlibExt/Analysis/ODE/PlanarCompetitive.lean`.
private theorem exists_tendsto_of_monotoneOn {f : ℝ → ℝ} {a lo hi : ℝ}
    (hm : MonotoneOn f (Ici a) ∨ AntitoneOn f (Ici a)) (hlo : ∀ t, a ≤ t → lo ≤ f t)
    (hhi : ∀ t, a ≤ t → f t ≤ hi) : ∃ L, Tendsto f atTop (𝓝 L) := by
  set g : ℝ → ℝ := fun x => f (max x a) with hg
  have heq : g =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop a] with x hx
    simp [hg, max_eq_left hx]
  rcases hm with hm | hm
  · have hgm : Monotone g := fun x y hxy =>
      hm (le_max_right x a) (le_max_right y a) (max_le_max hxy le_rfl)
    have hb : BddAbove (range g) := ⟨hi, by
      rintro _ ⟨x, rfl⟩
      exact hhi _ (le_max_right x a)⟩
    exact ⟨_, (tendsto_atTop_ciSup hgm hb).congr' heq⟩
  · have hga : Antitone g := fun x y hxy =>
      hm (le_max_right x a) (le_max_right y a) (max_le_max hxy le_rfl)
    have hb : BddBelow (range g) := ⟨lo, by
      rintro _ ⟨x, rfl⟩
      exact hlo _ (le_max_right x a)⟩
    exact ⟨_, (tendsto_atTop_ciInf hga hb).congr' heq⟩

/-- If `f' ≥ M` on `[T, ∞)`, then `f(t) ≥ f(T) + M (t - T)` there; a corollary of
`Convex.mul_sub_le_image_sub_of_le_deriv`. -/
private theorem le_of_deriv_ge {f f' : ℝ → ℝ} {T M : ℝ}
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (hge : ∀ t, T ≤ t → M ≤ f' t) {t : ℝ}
    (ht : T ≤ t) : f T + M * (t - T) ≤ f t := by
  have hint : ∀ y ∈ interior (Ici T), T ≤ y := fun y hy => interior_subset hy
  have key := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv (C := M)
    (HasDerivAt.continuousOn fun y (hy : T ≤ y) => hf y hy)
    (fun y hy => (hf y (hint y hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hf y (hint y hy)).deriv]; exact hge y (hint y hy))
  linarith [key T self_mem_Ici t ht ht]

/-- In the strip, the substrate and the complex are each monotone or antitone from some time on. -/
private theorem IsSolution.eventually_monotoneOn (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 ≤ k₂) (heT : 0 ≤ eT) {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c)
    (hs₀ : 0 ≤ s 0) (hc₀ : 0 ≤ c 0) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hstrip : ∀ t, t₁ ≤ t → c t ≤ eT) :
    ∃ t₀, t₁ ≤ t₀ ∧ (MonotoneOn s (Ici t₀) ∨ AntitoneOn s (Ici t₀)) ∧
      (MonotoneOn c (Ici t₀) ∨ AntitoneOn c (Ici t₀)) := by
  set χ : ℝ → ℝ := fun t => openSubstrateRate k₀ k₁ kb eT (s t) (c t) with hχ
  set ψ : ℝ → ℝ := fun t => complexRate k₁ kb k₂ (s t) (c t) (eT - c t) with hψ
  have hds : ∀ t, t₁ ≤ t → HasDerivAt s (χ t) t := fun t ht =>
    h.hasDerivAt_substrate t (ht₁.trans ht)
  have hdc : ∀ t, t₁ ≤ t → HasDerivAt c (ψ t) t := fun t ht =>
    h.hasDerivAt_complex t (ht₁.trans ht)
  -- the cone from a time `τ ≥ t₁`
  have hcone : ∀ τ, t₁ ≤ τ → ∀ σ : ℝ, 0 ≤ σ * χ τ → 0 ≤ σ * ψ τ →
      ∀ t, τ ≤ t → 0 ≤ σ * χ t ∧ 0 ≤ σ * ψ t := by
    intro τ hτ σ h4 h5 t ht
    have hτ0 : 0 ≤ τ := ht₁.trans hτ
    have hnn := h.nonneg hk₀ hk₁ hkb heT hs₀ hc₀ hτ0
    have := h.cone hk₀ hk₁ hkb hk₂ σ hτ0 hnn.1 hnn.2 (hstrip τ hτ) h4 h5 ht
    exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  by_cases hA : ∃ τ, t₁ ≤ τ ∧ 0 ≤ χ τ ∧ 0 ≤ ψ τ
  · obtain ⟨τ, hτ, h4, h5⟩ := hA
    have hc1 := hcone τ hτ 1 (by simpa using h4) (by simpa using h5)
    refine ⟨τ, hτ, Or.inl ?_, Or.inl ?_⟩
    · exact monotoneOn_of_hasDerivAt (convex_Ici τ) (fun t ht => hds t (hτ.trans ht))
        (fun t ht => by simpa using (hc1 t ht).1)
    · exact monotoneOn_of_hasDerivAt (convex_Ici τ) (fun t ht => hdc t (hτ.trans ht))
        (fun t ht => by simpa using (hc1 t ht).2)
  by_cases hB : ∃ τ, t₁ ≤ τ ∧ χ τ ≤ 0 ∧ ψ τ ≤ 0
  · obtain ⟨τ, hτ, h4, h5⟩ := hB
    have hc1 := hcone τ hτ (-1) (by simpa using h4) (by simpa using h5)
    refine ⟨τ, hτ, Or.inr ?_, Or.inr ?_⟩
    · exact antitoneOn_of_hasDerivAt (convex_Ici τ) (fun t ht => hds t (hτ.trans ht))
        (fun t ht => by simpa using (hc1 t ht).1)
    · exact antitoneOn_of_hasDerivAt (convex_Ici τ) (fun t ht => hdc t (hτ.trans ht))
        (fun t ht => by simpa using (hc1 t ht).2)
  simp only [not_exists, not_and, not_le] at hA hB
  have hχne : ∀ t ∈ Ici t₁, χ t ≠ 0 := fun t ht h0 => by
    rcases le_total 0 (ψ t) with h5 | h5
    · exact absurd (hA t ht h0.ge) (not_lt.2 h5)
    · exact absurd (hB t ht h0.le) (not_lt.2 h5)
  have hψne : ∀ t ∈ Ici t₁, ψ t ≠ 0 := fun t ht h0 => by
    rcases le_total 0 (χ t) with h4 | h4
    · exact absurd (hA t ht h4) (not_lt.2 h0.ge)
    · exact absurd (hB t ht h4) (not_lt.2 h0.le)
  have hχc : ContinuousOn χ (Ici t₁) := fun t ht =>
    (hasDerivAt_openSubstrateRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (eT := eT) (hds t ht)
      (hdc t ht)).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ (Ici t₁) := fun t ht =>
    (hasDerivAt_complexRate (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT) (hds t ht)
      (hdc t ht)).continuousAt.continuousWithinAt
  refine ⟨t₁, le_rfl, ?_, ?_⟩
  · rcases pos_or_neg_of_ne_zero hχc hχne with hp | hn
    · exact Or.inl (monotoneOn_of_hasDerivAt (convex_Ici t₁) (fun t ht => hds t ht)
        (fun t ht => (hp t ht).le))
    · exact Or.inr (antitoneOn_of_hasDerivAt (convex_Ici t₁) (fun t ht => hds t ht)
        (fun t ht => (hn t ht).le))
  · rcases pos_or_neg_of_ne_zero hψc hψne with hp | hn
    · exact Or.inl (monotoneOn_of_hasDerivAt (convex_Ici t₁) (fun t ht => hdc t ht)
        (fun t ht => (hp t ht).le))
    · exact Or.inr (antitoneOn_of_hasDerivAt (convex_Ici t₁) (fun t ht => hdc t ht)
        (fun t ht => (hn t ht).le))

/-- In the strip, if `s → ∞` and `c` converges, then `c → e_T`. -/
private theorem IsSolution.limit_complex_eq (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 ≤ k₂)
    {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c) (hnn : ∀ t, 0 ≤ t → 0 ≤ c t) {T cs : ℝ}
    (hT : 0 ≤ T) (hle : ∀ t, T ≤ t → c t ≤ eT) (hs : Tendsto s atTop atTop)
    (hc : Tendsto c atTop (𝓝 cs)) : cs = eT := by
  have hcs : cs ≤ eT := le_of_tendsto hc (eventually_atTop.2 ⟨T, hle⟩)
  by_contra hne
  have hlt : cs < eT := lt_of_le_of_ne hcs hne
  set δ := (eT - cs) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have heT0 : 0 ≤ eT := (hnn T hT).trans (hle T le_rfl)
  set B := (1 + (kb + k₂) * eT) / (k₁ * δ) with hB
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 ((hc.eventually (gt_mem_nhds
    (show cs < cs + δ by linarith))).and (hs.eventually (eventually_ge_atTop B)))
  set T₃ := max T₂ T
  have hψ : ∀ t, T₃ ≤ t → 1 ≤ complexRate k₁ kb k₂ (s t) (c t) (eT - c t) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hT₂ t ((le_max_left _ _).trans ht)
    have h3 := hle t ((le_max_right _ _).trans ht)
    have h4 := hnn t (hT.trans ((le_max_right _ _).trans ht))
    have hkδ : 0 < k₁ * δ := mul_pos hk₁ hδpos
    have h5 : k₁ * δ * B = 1 + (kb + k₂) * eT := by rw [hB]; field_simp
    have h6 : δ ≤ eT - c t := by rw [hδ] at h1 ⊢; linarith
    unfold complexRate
    have h7 : k₁ * δ * B ≤ k₁ * (eT - c t) * s t := by
      have h8 : 0 ≤ B := by rw [hB]; positivity
      calc k₁ * δ * B ≤ k₁ * (eT - c t) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hk₁.le) h8
        _ ≤ k₁ * (eT - c t) * s t :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hk₁.le (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left h3 (add_nonneg hkb hk₂)]
  have hT₃0 : 0 ≤ T₃ := hT.trans (le_max_right _ _)
  have hlow := fun t (ht : T₃ ≤ t) => le_of_deriv_ge
    (fun τ hτ => h.hasDerivAt_complex τ (hT₃0.trans hτ)) (fun τ hτ => hψ τ hτ) ht
  have h1 := hlow (T₃ + eT + 1) (by linarith)
  have h2 := hle (T₃ + eT + 1) (by linarith [le_max_right T₂ T])
  have h3 := hnn T₃ hT₃0
  linarith

/-- A convergent solution converges to a stationary state; a corollary of
`MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto`. -/
private theorem IsSolution.stationary_of_tendsto {s c : ℝ → ℝ}
    (h : IsSolution k₀ k₁ kb k₂ eT s c) {ss cs : ℝ} (hs : Tendsto s atTop (𝓝 ss))
    (hc : Tendsto c atTop (𝓝 cs)) :
    openSubstrateRate k₀ k₁ kb eT ss cs = 0 ∧ complexRate k₁ kb k₂ ss cs (eT - cs) = 0 := by
  have hcurve : IsIntegralCurveOn (fun t => ![s t, c t]) (fun _ => field k₀ k₁ kb k₂ eT) (Ici 0) :=
    fun t ht => (hasDerivAt_field_curve h ht).hasDerivWithinAt
  have hlim : Tendsto (fun t => ![s t, c t]) atTop (𝓝 ![ss, cs]) := tendsto_pi_nhds.2 fun i => by
    fin_cases i
    · simpa using hs
    · simpa using hc
  have h0 := MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto hcurve
    (field_contDiff (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂) (eT := eT)).continuous.continuousAt
    hlim
  exact ⟨by simpa [field] using congrFun h0 0, by simpa [field] using congrFun h0 1⟩

/-- **Convergence to $P_0$.** Let $k_0, k_{-1} \ge 0$, $k_1, k_2 > 0$ and let $e_T$ satisfy
$k_2e_T > k_0$ (so the genericity conditions hold). Every solution $(s, c)$ of the open system on
$[0, \infty)$ (`IsSolution`) with $s(0) \ge 0$ and $c(0) \ge 0$ has $(s(t), c(t)) \to P_0$
(`stationaryPoint`) as $t \to \infty$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Proposition 2)][eilertsen2021quasi].
-/
theorem IsSolution.tendsto_stationaryPoint (hk₀ : 0 ≤ k₀) (hk₁ : 0 < k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 < k₂) (hlt : k₀ < k₂ * eT) {s c : ℝ → ℝ} (h : IsSolution k₀ k₁ kb k₂ eT s c)
    (hs₀ : 0 ≤ s 0) (hc₀ : 0 ≤ c 0) :
    Tendsto (fun t => (s t, c t)) atTop (𝓝 (stationaryPoint k₀ k₁ kb k₂ eT)) := by
  have heT : 0 < eT := by nlinarith
  have hK : 0 < kb + k₂ := by linarith
  have hnn := fun t (ht : 0 ≤ t) => h.nonneg hk₀ hk₁.le hkb heT.le hs₀ hc₀ ht
  obtain ⟨T₁, hT₁, hstrip⟩ := h.exists_complex_le hk₀ hk₁.le hkb hk₂.le heT hK hs₀ hc₀
  obtain ⟨t₀, ht₀, hms, hmc⟩ := h.eventually_monotoneOn hk₀ hk₁.le hkb hk₂.le heT.le hs₀ hc₀
    hT₁.le hstrip
  have ht₀0 : 0 ≤ t₀ := hT₁.le.trans ht₀
  obtain ⟨cs, hcs⟩ := exists_tendsto_of_monotoneOn hmc (fun t ht => (hnn t (ht₀0.trans ht)).2)
    (fun t ht => hstrip t (ht₀.trans ht))
  have hbdd : ∃ B, ∀ t, t₀ ≤ t → s t ≤ B := by
    by_contra hno
    simp only [not_exists, not_forall, not_le] at hno
    have hmono : MonotoneOn s (Ici t₀) := by
      rcases hms with hm | ha
      · exact hm
      · obtain ⟨t, ht, hlt'⟩ := hno (s t₀)
        exact absurd (ha self_mem_Ici ht ht) (not_le.2 hlt')
    have hs_top : Tendsto s atTop atTop := tendsto_atTop_atTop.2 fun b => by
      obtain ⟨t, ht, hlt'⟩ := hno b
      exact ⟨t, fun u hu => hlt'.le.trans (hmono ht (ht.trans hu) hu)⟩
    have hcsE := h.limit_complex_eq hk₁ hkb hk₂.le (fun t ht => (hnn t ht).2) hT₁.le hstrip
      hs_top hcs
    -- near `e_T`, the total `s + c` decreases, so `s` stays bounded
    set ε := (k₂ * eT - k₀) / (2 * k₂) with hε
    have hεpos : 0 < ε := by rw [hε]; exact div_pos (by linarith) (by positivity)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hcs.eventually (lt_mem_nhds
      (show cs - ε < cs by linarith)))
    set T₃ := max T₂ 0
    have hT₃0 : 0 ≤ T₃ := le_max_right _ _
    have hanti : AntitoneOn (fun t => s t + c t) (Ici T₃) :=
      antitoneOn_of_hasDerivAt (convex_Ici T₃)
        (g' := fun t => openSubstrateRate k₀ k₁ kb eT (s t) (c t) +
          complexRate k₁ kb k₂ (s t) (c t) (eT - c t))
        (fun t ht => (h.hasDerivAt_substrate t (hT₃0.trans ht)).fun_add
          (h.hasDerivAt_complex t (hT₃0.trans ht)))
        (fun t ht => by
          rw [openSubstrateRate_add_complexRate]
          have h1 := hT₂ t ((le_max_left _ _).trans ht)
          rw [hcsE] at h1
          have h2 : k₂ * (eT - ε) < k₂ * c t := mul_lt_mul_of_pos_left h1 hk₂
          have h3 : k₂ * ε = (k₂ * eT - k₀) / 2 := by rw [hε]; field_simp
          nlinarith)
    obtain ⟨T₄, hT₄⟩ := eventually_atTop.1 (hs_top.eventually
      (eventually_gt_atTop (s T₃ + c T₃)))
    set t := max T₄ T₃
    have h1 := hanti self_mem_Ici (show T₃ ≤ t from le_max_right _ _) (le_max_right _ _)
    have h2 := hT₄ t (le_max_left _ _)
    have h3 := (hnn t (hT₃0.trans (le_max_right _ _))).2
    simp only at h1
    linarith
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨ss, hss⟩ := exists_tendsto_of_monotoneOn hms (fun t ht => (hnn t (ht₀0.trans ht)).1) hB
  have hstat := h.stationary_of_tendsto hss hcs
  have hP := (stationary_iff hk₁.ne' hk₂.ne' (by linarith) ss cs).1 hstat
  rw [← hP]
  exact hss.prodMk_nhds hcs

/-- **Unbounded substrate.** Let $k_0, k_{-1}, e_T \ge 0$, $k_1, k_2 > 0$ and $k_2e_T < k_0$ (the
inflow exceeds the maximal clearance rate $k_2e_T$; the genericity conditions hold). Every solution
$(s, c)$ of the open system on $[0, \infty)$ (`IsSolution`) with $s(0) \ge 0$ and $c(0) \ge 0$ has
$s(t) \to \infty$ and $c(t) \to e_T$ as $t \to \infty$.

Source: [J. Eilertsen, M. R. Roussel, S. Schnell and S. Walcher, *On the quasi-steady-state
approximation in an open Michaelis–Menten reaction mechanism* (Proposition 3)][eilertsen2021quasi],
where the solutions converge to the point at infinity in the direction of the $s$-axis,
asymptotically to the line $c = e_T$. -/
theorem IsSolution.tendsto_atTop_of_lt (hk₀ : 0 ≤ k₀) (hk₁ : 0 < k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 < k₂) (heT : 0 ≤ eT) (hlt : k₂ * eT < k₀) {s c : ℝ → ℝ}
    (h : IsSolution k₀ k₁ kb k₂ eT s c) (hs₀ : 0 ≤ s 0) (hc₀ : 0 ≤ c 0) :
    Tendsto s atTop atTop ∧ Tendsto c atTop (𝓝 eT) := by
  have hk₀pos : 0 < k₀ := by nlinarith
  have hnn := fun t (ht : 0 ≤ t) => h.nonneg hk₀ hk₁.le hkb heT hs₀ hc₀ ht
  rcases eq_or_lt_of_le heT with heT0 | heTpos
  · -- `e_T = 0`
    subst heT0
    have hsl : ∀ t, 0 ≤ t → s 0 + k₀ * (t - 0) ≤ s t := fun t ht =>
      le_of_deriv_ge (fun τ hτ => h.hasDerivAt_substrate τ hτ) (fun τ hτ => by
        have := hnn τ hτ
        rw [openSubstrateRate_def]
        nlinarith [mul_nonneg (mul_nonneg hk₁.le this.2) this.1, mul_nonneg hkb this.2]) ht
    refine ⟨tendsto_atTop_atTop.2 fun b => ⟨max 0 ((b - s 0) / k₀), fun t ht => ?_⟩, ?_⟩
    · have h1 := hsl t ((le_max_left _ _).trans ht)
      have h2 : (b - s 0) / k₀ ≤ t := (le_max_right _ _).trans ht
      rw [div_le_iff₀ hk₀pos] at h2
      linarith
    · have hac : AntitoneOn c (Ici 0) := antitoneOn_of_hasDerivAt (convex_Ici 0)
        (fun τ hτ => h.hasDerivAt_complex τ hτ) (fun τ hτ => by
          have := hnn τ hτ
          unfold complexRate
          nlinarith [mul_nonneg (mul_nonneg hk₁.le this.2) this.1,
            mul_nonneg (add_nonneg hkb hk₂.le) this.2])
      obtain ⟨cs, hcs⟩ := exists_tendsto_of_monotoneOn (Or.inr hac)
        (fun t ht => (hnn t ht).2) (fun t ht => hac self_mem_Ici ht ht)
      have hcs0 : 0 ≤ cs := ge_of_tendsto hcs (eventually_atTop.2 ⟨0, fun t ht => (hnn t ht).2⟩)
      have hcge : ∀ t, 0 ≤ t → cs ≤ c t := fun t ht =>
        le_of_tendsto hcs (eventually_atTop.2 ⟨t, fun u hu => hac ht (ht.trans hu) hu⟩)
      rcases eq_or_lt_of_le hcs0 with hcs0' | hcspos
      · rw [hcs0']
        exact hcs
      · exfalso
        have hlow : ∀ t, 0 ≤ t → (fun τ => -c τ) 0 + k₂ * cs * (t - 0) ≤ -c t := fun t ht =>
          le_of_deriv_ge (f' := fun τ => -complexRate k₁ kb k₂ (s τ) (c τ) (0 - c τ))
            (fun τ hτ => (h.hasDerivAt_complex τ hτ).neg) (fun τ hτ => by
              have := hnn τ hτ
              have := hcge τ hτ
              unfold complexRate
              nlinarith [mul_nonneg (mul_nonneg hk₁.le (hnn τ hτ).2) (hnn τ hτ).1,
                mul_nonneg hkb (hnn τ hτ).2, mul_le_mul_of_nonneg_left (hcge τ hτ) hk₂.le]) ht
        have h1 := hlow (c 0 / (k₂ * cs) + 1) (by positivity)
        have h2 := (hnn (c 0 / (k₂ * cs) + 1) (by positivity)).2
        have h3 : k₂ * cs * (c 0 / (k₂ * cs) + 1 - 0) = c 0 + k₂ * cs := by
          field_simp
          ring
        simp only at h1
        nlinarith [mul_pos hk₂ hcspos]
  · -- `e_T > 0`
    have hK : 0 < kb + k₂ := by linarith
    obtain ⟨T₁, hT₁, hstrip⟩ := h.exists_complex_le hk₀ hk₁.le hkb hk₂.le heTpos hK hs₀ hc₀
    obtain ⟨t₀, ht₀, hms, hmc⟩ := h.eventually_monotoneOn hk₀ hk₁.le hkb hk₂.le heT hs₀ hc₀
      hT₁.le hstrip
    have ht₀0 : 0 ≤ t₀ := hT₁.le.trans ht₀
    obtain ⟨cs, hcs⟩ := exists_tendsto_of_monotoneOn hmc
      (fun t ht => (hnn t (ht₀0.trans ht)).2) (fun t ht => hstrip t (ht₀.trans ht))
    have hcsle : cs ≤ eT := le_of_tendsto hcs (eventually_atTop.2 ⟨T₁, hstrip⟩)
    have hnotbdd : ¬ ∃ B, ∀ t, t₀ ≤ t → s t ≤ B := by
      rintro ⟨B, hB⟩
      obtain ⟨ss, hss⟩ := exists_tendsto_of_monotoneOn hms
        (fun t ht => (hnn t (ht₀0.trans ht)).1) hB
      have hstat := h.stationary_of_tendsto hss hcs
      have hsum := openSubstrateRate_add_complexRate (k₀ := k₀) (k₁ := k₁) (kb := kb) (k₂ := k₂)
        (eT := eT) ss cs
      rw [hstat.1, hstat.2] at hsum
      nlinarith [mul_le_mul_of_nonneg_left hcsle hk₂.le]
    simp only [not_exists, not_forall, not_le] at hnotbdd
    have hmono : MonotoneOn s (Ici t₀) := by
      rcases hms with hm | ha
      · exact hm
      · obtain ⟨t, ht, hlt'⟩ := hnotbdd (s t₀)
        exact absurd (ha self_mem_Ici ht ht) (not_le.2 hlt')
    have hs_top : Tendsto s atTop atTop := tendsto_atTop_atTop.2 fun b => by
      obtain ⟨t, ht, hlt'⟩ := hnotbdd b
      exact ⟨t, fun u hu => hlt'.le.trans (hmono ht (ht.trans hu) hu)⟩
    have hcsE := h.limit_complex_eq hk₁ hkb hk₂.le (fun t ht => (hnn t ht).2) hT₁.le hstrip
      hs_top hcs
    rw [hcsE] at hcs
    exact ⟨hs_top, hcs⟩

end Domains.Biology.Dynamics.OpenMichaelisMenten
