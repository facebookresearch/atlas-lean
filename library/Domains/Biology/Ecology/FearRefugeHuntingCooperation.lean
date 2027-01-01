/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.BandBarrier
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A predator–prey model with fear, refuge, hunting cooperation and harvesting

This module defines the predator–prey model of Mondal, Roy, Ghosh and Tiwari (`Params`,
`Params.Admissible`, `Params.field`): prey `N` and predators `P` follow

  `N' = r₀ N / (1 + k₁ P) - r₁ N - r₂ (1 + k₂ P) N² - α g(P) N P / (a + g(P) N)`,
  `P' = α₁ α g(P) N P / (a + g(P) N) - d₁ P - q E P / (c₁ E + c₂ P)`,

with `g(P) = (1 - m P) (1 + c P)`, and proves `Params.equilibria_stability`. If every parameter is
positive and `α₁ < 1` (`Params.Admissible`), then:

* every forward solution starting with `N ≥ 0` and `0 ≤ P < 1 / m` keeps these bounds, and a
  coordinate that starts positive stays positive;
* `E₀ = (0, 0)` is an equilibrium whose Jacobian matrix has the eigenvalues `r₀ - r₁` and
  `-(d₁ + q / c₁)`; it is locally exponentially stable if `r₀ < r₁` and unstable if `r₀ > r₁`;
* an equilibrium `(N, 0)` with `N > 0` exists exactly when `r₀ > r₁`, and then
  `N = N₁ = (r₀ - r₁) / r₂`; there is `δ > 0` such that, with `r₀` replaced by any `s` with
  `r₁ < s < r₁ + δ`, the equilibrium `((s - r₁) / r₂, 0)` is locally exponentially stable;
* if `r₀ > r₁`, the Jacobian matrix at `E₁` has the eigenvalues `-(r₀ - r₁)` and
  `λ_P = α₁ α N₁ / (a + N₁) - d₁ - q / c₁`; `λ_P < 0` exactly when
  `(r₀ - r₁) (c₁ (d₁ - α α₁) + q) + a r₂ (c₁ d₁ + q) > 0`, and `λ_P > 0` exactly when this
  expression is negative; `E₁` is locally exponentially stable if `λ_P < 0` and unstable if
  `λ_P > 0`;
* an equilibrium with `N > 0` and `0 < P < 1 / m` is locally exponentially stable if the
  Jacobian matrix `J` there has `-tr J > 0` and `det J > 0`.

Conventions: a quotient by zero is read as `0`; "stable" is read as
`IsLocallyExponentiallyStable` and "unstable" as the failure of `IsLyapunovStable`.
-/

public section

set_option autoImplicit false

open Set Filter Topology MathlibExt.Analysis.ODE

namespace Domains.Biology.Ecology.FearRefugeHuntingCooperation

-- `Domains.Biology.Ecology.FearRefugeAdditionalFood` (Saha, Pal and Melnik: a Beddington–DeAngelis
-- response with additional food and a constant refuge, no harvesting) and
-- `Domains.Biology.Dynamics.HarvestedPredatorPreyRefuge` (Haque and Sarwardi: logistic prey,
-- Holling type II predation, linear harvesting) are different models, so their fields are not
-- reused; the box and growth-rate arguments below follow the first. `TranscriticalBifurcation`
-- concerns scalar fields, so the exchange of stability at `r₀ = r₁` is stated through the two
-- planar equilibria.

/-- **Parameters of the fear–refuge–cooperation predator–prey model.** Fifteen real numbers
$r_0, r_1, r_2, k_1, k_2, \alpha, a, m, c, \alpha_1, d_1, q, E, c_1, c_2$: the prey birth, loss
and crowding coefficients $r_0, r_1, r_2$, the fear parameters $k_1, k_2$, the predation
parameters $\alpha$ and $a$, the refuge parameter $m$, the cooperation parameter $c$, the
conversion efficiency $\alpha_1$, the predator loss coefficient $d_1$, and the harvesting
parameters $q, E, c_1, c_2$, with $E$ the effort. No sign conditions are built in.

Source: as defined on the repository page [Equilibria and permanence of the fear–refuge–cooperation
predator–prey model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/fear-refuge-and-hunting-cooperation-predator-prey-model/equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md),
which credits [B. Mondal, S. Roy, U. Ghosh, P. K. Tiwari, *A systematic study of autonomous and
nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and
harvesting* (model (1))][mondal2022systematic] (not read; unverified). -/
structure Params where
  /-- Prey birth coefficient $r_0$. -/
  r₀ : ℝ
  /-- Prey loss coefficient $r_1$. -/
  r₁ : ℝ
  /-- Prey crowding coefficient $r_2$. -/
  r₂ : ℝ
  /-- Fear parameter $k_1$ on prey births. -/
  k₁ : ℝ
  /-- Fear parameter $k_2$ on prey crowding. -/
  k₂ : ℝ
  /-- Predation parameter $\alpha$. -/
  α : ℝ
  /-- Predation parameter $a$. -/
  a : ℝ
  /-- Refuge parameter $m$. -/
  m : ℝ
  /-- Hunting cooperation parameter $c$. -/
  c : ℝ
  /-- Conversion efficiency $\alpha_1$. -/
  α₁ : ℝ
  /-- Predator loss coefficient $d_1$. -/
  d₁ : ℝ
  /-- Harvesting parameter $q$. -/
  q : ℝ
  /-- Harvesting effort $E$. -/
  E : ℝ
  /-- Harvesting parameter $c_1$. -/
  c₁ : ℝ
  /-- Harvesting parameter $c_2$. -/
  c₂ : ℝ

namespace Params

/-- **Standing assumptions of the fear–refuge–cooperation predator–prey model.** For a parameter
set $(r_0, r_1, r_2, k_1, k_2, \alpha, a, m, c, \alpha_1, d_1, q, E, c_1, c_2)$ of the model: every
parameter is positive and the conversion efficiency satisfies $\alpha_1 < 1$.

Source: as stated on the repository page [Equilibria and permanence of the fear–refuge–cooperation
predator–prey model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/fear-refuge-and-hunting-cooperation-predator-prey-model/equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md),
which credits [B. Mondal, S. Roy, U. Ghosh, P. K. Tiwari, *A systematic study of autonomous and
nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and
harvesting* (model (1))][mondal2022systematic] (not read; unverified). -/
structure Admissible (p : Params) : Prop where
  r₀_pos : 0 < p.r₀
  r₁_pos : 0 < p.r₁
  r₂_pos : 0 < p.r₂
  k₁_pos : 0 < p.k₁
  k₂_pos : 0 < p.k₂
  α_pos : 0 < p.α
  a_pos : 0 < p.a
  m_pos : 0 < p.m
  c_pos : 0 < p.c
  α₁_pos : 0 < p.α₁
  α₁_lt_one : p.α₁ < 1
  d₁_pos : 0 < p.d₁
  q_pos : 0 < p.q
  E_pos : 0 < p.E
  c₁_pos : 0 < p.c₁
  c₂_pos : 0 < p.c₂

/-- **Fear–refuge–cooperation predator–prey field.** Let
$(r_0, r_1, r_2, k_1, k_2, \alpha, a, m, c, \alpha_1, d_1, q, E, c_1, c_2)$ be a parameter set of
real numbers and write $g(P) = (1 - mP)(1 + cP)$. At a state $(N, P) \in \mathbb{R}^2$ of prey
density $N$ and predator density $P$, the field has the two components

$$\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,g(P)\,NP}{a+g(P)\,N},\qquad
\frac{\alpha_1\alpha\,g(P)\,NP}{a+g(P)\,N}-d_1P-\frac{qEP}{c_1E+c_2P},$$

the right sides of the equations for $\dot N$ and $\dot P$, with a quotient by zero read as $0$.
Here $g$ combines a predator-dependent refuge ($m$) with hunting cooperation ($c$), $k_1$ and $k_2$
measure fear, $\alpha_1$ is the conversion efficiency, and the last term is saturating
(Michaelis–Menten) harvesting with effort $E$. The page takes every parameter positive, with
$\alpha_1 < 1$, and uses the model on $0 \le P < 1/m$, where $g > 0$; the definition does not
require any of this. The reading of a quotient by zero as $0$ is introduced here.

Source: as defined on the repository page [Equilibria and permanence of the fear–refuge–cooperation
predator–prey model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/fear-refuge-and-hunting-cooperation-predator-prey-model/equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md),
which credits [B. Mondal, S. Roy, U. Ghosh, P. K. Tiwari, *A systematic study of autonomous and
nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and
harvesting* (model (1))][mondal2022systematic] (not read; unverified). -/
noncomputable def field (p : Params) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.r₀ * x 0 / (1 + p.k₁ * x 1) - p.r₁ * x 0 - p.r₂ * (1 + p.k₂ * x 1) * x 0 ^ 2 -
      p.α * ((1 - p.m * x 1) * (1 + p.c * x 1)) * x 0 * x 1 /
        (p.a + (1 - p.m * x 1) * (1 + p.c * x 1) * x 0),
    p.α₁ * p.α * ((1 - p.m * x 1) * (1 + p.c * x 1)) * x 0 * x 1 /
        (p.a + (1 - p.m * x 1) * (1 + p.c * x 1) * x 0) -
      p.d₁ * x 1 - p.q * p.E * x 1 / (p.c₁ * p.E + p.c₂ * x 1)]

variable {p : Params}

/-- **Prey component of the fear–refuge–cooperation predator–prey field.** Let
$(r_0, r_1, r_2, k_1, k_2, \alpha, a, m, c, \alpha_1, d_1, q, E, c_1, c_2)$ be a parameter set of
real numbers. At every state $(N, P) \in \mathbb{R}^2$ of prey density $N$ and predator density
$P$, the first component of the field is

$$\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,(1-mP)(1+cP)\,NP}{a+(1-mP)(1+cP)\,N},$$

with a quotient by zero read as $0$. The reading of a quotient by zero as $0$ is introduced
here.

Source: as stated on the repository page [Equilibria and permanence of the fear–refuge–cooperation
predator–prey model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/fear-refuge-and-hunting-cooperation-predator-prey-model/equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md),
which credits [B. Mondal, S. Roy, U. Ghosh, P. K. Tiwari, *A systematic study of autonomous and
nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and
harvesting* (model (1))][mondal2022systematic] (not read; unverified). -/
theorem field_zero (x : Fin 2 → ℝ) : p.field x 0 =
    p.r₀ * x 0 / (1 + p.k₁ * x 1) - p.r₁ * x 0 - p.r₂ * (1 + p.k₂ * x 1) * x 0 ^ 2 -
      p.α * ((1 - p.m * x 1) * (1 + p.c * x 1)) * x 0 * x 1 /
        (p.a + (1 - p.m * x 1) * (1 + p.c * x 1) * x 0) := by
  simp only [field, Matrix.cons_val_zero]

/-- **Predator component of the fear–refuge–cooperation predator–prey field.** Let
$(r_0, r_1, r_2, k_1, k_2, \alpha, a, m, c, \alpha_1, d_1, q, E, c_1, c_2)$ be a parameter set of
real numbers. At every state $(N, P) \in \mathbb{R}^2$ of prey density $N$ and predator density
$P$, the second component of the field is

$$\frac{\alpha_1\alpha\,(1-mP)(1+cP)\,NP}{a+(1-mP)(1+cP)\,N}-d_1P-\frac{qEP}{c_1E+c_2P},$$

with a quotient by zero read as $0$. The reading of a quotient by zero as $0$ is introduced
here.

Source: as stated on the repository page [Equilibria and permanence of the fear–refuge–cooperation
predator–prey model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/fear-refuge-and-hunting-cooperation-predator-prey-model/equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md),
which credits [B. Mondal, S. Roy, U. Ghosh, P. K. Tiwari, *A systematic study of autonomous and
nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and
harvesting* (model (1))][mondal2022systematic] (not read; unverified). -/
theorem field_one (x : Fin 2 → ℝ) : p.field x 1 =
    p.α₁ * p.α * ((1 - p.m * x 1) * (1 + p.c * x 1)) * x 0 * x 1 /
        (p.a + (1 - p.m * x 1) * (1 + p.c * x 1) * x 0) -
      p.d₁ * x 1 - p.q * p.E * x 1 / (p.c₁ * p.E + p.c₂ * x 1) := by
  simp only [field, Matrix.cons_val_one, Matrix.cons_val_zero]

-- Per-capita growth rates, so that `field x i = x i * rate i x` (`field_eq_mul_rate`).
private noncomputable def rate (p : Params) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  ![p.r₀ / (1 + p.k₁ * x 1) - p.r₁ - p.r₂ * (1 + p.k₂ * x 1) * x 0 -
      p.α * ((1 - p.m * x 1) * (1 + p.c * x 1)) * x 1 /
        (p.a + (1 - p.m * x 1) * (1 + p.c * x 1) * x 0),
    p.α₁ * p.α * ((1 - p.m * x 1) * (1 + p.c * x 1)) * x 0 /
        (p.a + (1 - p.m * x 1) * (1 + p.c * x 1) * x 0) -
      p.d₁ - p.q * p.E / (p.c₁ * p.E + p.c₂ * x 1)] i

private theorem field_eq_mul_rate (i : Fin 2) (x : Fin 2 → ℝ) :
    p.field x i = x i * p.rate i x := by
  fin_cases i
  · simp only [Fin.zero_eta, field_zero, rate, Matrix.cons_val_zero]
    ring
  · simp only [Fin.mk_one, field_one, rate, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

-- On the strip `N ≥ 0`, `0 ≤ P ≤ 1 / m` the three denominators are positive.
private theorem denoms_pos (hp : p.Admissible) {y : Fin 2 → ℝ} (h0 : 0 ≤ y 0) (h1 : 0 ≤ y 1)
    (h1' : y 1 ≤ 1 / p.m) :
    0 < 1 + p.k₁ * y 1 ∧ 0 < p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0 ∧
      0 < p.c₁ * p.E + p.c₂ * y 1 := by
  have hmy : p.m * y 1 ≤ 1 := by
    rw [le_div_iff₀ hp.m_pos] at h1'
    linarith
  have hg : 0 ≤ (1 - p.m * y 1) * (1 + p.c * y 1) :=
    mul_nonneg (by linarith) (by nlinarith [hp.c_pos])
  refine ⟨by nlinarith [hp.k₁_pos], by nlinarith [hp.a_pos, mul_nonneg hg h0], ?_⟩
  nlinarith [mul_pos hp.c₁_pos hp.E_pos, mul_nonneg hp.c₂_pos.le h1]

private theorem contDiffAt_field {y : Fin 2 → ℝ} (h₁ : 1 + p.k₁ * y 1 ≠ 0)
    (h₂ : p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0 ≠ 0)
    (h₃ : p.c₁ * p.E + p.c₂ * y 1 ≠ 0) : ContDiffAt ℝ 1 p.field y := by
  refine contDiffAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [field_zero]
    fun_prop (disch := assumption)
  · simp only [field_one]
    fun_prop (disch := assumption)

private theorem continuousAt_rate (hp : p.Admissible) {z : Fin 2 → ℝ} (h0 : 0 ≤ z 0)
    (h1 : 0 ≤ z 1) (h1' : z 1 ≤ 1 / p.m) (i : Fin 2) : ContinuousAt (p.rate i) z := by
  obtain ⟨hF, hD, hQ⟩ := denoms_pos hp h0 h1 h1'
  have h₁ := hF.ne'
  have h₂ := hD.ne'
  have h₃ := hQ.ne'
  fin_cases i
  · change ContinuousAt (fun y : Fin 2 → ℝ => p.r₀ / (1 + p.k₁ * y 1) - p.r₁ -
      p.r₂ * (1 + p.k₂ * y 1) * y 0 - p.α * ((1 - p.m * y 1) * (1 + p.c * y 1)) * y 1 /
        (p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0)) z
    have : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ => p.r₀ / (1 + p.k₁ * y 1) - p.r₁ -
        p.r₂ * (1 + p.k₂ * y 1) * y 0 - p.α * ((1 - p.m * y 1) * (1 + p.c * y 1)) * y 1 /
          (p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0)) z := by
      fun_prop (disch := assumption)
    exact this.continuousAt
  · change ContinuousAt (fun y : Fin 2 → ℝ =>
      p.α₁ * p.α * ((1 - p.m * y 1) * (1 + p.c * y 1)) * y 0 /
        (p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0) -
      p.d₁ - p.q * p.E / (p.c₁ * p.E + p.c₂ * y 1)) z
    have : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ =>
        p.α₁ * p.α * ((1 - p.m * y 1) * (1 + p.c * y 1)) * y 0 /
          (p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0) -
        p.d₁ - p.q * p.E / (p.c₁ * p.E + p.c₂ * y 1)) z := by
      fun_prop (disch := assumption)
    exact this.continuousAt

/-! ### Forward solutions in the strip -/

-- On an open box around `[0, U] × [0, 1 / m]` the field agrees with a field that is locally
-- Lipschitz on all of `ℝ²`.
private theorem exists_locallyLipschitz_eq (hp : p.Admissible) {U : ℝ} (hU : 0 ≤ U) :
    ∃ F : (Fin 2 → ℝ) → Fin 2 → ℝ, LocallyLipschitz F ∧ ∃ δ > 0, ∀ y : Fin 2 → ℝ,
      (∀ i, -δ < y i) → y 0 < U + δ → y 1 < 1 / p.m + δ → F y = p.field y := by
  set hiK : Fin 2 → ℝ := ![U, 1 / p.m] with hhiK
  have hm := hp.m_pos
  have hK0 : (0 : Fin 2 → ℝ) ≤ hiK := fun i => by
    fin_cases i
    · simpa [hiK] using hU
    · change (0 : ℝ) ≤ 1 / p.m
      positivity
  set V : Set (Fin 2 → ℝ) := {y | 0 < 1 + p.k₁ * y 1 ∧
    0 < p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0 ∧ 0 < p.c₁ * p.E + p.c₂ * y 1}
  have hV : IsOpen V := by
    have c1 : Continuous fun y : Fin 2 → ℝ => 1 + p.k₁ * y 1 := by fun_prop
    have c2 : Continuous fun y : Fin 2 → ℝ => p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0 := by
      fun_prop
    have c3 : Continuous fun y : Fin 2 → ℝ => p.c₁ * p.E + p.c₂ * y 1 := by fun_prop
    exact (isOpen_lt continuous_const c1).inter
      ((isOpen_lt continuous_const c2).inter (isOpen_lt continuous_const c3))
  have hKV : Icc (0 : Fin 2 → ℝ) hiK ⊆ V := fun y hy =>
    denoms_pos hp (hy.1 0) (hy.1 1) (by simpa [hiK] using hy.2 1)
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hV hKV
  set lo : Fin 2 → ℝ := fun _ => -δ
  set hi : Fin 2 → ℝ := fun i => hiK i + δ
  have hlohi : lo ≤ hi := fun i => by
    have := hK0 i
    simp only [lo, hi, Pi.zero_apply] at this ⊢
    linarith
  -- The closed box `[lo, hi]` lies in `V`: each of its points is within `δ` of `[0, hiK]`.
  have hBV : Icc lo hi ⊆ V := by
    intro y hy
    refine hsub (Metric.mem_cthickening_of_dist_le y
      (fun i => projIcc (0 : ℝ) (hiK i) (hK0 i) (y i)) δ _ ⟨fun i => ?_, fun i => ?_⟩ ?_)
    · exact (projIcc (0 : ℝ) (hiK i) (hK0 i) (y i)).property.1
    · exact (projIcc (0 : ℝ) (hiK i) (hK0 i) (y i)).property.2
    · refine (dist_pi_le_iff hδ.le).2 fun i => ?_
      have h1 := hy.1 i
      have h2 := hy.2 i
      simp only [lo, hi] at h1 h2
      rw [Real.dist_eq, abs_le]
      rcases le_total (y i) 0 with hle | hle
      · rw [projIcc_of_le_left _ hle]
        constructor <;> linarith [hK0 i]
      · rcases le_total (hiK i) (y i) with hle' | hle'
        · rw [projIcc_of_right_le _ hle']
          constructor <;> linarith
        · rw [projIcc_of_mem _ ⟨hle, hle'⟩]
          constructor <;> simp [hδ.le]
  have hloc : LocallyLipschitzOn (Icc lo hi) p.field := by
    intro y hy
    obtain ⟨h₁, h₂, h₃⟩ := hBV hy
    obtain ⟨K, t, ht, hK⟩ := (contDiffAt_field h₁.ne' h₂.ne' h₃.ne').exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  set π : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i => projIcc (lo i) (hi i) (hlohi i) (y i)
  have hπ : ∀ y, π y ∈ Icc lo hi := fun y =>
    ⟨fun i => (projIcc (lo i) (hi i) (hlohi i) (y i)).property.1,
      fun i => (projIcc (lo i) (hi i) (hlohi i) (y i)).property.2⟩
  have hπlip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    calc dist (π y i) (π z i) ≤ dist (y i) (z i) := by
          simpa [π, Subtype.dist_eq] using (LipschitzWith.projIcc (hlohi i)).dist_le_mul (y i) (z i)
      _ ≤ dist y z := dist_le_pi_dist y z i
  refine ⟨p.field ∘ π, ?_, δ, hδ, fun y hy0 hy1 hy2 => ?_⟩
  · have hlip : LipschitzWith K (p.field ∘ π) := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      calc dist (p.field (π y)) (p.field (π z)) ≤ K * dist (π y) (π z) :=
            hK.dist_le_mul _ (hπ y) _ (hπ z)
        _ ≤ K * dist y z := by
            gcongr
            simpa using hπlip.dist_le_mul y z
    exact hlip.locallyLipschitz
  · have hmem : y ∈ Icc lo hi := ⟨fun i => (hy0 i).le, fun i => by
      fin_cases i
      · simpa [hi, hiK] using hy1.le
      · simpa [hi, hiK] using hy2.le⟩
    change p.field (π y) = p.field y
    congr 1
    funext i
    simp only [π]
    rw [projIcc_of_mem _ ⟨hmem.1 i, hmem.2 i⟩]

-- The field points into the box `[0, U] × [0, 1 / m]` on its faces when `U ≥ (r₀ - r₁) / r₂`.
private theorem field_inward (hp : p.Admissible) {U : ℝ} (hU : (p.r₀ - p.r₁) / p.r₂ ≤ U) :
    ∀ y ∈ Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m], ∀ i,
      (y i = (0 : Fin 2 → ℝ) i → 0 ≤ p.field y i) ∧ (y i = ![U, 1 / p.m] i → p.field y i ≤ 0) := by
  intro y hy i
  have h0 : 0 ≤ y 0 := hy.1 0
  have h1 : 0 ≤ y 1 := hy.1 1
  have h1' : y 1 ≤ 1 / p.m := by simpa using hy.2 1
  obtain ⟨hF, hD, hQ⟩ := denoms_pos hp h0 h1 h1'
  have hm := hp.m_pos
  have hmy : p.m * y 1 ≤ 1 := by
    rw [le_div_iff₀ hm] at h1'
    linarith
  have hg : 0 ≤ (1 - p.m * y 1) * (1 + p.c * y 1) :=
    mul_nonneg (by linarith) (by nlinarith [hp.c_pos])
  fin_cases i
  · refine ⟨fun h => by rw [field_eq_mul_rate]; simp_all, fun h => ?_⟩
    simp only [Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
    rw [field_eq_mul_rate]
    refine mul_nonpos_of_nonneg_of_nonpos h0 ?_
    have hr : p.r₀ / (1 + p.k₁ * y 1) ≤ p.r₀ :=
      div_le_self hp.r₀_pos.le (by nlinarith [hp.k₁_pos])
    have ht : 0 ≤ p.α * ((1 - p.m * y 1) * (1 + p.c * y 1)) * y 1 /
        (p.a + (1 - p.m * y 1) * (1 + p.c * y 1) * y 0) :=
      div_nonneg (mul_nonneg (mul_nonneg hp.α_pos.le hg) h1) hD.le
    have hc : p.r₂ * y 0 ≤ p.r₂ * (1 + p.k₂ * y 1) * y 0 := by
      have := mul_nonneg (mul_nonneg hp.r₂_pos.le (mul_nonneg hp.k₂_pos.le h1)) h0
      nlinarith
    have hU' : p.r₀ - p.r₁ ≤ p.r₂ * y 0 := by
      rw [h, ← div_le_iff₀' hp.r₂_pos]
      exact hU
    simp only [rate, Matrix.cons_val_zero]
    linarith
  · refine ⟨fun h => by rw [field_eq_mul_rate]; simp_all, fun h => ?_⟩
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h ⊢
    have hg0 : 1 - p.m * y 1 = 0 := by rw [h]; field_simp; ring
    rw [field_one, hg0]
    have : 0 ≤ p.q * p.E * y 1 / (p.c₁ * p.E + p.c₂ * y 1) :=
      div_nonneg (mul_nonneg (mul_pos hp.q_pos hp.E_pos).le h1) hQ.le
    have : 0 ≤ p.d₁ * y 1 := mul_nonneg hp.d₁_pos.le h1
    simp only [zero_mul, mul_zero, zero_div]
    linarith

-- Every forward solution starting in a box `[0, U] × [0, 1 / m]` as in `field_inward` stays in it.
private theorem mem_box (hp : p.Admissible) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : (p.r₀ - p.r₁) / p.r₂ ≤ U) {x : ℝ → Fin 2 → ℝ} (hx : IsForwardSolution p.field x)
    (h0 : x 0 ∈ Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m]) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m] := by
  set B := Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m] with hB
  obtain ⟨F, hF, δ, hδ, hFeq⟩ := exists_locallyLipschitz_eq hp hU0
  -- Near each state of `B` the field agrees with `F`.
  have hnear : ∀ y ∈ B, ∀ᶠ w in 𝓝 y, F w = p.field w := by
    intro y hy
    have hy0 : y 0 ≤ U := hy.2 0
    have hy1 : y 1 ≤ 1 / p.m := hy.2 1
    filter_upwards [eventually_all.2 fun i => continuousAt_const.eventually_lt
        (continuous_apply i).continuousAt ((neg_neg_iff_pos.2 hδ).trans_le (hy.1 i)),
      (continuous_apply 0).continuousAt.eventually_lt continuousAt_const
        (show y 0 < U + δ by linarith),
      (continuous_apply 1).continuousAt.eventually_lt continuousAt_const
        (show y 1 < 1 / p.m + δ by linarith)] with w hw hw0 hw1
    exact hFeq w hw hw0 hw1
  have hinF : ∀ y ∈ B, ∀ i, (y i = (0 : Fin 2 → ℝ) i → 0 ≤ F y i) ∧
      (y i = ![U, 1 / p.m] i → F y i ≤ 0) := by
    intro y hy i
    rw [(hnear y hy).self_of_nhds]
    exact field_inward hp hU y hy i
  have hle : (0 : Fin 2 → ℝ) ≤ ![U, 1 / p.m] := fun i => (h0.1 i).trans (h0.2 i)
  refine IsClosed.Icc_subset_of_forall_exists_gt (s := {τ | x τ ∈ B}) ?_ h0 ?_ ⟨ht, le_rfl⟩
  · rw [inter_comm]
    have hcont : ContinuousOn x (Icc 0 t) := fun τ hτ =>
      (hx τ hτ.1).continuousAt.continuousWithinAt
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
  · rintro σ ⟨hσB, hσ0, -⟩ y hy
    -- Shortly after `σ`, `x` is an integral curve of `F`, so it stays in `B`.
    obtain ⟨ε, hε, hεF⟩ :=
      Metric.eventually_nhds_iff.1 ((hx σ hσ0).continuousAt.eventually (hnear _ hσB))
    set τ := min y (σ + ε / 2)
    have hστ : σ < τ := lt_min hy (by linarith)
    have hcurve : IsIntegralCurveOn x (fun _ => F) (Icc σ τ) := by
      intro s hs
      have hds : dist s σ < ε := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2, min_le_right y (σ + ε / 2)]
      change HasDerivWithinAt x (F (x s)) (Icc σ τ) s
      rw [hεF hds]
      exact (hx s (hσ0.trans hs.1)).hasDerivWithinAt
    exact ⟨τ, mapsTo_Icc_of_inward hle hF hinF hcurve hσB ⟨hστ.le, le_rfl⟩, hστ,
      min_le_left _ _⟩

-- Every state of the strip `N ≥ 0`, `0 ≤ P ≤ 1 / m` is the initial state of a forward solution.
private theorem exists_isForwardSolution (hp : p.Admissible) {x₀ : Fin 2 → ℝ} (h0 : 0 ≤ x₀ 0)
    (h1 : 0 ≤ x₀ 1) (h1' : x₀ 1 ≤ 1 / p.m) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ IsForwardSolution p.field x := by
  set U := max (x₀ 0) ((p.r₀ - p.r₁) / p.r₂)
  have hU0 : 0 ≤ U := h0.trans (le_max_left _ _)
  have hx₀ : x₀ ∈ Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m] := ⟨fun i => by fin_cases i; exacts [h0, h1],
    fun i => by fin_cases i; exacts [le_max_left _ _, h1']⟩
  have hle : (0 : Fin 2 → ℝ) ≤ ![U, 1 / p.m] := fun i => (hx₀.1 i).trans (hx₀.2 i)
  obtain ⟨F, hF, δ, hδ, hFeq⟩ := exists_locallyLipschitz_eq hp hU0
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m]))
  have hbox : ∀ y ∈ Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m], F y = p.field y := fun y hy =>
    hFeq y (fun i => (neg_neg_iff_pos.2 hδ).trans_le (hy.1 i))
      (by have : y 0 ≤ U := hy.2 0; linarith) (by have : y 1 ≤ 1 / p.m := hy.2 1; linarith)
  have hK' : LipschitzOnWith K p.field (Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m]) := by
    intro a ha b hb
    rw [← hbox a ha, ← hbox b hb]
    exact hK ha hb
  obtain ⟨x, hx0, -, hder⟩ := exists_forward_solution_in_Icc hle hK'
    (field_inward hp (le_max_right _ _)) 0 hx₀
  exact ⟨x, hx0, fun t ht => hder t ht⟩

-- Invariance of the model's domain: `N ≥ 0`, `0 ≤ P < 1 / m`, and positive coordinates stay
-- positive.
private theorem invariance (hp : p.Admissible) {x : ℝ → Fin 2 → ℝ}
    (hx : IsForwardSolution p.field x) (h0 : 0 ≤ x 0 0) (h1 : 0 ≤ x 0 1) (h1' : x 0 1 < 1 / p.m)
    {t : ℝ} (ht : 0 ≤ t) :
    (0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧ x t 1 < 1 / p.m) ∧ (0 < x 0 0 → 0 < x t 0) ∧
      (0 < x 0 1 → 0 < x t 1) := by
  set U := max (x 0 0) ((p.r₀ - p.r₁) / p.r₂)
  have hU0 : 0 ≤ U := h0.trans (le_max_left _ _)
  have hx₀ : x 0 ∈ Icc (0 : Fin 2 → ℝ) ![U, 1 / p.m] := ⟨fun i => by fin_cases i; exacts [h0, h1],
    fun i => by fin_cases i; exacts [le_max_left _ _, h1'.le]⟩
  have hbox := fun s (hs : 0 ≤ s) => mem_box hp hU0 (le_max_right _ _) hx hx₀ hs
  have hb0 : ∀ s, 0 ≤ s → 0 ≤ x s 0 := fun s hs => (hbox s hs).1 0
  have hb1 : ∀ s, 0 ≤ s → 0 ≤ x s 1 := fun s hs => (hbox s hs).1 1
  have hb1' : ∀ s, 0 ≤ s → x s 1 ≤ 1 / p.m := fun s hs => (hbox s hs).2 1
  -- The strict bound `P < 1 / m`: at `P = 1 / m` the predator derivative is negative.
  have hlt : x t 1 < 1 / p.m := by
    refine MathlibExt.Analysis.ODE.BandBarrier.forall_lt_of_deriv_neg_at_max (ι := Unit)
      (F := fun _ s => x s 1) (F' := fun _ s => p.field (x s) 1)
      (fun _ s hs => hasDerivAt_pi.1 (hx s hs) 1) (fun _ => h1') (fun _ s hs hs1 _ => ?_) t ht ()
    have hm := hp.m_pos
    have hg0 : 1 - p.m * x s 1 = 0 := by rw [hs1]; field_simp; ring
    rw [field_one, hg0, hs1]
    have : 0 ≤ p.q * p.E * (1 / p.m) / (p.c₁ * p.E + p.c₂ * (1 / p.m)) := by
      have := hp.q_pos; have := hp.E_pos; have := hp.c₁_pos; have := hp.c₂_pos; positivity
    have : 0 < p.d₁ * (1 / p.m) := by have := hp.d₁_pos; positivity
    simp only [zero_mul, mul_zero, zero_div]
    linarith
  -- Positivity: each coordinate solves `ẏ = rate (x t) y` with a continuous rate.
  have hpos : ∀ i : Fin 2, 0 < x 0 i → 0 < x t i := by
    intro i hi
    refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
      (d := fun s => x s i) (g := fun s => p.rate i (x s)) (fun s hs => ?_) (fun s hs => ?_) hi ht
    · exact ((continuousAt_rate hp (hb0 s hs) (hb1 s hs) (hb1' s hs) i).comp
        (hx s hs).continuousAt).continuousWithinAt
    · have := (hasDerivAt_pi.1 (hx s hs) i).hasDerivWithinAt (s := Ici 0)
      rwa [field_eq_mul_rate, mul_comm] at this
  exact ⟨⟨hb0 t ht, hb1 t ht, hlt⟩, hpos 0, hpos 1⟩

/-! ### Instability from a positive per-capita rate -/

-- An equilibrium of the strip at which the per-capita rate of one species is positive is unstable.
private theorem not_isLyapunovStable_of_rate_pos (hp : p.Admissible) {z : Fin 2 → ℝ}
    (h0 : 0 ≤ z 0) (h1 : 0 ≤ z 1) (h1' : z 1 < 1 / p.m) (i : Fin 2) (hpos : 0 < p.rate i z) :
    ¬ IsLyapunovStable p.field z := by
  -- Near `z`, species `i` grows at least at half its per-capita rate at `z`.
  have hgrow : ∃ ρ > 0, ∀ y : Fin 2 → ℝ, ‖y - z‖ < ρ → 0 < y i →
      p.rate i z / 2 * y i ≤ p.field y i := by
    obtain ⟨ρ, hρ, hρz⟩ := Metric.eventually_nhds_iff.1
      ((continuousAt_rate hp h0 h1 h1'.le i).eventually (lt_mem_nhds (half_lt_self hpos)))
    refine ⟨ρ, hρ, fun y hy hyi => ?_⟩
    have hr : p.rate i z / 2 < p.rate i y := hρz (by rwa [dist_eq_norm])
    rw [field_eq_mul_rate]
    nlinarith
  -- Forward solutions start at the states `z + ε eᵢ`, arbitrarily close to `z`.
  have hsol : ∀ r > 0, ∃ x : ℝ → Fin 2 → ℝ,
      IsForwardSolution p.field x ∧ ‖x 0 - z‖ < r ∧ 0 < x 0 i := by
    intro r hr
    set ε := min (r / 2) ((1 / p.m - z 1) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hεm : ε ≤ (1 / p.m - z 1) / 2 := min_le_right _ _
    have hc : ∀ j, (z + Pi.single i ε : Fin 2 → ℝ) j = z j + if j = i then ε else 0 := fun j => by
      simp [Pi.single_apply]
    obtain ⟨x, hx0, hx⟩ := exists_isForwardSolution hp (x₀ := z + Pi.single i ε)
      (by rw [hc]; split_ifs <;> linarith) (by rw [hc]; split_ifs <;> linarith)
      (by rw [hc]; split_ifs <;> linarith)
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hx0, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hε]
      exact (min_le_left _ _).trans_lt (by linarith)
    · have hzi : 0 ≤ z i := by fin_cases i <;> assumption
      rw [hx0, hc, ite_eq_left rfl]
      linarith
  obtain ⟨ρ, hρ, hg⟩ := hgrow
  exact not_isLyapunovStable_of_growth hρ (half_pos hpos) hg hsol

/-! ### The prey axis -/

-- The field on the prey axis `P = 0`.
private theorem field_preyAxis (N : ℝ) : p.field ![N, 0] = ![(p.r₀ - p.r₁ - p.r₂ * N) * N, 0] := by
  have hN : p.field ![N, 0] 0 = (p.r₀ - p.r₁ - p.r₂ * N) * N := by
    rw [field_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, div_one, one_mul,
      sub_zero, zero_div]
    ring
  have hP : p.field ![N, 0] 1 = 0 := by
    rw [field_one]
    simp
  exact funext (Fin.forall_fin_two.2 ⟨hN, hP⟩)

-- The derivative of the field at a point `(N, 0)` of the prey axis.
private theorem hasFDerivAt_field_preyAxis (hp : p.Admissible) {N : ℝ} (hN : 0 ≤ N) :
    HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![p.r₀ - p.r₁ - 2 * p.r₂ * N, -(p.r₀ * p.k₁ * N) - p.r₂ * p.k₂ * N ^ 2 - p.α * N / (p.a + N);
        0, p.α₁ * p.α * N / (p.a + N) - p.d₁ - p.q / p.c₁])) ![N, 0] := by
  set x : Fin 2 → ℝ := ![N, 0] with hxdef
  have hx0 : x 0 = N := rfl
  have hx1 : x 1 = 0 := rfl
  have haN : p.a + N ≠ 0 := by linarith [hp.a_pos]
  have hcE : p.c₁ * p.E ≠ 0 := (mul_pos hp.c₁_pos hp.E_pos).ne'
  have hE := hp.E_pos.ne'
  have hc₁ := hp.c₁_pos.ne'
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hF := (hY.const_mul p.k₁).const_add 1
  have hG := ((hY.const_mul p.m).const_sub 1).fun_mul ((hY.const_mul p.c).const_add 1)
  have hD := (hG.fun_mul hX).const_add p.a
  have hQ := (hY.const_mul p.c₂).const_add (p.c₁ * p.E)
  have hF0 : 1 + p.k₁ * x 1 ≠ 0 := by simp [hx1]
  have hD0 : p.a + (1 - p.m * x 1) * (1 + p.c * x 1) * x 0 ≠ 0 := by simpa [hx0, hx1] using haN
  have hQ0 : p.c₁ * p.E + p.c₂ * x 1 ≠ 0 := by simpa [hx1] using hcE
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun y => p.field y 0) _ _
    simp only [field_zero, div_eq_mul_inv]
    refine (((((hX.const_mul p.r₀).fun_mul ((hasFDerivAt_inv hF0).comp x hF)).fun_sub
      (hX.const_mul p.r₁)).fun_sub ((((hY.const_mul p.k₂).const_add 1).const_mul p.r₂).fun_mul
        (hX.pow 2))).fun_sub ((((hG.const_mul p.α).fun_mul hX).fun_mul hY).fun_mul
          ((hasFDerivAt_inv hD0).comp x hD))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, hx0, hx1]
    field_simp
    ring
  · change HasFDerivAt (fun y => p.field y 1) _ _
    simp only [field_one, div_eq_mul_inv]
    refine (((((((hG.const_mul (p.α₁ * p.α)).fun_mul hX).fun_mul hY).fun_mul
      ((hasFDerivAt_inv hD0).comp x hD)).fun_sub (hY.const_mul p.d₁)).fun_sub
        ((hY.const_mul (p.q * p.E)).fun_mul ((hasFDerivAt_inv hQ0).comp x hQ)))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, hx0, hx1]
    field_simp

-- Stability at `E₁ = ((r₀ - r₁) / r₂, 0)` when the predator invasion rate is negative.
private theorem e₁_stable (hp : p.Admissible) (hr : p.r₁ < p.r₀)
    (hlam : p.α₁ * p.α * ((p.r₀ - p.r₁) / p.r₂) / (p.a + (p.r₀ - p.r₁) / p.r₂) - p.d₁ -
      p.q / p.c₁ < 0) :
    IsLocallyExponentiallyStable p.field ![(p.r₀ - p.r₁) / p.r₂, 0] := by
  have hN : 0 < (p.r₀ - p.r₁) / p.r₂ := div_pos (by linarith) hp.r₂_pos
  have hrN : p.r₂ * ((p.r₀ - p.r₁) / p.r₂) = p.r₀ - p.r₁ := by field_simp [hp.r₂_pos.ne']
  refine LinearizedStability.globalSolution_decay_of_hasFDerivAt ?_
    (hasFDerivAt_field_preyAxis hp hN.le) ?_
  · rw [field_preyAxis, hrN, sub_self, zero_mul]
    funext i
    fin_cases i <;> rfl
  · rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, sub_zero]
    constructor <;> nlinarith

/-- **Equilibria and local stability of the fear–refuge–cooperation predator–prey model.** Let
$(r_0, r_1, r_2, k_1, k_2, \alpha, a, m, c, \alpha_1, d_1, q, E, c_1, c_2)$ be a parameter set with
every parameter positive and $\alpha_1 < 1$, and let $F$ be the field of the model on
$\mathbb{R}^2$: with $g(P) = (1 - mP)(1 + cP)$, at a state $(N, P)$ of prey density $N$ and
predator density $P$,

$$F(N, P) = \Big(\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,g(P)\,NP}{a+g(P)\,N},\
\frac{\alpha_1\alpha\,g(P)\,NP}{a+g(P)\,N}-d_1P-\frac{qEP}{c_1E+c_2P}\Big),$$

with a quotient by zero read as $0$. A forward solution is a function $x : \mathbb{R} \to
\mathbb{R}^2$ with derivative $F(x(t))$ at every $t \ge 0$ (two-sided, also at $t = 0$). An
equilibrium $x_*$ is called locally exponentially stable if there are $r, C, \lambda > 0$ such that
every forward solution with $\|x(0) - x_*\| < r$ satisfies
$\|x(t) - x_*\| \le C e^{-\lambda t} \|x(0) - x_*\|$ for all $t \ge 0$, and unstable if it is not
Lyapunov stable: there is $\varepsilon > 0$ such that arbitrarily close to $x_*$ some forward
solution starts that later leaves the $\varepsilon$-ball around $x_*$. Distances on $\mathbb{R}^2$
are measured in the maximum norm. Write $N_1 = (r_0 - r_1)/r_2$, $E_0 = (0, 0)$,
$E_1 = (N_1, 0)$, and
$\lambda_P = \alpha_1\alpha N_1/(a + N_1) - d_1 - q/c_1$ for the predator invasion rate.

1. Every forward solution with $N(0) \ge 0$ and $0 \le P(0) < 1/m$ has $N(t) \ge 0$ and
   $0 \le P(t) < 1/m$ for all $t \ge 0$; if moreover $N(0) > 0$ (respectively $P(0) > 0$), then
   $N(t) > 0$ (respectively $P(t) > 0$) for all $t \ge 0$. The page's invariance of the positive
   quadrant is read here on the model's domain $N \ge 0$, $0 \le P < 1/m$.
2. $E_0$ is an equilibrium, the derivative of $F$ at $E_0$ is the diagonal matrix with entries
   $r_0 - r_1$ and $-(d_1 + q/c_1)$, whose complex eigenvalues are exactly these two numbers;
   $E_0$ is locally exponentially stable if $r_0 < r_1$ and unstable if $r_0 > r_1$.
3. For $N > 0$, the state $(N, 0)$ is an equilibrium exactly when $r_0 > r_1$ and $N = N_1$.
4. There is $\delta > 0$ such that for every $s$ with $r_1 < s < r_1 + \delta$, the equilibrium
   $((s - r_1)/r_2, 0)$ of the model with $r_0$ replaced by $s$ is locally exponentially stable.
5. If $r_0 > r_1$, the derivative of $F$ at $E_1$ is given by a matrix whose complex eigenvalues
   are exactly $-(r_0 - r_1)$ and $\lambda_P$; $\lambda_P < 0$ exactly when
   $(r_0 - r_1)[c_1(d_1 - \alpha\alpha_1) + q] + a r_2 (c_1 d_1 + q) > 0$, and $\lambda_P > 0$
   exactly when this expression is negative; $E_1$ is locally exponentially stable if
   $\lambda_P < 0$ and unstable if $\lambda_P > 0$.
6. Let $e$ be an equilibrium with $N > 0$ and $0 < P < 1/m$. Then $F$ has a derivative at $e$,
   and if its matrix $J$ satisfies $-\operatorname{tr} J > 0$ and $\det J > 0$, then $e$ is
   locally exponentially stable.

The page's exchange of stability between $E_0$ and $E_1$ through a transcritical bifurcation at
$r_0 = r_1$ is read here as items 2 to 4. The page's local asymptotic stability is read as local
exponential stability, which implies it. The reading of a quotient by zero as $0$ is introduced
here.

Source: as stated on the repository page [Equilibria and permanence of the fear–refuge–cooperation
predator–prey model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/fear-refuge-and-hunting-cooperation-predator-prey-model/equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md),
which credits [B. Mondal, S. Roy, U. Ghosh, P. K. Tiwari, *A systematic study of autonomous and
nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and
harvesting* (model (1), Theorem 1 and Theorem 2 (autonomous model))][mondal2022systematic]
(not read; unverified). -/
theorem equilibria_stability (hp : p.Admissible) :
    (∀ x : ℝ → Fin 2 → ℝ, IsForwardSolution p.field x → 0 ≤ x 0 0 → 0 ≤ x 0 1 →
      x 0 1 < 1 / p.m → ∀ t, 0 ≤ t →
        (0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧ x t 1 < 1 / p.m) ∧ (0 < x 0 0 → 0 < x t 0) ∧
          (0 < x 0 1 → 0 < x t 1)) ∧
    (p.field 0 = 0 ∧
      HasFDerivAt p.field (LinearMap.toContinuousLinearMap
        (Matrix.toLin' !![p.r₀ - p.r₁, 0; 0, -(p.d₁ + p.q / p.c₁)])) 0 ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((!![p.r₀ - p.r₁, 0; 0, -(p.d₁ + p.q / p.c₁)] :
          Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) ↔
        z = ↑(p.r₀ - p.r₁) ∨ z = ↑(-(p.d₁ + p.q / p.c₁))) ∧
      (p.r₀ < p.r₁ → IsLocallyExponentiallyStable p.field 0) ∧
      (p.r₁ < p.r₀ → ¬ IsLyapunovStable p.field 0)) ∧
    (∀ N : ℝ, 0 < N → (p.field ![N, 0] = 0 ↔ p.r₁ < p.r₀ ∧ N = (p.r₀ - p.r₁) / p.r₂)) ∧
    (∃ δ > 0, ∀ s : ℝ, p.r₁ < s → s < p.r₁ + δ →
      IsLocallyExponentiallyStable ({ p with r₀ := s }).field ![(s - p.r₁) / p.r₂, 0]) ∧
    (p.r₁ < p.r₀ →
      (∃ J : Matrix (Fin 2) (Fin 2) ℝ, HasFDerivAt p.field
          (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) ![(p.r₀ - p.r₁) / p.r₂, 0] ∧
        ∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ z = ↑(-(p.r₀ - p.r₁)) ∨
          z = ↑(p.α₁ * p.α * ((p.r₀ - p.r₁) / p.r₂) / (p.a + (p.r₀ - p.r₁) / p.r₂) - p.d₁ -
            p.q / p.c₁)) ∧
      (p.α₁ * p.α * ((p.r₀ - p.r₁) / p.r₂) / (p.a + (p.r₀ - p.r₁) / p.r₂) - p.d₁ - p.q / p.c₁ < 0
        ↔ 0 < (p.r₀ - p.r₁) * (p.c₁ * (p.d₁ - p.α * p.α₁) + p.q) +
          p.a * p.r₂ * (p.c₁ * p.d₁ + p.q)) ∧
      (0 < p.α₁ * p.α * ((p.r₀ - p.r₁) / p.r₂) / (p.a + (p.r₀ - p.r₁) / p.r₂) - p.d₁ - p.q / p.c₁
        ↔ (p.r₀ - p.r₁) * (p.c₁ * (p.d₁ - p.α * p.α₁) + p.q) +
          p.a * p.r₂ * (p.c₁ * p.d₁ + p.q) < 0) ∧
      (p.α₁ * p.α * ((p.r₀ - p.r₁) / p.r₂) / (p.a + (p.r₀ - p.r₁) / p.r₂) - p.d₁ - p.q / p.c₁ < 0
        → IsLocallyExponentiallyStable p.field ![(p.r₀ - p.r₁) / p.r₂, 0]) ∧
      (0 < p.α₁ * p.α * ((p.r₀ - p.r₁) / p.r₂) / (p.a + (p.r₀ - p.r₁) / p.r₂) - p.d₁ - p.q / p.c₁
        → ¬ IsLyapunovStable p.field ![(p.r₀ - p.r₁) / p.r₂, 0])) ∧
    ∀ e : Fin 2 → ℝ, 0 < e 0 → 0 < e 1 → e 1 < 1 / p.m → p.field e = 0 →
      (∃ J : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) e) ∧
      ∀ J : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) e →
          0 < -J.trace → 0 < J.det → IsLocallyExponentiallyStable p.field e := by
  have hm := hp.m_pos
  have hc₁ := hp.c₁_pos
  have hr₂ := hp.r₂_pos
  have hdq : 0 < p.d₁ + p.q / p.c₁ := by have := hp.d₁_pos; have := hp.q_pos; positivity
  -- Item 2: the extinction state.
  have hE₀ : p.field 0 = 0 := by
    have := field_preyAxis (p := p) 0
    simpa [show (![0, 0] : Fin 2 → ℝ) = 0 from by funext i; fin_cases i <;> rfl] using this
  have hJ₀ : HasFDerivAt p.field (LinearMap.toContinuousLinearMap
      (Matrix.toLin' !![p.r₀ - p.r₁, 0; 0, -(p.d₁ + p.q / p.c₁)])) 0 := by
    have h := hasFDerivAt_field_preyAxis hp (le_refl (0 : ℝ))
    rw [show (![0, 0] : Fin 2 → ℝ) = 0 from by funext i; fin_cases i <;> rfl] at h
    convert h using 4
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
      ring
  refine ⟨fun x hx h0 h1 h1' t ht => invariance hp hx h0 h1 h1' ht, ⟨hE₀, hJ₀, fun z => ?_,
    fun hr => ?_, fun hr => ?_⟩, fun N hN => ?_, ?_, fun hr => ?_, fun e he0 he1 he1' he => ?_⟩
  · simpa using MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_of_triangular
      (M := !![p.r₀ - p.r₁, 0; 0, -(p.d₁ + p.q / p.c₁)]) (Or.inr (by simp)) z
  · refine LinearizedStability.globalSolution_decay_of_hasFDerivAt hE₀ hJ₀ ?_
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, sub_zero]
    constructor <;> nlinarith
  · refine not_isLyapunovStable_of_rate_pos hp (by simp) (by simp)
      (by change (0 : ℝ) < 1 / p.m; positivity) 0 ?_
    simp [rate]
    linarith
  -- Item 3: equilibria on the prey axis.
  · rw [field_preyAxis]
    constructor
    · intro h
      have h0 : (p.r₀ - p.r₁ - p.r₂ * N) * N = 0 := by simpa using congrFun h 0
      have h0' : p.r₀ - p.r₁ - p.r₂ * N = 0 := (mul_eq_zero.1 h0).resolve_right hN.ne'
      refine ⟨by nlinarith, ?_⟩
      field_simp
      linarith
    · rintro ⟨-, rfl⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply]
        field_simp
        ring
      · rfl
  -- Item 4: stability of `E₁` just after `r₀ = r₁`.
  · have hαα := mul_pos hp.α₁_pos hp.α_pos
    refine ⟨p.a * p.r₂ * (p.d₁ + p.q / p.c₁) / (p.α₁ * p.α),
      div_pos (mul_pos (mul_pos hp.a_pos hr₂) hdq) hαα, fun s hs hsδ => ?_⟩
    have hp' : ({ p with r₀ := s } : Params).Admissible :=
      { hp with r₀_pos := lt_trans hp.r₁_pos hs }
    refine e₁_stable hp' hs ?_
    change p.α₁ * p.α * ((s - p.r₁) / p.r₂) / (p.a + (s - p.r₁) / p.r₂) - p.d₁ - p.q / p.c₁ < 0
    have hN : 0 < (s - p.r₁) / p.r₂ := div_pos (by linarith) hr₂
    have hsδ' : (s - p.r₁) * (p.α₁ * p.α) < p.a * p.r₂ * (p.d₁ + p.q / p.c₁) := by
      have h := hsδ
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ hαα] at h
      exact h
    have ha := hp.a_pos
    have key : p.α₁ * p.α * ((s - p.r₁) / p.r₂) < (p.d₁ + p.q / p.c₁) * p.a := by
      rw [mul_div_assoc', div_lt_iff₀ hr₂]
      linarith
    have : p.α₁ * p.α * ((s - p.r₁) / p.r₂) / (p.a + (s - p.r₁) / p.r₂) < p.d₁ + p.q / p.c₁ := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [mul_pos hdq hN]
    linarith
  -- Item 5: the prey-only equilibrium `E₁`.
  · have hN : 0 < (p.r₀ - p.r₁) / p.r₂ := div_pos (by linarith) hr₂
    have hrN : p.r₂ * ((p.r₀ - p.r₁) / p.r₂) = p.r₀ - p.r₁ := by field_simp
    have ha := hp.a_pos
    have hden : 0 < p.c₁ * (p.a + (p.r₀ - p.r₁) / p.r₂) := mul_pos hc₁ (by linarith)
    -- `c₁ r₂ (a + N₁) λ_P` is minus the expression of the page.
    have hlam : p.c₁ * p.r₂ * (p.a + (p.r₀ - p.r₁) / p.r₂) *
        (p.α₁ * p.α * ((p.r₀ - p.r₁) / p.r₂) / (p.a + (p.r₀ - p.r₁) / p.r₂) - p.d₁ - p.q / p.c₁) =
        -((p.r₀ - p.r₁) * (p.c₁ * (p.d₁ - p.α * p.α₁) + p.q) +
          p.a * p.r₂ * (p.c₁ * p.d₁ + p.q)) := by
      field_simp
      ring
    have hpos : 0 < p.c₁ * p.r₂ * (p.a + (p.r₀ - p.r₁) / p.r₂) := by
      have := mul_pos hc₁ hr₂; nlinarith
    refine ⟨⟨_, hasFDerivAt_field_preyAxis hp hN.le, fun z => ?_⟩, ?_, ?_, e₁_stable hp hr,
      fun h => not_isLyapunovStable_of_rate_pos hp hN.le le_rfl
        (by change (0 : ℝ) < 1 / p.m; positivity) 1 ?_⟩
    · rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_of_triangular
        (Or.inr (by simp))]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [show p.r₀ - p.r₁ - 2 * p.r₂ * ((p.r₀ - p.r₁) / p.r₂) = -(p.r₀ - p.r₁) by linarith]
    · constructor
      · intro h
        nlinarith
      · intro h
        by_contra hc
        nlinarith
    · constructor
      · intro h
        nlinarith
      · intro h
        by_contra hc
        nlinarith
    · simp only [rate, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [mul_zero, sub_zero, add_zero, mul_one, one_mul]
      rw [show p.q * p.E / (p.c₁ * p.E) = p.q / p.c₁ by field_simp [hp.E_pos.ne']]
      exact h
  -- Item 6: interior equilibria.
  · have hmy : p.m * e 1 < 1 := by
      rw [lt_div_iff₀ hm] at he1'
      linarith
    have hg : 0 < (1 - p.m * e 1) * (1 + p.c * e 1) :=
      mul_pos (by linarith) (by nlinarith [hp.c_pos])
    have h₁ : 1 + p.k₁ * e 1 ≠ 0 := by nlinarith [hp.k₁_pos]
    have h₂ : p.a + (1 - p.m * e 1) * (1 + p.c * e 1) * e 0 ≠ 0 := by
      nlinarith [hp.a_pos, mul_pos hg he0]
    have h₃ : p.c₁ * p.E + p.c₂ * e 1 ≠ 0 := by
      nlinarith [mul_pos hc₁ hp.E_pos, mul_pos hp.c₂_pos he1]
    refine ⟨⟨LinearMap.toMatrix' (fderiv ℝ p.field e : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ), ?_⟩,
      fun J hJ htr hdet => LinearizedStability.globalSolution_decay_of_hasFDerivAt he hJ ?_⟩
    · have hd := ((contDiffAt_field h₁ h₂ h₃).differentiableAt one_ne_zero).hasFDerivAt
      convert hd using 1
      ext v
      simp
    · rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
      exact ⟨by linarith, hdet⟩

end Params

end Domains.Biology.Ecology.FearRefugeHuntingCooperation
