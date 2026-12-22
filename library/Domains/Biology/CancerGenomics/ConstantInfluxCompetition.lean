/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The constant-influx normal–tumour competition model

Fassoni and Yang model the numbers `N` of normal and `A` of tumour cells in a tissue by

  `N' = r_N - μ_N N - β₁ N A`,  `A' = r_A A (1 - A / K_A) - β₃ N A - (μ_A + ε_A) A`,

with constant production `r_N > 0` and mortality `μ_N > 0` of normal cells, logistic growth
`r_A, K_A > 0` of tumour cells, natural and apoptotic tumour mortalities `μ_A, ε_A ≥ 0`, damage
`β₁ > 0` of tumour cells to the tissue and tissue response `β₃ > 0` against tumour cells. The net
tumour growth rate `l_A = r_A - (μ_A + ε_A)` is assumed positive. With

  `β₁th = μ_N r_A / (l_A K_A)`,  `β₃th = (μ_N / r_N) l_A`,
  `η = r_A r_N (β₃ - β₃th) / (K_A l_A²)`,  `β₁Δth = β₁th + 2 η + 2 √(η (β₁th + η))`,

the cancer-free equilibrium is `P₀ = (r_N / μ_N, 0)` and the tumour equilibria are
`Pᵢ = (r_N / (μ_N + β₁ Aᵢ), Aᵢ)`, where `A₁ ≤ A₂` are the roots of `a A² + b A + c = 0` with
`a = β₁ r_A / K_A`, `b = l_A (β₁th - β₁)` and `c = r_N (β₃ - β₃th)`.

## Main results

* `field_eq_zero_iff`, `N_ne_zero_of_field_eq_zero`: the equilibria with `A ≥ 0` are `P₀` and
  the points `(r_N / (μ_N + β₁ A), A)` with `A > 0` a root of the quadratic; no equilibrium has
  `N = 0`.
* `equilibria_regime_one`, `equilibria_regime_two`, `equilibria_regime_three`: the exact set of
  equilibria with `A ≥ 0` in each parameter regime, with `0 < A₁ < A₂` in the bistable regime
  and `A₁ < 0 < A₂` when `β₃ < β₃th`; `disc_eq`, `disc_eq_zero_iff` and the sign lemmas locate
  the discriminant.
* `hasFDerivAt_field`, `jacobian_P₀`, `jacobian_P₁`, `jacobian_P₂`: the Jacobian, its trace,
  determinant and eigenvalues at the equilibria (`P₀` and `P₂` linearly stable, `P₁` and, for
  `β₃ < β₃th`, `P₀` saddles); `isLocallyAsymptoticallyStable_P₀`,
  `isLocallyAsymptoticallyStable_P₂`: local asymptotic stability by linearization.
* `dulac_divergence`, `dulacDivergence_neg`: the field scaled by the Dulac function `1 / (N A)`
  has divergence `-(r_A N A + K_A r_N) / (K_A A N²) < 0` on the open positive quadrant.
* `IsSolution.mem_box`, `IsSolution.eventually_mem_box`, `exists_isSolution`: forward solutions
  from nonnegative data exist, stay nonnegative and bounded, never leave the box
  `[0, r_N / μ_N] × [0, l_A K_A / r_A]` once in it, and eventually enter every neighbourhood of
  it; `IsSolution.tendsto_P₀_of_A_eq_zero`: the `N`-axis is invariant and is attracted to `P₀`.
* `WantedExt.Biology.CancerGenomics.ConstantInfluxCompetitionWanted.equilibrium_regimes`:
  every state in the quadrant is attracted to $P_0$ in the first regime, and every state with
  $A>0$ is attracted to $P_2$ in the third. Once the two components of the velocity have
  opposite weak signs, they keep them, giving convergence even on the boundary of the quadrant.
  In the bistable regime, distinct states ordered by increasing $N$ and decreasing $A$ cannot
  both approach the saddle. Thus $N+A$ parametrizes the curve separating the two sink basins.

## Conventions

States are vectors `x : Fin 2 → ℝ` with `x 0 = N` and `x 1 = A`, normed by the maximum norm. A
solution is a curve with two-sided derivative given by the field at every time `t ≥ 0`. The roots
`A₁, A₂` and the threshold `β₁Δth` use `Real.sqrt`, which is `0` at negative arguments: `A₁, A₂`
are the roots only when the discriminant is nonnegative, and `β₁Δth` is the source's threshold
when `β₃ > β₃th`.

## References

* [A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights from
  a toy model* (§§2–3, equations (1)–(6) and Theorem 1)][fassoni2016resilience]. The model,
  thresholds and three regimes are from this paper. The parametrization by $N+A$ is derived here.
-/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Topology

namespace Domains.Biology.CancerGenomics.ConstantInfluxCompetition

open MathlibExt.Biology.Dynamics.PlanarStability

/-- **Parameters of the constant-influx normal–tumour competition model.** The constant
production `rN > 0` and mortality `μN > 0` of normal cells, the logistic growth rate `rA > 0`
and carrying capacity `KA > 0` of tumour cells, their natural and apoptotic mortalities
`μA, εA ≥ 0`, the damage `β₁ > 0` of tumour cells to normal tissue and the tissue response
`β₃ > 0` against tumour cells, with positive net tumour growth rate `rA - (μA + εA) > 0`.

Source: A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights
from a toy model*, arXiv:1604.08921 (2016), Section 2, system (1), and Section 3.1, (3). -/
structure Params where
  /-- Constant production rate of normal cells. -/
  rN : ℝ
  /-- Mortality rate of normal cells. -/
  μN : ℝ
  /-- Logistic growth rate of tumour cells. -/
  rA : ℝ
  /-- Carrying capacity of tumour cells. -/
  KA : ℝ
  /-- Natural mortality rate of tumour cells. -/
  μA : ℝ
  /-- Apoptotic mortality rate of tumour cells. -/
  εA : ℝ
  /-- Damage of tumour cells to normal tissue. -/
  β₁ : ℝ
  /-- Response of the tissue against tumour cells. -/
  β₃ : ℝ
  /-- Normal cells are produced at a positive rate. -/
  rN_pos : 0 < rN
  /-- Normal cells have positive mortality. -/
  μN_pos : 0 < μN
  /-- Tumour cells have a positive logistic growth rate. -/
  rA_pos : 0 < rA
  /-- Tumour cells have a positive carrying capacity. -/
  KA_pos : 0 < KA
  /-- The natural tumour mortality is nonnegative. -/
  μA_nonneg : 0 ≤ μA
  /-- The apoptotic tumour mortality is nonnegative. -/
  εA_nonneg : 0 ≤ εA
  /-- Tumour cells damage the normal tissue. -/
  β₁_pos : 0 < β₁
  /-- The tissue responds against tumour cells. -/
  β₃_pos : 0 < β₃
  /-- The net tumour growth rate `l_A = r_A - (μ_A + ε_A)` is positive. -/
  lA_pos : 0 < rA - (μA + εA)

namespace Params

variable (p : Params)

/-- **Net tumour growth rate.** `l_A = r_A - (μ_A + ε_A)`, positive by assumption.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (3). -/
def lA : ℝ := p.rA - (p.μA + p.εA)

/-- **Normal-cell rate.** `dN/dt = r_N - μ_N N - β₁ N A` at `(N, A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 2, (1a). -/
def fieldN (N A : ℝ) : ℝ := p.rN - p.μN * N - p.β₁ * N * A

/-- **Tumour-cell rate.** `dA/dt = r_A A (1 - A / K_A) - β₃ N A - (μ_A + ε_A) A` at `(N, A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 2, (1b). -/
def fieldA (N A : ℝ) : ℝ := p.rA * A * (1 - A / p.KA) - p.β₃ * N * A - (p.μA + p.εA) * A

/-- **The vector field.** At a state `x` with `N = x 0` and `A = x 1`, the field
`(r_N - μ_N N - β₁ N A, r_A A (1 - A / K_A) - β₃ N A - (μ_A + ε_A) A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 2, system (1). -/
def field (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![p.fieldN (x 0) (x 1), p.fieldA (x 0) (x 1)]

@[simp] theorem field_apply_zero (x : Fin 2 → ℝ) : p.field x 0 = p.fieldN (x 0) (x 1) := rfl

@[simp] theorem field_apply_one (x : Fin 2 → ℝ) : p.field x 1 = p.fieldA (x 0) (x 1) := rfl

/-- **Forward solutions.** `x` solves the model on `[0, ∞)`: at every `t ≥ 0` it has two-sided
derivative `field (x t)`, with `x t 0 = N(t)` and `x t 1 = A(t)`. -/
def IsSolution (x : ℝ → Fin 2 → ℝ) : Prop := ∀ t, 0 ≤ t → HasDerivAt x (p.field (x t)) t

/-- **Aggressiveness threshold.** `β₁th = μ_N r_A / (l_A K_A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (3). -/
def β₁th : ℝ := p.μN * p.rA / (p.lA * p.KA)

/-- **Tissue-response threshold.** `β₃th = (μ_N / r_N) l_A`, that is `l_A / N₀` with
`N₀ = r_N / μ_N`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (3). -/
def β₃th : ℝ := p.μN / p.rN * p.lA

/-- **The auxiliary quantity `η`.** `η = r_A r_N (β₃ - β₃th) / (K_A l_A²)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, after (4). -/
def η : ℝ := p.rA * p.rN * (p.β₃ - p.β₃th) / (p.KA * p.lA ^ 2)

/-- **Saddle-node threshold.** `β₁Δth = β₁th + 2 η + 2 √(η (β₁th + η))`, the source's threshold
for `β₃ > β₃th` (`Real.sqrt` is `0` at negative arguments).

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (4). -/
def β₁Δth : ℝ := p.β₁th + 2 * p.η + 2 * √(p.η * (p.β₁th + p.η))

/-- **Leading coefficient** `a = β₁ r_A / K_A` of the equilibrium quadratic.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (2). -/
def a : ℝ := p.β₁ * p.rA / p.KA

/-- **Linear coefficient** `b = l_A (β₁th - β₁)` of the equilibrium quadratic.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (2). -/
def b : ℝ := p.lA * (p.β₁th - p.β₁)

/-- **Constant coefficient** `c = r_N (β₃ - β₃th)` of the equilibrium quadratic.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (2). -/
def c : ℝ := p.rN * (p.β₃ - p.β₃th)

/-- **Discriminant** `b² - 4 a c` of the equilibrium quadratic.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1. -/
def disc : ℝ := p.b ^ 2 - 4 * p.a * p.c

/-- **Smaller root** `A₁ = (-b - √(b² - 4 a c)) / (2 a)` of `a A² + b A + c = 0` (a root when the
discriminant is nonnegative).

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (2), and Section 3.2. -/
def A₁ : ℝ := (-p.b - √p.disc) / (2 * p.a)

/-- **Larger root** `A₂ = (-b + √(b² - 4 a c)) / (2 a)` of `a A² + b A + c = 0` (a root when the
discriminant is nonnegative).

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (2), and Section 3.2. -/
def A₂ : ℝ := (-p.b + √p.disc) / (2 * p.a)

/-- **Normal cells at a tumour equilibrium.** `r_N / (μ_N + β₁ A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1. -/
def tumourN (A : ℝ) : ℝ := p.rN / (p.μN + p.β₁ * A)

/-- **Cancer-free equilibrium** `P₀ = (r_N / μ_N, 0)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1. -/
def P₀ : Fin 2 → ℝ := ![p.rN / p.μN, 0]

/-- **First tumour equilibrium** `P₁ = (r_N / (μ_N + β₁ A₁), A₁)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1. -/
def P₁ : Fin 2 → ℝ := ![p.tumourN p.A₁, p.A₁]

/-- **Second tumour equilibrium** `P₂ = (r_N / (μ_N + β₁ A₂), A₂)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1. -/
def P₂ : Fin 2 → ℝ := ![p.tumourN p.A₂, p.A₂]

/-- **Jacobian matrix** of the field at `x = (N, A)`:
`[[-(μ_N + β₁ A), -β₁ N], [-β₃ A, l_A - 2 (r_A / K_A) A - β₃ N]]`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
def jacobian (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(p.μN + p.β₁ * x 1), -(p.β₁ * x 0); -(p.β₃ * x 1),
    p.lA - 2 * (p.rA / p.KA) * x 1 - p.β₃ * x 0]

/-- **Comparison box** corner `(r_N / μ_N, l_A K_A / r_A)` of the box
`B = [0, r_N / μ_N] × [0, l_A K_A / r_A]`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3, (6). -/
def boxUpper : Fin 2 → ℝ := ![p.rN / p.μN, p.lA * p.KA / p.rA]

/-- **Dulac-scaled normal-cell rate** `(dN/dt) / (N A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
def dulacN (N A : ℝ) : ℝ := p.fieldN N A / (N * A)

/-- **Dulac-scaled tumour-cell rate** `(dA/dt) / (N A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
def dulacA (N A : ℝ) : ℝ := p.fieldA N A / (N * A)

/-- **Divergence of the Dulac-scaled field** `-(r_A N A + K_A r_N) / (K_A A N²)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
def dulacDivergence (N A : ℝ) : ℝ := -(p.rA * N * A + p.KA * p.rN) / (p.KA * A * N ^ 2)

/-- **Lyapunov stability.** For every `ε > 0` there is `δ > 0` such that every forward solution
starting within `δ` of `P` stays within `ε` of `P` at all times `t ≥ 0`. -/
def IsLyapunovStable (P : Fin 2 → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, p.IsSolution x → ‖x 0 - P‖ < δ → ∀ t, 0 ≤ t → ‖x t - P‖ < ε

/-- **Local asymptotic stability.** `P` is Lyapunov stable and attracts every forward solution
starting within some `δ > 0` of it. -/
def IsLocallyAsymptoticallyStable (P : Fin 2 → ℝ) : Prop :=
  p.IsLyapunovStable P ∧ ∃ δ > 0, ∀ x, p.IsSolution x → ‖x 0 - P‖ < δ → Tendsto x atTop (𝓝 P)

/-- **Basin of attraction** of `P`: the initial states from which every forward solution
converges to `P`. A state from which no forward solution exists (some states with `A < 0` blow up
in finite time) belongs to every basin; from nonnegative states forward solutions exist
(`exists_isSolution`), so statements about basins intersect them with the nonnegative
quadrant. -/
def basin (P : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x₀ | ∀ x, p.IsSolution x → x 0 = x₀ → Tendsto x atTop (𝓝 P)}

/-- **Global asymptotic stability on a set** `S` of initial states: `P` is locally
asymptotically stable and `S` lies in its basin. -/
def IsGloballyAsymptoticallyStableOn (S : Set (Fin 2 → ℝ)) (P : Fin 2 → ℝ) : Prop :=
  p.IsLocallyAsymptoticallyStable P ∧ S ⊆ p.basin P

/-! ### Elementary facts -/

theorem lA_pos' : 0 < p.lA := p.lA_pos

private theorem vec_eq_iff {x : Fin 2 → ℝ} {u v : ℝ} : x = ![u, v] ↔ x 0 = u ∧ x 1 = v := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]

theorem field_eq_zero_iff_components {x : Fin 2 → ℝ} :
    p.field x = 0 ↔ p.fieldN (x 0) (x 1) = 0 ∧ p.fieldA (x 0) (x 1) = 0 := by
  simp [funext_iff, Fin.forall_fin_two]

/-- **Factored tumour rate.** `dA/dt = A (l_A - (r_A / K_A) A - β₃ N)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2, (5). -/
theorem fieldA_eq (N A : ℝ) : p.fieldA N A = A * (p.lA - p.rA / p.KA * A - p.β₃ * N) := by
  have := p.KA_pos.ne'
  simp only [fieldA, lA]
  field_simp
  ring

theorem den_pos {A : ℝ} (hA : 0 ≤ A) : 0 < p.μN + p.β₁ * A := by
  have := p.μN_pos; have := p.β₁_pos; positivity

theorem tumourN_pos {A : ℝ} (hA : 0 ≤ A) : 0 < p.tumourN A :=
  div_pos p.rN_pos (p.den_pos hA)

theorem fieldN_eq_zero_iff {N A : ℝ} (hA : 0 ≤ A) : p.fieldN N A = 0 ↔ N = p.tumourN A := by
  rw [tumourN, eq_div_iff (p.den_pos hA).ne', fieldN]
  constructor <;> intro h <;> linear_combination -h

theorem a_pos : 0 < p.a := by
  have := p.β₁_pos; have := p.rA_pos; have := p.KA_pos; unfold a; positivity

theorem β₁th_pos : 0 < p.β₁th := by
  have := p.μN_pos; have := p.rA_pos; have := p.KA_pos; have := p.lA_pos'; unfold β₁th; positivity

theorem c_pos_iff : 0 < p.c ↔ p.β₃th < p.β₃ := by
  rw [c]; constructor
  · intro h; by_contra h'; push Not at h'; nlinarith [p.rN_pos]
  · intro h; exact mul_pos p.rN_pos (by linarith)

theorem c_neg_iff : p.c < 0 ↔ p.β₃ < p.β₃th := by
  rw [c]; constructor
  · intro h; by_contra h'; push Not at h'; nlinarith [p.rN_pos]
  · intro h; exact mul_neg_of_pos_of_neg p.rN_pos (by linarith)

/-- **The equilibrium quadratic.**
`a A² + b A + c = -((l_A - (r_A / K_A) A) (μ_N + β₁ A) - β₃ r_N)`:
substituting `N = r_N / (μ_N + β₁ A)` into `l_A - (r_A / K_A) A - β₃ N = 0` and clearing the
denominator gives `a A² + b A + c = 0`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (2) and (3). -/
theorem quad_eq (A : ℝ) : p.a * A ^ 2 + p.b * A + p.c =
    -((p.lA - p.rA / p.KA * A) * (p.μN + p.β₁ * A) - p.β₃ * p.rN) := by
  have := p.lA_pos'.ne'; have := p.rN_pos.ne'; have := p.KA_pos.ne'
  simp only [a, b, c, β₁th, β₃th]
  field_simp
  ring

/-- **No extinction of normal cells.** No equilibrium has `N = 0`: there `dN/dt = r_N > 0`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 2. -/
theorem N_ne_zero_of_field_eq_zero {x : Fin 2 → ℝ} (h : p.field x = 0) : x 0 ≠ 0 := by
  intro h0
  have h1 := ((p.field_eq_zero_iff_components).1 h).1
  rw [fieldN, h0] at h1
  linarith [p.rN_pos]

/-- **Equilibria with nonnegative tumour size.** For `A = x 1 ≥ 0`, `x` is an equilibrium iff
`x = P₀`, or `A > 0`, `a A² + b A + c = 0` and `N = x 0 = r_N / (μ_N + β₁ A)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1. -/
theorem field_eq_zero_iff {x : Fin 2 → ℝ} (hA : 0 ≤ x 1) :
    p.field x = 0 ↔ x = p.P₀ ∨
      (0 < x 1 ∧ p.a * x 1 ^ 2 + p.b * x 1 + p.c = 0 ∧ x 0 = p.tumourN (x 1)) := by
  have hd := p.den_pos hA
  rw [field_eq_zero_iff_components, fieldN_eq_zero_iff p hA, fieldA_eq, P₀, vec_eq_iff]
  have hND : ∀ {N : ℝ}, N = p.tumourN (x 1) → N * (p.μN + p.β₁ * x 1) = p.rN := by
    intro N hN; rw [hN, tumourN, div_mul_cancel₀ _ hd.ne']
  constructor
  · rintro ⟨hN, hAeq⟩
    rcases hA.eq_or_lt with h0 | hpos
    · left; refine ⟨?_, h0.symm⟩; rw [hN, ← h0]; simp [tumourN]
    · right
      have h1 := (mul_eq_zero.1 hAeq).resolve_left hpos.ne'
      refine ⟨hpos, ?_, hN⟩
      rw [quad_eq]
      linear_combination (-(p.μN + p.β₁ * x 1)) * h1 - p.β₃ * hND hN
  · rintro (⟨hN, h0⟩ | ⟨hpos, hq, hN⟩)
    · refine ⟨?_, by rw [h0]; ring⟩
      rw [hN, h0]; simp [tumourN]
    · refine ⟨hN, ?_⟩
      rw [quad_eq] at hq
      have hm : (p.lA - p.rA / p.KA * x 1 - p.β₃ * x 0) * (p.μN + p.β₁ * x 1) = 0 := by
        linear_combination -hq - p.β₃ * hND hN
      rw [(mul_eq_zero.1 hm).resolve_right hd.ne', mul_zero]

theorem field_P₀ : p.field p.P₀ = 0 := by
  rw [p.field_eq_zero_iff (by simp [P₀])]; exact Or.inl rfl

/-- **Positivity of normal cells at equilibrium.** An equilibrium with `A ≥ 0` has `N > 0`. -/
theorem N_pos_of_field_eq_zero {x : Fin 2 → ℝ} (h : p.field x = 0) (hA : 0 ≤ x 1) : 0 < x 0 := by
  rcases (p.field_eq_zero_iff hA).1 h with rfl | ⟨-, -, hN⟩
  · simpa [P₀] using div_pos p.rN_pos p.μN_pos
  · rw [hN]; exact p.tumourN_pos hA

/-! ### The discriminant and the roots -/

/-- **Factorization of the quadratic.** For a nonnegative discriminant,
`a y² + b y + c = a (y - A₁) (y - A₂)`. -/
theorem quad_eq_mul (hd : 0 ≤ p.disc) (y : ℝ) :
    p.a * y ^ 2 + p.b * y + p.c = p.a * ((y - p.A₁) * (y - p.A₂)) := by
  have ha := p.a_pos.ne'
  have hs : √p.disc ^ 2 = p.b ^ 2 - 4 * p.a * p.c := Real.sq_sqrt hd
  have hsum : p.A₁ + p.A₂ = -p.b / p.a := by simp only [A₁, A₂]; field_simp; ring
  have hprod : p.A₁ * p.A₂ = p.c / p.a := by
    simp only [A₁, A₂]
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) ha]
    linear_combination (-p.a) * hs
  have : p.a * ((y - p.A₁) * (y - p.A₂)) = p.a * y ^ 2 - p.a * (p.A₁ + p.A₂) * y +
      p.a * (p.A₁ * p.A₂) := by ring
  rw [this, hsum, hprod]; field_simp; ring

theorem quad_eq_zero_iff (hd : 0 ≤ p.disc) (y : ℝ) :
    p.a * y ^ 2 + p.b * y + p.c = 0 ↔ y = p.A₁ ∨ y = p.A₂ := by
  rw [p.quad_eq_mul hd, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [p.a_pos.ne']

theorem two_a_A₁_add_b : 2 * p.a * p.A₁ + p.b = -√p.disc := by
  have := p.a_pos.ne'; simp only [A₁]; field_simp; ring

theorem two_a_A₂_add_b : 2 * p.a * p.A₂ + p.b = √p.disc := by
  have := p.a_pos.ne'; simp only [A₂]; field_simp; ring

/-- **The discriminant through the thresholds.** `b² - 4 a c = l_A² ((β₁ - β₁th)² - 4 η β₁)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (4). -/
theorem disc_eq : p.disc = p.lA ^ 2 * ((p.β₁ - p.β₁th) ^ 2 - 4 * p.η * p.β₁) := by
  have := p.lA_pos'.ne'; have := p.KA_pos.ne'
  simp only [disc, a, b, c, η]
  field_simp
  ring

theorem η_pos (h : p.β₃th < p.β₃) : 0 < p.η := by
  have := p.rA_pos; have := p.rN_pos; have := p.KA_pos; have := p.lA_pos'
  have : 0 < p.β₃ - p.β₃th := by linarith
  unfold η; positivity

private theorem thr_factor (hη : 0 ≤ p.η) (x : ℝ) :
    (x - p.β₁th) ^ 2 - 4 * p.η * x =
      (x - (p.β₁th + 2 * p.η - 2 * √(p.η * (p.β₁th + p.η)))) * (x - p.β₁Δth) := by
  have hs : √(p.η * (p.β₁th + p.η)) ^ 2 = p.η * (p.β₁th + p.η) :=
    Real.sq_sqrt (mul_nonneg hη (by linarith [p.β₁th_pos]))
  simp only [β₁Δth]
  linear_combination 4 * hs

private theorem lower_root_le (hη : 0 ≤ p.η) :
    p.β₁th + 2 * p.η - 2 * √(p.η * (p.β₁th + p.η)) ≤ p.β₁th := by
  have ht := p.β₁th_pos
  have hs : √(p.η * (p.β₁th + p.η)) ^ 2 = p.η * (p.β₁th + p.η) :=
    Real.sq_sqrt (mul_nonneg hη (by linarith))
  have hs0 := Real.sqrt_nonneg (p.η * (p.β₁th + p.η))
  nlinarith [mul_nonneg hη ht.le]

/-- **The saddle-node threshold exceeds `β₁th`** when `β₃ > β₃th`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (4). -/
theorem β₁th_lt_β₁Δth (h : p.β₃th < p.β₃) : p.β₁th < p.β₁Δth := by
  have := p.η_pos h
  have := Real.sqrt_nonneg (p.η * (p.β₁th + p.η))
  unfold β₁Δth; linarith

/-- **Characterization of `β₁Δth`.** For `β₃ > β₃th` and `β₁ > β₁th`, the discriminant vanishes
iff `β₁ = β₁Δth`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (4). -/
theorem disc_eq_zero_iff (h₃ : p.β₃th < p.β₃) (h₁ : p.β₁th < p.β₁) :
    p.disc = 0 ↔ p.β₁ = p.β₁Δth := by
  have hη := (p.η_pos h₃).le
  have hl := pow_pos p.lA_pos' 2
  rw [disc_eq, thr_factor p hη, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have := p.lower_root_le hη
  constructor
  · rintro (h | h | h)
    · exact absurd h hl.ne'
    · linarith
    · exact h
  · exact fun h => Or.inr (Or.inr h)

/-- **Negative discriminant in the cure regime.** If `β₃ > β₃th` and `β₁th < β₁ < β₁Δth`, then
`b² - 4 a c < 0`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (4). -/
theorem disc_neg (h₃ : p.β₃th < p.β₃) (h₁ : p.β₁th < p.β₁) (h₂ : p.β₁ < p.β₁Δth) :
    p.disc < 0 := by
  have hη := (p.η_pos h₃).le
  rw [disc_eq, thr_factor p hη]
  have := p.lower_root_le hη
  exact mul_neg_of_pos_of_neg (pow_pos p.lA_pos' 2)
    (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- **Positive discriminant in the bistable regime.** If `β₃ > β₃th` and `β₁ > β₁Δth`, then
`b² - 4 a c > 0`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, (4). -/
theorem disc_pos_of_β₁Δth_lt (h₃ : p.β₃th < p.β₃) (h₂ : p.β₁Δth < p.β₁) : 0 < p.disc := by
  have hη := (p.η_pos h₃).le
  rw [disc_eq, thr_factor p hη]
  have := p.lower_root_le hη
  have := p.β₁th_lt_β₁Δth h₃
  exact mul_pos (pow_pos p.lA_pos' 2) (mul_pos (by linarith) (by linarith))

/-- **Positive discriminant in the cancer regime.** If `β₃ < β₃th`, then `b² - 4 a c > 0`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1. -/
theorem disc_pos_of_β₃_lt (h₃ : p.β₃ < p.β₃th) : 0 < p.disc := by
  have := (p.c_neg_iff).2 h₃; have := p.a_pos
  unfold disc; nlinarith [sq_nonneg p.b]

/-! ### The three regimes -/

/-- **Regime 1 (cure): `P₀` is the only equilibrium with `A ≥ 0`.** If `β₃ > β₃th` and
`β₁ < β₁Δth`, then `x` with `x 1 ≥ 0` is an equilibrium iff `x = P₀`; `P₀` is nonnegative.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, case I. -/
theorem equilibria_regime_one (h₃ : p.β₃th < p.β₃) (h₁ : p.β₁ < p.β₁Δth) :
    0 ≤ p.P₀ ∧ ∀ x : Fin 2 → ℝ, 0 ≤ x 1 → (p.field x = 0 ↔ x = p.P₀) := by
  refine ⟨fun i => by fin_cases i <;> simp [P₀, (div_pos p.rN_pos p.μN_pos).le], fun x hA => ?_⟩
  rw [p.field_eq_zero_iff hA]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨hpos, hq, -⟩
  have hc := (p.c_pos_iff).2 h₃
  have ha := p.a_pos
  rcases le_or_gt p.β₁ p.β₁th with hle | hlt
  · have hb : 0 ≤ p.b := mul_nonneg p.lA_pos'.le (by linarith)
    nlinarith [mul_nonneg hb hpos.le, sq_nonneg (x 1)]
  · have hd := p.disc_neg h₃ hlt h₁
    have : 4 * p.a * (p.a * x 1 ^ 2 + p.b * x 1 + p.c) = (2 * p.a * x 1 + p.b) ^ 2 - p.disc := by
      unfold disc; ring
    rw [hq, mul_zero] at this
    nlinarith [sq_nonneg (2 * p.a * x 1 + p.b)]

/-- **Regime 2 (bistability): three nonnegative equilibria.** If `β₃ > β₃th` and `β₁ > β₁Δth`,
then `0 < A₁ < A₂`, the equilibria with `A ≥ 0` are exactly `P₀`, `P₁` and `P₂`, these are pairwise
distinct, and `P₁`, `P₂` have positive coordinates.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, case II. -/
theorem equilibria_regime_two (h₃ : p.β₃th < p.β₃) (h₁ : p.β₁Δth < p.β₁) :
    0 < p.A₁ ∧ p.A₁ < p.A₂ ∧ 0 < p.disc ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ x 1 → (p.field x = 0 ↔ x = p.P₀ ∨ x = p.P₁ ∨ x = p.P₂)) ∧
      p.P₀ ≠ p.P₁ ∧ p.P₀ ≠ p.P₂ ∧ p.P₁ ≠ p.P₂ ∧
      0 < p.P₁ 0 ∧ 0 < p.P₁ 1 ∧ 0 < p.P₂ 0 ∧ 0 < p.P₂ 1 := by
  have hd := p.disc_pos_of_β₁Δth_lt h₃ h₁
  have hc := (p.c_pos_iff).2 h₃
  have ha := p.a_pos
  have hb : p.b < 0 := mul_neg_of_pos_of_neg p.lA_pos' (by linarith [p.β₁th_lt_β₁Δth h₃])
  have hs := Real.sqrt_pos.2 hd
  have hs2 : √p.disc ^ 2 = p.b ^ 2 - 4 * p.a * p.c := Real.sq_sqrt hd.le
  have hsb : √p.disc < -p.b := by nlinarith
  have hA₁ : 0 < p.A₁ := div_pos (by linarith) (by positivity)
  have hA₁₂ : p.A₁ < p.A₂ := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hA₂ : 0 < p.A₂ := hA₁.trans hA₁₂
  have hP₁ : p.P₁ 1 = p.A₁ := by simp [P₁]
  have hP₂ : p.P₂ 1 = p.A₂ := by simp [P₂]
  refine ⟨hA₁, hA₁₂, hd, fun x hA => ?_, ?_, ?_, ?_, ?_, by rw [hP₁]; exact hA₁, ?_,
    by rw [hP₂]; exact hA₂⟩
  · rw [p.field_eq_zero_iff hA, p.quad_eq_zero_iff hd.le, P₁, P₂, vec_eq_iff, vec_eq_iff]
    constructor
    · rintro (h | ⟨-, h | h, hN⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨by rw [hN, h], h⟩)
      · exact Or.inr (Or.inr ⟨by rw [hN, h], h⟩)
    · rintro (h | ⟨hN, h⟩ | ⟨hN, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by rw [h]; exact hA₁, Or.inl h, by rw [hN, h]⟩
      · exact Or.inr ⟨by rw [h]; exact hA₂, Or.inr h, by rw [hN, h]⟩
  · intro h; have := congrFun h 1; simp [P₀, P₁] at this; linarith
  · intro h; have := congrFun h 1; simp [P₀, P₂] at this; linarith
  · intro h; have := congrFun h 1; simp [P₁, P₂] at this; linarith
  · simpa [P₁] using p.tumourN_pos hA₁.le
  · simpa [P₂] using p.tumourN_pos hA₂.le

/-- **Regime 3 (cancer): `P₀` and a unique positive tumour equilibrium.** If `β₃ < β₃th`, then
`A₁ < 0 < A₂`, the equilibria with `A ≥ 0` are exactly `P₀` and `P₂`, and `P₂ ≠ P₀` has positive
coordinates.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.1, case III. -/
theorem equilibria_regime_three (h₃ : p.β₃ < p.β₃th) :
    p.A₁ < 0 ∧ 0 < p.A₂ ∧ 0 < p.disc ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ x 1 → (p.field x = 0 ↔ x = p.P₀ ∨ x = p.P₂)) ∧
      p.P₀ ≠ p.P₂ ∧ 0 < p.P₂ 0 ∧ 0 < p.P₂ 1 := by
  have hd := p.disc_pos_of_β₃_lt h₃
  have hc := (p.c_neg_iff).2 h₃
  have ha := p.a_pos
  have hs0 := Real.sqrt_nonneg p.disc
  have hs2 : √p.disc ^ 2 = p.b ^ 2 - 4 * p.a * p.c := Real.sq_sqrt hd.le
  have hsb : |p.b| < √p.disc := by
    rw [← abs_of_nonneg hs0]; apply sq_lt_sq.1; rw [hs2]; nlinarith
  have hA₁ : p.A₁ < 0 :=
    div_neg_of_neg_of_pos (by linarith [neg_le_abs p.b]) (by positivity)
  have hA₂ : 0 < p.A₂ := div_pos (by linarith [le_abs_self p.b]) (by positivity)
  refine ⟨hA₁, hA₂, hd, fun x hA => ?_, ?_, by simpa [P₂] using p.tumourN_pos hA₂.le,
    by simpa [P₂] using hA₂⟩
  · rw [p.field_eq_zero_iff hA, p.quad_eq_zero_iff hd.le, P₂, vec_eq_iff]
    constructor
    · rintro (h | ⟨hpos, h | h, hN⟩)
      · exact Or.inl h
      · linarith
      · exact Or.inr ⟨by rw [hN, h], h⟩
    · rintro (h | ⟨hN, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by rw [h]; exact hA₂, Or.inr h, by rw [hN, h]⟩
  · intro h; have := congrFun h 1; simp [P₀, P₂] at this; linarith

/-! ### Linearization -/

/-- **The Jacobian is the derivative of the field** at every state.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
theorem hasFDerivAt_field (x : Fin 2 → ℝ) :
    HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' (p.jacobian x))) x := by
  have hN := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have hA := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun y => p.field y 0) _ x
    simp only [field_apply_zero, fieldN]
    convert ((hasFDerivAt_const p.rN x).sub (hN.const_mul p.μN)).sub
      ((hN.const_mul p.β₁).mul hA) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun y => p.field y 1) _ x
    simp only [field_apply_one, fieldA_eq]
    convert hA.mul (((hasFDerivAt_const p.lA x).sub (hA.const_mul (p.rA / p.KA))).sub
      (hN.const_mul p.β₃)) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

/-- **Linearization at `P₀`.** The Jacobian at `P₀` has trace `-μ_N + (r_N / μ_N) (β₃th - β₃)`,
determinant `r_N (β₃ - β₃th)` and eigenvalues exactly `-μ_N` and `(r_N / μ_N) (β₃th - β₃)`. If
`β₃ > β₃th` it is Hurwitz (both eigenvalues negative); if `β₃ < β₃th`, `P₀` is a saddle
(determinant negative).

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
theorem jacobian_P₀ :
    (p.jacobian p.P₀).trace = -p.μN + p.rN / p.μN * (p.β₃th - p.β₃) ∧
      (p.jacobian p.P₀).det = p.rN * (p.β₃ - p.β₃th) ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((p.jacobian p.P₀).map (algebraMap ℝ ℂ)) ↔
        z = ↑(-p.μN) ∨ z = ↑(p.rN / p.μN * (p.β₃th - p.β₃))) ∧
      (p.β₃th < p.β₃ → (p.jacobian p.P₀).trace < 0 ∧ 0 < (p.jacobian p.P₀).det ∧
        (p.jacobian p.P₀).IsHurwitz) ∧
      (p.β₃ < p.β₃th → (p.jacobian p.P₀).det < 0 ∧
        linearType (p.jacobian p.P₀).trace (p.jacobian p.P₀).det = .saddle) := by
  have hμ := p.μN_pos.ne'; have hr := p.rN_pos.ne'
  have htr : (p.jacobian p.P₀).trace = -p.μN + p.rN / p.μN * (p.β₃th - p.β₃) := by
    simp [jacobian, P₀, Matrix.trace_fin_two, β₃th]; field_simp
  have hdet : (p.jacobian p.P₀).det = p.rN * (p.β₃ - p.β₃th) := by
    simp [jacobian, P₀, Matrix.det_fin_two, β₃th]; field_simp; ring
  refine ⟨htr, hdet, fun z => ?_, fun h => ?_, fun h => ?_⟩
  · rw [mem_spectrum_iff_isCharRoot, IsCharRoot, htr, hdet]
    have hfactor : z ^ 2 - (↑(-p.μN + p.rN / p.μN * (p.β₃th - p.β₃)) : ℂ) * z +
        ↑(p.rN * (p.β₃ - p.β₃th)) = (z - ↑(-p.μN)) * (z - ↑(p.rN / p.μN * (p.β₃th - p.β₃))) := by
      have hμc : (p.μN : ℂ) ≠ 0 := by exact_mod_cast hμ
      push_cast; field_simp; ring
    rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · have hτ : (p.jacobian p.P₀).trace < 0 := by
      rw [htr]; have := div_pos p.rN_pos p.μN_pos; nlinarith [p.μN_pos]
    have hΔ : 0 < (p.jacobian p.P₀).det := by rw [hdet]; exact mul_pos p.rN_pos (by linarith)
    exact ⟨hτ, hΔ, (isHurwitz_iff_trace_neg_and_det_pos _).2 ⟨hτ, hΔ⟩⟩
  · have hΔ : (p.jacobian p.P₀).det < 0 := by
      rw [hdet]; exact mul_neg_of_pos_of_neg p.rN_pos (by linarith)
    exact ⟨hΔ, linearType_eq_saddle_iff.2 hΔ⟩

/-- **Linearization at a tumour equilibrium.** At an equilibrium `x` with `A = x 1 > 0`, the
Jacobian has negative trace `-(μ_N + β₁ A) - (r_A / K_A) A` and determinant `A (2 a A + b)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
theorem jacobian_of_tumour_equilibrium {x : Fin 2 → ℝ} (h : p.field x = 0) (hA : 0 < x 1) :
    (p.jacobian x).trace = -(p.μN + p.β₁ * x 1) - p.rA / p.KA * x 1 ∧
      (p.jacobian x).trace < 0 ∧
      (p.jacobian x).det = x 1 * (2 * p.a * x 1 + p.b) := by
  have hc := (p.field_eq_zero_iff_components).1 h
  have hrel : p.lA - p.rA / p.KA * x 1 - p.β₃ * x 0 = 0 :=
    (mul_eq_zero.1 ((p.fieldA_eq _ _).symm.trans hc.2)).resolve_left hA.ne'
  have hK := p.KA_pos
  have htr : (p.jacobian x).trace = -(p.μN + p.β₁ * x 1) - p.rA / p.KA * x 1 := by
    simp only [jacobian, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ]
    linear_combination hrel
  refine ⟨htr, ?_, ?_⟩
  · rw [htr]; have := p.den_pos hA.le; have : 0 < p.rA / p.KA * x 1 := by
      have := p.rA_pos; positivity
    linarith
  · have hb : p.b = p.μN * (p.rA / p.KA) - p.lA * p.β₁ := by
      have := p.lA_pos'.ne'; simp only [b, β₁th]; field_simp
    simp only [jacobian, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hb, a]
    linear_combination (-p.μN) * hrel

/-- **`P₁` is a saddle.** If the discriminant is positive and `A₁ > 0` (as in regime 2), `P₁` is an
equilibrium and the Jacobian there has determinant `-A₁ √(b² - 4 a c) < 0`: its eigenvalues are
real of opposite signs.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
theorem jacobian_P₁ (hd : 0 < p.disc) (hA : 0 < p.A₁) :
    p.field p.P₁ = 0 ∧ (p.jacobian p.P₁).det = -(p.A₁ * √p.disc) ∧
      (p.jacobian p.P₁).det < 0 ∧
      linearType (p.jacobian p.P₁).trace (p.jacobian p.P₁).det = .saddle := by
  have hP : p.field p.P₁ = 0 := by
    rw [p.field_eq_zero_iff (by simpa [P₁] using hA.le)]
    exact Or.inr ⟨by simpa [P₁] using hA,
      by simpa [P₁] using ((p.quad_eq_zero_iff hd.le p.A₁).2 (Or.inl rfl)), by simp [P₁]⟩
  have hdet : (p.jacobian p.P₁).det = -(p.A₁ * √p.disc) := by
    rw [(p.jacobian_of_tumour_equilibrium hP (by simpa [P₁] using hA)).2.2]
    have h1 : p.P₁ 1 = p.A₁ := by simp [P₁]
    rw [h1, two_a_A₁_add_b]; ring
  have hneg : (p.jacobian p.P₁).det < 0 := by
    rw [hdet]; have := Real.sqrt_pos.2 hd; nlinarith
  exact ⟨hP, hdet, hneg, linearType_eq_saddle_iff.2 hneg⟩

/-- **`P₂` is linearly stable.** If the discriminant is positive and `A₂ > 0` (as in regimes 2 and
3), `P₂` is an equilibrium, the Jacobian there has negative trace and determinant
`A₂ √(b² - 4 a c) > 0`, and it is Hurwitz.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
theorem jacobian_P₂ (hd : 0 < p.disc) (hA : 0 < p.A₂) :
    p.field p.P₂ = 0 ∧ (p.jacobian p.P₂).trace < 0 ∧ (p.jacobian p.P₂).det = p.A₂ * √p.disc ∧
      0 < (p.jacobian p.P₂).det ∧ (p.jacobian p.P₂).IsHurwitz := by
  have hP : p.field p.P₂ = 0 := by
    rw [p.field_eq_zero_iff (by simpa [P₂] using hA.le)]
    exact Or.inr ⟨by simpa [P₂] using hA,
      by simpa [P₂] using ((p.quad_eq_zero_iff hd.le p.A₂).2 (Or.inr rfl)), by simp [P₂]⟩
  have hJ := p.jacobian_of_tumour_equilibrium hP (by simpa [P₂] using hA)
  have hdet : (p.jacobian p.P₂).det = p.A₂ * √p.disc := by
    have h1 : p.P₂ 1 = p.A₂ := by simp [P₂]
    rw [hJ.2.2, h1, two_a_A₂_add_b]
  have hpos : 0 < (p.jacobian p.P₂).det := by rw [hdet]; exact mul_pos hA (Real.sqrt_pos.2 hd)
  exact ⟨hP, hJ.2.1, hdet, hpos, (isHurwitz_iff_trace_neg_and_det_pos _).2 ⟨hJ.2.1, hpos⟩⟩

/-- **Local asymptotic stability from a Hurwitz linearization.** An equilibrium whose Jacobian is
Hurwitz is Lyapunov stable and attracts every forward solution starting close enough to it
(Lyapunov's indirect method). -/
theorem isLocallyAsymptoticallyStable_of_isHurwitz {P : Fin 2 → ℝ} (hP : p.field P = 0)
    (hJ : (p.jacobian P).IsHurwitz) : p.IsLocallyAsymptoticallyStable P := by
  obtain ⟨δ, C, α, hδ, hC, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hP
      (p.hasFDerivAt_field P) hJ
  refine ⟨fun ε hε => ⟨min δ (ε / (2 * C)), by positivity, fun x hx h0 t ht => ?_⟩,
    δ, hδ, fun x hx h0 => ?_⟩
  · have h1 := hdecay x hx (lt_of_lt_of_le h0 (min_le_left _ _)) t ht
    have h2 : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : ‖x 0 - P‖ < ε / (2 * C) := lt_of_lt_of_le h0 (min_le_right _ _)
    have h4 : C * ‖x 0 - P‖ < ε / 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)] at h3; nlinarith
    have h5 : C * Real.exp (-(α * t)) * ‖x 0 - P‖ ≤ C * ‖x 0 - P‖ := by
      have := norm_nonneg (x 0 - P)
      calc C * Real.exp (-(α * t)) * ‖x 0 - P‖ = C * ‖x 0 - P‖ * Real.exp (-(α * t)) := by ring
        _ ≤ C * ‖x 0 - P‖ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C * ‖x 0 - P‖ := mul_one _
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t => C * Real.exp (-(α * t)) * ‖x 0 - P‖) atTop (𝓝 0) := by
      have : Tendsto (fun t => Real.exp (-(α * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa using (this.const_mul C).mul_const ‖x 0 - P‖
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht using hdecay x hx h0 t ht

/-- **`P₀` is locally asymptotically stable** when `β₃ > β₃th`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
theorem isLocallyAsymptoticallyStable_P₀ (h : p.β₃th < p.β₃) :
    p.IsLocallyAsymptoticallyStable p.P₀ :=
  p.isLocallyAsymptoticallyStable_of_isHurwitz p.field_P₀ (p.jacobian_P₀.2.2.2.1 h).2.2

/-- **`P₂` is locally asymptotically stable** when the discriminant is positive and `A₂ > 0`, as
in regimes 2 and 3.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.2. -/
theorem isLocallyAsymptoticallyStable_P₂ (hd : 0 < p.disc) (hA : 0 < p.A₂) :
    p.IsLocallyAsymptoticallyStable p.P₂ :=
  p.isLocallyAsymptoticallyStable_of_isHurwitz (p.jacobian_P₂ hd hA).1
    (p.jacobian_P₂ hd hA).2.2.2.2

/-! ### The Dulac function `1 / (N A)` -/

theorem hasDerivAt_dulacN {N A : ℝ} (hN : N ≠ 0) (hA : A ≠ 0) :
    HasDerivAt (fun n => p.dulacN n A) (-(p.rN / (N ^ 2 * A))) N := by
  have hnum : HasDerivAt (fun n => p.fieldN n A) (-p.μN - p.β₁ * A) N :=
    ((((hasDerivAt_id' N).const_mul p.μN).const_sub p.rN).sub
      (((hasDerivAt_id' N).const_mul p.β₁).mul_const A)).congr_deriv (by ring)
  have hden : HasDerivAt (fun n => n * A) A N :=
    ((hasDerivAt_id' N).mul_const A).congr_deriv (one_mul A)
  refine (hnum.div hden (mul_ne_zero hN hA)).congr_deriv ?_
  simp only [fieldN]; field_simp; ring

theorem hasDerivAt_dulacA {N A : ℝ} (hN : N ≠ 0) (hA : A ≠ 0) :
    HasDerivAt (fun a => p.dulacA N a) (-(p.rA / (p.KA * N))) A := by
  have hK := p.KA_pos.ne'
  have hnum : HasDerivAt (fun a => p.fieldA N a)
      (p.rA * (1 - A / p.KA) - p.rA * A / p.KA - p.β₃ * N - (p.μA + p.εA)) A :=
    (((((hasDerivAt_id' A).const_mul p.rA).mul
      (((hasDerivAt_id' A).div_const p.KA).const_sub 1)).sub
      ((hasDerivAt_id' A).const_mul (p.β₃ * N))).sub
      ((hasDerivAt_id' A).const_mul (p.μA + p.εA))).congr_deriv (by ring)
  have hden : HasDerivAt (fun a => N * a) N A :=
    ((hasDerivAt_id' A).const_mul N).congr_deriv (mul_one N)
  refine (hnum.div hden (mul_ne_zero hN hA)).congr_deriv ?_
  simp only [fieldA]; field_simp; ring

/-- **Negative divergence of the Dulac-scaled field.** For `N, A ≠ 0`,
`∂/∂N ((dN/dt) / (N A)) + ∂/∂A ((dA/dt) / (N A)) = -(r_A N A + K_A r_N) / (K_A A N²)`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
theorem dulac_divergence {N A : ℝ} (hN : N ≠ 0) (hA : A ≠ 0) :
    deriv (fun n => p.dulacN n A) N + deriv (fun a => p.dulacA N a) A =
      p.dulacDivergence N A := by
  rw [(p.hasDerivAt_dulacN hN hA).deriv, (p.hasDerivAt_dulacA hN hA).deriv, dulacDivergence]
  have := p.KA_pos.ne'
  field_simp
  ring

/-- **Negative Dulac divergence on the positive quadrant.** For `N, A > 0` the divergence
`-(r_A N A + K_A r_N) / (K_A A N²)` of the Dulac-scaled field is negative.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
theorem dulacDivergence_neg {N A : ℝ} (hN : 0 < N) (hA : 0 < A) : p.dulacDivergence N A < 0 := by
  have := p.rA_pos; have := p.KA_pos; have := p.rN_pos
  unfold dulacDivergence
  have : 0 < p.rA * N * A + p.KA * p.rN := by positivity
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-! ### Comparison bounds, invariant boxes and solutions -/

/-- **Comparison bound for normal cells.** For `N, A ≥ 0`, `dN/dt ≤ r_N - μ_N N`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
theorem fieldN_le {N A : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) : p.fieldN N A ≤ p.rN - p.μN * N := by
  have := mul_nonneg (mul_nonneg p.β₁_pos.le hN) hA
  unfold fieldN; linarith

/-- **Comparison bound for tumour cells.** For `N, A ≥ 0`,
`dA/dt ≤ l_A A (1 - r_A A / (l_A K_A))`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
theorem fieldA_le {N A : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) :
    p.fieldA N A ≤ p.lA * A * (1 - p.rA * A / (p.lA * p.KA)) := by
  have := mul_nonneg (mul_nonneg p.β₃_pos.le hN) hA
  have hl := p.lA_pos'.ne'; have hK := p.KA_pos.ne'
  have heq : p.lA * A * (1 - p.rA * A / (p.lA * p.KA)) = p.lA * A - p.rA / p.KA * A ^ 2 := by
    field_simp
  rw [heq, fieldA_eq]; nlinarith

/-- **Equilibria lie in the comparison box.** An equilibrium with `A ≥ 0` lies in
`[0, r_N / μ_N] × [0, l_A K_A / r_A]`. -/
theorem mem_box_of_field_eq_zero {x : Fin 2 → ℝ} (h : p.field x = 0) (hA : 0 ≤ x 1) :
    x ∈ Icc 0 p.boxUpper := by
  have hN := p.N_pos_of_field_eq_zero h hA
  have hc := (p.field_eq_zero_iff_components).1 h
  have h1 := le_of_eq_of_le hc.1.symm (p.fieldN_le hN.le hA)
  have h2 := le_of_eq_of_le hc.2.symm (p.fieldA_le hN.le hA)
  have hμ := p.μN_pos; have hl := p.lA_pos'; have hr := p.rA_pos; have hK := p.KA_pos
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  · exact hN.le
  · exact hA
  · change x 0 ≤ p.rN / p.μN; rw [le_div_iff₀ hμ]; linarith
  · change x 1 ≤ p.lA * p.KA / p.rA
    rcases hA.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hr]
      have : 0 ≤ 1 - p.rA * x 1 / (p.lA * p.KA) := by
        by_contra hneg; push Not at hneg; nlinarith [mul_pos hl hpos]
      rw [sub_nonneg, div_le_one (by positivity)] at this; linarith

theorem contDiff_field : ContDiff ℝ 1 p.field := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 1 fun x : Fin 2 → ℝ => p.fieldN (x 0) (x 1)
    unfold fieldN; fun_prop
  · change ContDiff ℝ 1 fun x : Fin 2 → ℝ => p.fieldA (x 0) (x 1)
    unfold fieldA; fun_prop

theorem locallyLipschitz_field : LocallyLipschitz p.field :=
  p.contDiff_field.locallyLipschitz

private theorem inward {hi : Fin 2 → ℝ} (h0 : p.rN / p.μN ≤ hi 0)
    (h1 : hi 1 = 0 ∨ p.lA * p.KA / p.rA ≤ hi 1) :
    ∀ y ∈ Icc (0 : Fin 2 → ℝ) hi, ∀ i,
      (y i = (0 : Fin 2 → ℝ) i → 0 ≤ p.field y i) ∧ (y i = hi i → p.field y i ≤ 0) := by
  intro y hy
  have hy0 : 0 ≤ y 0 := hy.1 0
  have hy1 : 0 ≤ y 1 := hy.1 1
  have hμ := p.μN_pos; have hr := p.rA_pos; have hK := p.KA_pos
  rw [Fin.forall_fin_two]
  simp only [Pi.zero_apply, field_apply_zero, field_apply_one]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [fieldN, h]; simp only [mul_zero, zero_mul, sub_zero]; exact p.rN_pos.le
  · have := p.fieldN_le hy0 hy1
    rw [div_le_iff₀ hμ] at h0
    rw [← h] at h0
    linarith
  · rw [fieldA_eq, h, zero_mul]
  · rw [fieldA_eq]
    rcases h1 with h1 | h1
    · rw [h, h1, zero_mul]
    · apply mul_nonpos_of_nonneg_of_nonpos hy1
      have : p.lA ≤ p.rA / p.KA * y 1 := by
        rw [div_le_iff₀ hr, ← h] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hK]; nlinarith
      nlinarith [mul_nonneg p.β₃_pos.le hy0]

/-- **Trapping boxes.** A forward solution starting in a box `[0, hi]` with `hi 0 ≥ r_N / μ_N`
and either `hi 1 = 0` or `hi 1 ≥ l_A K_A / r_A` stays in it at all times `t ≥ 0`. -/
theorem IsSolution.mem_Icc {x : ℝ → Fin 2 → ℝ} (hx : p.IsSolution x) {hi : Fin 2 → ℝ}
    (h0 : p.rN / p.μN ≤ hi 0) (h1 : hi 1 = 0 ∨ p.lA * p.KA / p.rA ≤ hi 1)
    (hx0 : x 0 ∈ Icc 0 hi) {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 hi := by
  have hle : (0 : Fin 2 → ℝ) ≤ hi := hx0.1.trans hx0.2
  exact MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward hle p.locallyLipschitz_field
    (p.inward h0 h1) (a := 0) (b := t) (fun s hs => (hx s hs.1).hasDerivWithinAt) hx0
    ⟨ht, le_rfl⟩

/-- **Forward invariance of the comparison box.** A forward solution starting in
`B = [0, r_N / μ_N] × [0, l_A K_A / r_A]` stays in `B` at all times `t ≥ 0`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3, (6). -/
theorem IsSolution.mem_box {x : ℝ → Fin 2 → ℝ} (hx : p.IsSolution x) (hx0 : x 0 ∈ Icc 0 p.boxUpper)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 p.boxUpper :=
  hx.mem_Icc p (by simp [boxUpper]) (Or.inr (by simp [boxUpper])) hx0 ht

/-- **Nonnegativity and boundedness.** A forward solution with nonnegative initial state stays in
`[0, max (x 0) (r_N / μ_N, l_A K_A / r_A)]` at all times `t ≥ 0`. -/
theorem IsSolution.mem_Icc_sup {x : ℝ → Fin 2 → ℝ} (hx : p.IsSolution x) (hx0 : 0 ≤ x 0)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 (x 0 ⊔ p.boxUpper) :=
  hx.mem_Icc p (by simp [boxUpper]) (Or.inr (by simp [boxUpper])) ⟨hx0, le_sup_left⟩ ht

theorem IsSolution.comp_add {x : ℝ → Fin 2 → ℝ} (hx : p.IsSolution x) {T : ℝ} (hT : 0 ≤ T) :
    p.IsSolution fun s => x (T + s) := fun s hs =>
  (hx (T + s) (by linarith)).comp_const_add T s

private theorem hit_below {u u' : ℝ → ℝ} {T κ L : ℝ} (hκ : 0 < κ)
    (hu : ∀ t, T ≤ t → HasDerivAt u (u' t) t) (hlow : ∀ t, T ≤ t → 0 ≤ u t)
    (hder : ∀ t, T ≤ t → L < u t → u' t ≤ -κ) : ∃ t, T ≤ t ∧ u t ≤ L := by
  by_contra hne
  push Not at hne
  obtain ⟨s, hs⟩ : ∃ s, s = T + 2 * u T / κ + 1 := ⟨_, rfl⟩
  have huT := hlow T le_rfl
  have hTs : T ≤ s := by rw [hs]; have : 0 ≤ 2 * u T / κ := by positivity
                         linarith
  have hB := image_le_of_deriv_right_lt_deriv_boundary' (a := T) (b := s) (f := u) (f' := u')
    (fun t ht => (hu t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ht.1).hasDerivWithinAt)
    (B := fun t => u T - κ / 2 * (t - T)) (B' := fun _ => -(κ / 2)) (by simp)
    (by fun_prop)
    (fun t _ => ((((hasDerivAt_id' t).sub_const T).const_mul (κ / 2)).const_sub (u T)
      |>.congr_deriv (by ring)).hasDerivWithinAt)
    (fun t ht _ => by have := hder t ht.1 (hne t ht.1); linarith)
    ⟨hTs, le_rfl⟩
  have hsT : κ / 2 * (s - T) = u T + κ / 2 := by rw [hs]; field_simp; ring
  have := hlow s hTs
  have hB' : u s ≤ u T - κ / 2 * (s - T) := hB
  linarith

/-- **Eventual confinement to the comparison box.** Every forward solution with nonnegative
initial state eventually lies in `[0, r_N / μ_N + ε] × [0, l_A K_A / r_A + ε]`, for every `ε > 0`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3, (6). -/
theorem IsSolution.eventually_mem_box {x : ℝ → Fin 2 → ℝ} (hx : p.IsSolution x) (hx0 : 0 ≤ x 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, x t ∈ Icc 0 (p.boxUpper + fun _ => ε) := by
  have hbd := fun t (ht : 0 ≤ t) => hx.mem_Icc_sup p hx0 ht
  have hcomp : ∀ i, ∀ t, 0 ≤ t → HasDerivAt (fun s => x s i) (p.field (x t) i) t :=
    fun i t ht => hasDerivAt_pi.1 (hx t ht) i
  have hμ := p.μN_pos; have hr := p.rA_pos; have hK := p.KA_pos; have hl := p.lA_pos'
  -- normal cells drop below `r_N / μ_N + ε`
  obtain ⟨T₁, hT₁, hN₁⟩ := hit_below (u := fun s => x s 0) (L := p.rN / p.μN + ε)
    (κ := p.μN * ε) (by positivity) (fun t ht => hcomp 0 t ht) (fun t ht => (hbd t ht).1 0)
    (fun t ht hL => by
      have h := p.fieldN_le ((hbd t ht).1 0) ((hbd t ht).1 1)
      simp only [field_apply_zero]
      have : p.rN + p.μN * ε < p.μN * x t 0 := by
        have := (div_lt_iff₀ hμ).1 (show p.rN / p.μN < x t 0 - ε by linarith); nlinarith
      linarith)
  -- from `T₁` on, normal cells stay below it
  have hy₁ := hx.comp_add p hT₁
  have hN : ∀ t, T₁ ≤ t → x t 0 ≤ p.rN / p.μN + ε ∧ 0 ≤ x t 0 ∧ 0 ≤ x t 1 := by
    intro t ht
    have hmem := hy₁.mem_Icc p (hi := ![p.rN / p.μN + ε, max (x T₁ 1) (p.lA * p.KA / p.rA)])
      (by simp; linarith) (Or.inr (by simp)) (by
        refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
        · simpa using (hbd T₁ hT₁).1 0
        · simpa using (hbd T₁ hT₁).1 1
        · simpa using hN₁
        · simp) (show 0 ≤ t - T₁ by linarith)
    simp only [add_sub_cancel] at hmem
    exact ⟨by simpa using hmem.2 0, hmem.1 0, hmem.1 1⟩
  -- tumour cells drop below `l_A K_A / r_A + ε`
  set K' := p.lA * p.KA / p.rA
  have hK' : 0 < K' := by positivity
  obtain ⟨T₂, hT₂, hA₂⟩ := hit_below (u := fun s => x s 1) (L := K' + ε) (T := T₁)
    (κ := p.rA / p.KA * ε * (K' + ε)) (by positivity) (fun t ht => hcomp 1 t (hT₁.trans ht))
    (fun t ht => (hN t ht).2.2)
    (fun t ht hL => by
      obtain ⟨-, hN0, hA0⟩ := hN t ht
      simp only [field_apply_one, fieldA_eq]
      have hlK : p.lA = p.rA / p.KA * K' := by simp only [K']; field_simp
      have hAp : 0 < x t 1 := by linarith
      have hc : 0 < p.rA / p.KA := by positivity
      have h1 : p.lA - p.rA / p.KA * x t 1 - p.β₃ * x t 0 ≤ -(p.rA / p.KA * ε) := by
        rw [hlK]; nlinarith [mul_nonneg p.β₃_pos.le hN0]
      have h2 : x t 1 * (p.lA - p.rA / p.KA * x t 1 - p.β₃ * x t 0) ≤
          x t 1 * (-(p.rA / p.KA * ε)) := mul_le_mul_of_nonneg_left h1 hAp.le
      nlinarith [mul_pos hc hε])
  -- from `T₂` on, the solution stays in the enlarged box
  refine eventually_atTop.2 ⟨T₂, fun t ht => ?_⟩
  have hT₂0 : 0 ≤ T₂ := hT₁.trans hT₂
  have hmem := (hx.comp_add p hT₂0).mem_Icc p (hi := p.boxUpper + fun _ => ε)
    (by simp [boxUpper]; linarith) (Or.inr (by simp [boxUpper]; linarith)) (by
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
      · simpa using (hbd T₂ hT₂0).1 0
      · simpa using (hbd T₂ hT₂0).1 1
      · simpa [boxUpper] using (hN T₂ hT₂).1
      · simpa [boxUpper] using hA₂) (show 0 ≤ t - T₂ by linarith)
  simpa only [add_sub_cancel] using hmem

/-- **Existence of forward solutions.** From every nonnegative initial state there is a forward
solution. -/
theorem exists_isSolution {x₀ : Fin 2 → ℝ} (hx₀ : 0 ≤ x₀) : ∃ x, p.IsSolution x ∧ x 0 = x₀ := by
  have hle : (0 : Fin 2 → ℝ) ≤ x₀ ⊔ p.boxUpper := hx₀.trans le_sup_left
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin 2 → ℝ) (x₀ ⊔ p.boxUpper)))
    p.locallyLipschitz_field.locallyLipschitzOn
  obtain ⟨x, hx0, -, hx⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc hle hK
    (p.inward (by simp [boxUpper]) (Or.inr (by simp [boxUpper]))) 0 ⟨hx₀, le_sup_left⟩
  exact ⟨x, fun t ht => hx t ht, hx0⟩

/-- **The `N`-axis is invariant and attracted to `P₀`.** A forward solution with `N(0) ≥ 0` and
`A(0) = 0` has `A(t) = 0` for all `t ≥ 0` and converges to `P₀`.

Source: Fassoni and Yang, arXiv:1604.08921 (2016), Section 3.3. -/
theorem IsSolution.tendsto_P₀_of_A_eq_zero {x : ℝ → Fin 2 → ℝ} (hx : p.IsSolution x)
    (hN0 : 0 ≤ x 0 0) (hA0 : x 0 1 = 0) :
    (∀ t, 0 ≤ t → x t 1 = 0) ∧ Tendsto x atTop (𝓝 p.P₀) := by
  have hzero : ∀ t, 0 ≤ t → x t 1 = 0 := by
    intro t ht
    have := hx.mem_Icc p (hi := ![max (x 0 0) (p.rN / p.μN), 0]) (by simp) (Or.inl (by simp))
      (by
        refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
        · simpa using hN0
        · simp [hA0]
        · simp
        · simp [hA0]) ht
    exact le_antisymm (by simpa using this.2 1) (this.1 1)
  refine ⟨hzero, ?_⟩
  set u : ℝ → ℝ := fun t => x t 0 - p.rN / p.μN
  have hμ := p.μN_pos
  have hu : ∀ t, 0 ≤ t → HasDerivAt u (-p.μN * u t) t := by
    intro t ht
    have h := (hasDerivAt_pi.1 (hx t ht) 0).sub_const (p.rN / p.μN)
    convert h using 1
    simp only [field_apply_zero, fieldN, hzero t ht, u]; field_simp; ring
  have hle : ∀ t, 0 ≤ t → u t ≤ Real.exp (-p.μN * t) * u 0 := fun t ht =>
    le_exp_mul_of_hasDerivWithinAt_Ici (fun s hs => (hu s hs).hasDerivWithinAt)
      (fun s _ => le_rfl) ht
  have hge : ∀ t, 0 ≤ t → -u t ≤ Real.exp (-p.μN * t) * (-u 0) := fun t ht =>
    le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => -u s)
      (fun s hs => (hu s hs).neg.hasDerivWithinAt) (fun s _ => by ring_nf; rfl) ht
  have hexp : Tendsto (fun t => Real.exp (-p.μN * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
    refine this.congr fun t => ?_
    simp [neg_mul]
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hup : Tendsto (fun t => Real.exp (-p.μN * t) * u 0) atTop (𝓝 0) := by
      simpa using hexp.mul_const (u 0)
    have hlo : Tendsto (fun t => -(Real.exp (-p.μN * t) * (-u 0))) atTop (𝓝 0) := by
      simpa using (hexp.mul_const (-u 0)).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht; linarith [hge t ht]
    · filter_upwards [eventually_ge_atTop 0] with t ht; exact hle t ht
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have : Tendsto (fun t => u t + p.rN / p.μN) atTop (𝓝 (0 + p.rN / p.μN)) :=
      hu0.add_const _
    simpa [u, P₀] using this
  · simp only [P₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [hzero t ht]

end Params

end Domains.Biology.CancerGenomics.ConstantInfluxCompetition

end

open Set Filter Matrix
open scoped Topology
open Domains.Biology.CancerGenomics.ConstantInfluxCompetition

namespace WantedExt.Biology.CancerGenomics.ConstantInfluxCompetitionWanted

private abbrev State := Fin 2 → ℝ

private theorem integral {p : Params} {x : ℝ → State} (hx : p.IsSolution x) :
    IsIntegralCurveOn x (fun _ => p.field) (Ici 0) := fun t ht => (hx t ht).hasDerivWithinAt

private theorem mem_basin_of_tendsto {p : Params} {x : ℝ → State} (hx : p.IsSolution x)
    {P : State} (h : Tendsto x atTop (𝓝 P)) : x 0 ∈ p.basin P := by
  intro y hy hy0
  have he := MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn p.locallyLipschitz_field
    (integral hx) (integral hy) hy0.symm
  exact h.congr' ((eventually_ge_atTop 0).mono fun _ ht => he ht)

private theorem basin_axis (p : Params) {z : State} (hz : 0 ≤ z 0) (ha : z 1 = 0) :
    z ∈ p.basin p.P₀ := by
  intro x hx h
  exact (hx.tendsto_P₀_of_A_eq_zero p (h ▸ hz) (h ▸ ha)).2

-- A row-vector linear system with continuous, nonnegative off-diagonal rates preserves signs.
private theorem cone_forward {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {v : ℝ → State} {s t : ℝ}
    (hst : s ≤ t) (hc : ∀ i j, ContinuousOn (fun r => Q r i j) (Icc s t))
    (hoff : ∀ r ∈ Icc s t, 0 ≤ Q r 0 1 ∧ 0 ≤ Q r 1 0)
    (hd : ∀ r ∈ Icc s t, HasDerivAt v (vecMul (v r) (Q r)) r) (hs : 0 ≤ v s) : 0 ≤ v t := by
  have hf : ProbabilityTheory.IsForwardFlow Q s t v :=
    ⟨fun r hr => (hd r hr).continuousAt.continuousWithinAt,
      fun r hr => hd r (Ioo_subset_Icc_self hr)⟩
  choose M hM using fun i j => isCompact_Icc.exists_bound_of_continuousOn (hc i j)
  apply hf.nonneg (M := ∑ i, ∑ j, M i j) _ _ hs t (right_mem_Icc.2 hst)
  · intro r hr i j hij
    have h := hoff r (Ioo_subset_Icc_self hr)
    fin_cases i <;> fin_cases j <;> simp_all
  · intro r hr i j
    have hn (i j : Fin 2) : 0 ≤ M i j := (norm_nonneg _).trans (hM i j s (left_mem_Icc.2 hst))
    calc |Q r i j| ≤ M i j := hM i j r (Ioo_subset_Icc_self hr)
      _ ≤ ∑ k, M i k := Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)
      _ ≤ ∑ l, ∑ k, M l k := Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => hn l k)
        (Finset.mem_univ i)

-- Signs are reversed in the second coordinate, so the cross interactions become cooperative.
private noncomputable def rates (p : Params) (x y : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(p.μN + p.β₁ * y 1), p.β₃ * y 1; p.β₁ * x 0,
    p.lA - p.rA / p.KA * (x 1 + y 1) - p.β₃ * x 0]

private theorem cone_rates {p : Params} {x y v : ℝ → State} (hx : p.IsSolution x)
    (hy : p.IsSolution y) (hx0 : 0 ≤ x 0) (hy0 : 0 ≤ y 0) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hd : ∀ r, 0 ≤ r → HasDerivAt v (vecMul (v r) (rates p (x r) (y r))) r)
    (h : 0 ≤ v s) : 0 ≤ v t := by
  apply cone_forward (Q := fun r => rates p (x r) (y r)) ht _ _ (fun r hr => hd r (hs.trans hr.1)) h
  · intro i j
    have cx (i : Fin 2) : ContinuousOn (fun r => x r i) (Icc s t) := fun r hr =>
      (hasDerivAt_pi.1 (hx r (hs.trans hr.1)) i).continuousAt.continuousWithinAt
    have cy (i : Fin 2) : ContinuousOn (fun r => y r i) (Icc s t) := fun r hr =>
      (hasDerivAt_pi.1 (hy r (hs.trans hr.1)) i).continuousAt.continuousWithinAt
    fin_cases i <;> fin_cases j
    · exact (continuousOn_const.add ((cy 1).const_mul p.β₁)).neg
    · exact (cy 1).const_mul p.β₃
    · exact (cx 0).const_mul p.β₁
    · exact (continuousOn_const.sub (((cx 1).add (cy 1)).const_mul (p.rA / p.KA))).sub
        ((cx 0).const_mul p.β₃)
  · intro r hr
    exact ⟨mul_nonneg p.β₃_pos.le ((hy.mem_Icc_sup p hy0 (hs.trans hr.1)).1 1),
      mul_nonneg p.β₁_pos.le ((hx.mem_Icc_sup p hx0 (hs.trans hr.1)).1 0)⟩

private theorem vel_sign {p : Params} {x : ℝ → State} (hx : p.IsSolution x) (hx0 : 0 ≤ x 0)
    {s t σ : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (h : 0 ≤ σ * p.field (x s) 0 ∧ σ * p.field (x s) 1 ≤ 0) :
    0 ≤ σ * p.field (x t) 0 ∧ σ * p.field (x t) 1 ≤ 0 := by
  let v (r : ℝ) : State := ![σ * p.field (x r) 0, -(σ * p.field (x r) 1)]
  have hd (r : ℝ) (hr : 0 ≤ r) : HasDerivAt v (vecMul (v r) (rates p (x r) (x r))) r := by
    have hv := (p.hasFDerivAt_field (x r)).comp_hasDerivAt r (hx r hr)
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · apply ((hasDerivAt_pi.1 hv 0).const_mul σ).congr_deriv
      simp [v, rates, Params.jacobian, Matrix.toLin'_apply, vecMul, dotProduct, Fin.sum_univ_two]
      ring
    · apply ((hasDerivAt_pi.1 hv 1).const_mul σ).neg.congr_deriv
      simp [v, rates, Params.jacobian, Matrix.toLin'_apply, vecMul, dotProduct, Fin.sum_univ_two]
      ring
  have h0 : 0 ≤ v s := by
    intro i
    fin_cases i
    · exact h.1
    · exact neg_nonneg.mpr h.2
  have hn := cone_rates hx hx hx0 hx0 hs ht hd h0
  exact ⟨hn 0, neg_nonneg.mp (hn 1)⟩

-- The field is competitive on the closed quadrant, but not on an open neighborhood of it
-- as required by `PlanarCompetitive.exists_tendsto_of_competitive`. Apply sign preservation
-- along the trajectory itself. A velocity that never enters a mixed-sign cone has no zero
-- component, so continuity again fixes the sign of each component.
private theorem eventual_drift {p : Params} {x : ℝ → State} (hx : p.IsSolution x) (hx0 : 0 ≤ x 0) :
    ∃ s ≥ 0, ∀ i, (∀ t ≥ s, 0 ≤ p.field (x t) i) ∨ (∀ t ≥ s, p.field (x t) i ≤ 0) := by
  let f (t : ℝ) := p.field (x t)
  by_cases h : ∃ s ≥ 0, (0 ≤ f s 0 ∧ f s 1 ≤ 0) ∨ (f s 0 ≤ 0 ∧ 0 ≤ f s 1)
  · obtain ⟨s, hs, h | h⟩ := h
    · have hh (t) (ht : s ≤ t) := vel_sign hx hx0 (σ := 1) hs ht (by simpa [f] using h)
      refine ⟨s, hs, fun i => ?_⟩
      fin_cases i
      · exact Or.inl fun t ht => by simpa using (hh t ht).1
      · exact Or.inr fun t ht => by simpa using (hh t ht).2
    · have hh (t) (ht : s ≤ t) := vel_sign hx hx0 (σ := -1) hs ht (by simpa [f] using h)
      refine ⟨s, hs, fun i => ?_⟩
      fin_cases i
      · exact Or.inr fun t ht => by simpa using (hh t ht).1
      · exact Or.inl fun t ht => by simpa using (hh t ht).2
  · refine ⟨0, le_rfl, fun i => ?_⟩
    have hc := (continuous_apply i).comp_continuousOn
      (p.contDiff_field.continuous.comp_continuousOn (integral hx).continuousOn)
    have hn (t : ℝ) (ht : 0 ≤ t) : f t i ≠ 0 := by
      intro he
      apply h
      refine ⟨t, ht, ?_⟩
      fin_cases i <;> change _ = 0 at he
      · rcases le_total (f t 1) 0 with ha | ha
        exacts [Or.inl ⟨he.ge, ha⟩, Or.inr ⟨he.le, ha⟩]
      · rcases le_total (f t 0) 0 with hn | hn
        exacts [Or.inr ⟨hn, he.ge⟩, Or.inl ⟨hn, he.le⟩]
    rcases isPreconnected_Ici.mapsTo_Ioi_or_Iio hc hn with hp | hp
    · exact Or.inl fun _ ht => le_of_lt (hp ht)
    · exact Or.inr fun _ ht => le_of_lt (hp ht)

private theorem coordinate_limit {u w : ℝ → ℝ} {s b : ℝ}
    (hd : ∀ t ≥ s, HasDerivAt u (w t) t) (hb : ∀ t ≥ s, u t ≤ b)
    (hw : ∀ t ≥ s, 0 ≤ w t) : ∃ l, Tendsto u atTop (𝓝 l) := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
    (f := u) (f' := w) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hw t (interior_subset ht))
  let v (t : ℝ) := u (max t s)
  have hv : Monotone v := fun a b h =>
    hm (le_max_right a s) (le_max_right b s) (max_le_max h le_rfl)
  have hvb : BddAbove (range v) := ⟨b, by rintro _ ⟨t, rfl⟩; exact hb _ (le_max_right t s)⟩
  refine ⟨_, (tendsto_atTop_ciSup hv hvb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop s] with t ht using by simp [v, max_eq_left ht]

private theorem limit_eqm {p : Params} {x : ℝ → State} (hx : p.IsSolution x) (h0 : 0 ≤ x 0) :
    ∃ e : State, 0 ≤ e ∧ p.field e = 0 ∧ Tendsto x atTop (𝓝 e) := by
  obtain ⟨s, hs, h⟩ := eventual_drift hx h0
  have hb (t) (ht : s ≤ t) := hx.mem_Icc_sup p h0 (hs.trans ht)
  have hl (i : Fin 2) : ∃ l, Tendsto (fun t => x t i) atTop (𝓝 l) := by
    have hd (t) (ht : s ≤ t) := hasDerivAt_pi.1 (hx t (hs.trans ht)) i
    rcases h i with hw | hw
    · exact coordinate_limit hd (fun t ht => (hb t ht).2 i) hw
    · obtain ⟨l, hl⟩ := coordinate_limit (fun t ht => (hd t ht).fun_neg) (b := 0)
        (fun t ht => neg_nonpos.mpr ((hb t ht).1 i)) (fun t ht => neg_nonneg.mpr (hw t ht))
      exact ⟨-l, by simpa using hl.neg⟩
  choose e he using hl
  have hlim := tendsto_pi_nhds.2 he
  exact ⟨e, fun i => ge_of_tendsto (he i) ((eventually_ge_atTop s).mono fun t ht => (hb t ht).1 i),
    MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto (integral hx)
      p.contDiff_field.continuous.continuousAt hlim, hlim⟩

private theorem not_limit_P₀ {p : Params} (h₃ : p.β₃ < p.β₃th) {x : ℝ → State}
    (hx : p.IsSolution x) (ha : 0 < x 0 1) : ¬ Tendsto x atTop (𝓝 p.P₀) := by
  intro hlim
  let g (z : State) := p.lA - p.rA / p.KA * z 1 - p.β₃ * z 0
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd (t) (ht : 0 ≤ t) : HasDerivAt (fun r => x r 1) (g (x t) * x t 1) t := by
    simpa [g, p.fieldA_eq, mul_comm] using hasDerivAt_pi.1 (hx t ht) 1
  have hpos (t) (ht : 0 ≤ t) :=
    MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
      hd (fun r hr _ => (hg.continuousAt.comp (hx r hr).continuousAt).continuousWithinAt) ha ht
  have hgp : 0 < g p.P₀ := by
    have hμ := p.μN_pos
    have hr := p.rN_pos
    simp only [Params.β₃th] at h₃
    simp [g, Params.P₀]
    field_simp at h₃ ⊢
    linarith
  obtain ⟨s, hs⟩ := eventually_atTop.1 (((hg.tendsto _).comp hlim).eventually (Ioi_mem_nhds hgp))
  let T := max s 0
  have hmono : MonotoneOn (fun t => x t 1) (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) (f' := fun t => g (x t) * x t 1)
    · exact fun t ht => (hd t ((le_max_right _ _).trans ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t ((le_max_right _ _).trans (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      have ht' : T ≤ t := interior_subset ht
      exact mul_nonneg (le_of_lt (hs t ((le_max_left _ _).trans ht')))
        (hpos t ((le_max_right _ _).trans ht')).le
  have hle := ge_of_tendsto (tendsto_pi_nhds.1 hlim 1) ((eventually_ge_atTop T).mono
    fun t ht => hmono self_mem_Ici ht ht)
  exact (hpos T (le_max_right _ _)).not_ge hle

-- On a common trapping box, the time-T map is Lipschitz in its initial state.
private theorem close_at {p : Params} {u : State} {K : NNReal}
    (hK : LipschitzOnWith K p.field (Icc 0 u))
    {x y : ℝ → State} (hx : p.IsSolution x) (hy : p.IsSolution y)
    (hxb : ∀ t ≥ 0, x t ∈ Icc 0 u) (hyb : ∀ t ≥ 0, y t ∈ Icc 0 u) {T : ℝ} (hT : 0 ≤ T) :
    dist (x T) (y T) ≤ dist (x 0) (y 0) * Real.exp (K * T) := by
  simpa using dist_le_of_trajectories_ODE_of_mem (v := fun _ => p.field)
    (s := fun _ => Icc 0 u) (fun _ _ => hK) ((integral hx).continuousOn.mono Icc_subset_Ici_self)
    (fun r hr => (hx r hr.1).hasDerivWithinAt) (fun r hr => hxb r hr.1)
    ((integral hy).continuousOn.mono Icc_subset_Ici_self) (fun r hr => (hy r hr.1).hasDerivWithinAt)
    (fun r hr => hyb r hr.1) le_rfl T (right_mem_Icc.mpr hT)

private theorem open_basin {p : Params} {P : State} (hP : p.IsLocallyAsymptoticallyStable P) :
    ∃ U : Set State, IsOpen U ∧ p.basin P ∩ Ici 0 = U ∩ Ici 0 := by
  let Q := Ici (0 : State)
  refine ⟨(closure (Q \ p.basin P))ᶜ, isClosed_closure.isOpen_compl, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzQ⟩
    refine ⟨?_, hzQ⟩
    obtain ⟨x, hx, hxz⟩ := p.exists_isSolution hzQ
    obtain ⟨δ, hδ, hatt⟩ := hP.2
    obtain ⟨T, hd, hT⟩ := ((hz x hx hxz).eventually (Metric.ball_mem_nhds P (half_pos hδ)) |>.and
      (eventually_ge_atTop 0)).exists
    let u : State := (z + 1) ⊔ p.boxUpper
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc : IsCompact (Icc 0 u)) p.locallyLipschitz_field.locallyLipschitzOn
    have hbox {y : ℝ → State} (hy : p.IsSolution y) (h0 : 0 ≤ y 0) (hu : y 0 ≤ z + 1) :
        ∀ t ≥ 0, y t ∈ Icc 0 u := fun t ht =>
      (Icc_subset_Icc le_rfl (sup_le_sup_right hu _)) (hy.mem_Icc_sup p h0 ht)
    let ε := min 1 (δ / 2 / Real.exp (K * T))
    have hε : 0 < ε := lt_min one_pos (div_pos (half_pos hδ) (Real.exp_pos _))
    intro hcl
    obtain ⟨w, ⟨hw, hn⟩, hwz⟩ := Metric.mem_closure_iff.1 hcl ε hε
    apply hn
    intro y hy hyw
    have hdist : dist w z < ε := by rwa [dist_comm]
    have hnear : ∀ i, dist (w i) (z i) < 1 := fun i =>
      (dist_le_pi_dist w z i).trans_lt (hdist.trans_le (min_le_left _ _))
    have hyle : y 0 ≤ z + 1 := by
      intro i
      have hh := abs_lt.mp (show |w i - z i| < 1 from hnear i)
      rw [hyw]; change w i ≤ z i + 1; linarith [hh.2]
    have hxle : x 0 ≤ z + 1 := by rw [hxz]; exact fun i => by change z i ≤ z i + 1; linarith
    have he := close_at hK hy hx (hbox hy (hyw ▸ hw) hyle) (hbox hx (hxz ▸ hzQ) hxle) hT
    rw [hxz, hyw] at he
    have hdt : dist (y T) (x T) < δ / 2 := he.trans_lt
      ((lt_div_iff₀ (Real.exp_pos _)).mp (hdist.trans_le (min_le_right _ _)))
    have hnearP : dist (y T) P < δ := by
      have htri := dist_triangle (y T) (x T) P
      change dist (x T) P < δ / 2 at hd
      linarith
    have hlim := hatt _ (hy.comp_add p hT) (by simpa [dist_eq_norm] using hnearP)
    have hh := hlim.comp (tendsto_atTop_add_const_left atTop (-T) tendsto_id)
    simpa [Function.comp_def] using hh
  · rintro ⟨hu, hz⟩
    exact ⟨not_not.mp (fun hn => hu (subset_closure ⟨hz, hn⟩)), hz⟩

-- The southeast order: more normal cells and fewer tumour cells.
private def southeast (x y : State) : Prop := x 0 ≤ y 0 ∧ y 1 ≤ x 1

private def gap (x y : State) : State := ![y 0 - x 0, x 1 - y 1]

private theorem gap_nonneg {x y : State} : 0 ≤ gap x y ↔ southeast x y := by
  simp [Pi.le_def, Fin.forall_fin_two, gap, southeast]

private theorem deriv_gap {p : Params} {x y : ℝ → State} (hx : p.IsSolution x) (hy : p.IsSolution y)
    {r : ℝ} (hr : 0 ≤ r) : HasDerivAt (fun t => gap (x t) (y t))
      (vecMul (gap (x r) (y r)) (rates p (x r) (y r))) r := by
  have X := hasDerivAt_pi.1 (hx r hr)
  have Y := hasDerivAt_pi.1 (hy r hr)
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · apply ((Y 0).sub (X 0)).congr_deriv
    simp [gap, rates, vecMul, dotProduct, Fin.sum_univ_two, Params.fieldN]
    ring
  · apply ((X 1).sub (Y 1)).congr_deriv
    simp [gap, rates, vecMul, dotProduct, Fin.sum_univ_two, p.fieldA_eq]
    ring

private theorem ordered_flow {p : Params} {x y : ℝ → State} (hx : p.IsSolution x)
    (hy : p.IsSolution y) (hx0 : 0 ≤ x 0) (hy0 : 0 ≤ y 0) (h : southeast (x 0) (y 0))
    {t : ℝ} (ht : 0 ≤ t) : southeast (x t) (y t) :=
  gap_nonneg.mp (cone_rates hx hy hx0 hy0 le_rfl ht (fun _ hr => deriv_gap hx hy hr)
    (gap_nonneg.mpr h))

private theorem distinct_flow {p : Params} {x y : ℝ → State}
    (hx : p.IsSolution x) (hy : p.IsSolution y)
    (h0 : x 0 ≠ y 0) {t : ℝ} (ht : 0 ≤ t) : x t ≠ y t := by
  intro he
  have X : ContinuousOn x (Icc 0 t) := (integral hx).continuousOn.mono Icc_subset_Ici_self
  have Y : ContinuousOn y (Icc 0 t) := (integral hy).continuousOn.mono Icc_subset_Ici_self
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn X).union (isCompact_Icc.image_of_continuousOn Y))
    p.locallyLipschitz_field.locallyLipschitzOn
  apply h0
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => p.field)
    (s := fun _ => x '' Icc 0 t ∪ y '' Icc 0 t) (fun _ _ => hK) X
    (fun r hr => (hx r hr.1.le).hasDerivWithinAt)
    (fun r hr => Or.inl ⟨r, Ioc_subset_Icc_self hr, rfl⟩)
    Y (fun r hr => (hy r hr.1.le).hasDerivWithinAt)
    (fun r hr => Or.inr ⟨r, Ioc_subset_Icc_self hr, rfl⟩)
    he (left_mem_Icc.mpr ht)

-- At the saddle the matrix of the gap equation has negative determinant. Hence a positive
-- linear combination of the two gaps is increasing when both solutions are close to it.
private theorem saddle_weights {p : Params} {e : State} (he : p.field e = 0) (hn : 0 < e 0)
    (ha : 0 < e 1) (hd : (p.jacobian e).det < 0) : ∃ k > 0,
    0 < k * rates p e e 0 0 + rates p e e 0 1 ∧ 0 < k * rates p e e 1 0 + rates p e e 1 1 := by
  let M := rates p e e
  have hm : M 1 1 = -(p.rA / p.KA * e 1) := by
    have h := (p.field_eq_zero_iff_components.mp he).2
    rw [p.fieldA_eq] at h
    have h' := (mul_eq_zero.mp h).resolve_left ha.ne'
    change p.lA - p.rA / p.KA * (e 1 + e 1) - p.β₃ * e 0 = _
    linarith
  have ha' : 0 < -M 0 0 := by simpa [M, rates] using p.den_pos ha.le
  have hb : 0 < M 1 0 := mul_pos p.β₁_pos hn
  have hc : 0 < M 0 1 := mul_pos p.β₃_pos ha
  have hd' : 0 < -M 1 1 := by rw [hm, neg_neg]; exact mul_pos (div_pos p.rA_pos p.KA_pos) ha
  have hprod : (-M 1 1) * (-M 0 0) < M 0 1 * M 1 0 := by
    simp [M, rates, Matrix.det_fin_two, Params.jacobian] at hd ⊢
    nlinarith
  obtain ⟨k, hk₁, hk₂⟩ := exists_between ((div_lt_div_iff₀ hb ha').mpr hprod)
  refine ⟨k, (div_pos hd' hb).trans hk₁, ?_, ?_⟩
  · change 0 < k * M 0 0 + M 0 1
    linarith [(lt_div_iff₀ ha').mp hk₂]
  · change 0 < k * M 1 0 + M 1 1
    linarith [(div_lt_iff₀ hb).mp hk₁]

private theorem saddle_unordered {p : Params} {e a b : State} (he : p.field e = 0) (hn : 0 < e 0)
    (ha : 0 < e 1) (hd : (p.jacobian e).det < 0) (hA : 0 ≤ a) (hB : 0 ≤ b) (hab : southeast a b)
    (h₁ : a ∈ p.basin e) (h₂ : b ∈ p.basin e) : a = b := by
  by_contra hne
  obtain ⟨x, hx, hxa⟩ := p.exists_isSolution hA
  obtain ⟨y, hy, hyb⟩ := p.exists_isSolution hB
  subst a; subst b
  have X := tendsto_pi_nhds.1 (h₁ x hx rfl)
  have Y := tendsto_pi_nhds.1 (h₂ y hy rfl)
  obtain ⟨k, hk, hk₀, hk₁⟩ := saddle_weights he hn ha hd
  let c (i : Fin 2) (r : ℝ) := k * rates p (x r) (y r) i 0 + rates p (x r) (y r) i 1
  have lim (i : Fin 2) : Tendsto (c i) atTop (𝓝 (k * rates p e e i 0 + rates p e e i 1)) := by
    fin_cases i
    · exact (((tendsto_const_nhds.add ((Y 1).const_mul p.β₁)).neg).const_mul k).add
        ((Y 1).const_mul p.β₃)
    · exact (((X 0).const_mul p.β₁).const_mul k).add
        ((tendsto_const_nhds.sub (((X 1).add (Y 1)).const_mul (p.rA / p.KA))).sub
          ((X 0).const_mul p.β₃))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((lim 0).eventually (Ioi_mem_nhds hk₀)).and
    ((lim 1).eventually (Ioi_mem_nhds hk₁)))
  let S := max T 0
  let w (r : ℝ) := gap (x r) (y r)
  let d (r : ℝ) := k * w r 0 + w r 1
  have hw {r} (hr : 0 ≤ r) : 0 ≤ w r := gap_nonneg.mpr (ordered_flow hx hy hA hB hab hr)
  have hder (r) (hr : S ≤ r) : HasDerivAt d (w r 0 * c 0 r + w r 1 * c 1 r) r := by
    have hh := hasDerivAt_pi.1 (deriv_gap hx hy ((le_max_right _ _).trans hr))
    apply (((hh 0).const_mul k).add (hh 1)).congr_deriv
    simp [w, c, vecMul, dotProduct, Fin.sum_univ_two]; ring
  have hm : MonotoneOn d (Ici S) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici S) (f' := fun r => _)
      (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).hasDerivWithinAt)
    intro r hr
    have hr' : S ≤ r := interior_subset hr
    have hw' := hw ((le_max_right _ _).trans hr')
    have hc := hT r ((le_max_left _ _).trans hr')
    exact add_nonneg (mul_nonneg (hw' 0) (le_of_lt hc.1)) (mul_nonneg (hw' 1) (le_of_lt hc.2))
  have hl : Tendsto d atTop (𝓝 0) := by
    simpa [d, w, gap] using (((Y 0).sub (X 0)).const_mul k).add ((X 1).sub (Y 1))
  have hle : d S ≤ 0 :=
    ge_of_tendsto hl ((eventually_ge_atTop S).mono fun _ ht => hm self_mem_Ici ht ht)
  have hws := hw (r := S) (le_max_right _ _)
  have h0 : 0 ≤ w S 0 := hws 0
  have h1 : 0 ≤ w S 1 := hws 1
  change k * w S 0 + w S 1 ≤ 0 at hle
  have hzero : w S 0 = 0 ∧ w S 1 = 0 := by
    have hmul := (mul_nonneg hk.le h0).antisymm' (by linarith : k * w S 0 ≤ 0)
    exact ⟨(mul_eq_zero.mp hmul).resolve_left hk.ne', by linarith⟩
  apply distinct_flow hx hy hne (le_max_right T 0)
  funext i
  fin_cases i
  · exact (sub_eq_zero.mp hzero.1).symm
  · exact sub_eq_zero.mp hzero.2

-- Two open attracting basins, with strictly ordered perturbations of every point on their boundary.
private structure Separation where
  U : Set State
  V : Set State
  W : Set State
  openU : IsOpen U
  openV : IsOpen V
  apart : ∀ {x}, 0 ≤ x → x ∈ U → x ∉ V
  wall : ∀ x, x ∈ W ↔ 0 ≤ x ∧ x ∉ U ∧ x ∉ V
  axis : ∀ {x}, 0 ≤ x 0 → x 1 = 0 → x ∈ U
  right : ∀ {x y}, x ∈ W → 0 ≤ y → southeast x y → x ≠ y → y ∈ U
  left : ∀ {x y}, x ∈ W → 0 ≤ y → southeast y x → x ≠ y → y ∈ V

private theorem boundary_eq (h : Separation) :
    h.W = Ici 0 ∩ closure (h.U ∩ Ici 0) ∩ closure (h.V ∩ Ici 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hq, hnu, -⟩ := (h.wall x).mp hx
    have ha : 0 < x 1 := (hq 1).lt_of_ne fun he => hnu (h.axis (hq 0) he.symm)
    refine ⟨⟨hq, Metric.mem_closure_iff.mpr fun ε hε => ?_⟩,
      Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
    · let d := min (x 1) ε / 2
      have hd : 0 < d := half_pos (lt_min ha hε)
      have hda : d < x 1 := (half_lt_self (lt_min ha hε)).trans_le (min_le_left _ _)
      have hde : d < ε := (half_lt_self (lt_min ha hε)).trans_le (min_le_right _ _)
      let y : State := ![x 0, x 1 - d]
      have hy : 0 ≤ y := by intro i; fin_cases i; exacts [hq 0, sub_nonneg.mpr hda.le]
      have hne (he : x = y) : False := by
        have he' : x 1 = x 1 - d := congrFun he 1
        linarith
      refine ⟨y, ⟨h.right hx hy ⟨le_rfl, sub_le_self _ hd.le⟩ hne, hy⟩, (dist_pi_lt_iff hε).mpr ?_⟩
      intro i; fin_cases i <;> simp [y, abs_of_pos hd, hε, hde]
    · let y : State := ![x 0, x 1 + ε / 2]
      have hy : 0 ≤ y := by intro i; fin_cases i; exacts [hq 0, add_nonneg ha.le (half_pos hε).le]
      have hne (he : x = y) : False := by
        have he' : x 1 = x 1 + ε / 2 := congrFun he 1
        linarith
      refine ⟨y, ⟨h.left hx hy ⟨le_rfl, le_add_of_nonneg_right (half_pos hε).le⟩ hne, hy⟩,
        (dist_pi_lt_iff hε).mpr ?_⟩
      intro i; fin_cases i <;> simp [y, abs_of_pos hε, hε, half_lt_self hε]
  · rintro ⟨⟨hq, hU⟩, hV⟩
    apply (h.wall x).mpr
    refine ⟨hq, fun hu => ?_, fun hv => ?_⟩
    · obtain ⟨z, hzU, hzV, hzQ⟩ := mem_closure_iff_nhds.mp hV h.U (h.openU.mem_nhds hu)
      exact h.apart hzQ hzU hzV
    · obtain ⟨z, hzV, hzU, hzQ⟩ := mem_closure_iff_nhds.mp hU h.V (h.openV.mem_nhds hv)
      exact h.apart hzQ hzU hzV

private abbrev level (x : State) : ℝ := x 0 + x 1

-- Every diagonal segment with opposite ends in the two basins meets their complement.
private theorem meets_wall (h : Separation) {d : ℝ} (hd : 0 ≤ d) (hv : (![0, d] : State) ∈ h.V) :
    ∃ x ∈ h.W, level x = d := by
  let f (s : ℝ) : State := ![d - s, s]
  have hc : Continuous f := continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  have hq {s : ℝ} (hs : s ∈ Icc 0 d) : 0 ≤ f s := by
    intro i; fin_cases i; exacts [sub_nonneg.mpr hs.2, hs.1]
  by_contra! hn
  have hcover : f '' Icc 0 d ⊆ h.U ∪ h.V := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hh
    exact hn (f s) ((h.wall _).mpr ⟨hq hs, fun hu => hh (Or.inl hu), fun hv => hh (Or.inr hv)⟩)
      (by simp [f, level])
  have hpre := isPreconnected_Icc.image f (s := Icc 0 d) hc.continuousOn
  obtain ⟨_, ⟨s, hs, rfl⟩, hu, hv'⟩ := hpre h.U h.V h.openU h.openV hcover
    ⟨_, mem_image_of_mem f (left_mem_Icc.mpr hd), h.axis (by simpa [f] using hd) rfl⟩
    ⟨_, mem_image_of_mem f (right_mem_Icc.mpr hd), by simpa [f] using hv⟩
  exact h.apart (hq hs) hu hv'

private theorem wall_at (h : Separation) {x : State} (hx : x ∈ h.W) {d : ℝ} (hd : x 1 < d) :
    ∃ y ∈ h.W, level y = d := by
  have hq := ((h.wall _).mp hx).1
  have hd0 : 0 ≤ d := (hq 1).trans hd.le
  apply meets_wall h hd0
  have hq' : 0 ≤ (![0, d] : State) := by intro i; fin_cases i; exacts [le_rfl, hd0]
  refine h.left hx hq' ⟨hq 0, hd.le⟩ fun he => hd.ne ?_
  exact congrFun he 1

-- Ordered wall points in the southeast order coincide; hence both coordinates vary in the
-- same direction along the wall, and their sum controls distance in the maximum norm.
private theorem wall_dist (h : Separation) {x y : State} (hx : x ∈ h.W) (hy : y ∈ h.W) :
    dist x y ≤ dist (level x) (level y) := by
  have heq {a b : State} (ha : a ∈ h.W) (hb : b ∈ h.W) (hab : southeast a b) : a = b := by
    by_contra hne
    exact ((h.wall b).mp hb).2.1 (h.right ha ((h.wall b).mp hb).1 hab hne)
  have ho : x ≤ y ∨ y ≤ x := by
    rcases le_total (x 0) (y 0) with h0 | h0 <;> rcases le_total (x 1) (y 1) with h1 | h1
    · left; intro i; fin_cases i; exacts [h0, h1]
    · exact Or.inl (heq hx hy ⟨h0, h1⟩).le
    · exact Or.inr (heq hy hx ⟨h0, h1⟩).le
    · right; intro i; fin_cases i; exacts [h0, h1]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rcases ho with ho | ho
  · simp only [Real.dist_eq, level, abs_of_nonpos (sub_nonpos.mpr (ho i)),
      abs_of_nonpos (sub_nonpos.mpr (add_le_add (ho 0) (ho 1)))]
    fin_cases i <;> linarith! only [ho 0, ho 1]
  · simp only [Real.dist_eq, level, abs_of_nonneg (sub_nonneg.mpr (ho i)),
      abs_of_nonneg (sub_nonneg.mpr (add_le_add (ho 0) (ho 1)))]
    fin_cases i <;> linarith! only [ho 0, ho 1]

private theorem wall_curve (h : Separation) {e : State} (he : e ∈ h.W) (hne : 0 < e 0) :
    ∃ γ : ℝ → State, ∃ I : Set ℝ, I.OrdConnected ∧ (0 : ℝ) ∈ interior I ∧
      ContinuousOn γ I ∧ InjOn γ I ∧ γ 0 = e ∧ γ '' I = h.W := by
  classical
  let I := {t : ℝ | ∃ x ∈ h.W, level x = level e + t}
  let γ (t : ℝ) : State := if ht : t ∈ I then ht.choose else e
  have spec {t} (ht : t ∈ I) : γ t ∈ h.W ∧ level (γ t) = level e + t := by
    simpa only [γ, dite_eq_left ht] using ht.choose_spec
  have h0 : 0 ∈ I := ⟨e, he, (add_zero _).symm⟩
  have ctrl {x y : State} (hx : x ∈ h.W) (hy : y ∈ h.W) (hxy : level x = level y) : x = y :=
    dist_le_zero.mp (by simpa [hxy] using wall_dist h hx hy)
  refine ⟨γ, I, ⟨?_⟩, ?_, (LipschitzOnWith.mk_one ?_).continuousOn, ?_,
    ctrl (spec h0).1 he ((spec h0).2.trans (add_zero _)), ?_⟩
  · intro s hs t _ u hu
    rcases hu.1.eq_or_lt with heq | hlt
    · exact heq ▸ hs
    obtain ⟨x, hx, heq⟩ := hs
    have hn : 0 ≤ x 0 := ((h.wall x).mp hx).1 0
    apply wall_at h hx
    change x 0 + x 1 = level e + s at heq
    linarith
  · apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (Ioi_mem_nhds (show -(e 0) < 0 by linarith)) fun t ht => ?_
    apply wall_at h he
    change -(e 0) < t at ht
    change e 1 < e 0 + e 1 + t
    linarith
  · intro s hs t ht
    simpa only [(spec hs).2, (spec ht).2, dist_add_left] using wall_dist h (spec hs).1 (spec ht).1
  · intro s hs t ht hst
    exact add_left_cancel ((spec hs).2.symm.trans ((congrArg level hst).trans (spec ht).2))
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (spec ht).1
    · intro hx
      have hh : level x = level e + (level x - level e) := by ring
      have ht : level x - level e ∈ I := ⟨x, hx, hh⟩
      exact ⟨_, ht, ctrl (spec ht).1 hx ((spec ht).2.trans hh.symm)⟩

private theorem ordered_limits {p : Params} {x y e f : State} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : southeast x y) (he : x ∈ p.basin e) (hf : y ∈ p.basin f) : f 1 ≤ e 1 := by
  obtain ⟨u, hu, rfl⟩ := p.exists_isSolution hx
  obtain ⟨v, hv, rfl⟩ := p.exists_isSolution hy
  exact le_of_tendsto_of_tendsto (tendsto_pi_nhds.1 (hf v hv rfl) 1)
    (tendsto_pi_nhds.1 (he u hu rfl) 1) ((eventually_ge_atTop 0).mono
      fun _ ht => (ordered_flow hu hv hx hy hxy ht).2)

private theorem three_basins {p : Params} (h₃ : p.β₃th < p.β₃) (h₁ : p.β₁Δth < p.β₁) :
    Ici 0 ⊆ p.basin p.P₀ ∪ p.basin p.P₁ ∪ p.basin p.P₂ := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := p.exists_isSolution hz
  obtain ⟨e, he, heq, hlim⟩ := limit_eqm hx hz
  rcases ((p.equilibria_regime_two h₃ h₁).2.2.2.1 e (he 1)).mp heq with h | h | h <;> subst e
  exacts [Or.inl (Or.inl (mem_basin_of_tendsto hx hlim)),
    Or.inl (Or.inr (mem_basin_of_tendsto hx hlim)), Or.inr (mem_basin_of_tendsto hx hlim)]

private theorem bistable_geometry {p : Params} (h₃ : p.β₃th < p.β₃) (h₁ : p.β₁Δth < p.β₁) :
    (∃ U V : Set State, IsOpen U ∧ IsOpen V ∧ p.basin p.P₀ ∩ Ici 0 = U ∩ Ici 0 ∧
      p.basin p.P₂ ∩ Ici 0 = V ∩ Ici 0) ∧
    p.basin p.P₁ ∩ Ici 0 = Ici 0 ∩ closure (p.basin p.P₀ ∩ Ici 0) ∩ closure (p.basin p.P₂ ∩ Ici 0) ∧
    ∃ γ : ℝ → State, ∃ I : Set ℝ, I.OrdConnected ∧ (0 : ℝ) ∈ interior I ∧
      ContinuousOn γ I ∧ InjOn γ I ∧ γ 0 = p.P₁ ∧ γ '' I = p.basin p.P₁ ∩ Ici 0 := by
  obtain ⟨ha, ha', hd, -, -, -, -, hn, hp, -, -⟩ := p.equilibria_regime_two h₃ h₁
  obtain ⟨he, -, hdet, -⟩ := p.jacobian_P₁ hd ha
  obtain ⟨U, hU, eU⟩ := open_basin (p.isLocallyAsymptoticallyStable_P₀ h₃)
  obtain ⟨V, hV, eV⟩ := open_basin (p.isLocallyAsymptoticallyStable_P₂ hd (ha.trans ha'))
  have hu {x : State} (hx : 0 ≤ x) : x ∈ p.basin p.P₀ ↔ x ∈ U := by
    simpa [Set.mem_inter_iff, hx] using Set.ext_iff.mp eU x
  have hv {x : State} (hx : 0 ≤ x) : x ∈ p.basin p.P₂ ↔ x ∈ V := by
    simpa [Set.mem_inter_iff, hx] using Set.ext_iff.mp eV x
  have h01 : p.P₀ 1 < p.P₁ 1 := ha
  have h12 : p.P₁ 1 < p.P₂ 1 := ha'
  have hrefl (x : State) : southeast x x := ⟨le_rfl, le_rfl⟩
  have uniq {a b : State} := saddle_unordered (a := a) (b := b) he hn hp hdet
  let W := p.basin p.P₁ ∩ Ici 0
  let sep : Separation := {
    U := U, V := V, W := W, openU := hU, openV := hV
    apart := fun hx hxU hxV => (h01.trans h12).not_ge
      (ordered_limits hx hx (hrefl _) ((hu hx).mpr hxU) ((hv hx).mpr hxV))
    wall := fun x => by
      constructor
      · rintro ⟨h, hx⟩
        exact ⟨hx, fun hU => h01.not_ge (ordered_limits hx hx (hrefl _) ((hu hx).mpr hU) h),
          fun hV => h12.not_ge (ordered_limits hx hx (hrefl _) h ((hv hx).mpr hV))⟩
      · rintro ⟨hx, hU, hV⟩
        rcases three_basins h₃ h₁ hx with (h | h) | h
        exacts [False.elim (hU ((hu hx).mp h)), ⟨h, hx⟩, False.elim (hV ((hv hx).mp h))]
    axis := fun {x} hn ha =>
      (hu (fun i => by fin_cases i; exacts [hn, ha.ge])).mp (basin_axis p hn ha)
    right := fun {x y} ⟨h, hx⟩ hy hxy hne => by
      rcases three_basins h₃ h₁ hy with (hh | hh) | hh
      exacts [(hu hy).mp hh, False.elim (hne (uniq hx hy hxy h hh)),
        False.elim (h12.not_ge (ordered_limits hx hy hxy h hh))]
    left := fun {x y} ⟨h, hx⟩ hy hyx hne => by
      rcases three_basins h₃ h₁ hy with (hh | hh) | hh
      exacts [False.elim (h01.not_ge (ordered_limits hy hx hyx hh h)),
        False.elim (hne (uniq hy hx hyx hh h).symm), (hv hy).mp hh] }
  have heS : p.IsSolution (fun _ => p.P₁) := fun t _ => he ▸ hasDerivAt_const t _
  have heW : p.P₁ ∈ W := ⟨mem_basin_of_tendsto heS tendsto_const_nhds,
    fun i => by fin_cases i; exacts [hn.le, hp.le]⟩
  refine ⟨⟨U, V, hU, hV, eU, eV⟩, ?_, wall_curve sep heW hn⟩
  rw [eU, eV]
  exact boundary_eq sep

/-- **Equilibrium regimes of the constant-influx normal–tumour competition model.** Let
`N' = r_N - μ_N N - β₁ N A` and `A' = r_A A (1 - A / K_A) - β₃ N A - (μ_A + ε_A) A` with
`r_N, μ_N, r_A, K_A, β₁, β₃ > 0`, `μ_A, ε_A ≥ 0` and `l_A = r_A - (μ_A + ε_A) > 0`, states
`x = (N, A)` with `x 0 = N` and `x 1 = A`, and the nonnegative quadrant `Q = {x | x ≥ 0}`. Let
`β₁th = μ_N r_A / (l_A K_A)`, `β₃th = (μ_N / r_N) l_A`, `η = r_A r_N (β₃ - β₃th) / (K_A l_A²)`
and `β₁Δth = β₁th + 2 η + 2 √(η (β₁th + η))`; let `P₀ = (r_N / μ_N, 0)` and
`Pᵢ = (r_N / (μ_N + β₁ Aᵢ), Aᵢ)`, where `A₁ ≤ A₂` are the roots of `a A² + b A + c = 0` with
`a = β₁ r_A / K_A`, `b = l_A (β₁th - β₁)` and `c = r_N (β₃ - β₃th)`.

A forward solution has two-sided derivative given by the field at every `t ≥ 0`. A point is
locally asymptotically stable if it is Lyapunov stable and attracts every forward solution that
starts close enough to it; its basin is the set of initial states from which every forward
solution converges to it; it is globally asymptotically stable on a set `S` if it is locally
asymptotically stable and `S` lies in its basin.

1. (Cure.) If `β₃ > β₃th` and `β₁ < β₁Δth`, then `P₀` is the only equilibrium in `Q`, and it is
   globally asymptotically stable on `Q`.
2. (Bistability.) If `β₃ > β₃th` and `β₁ > β₁Δth`, then `0 < A₁ < A₂`, the equilibria in `Q` are
   exactly `P₀`, `P₁` and `P₂`, `P₀` and `P₂` are locally asymptotically stable, and `P₁` is a
   saddle (its Jacobian has negative determinant). Its stable set `W = basin P₁ ∩ Q` is the
   separatrix between the basins of `P₀` and `P₂`: every state of `Q` lies in the basin of one
   of the three equilibria; the basins of `P₀` and `P₂` are relatively open in `Q`; `W` is the
   set of points of `Q` in the closure of both of them; and `W` is a curve through `P₁`, the
   image of an interval `I` having `0` in its interior under a map `γ` continuous and injective
   on `I` with `γ 0 = P₁`.
3. (Cancer.) If `β₃ < β₃th`, then the equilibria in `Q` are exactly `P₀` and `P₂`, and `P₂` is
   globally asymptotically stable on the states of `Q` with `A > 0`.

Source: A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights
from a toy model*, arXiv:1604.08921 (2016), Section 3.1 (cases I–III) and Section 3.3,
Theorem 1. -/
public theorem equilibrium_regimes (p : Params) :
    (p.β₃th < p.β₃ → p.β₁ < p.β₁Δth →
      (∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), p.field x = 0 ↔ x = p.P₀) ∧
        p.IsGloballyAsymptoticallyStableOn (Set.Ici 0) p.P₀) ∧
    (p.β₃th < p.β₃ → p.β₁Δth < p.β₁ →
      (∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), p.field x = 0 ↔ x = p.P₀ ∨ x = p.P₁ ∨ x = p.P₂) ∧
        0 < p.A₁ ∧ p.A₁ < p.A₂ ∧
        p.IsLocallyAsymptoticallyStable p.P₀ ∧ p.IsLocallyAsymptoticallyStable p.P₂ ∧
        (p.jacobian p.P₁).det < 0 ∧
        Set.Ici 0 ⊆ p.basin p.P₀ ∪ p.basin p.P₁ ∪ p.basin p.P₂ ∧
        (∃ U V : Set (Fin 2 → ℝ), IsOpen U ∧ IsOpen V ∧
          p.basin p.P₀ ∩ Set.Ici 0 = U ∩ Set.Ici 0 ∧ p.basin p.P₂ ∩ Set.Ici 0 = V ∩ Set.Ici 0) ∧
        p.basin p.P₁ ∩ Set.Ici 0 =
          Set.Ici 0 ∩ closure (p.basin p.P₀ ∩ Set.Ici 0) ∩ closure (p.basin p.P₂ ∩ Set.Ici 0) ∧
        ∃ γ : ℝ → Fin 2 → ℝ, ∃ I : Set ℝ, I.OrdConnected ∧ (0 : ℝ) ∈ interior I ∧
          ContinuousOn γ I ∧ Set.InjOn γ I ∧ γ 0 = p.P₁ ∧ γ '' I = p.basin p.P₁ ∩ Set.Ici 0) ∧
    (p.β₃ < p.β₃th →
      (∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), p.field x = 0 ↔ x = p.P₀ ∨ x = p.P₂) ∧
        p.IsGloballyAsymptoticallyStableOn {x | 0 ≤ x ∧ 0 < x 1} p.P₂) := by
  refine ⟨fun h₃ h₁ => ?_, fun h₃ h₁ => ?_, fun h₃ => ?_⟩
  · have he := (p.equilibria_regime_one h₃ h₁).2
    refine ⟨fun x hx => he x (hx 1), p.isLocallyAsymptoticallyStable_P₀ h₃, ?_⟩
    intro z hz x hx hxz
    obtain ⟨e, heQ, heq, hlim⟩ := limit_eqm hx (hxz ▸ hz)
    rwa [(he e (heQ 1)).mp heq] at hlim
  · obtain ⟨ha, hlt, hd, he, -⟩ := p.equilibria_regime_two h₃ h₁
    exact ⟨fun x hx => he x (hx 1), ha, hlt, p.isLocallyAsymptoticallyStable_P₀ h₃,
      p.isLocallyAsymptoticallyStable_P₂ hd (ha.trans hlt), (p.jacobian_P₁ hd ha).2.2.1,
      three_basins h₃ h₁, bistable_geometry h₃ h₁⟩
  · obtain ⟨-, ha, hd, he, -⟩ := p.equilibria_regime_three h₃
    refine ⟨fun x hx => he x (hx 1), p.isLocallyAsymptoticallyStable_P₂ hd ha, ?_⟩
    rintro z ⟨hz, hA⟩ x hx rfl
    obtain ⟨e, heQ, heq, hlim⟩ := limit_eqm hx hz
    rcases (he e (heQ 1)).mp heq with rfl | rfl
    · exact False.elim (not_limit_P₀ h₃ hx hA hlim)
    · exact hlim

end WantedExt.Biology.CancerGenomics.ConstantInfluxCompetitionWanted
