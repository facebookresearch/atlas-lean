/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.Order.Group.Indicator
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Glioma under chemotherapy and anti-angiogenic therapy: the glioma-free equilibrium

Hanum, Susyanto and Ertiningsih model glial cells `g₁`, chemotherapy-sensitive glioma cells
`g₂`, resistant glioma cells `g₃`, endothelial cells `g₄`, neurons `g₅`, the chemotherapy agent
`q` and the anti-angiogenic agent `y` by the nondimensional system (3) of the source (see
`Params.field`), with the Heaviside function `F` and the kill rates
`d_i(g₄, y) = d_{i0} + d_{i1} g₄ + d_{i2} y`. Without cells the agents settle at `q₀ = φ / ψ`
and `y₀ = δ / γ`, which gives the glioma-free equilibrium `E₀ = (0, 0, 0, 0, 0, q₀, y₀)`.

In the variable order `g₁, g₂, g₃, g₄, g₅, q, y` the Jacobian at `E₀` is lower triangular, so its
eigenvalues are its diagonal entries `p₁ - d₁(0, y₀) q₀ / a₁`, `p₂ - u - ρ - d₂(0, y₀) q₀ / a₂`,
`p₃ - ρ`, `p₄ - d₄ y₀ / a₄`, `-d₅(0, y₀) q₀ / a₅`, `-ψ` and `-γ`. For positive infusion and
clearance rates `φ, ψ, δ, γ`, positive Holling constants and `d₅(0, y₀) > 0`, the first four are
the stability conditions of Teorema 3.1 of the source, and under them Lyapunov's indirect method
gives local exponential stability of `E₀`.

## Main definitions

* `Params`, `Params.d₁`, `Params.d₂`, `Params.d₅`, `Params.glialRate`, `Params.field`: the rates,
  the kill rates, the glial growth rate `g₁'` and the vector field.
* `Params.IsSolution`: forward solutions.
* `Params.q₀`, `Params.y₀`, `Params.gliomaFree`, `Params.jacobian`: the glioma-free equilibrium
  and the Jacobian there.

## Main results

* `Params.field_gliomaFree`: `E₀` is an equilibrium.
* `Params.hasFDerivAt_field`: the field is differentiable at `E₀` with derivative `jacobian`.
* `Params.jacobian_isLowerTriangular`, `Params.mem_spectrum_jacobian_iff`: the Jacobian is lower
  triangular and its eigenvalues are its seven diagonal entries.
* `Params.isHurwitz_jacobian_iff`: for `φ, ψ, γ, a₅ > 0` and `d₅(0, y₀) > 0`, the Jacobian is
  Hurwitz exactly when `p₁ < d₁(0, y₀) q₀ / a₁`, `p₂ - u - ρ < d₂(0, y₀) q₀ / a₂`, `p₃ < ρ` and
  `p₄ < d₄ y₀ / a₄`.
* `Params.gliomaFree_decay`: if moreover `δ > 0` and `a₁, a₂, a₄ ≠ 0`, under these four
  conditions forward solutions near `E₀` decay to it exponentially (Teorema 3.1). Local asymptotic
  stability follows in `GliomaCombinedTherapyStability`.
* `Params.p₄_lt_iff`: the endothelial condition in the source's form `δ > p₄ γ a₄ / d₄`.

## Implementation notes

States are vectors `x : Fin 7 → ℝ` with `x 0 = g₁`, …, `x 4 = g₅`, `x 5 = q`, `x 6 = y`, normed
by the maximum norm. The Heaviside function is `(Ioi 0).indicator 1`, which is `1` on positive
arguments and `0` otherwise, as in the source. Division by zero gives `0`. A forward solution has
a two-sided derivative given by the field at every time `t ≥ 0`; the stability results concern
such solutions and do not assert that they exist. The rates are arbitrary real numbers and each
theorem states the sign conditions it uses.

## References

* L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy and
  Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
  Section 2, system (3), and Section 3, Teorema 3.1.
  <https://doi.org/10.48550/arXiv.2308.11212>
-/

@[expose] public noncomputable section

open Set Filter Matrix
open scoped Topology

namespace Domains.Biology.CancerGenomics.GliomaCombinedTherapy

/-- **Parameters of the glioma model under chemotherapy and anti-angiogenic therapy.** The
nondimensional rates of the model: proliferation rates `p₁, …, p₄`, competition coefficients
`β₁, β₂, β₃`, the endothelial support `τ` of the glioma carrying capacity `1 + τ g₄`, the
chemotherapy-induced conversion rate `u` of sensitive into resistant glioma cells, the
anti-angiogenic removal rate `ρ` of glioma cells, the angiogenic signal `μ`, the neuron-loss
coefficient `α`, the chemotherapy kill coefficients `d₁₀, d₁₁, d₁₂`, `d₂₀, d₂₁, d₂₂` and
`d₅₀, d₅₁, d₅₂`, the anti-angiogenic kill rate `d₄`, the Holling type II constants
`a₁, a₂, a₄, a₅`, the infusion and clearance rates `φ, ψ` of the chemotherapy agent and `δ, γ` of
the anti-angiogenic agent, and the uptake rates `c₁, c₂, c₄, c₅`. The fields are arbitrary real
numbers; each theorem states the sign conditions it uses.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 2, system (3). -/
structure Params where
  /-- Proliferation rate of glial cells. -/
  p₁ : ℝ
  /-- Proliferation rate of chemotherapy-sensitive glioma cells. -/
  p₂ : ℝ
  /-- Proliferation rate of resistant glioma cells. -/
  p₃ : ℝ
  /-- Proliferation rate of endothelial cells. -/
  p₄ : ℝ
  /-- Competition of glioma cells against glial cells. -/
  β₁ : ℝ
  /-- Competition of glial cells against sensitive glioma cells. -/
  β₂ : ℝ
  /-- Competition of glial cells against resistant glioma cells. -/
  β₃ : ℝ
  /-- Endothelial support of the glioma carrying capacity `1 + τ g₄`. -/
  τ : ℝ
  /-- Chemotherapy-induced conversion rate of sensitive into resistant glioma cells. -/
  u : ℝ
  /-- Removal rate of glioma cells under anti-angiogenic therapy. -/
  ρ : ℝ
  /-- Production rate of endothelial cells driven by glioma cells. -/
  μ : ℝ
  /-- Neuron loss per unit decline of glial cells. -/
  α : ℝ
  /-- Chemotherapy kill rate on glial cells at `g₄ = y = 0`. -/
  d₁₀ : ℝ
  /-- Increase of the glial kill rate per unit of endothelial cells. -/
  d₁₁ : ℝ
  /-- Increase of the glial kill rate per unit of anti-angiogenic agent. -/
  d₁₂ : ℝ
  /-- Chemotherapy kill rate on sensitive glioma cells at `g₄ = y = 0`. -/
  d₂₀ : ℝ
  /-- Increase of the sensitive-glioma kill rate per unit of endothelial cells. -/
  d₂₁ : ℝ
  /-- Increase of the sensitive-glioma kill rate per unit of anti-angiogenic agent. -/
  d₂₂ : ℝ
  /-- Kill rate of endothelial cells by the anti-angiogenic agent. -/
  d₄ : ℝ
  /-- Chemotherapy kill rate on neurons at `g₄ = y = 0`. -/
  d₅₀ : ℝ
  /-- Increase of the neuron kill rate per unit of endothelial cells. -/
  d₅₁ : ℝ
  /-- Increase of the neuron kill rate per unit of anti-angiogenic agent. -/
  d₅₂ : ℝ
  /-- Holling type II constant for glial cells. -/
  a₁ : ℝ
  /-- Holling type II constant for sensitive glioma cells. -/
  a₂ : ℝ
  /-- Holling type II constant for endothelial cells. -/
  a₄ : ℝ
  /-- Holling type II constant for neurons. -/
  a₅ : ℝ
  /-- Infusion rate of the chemotherapy agent. -/
  φ : ℝ
  /-- Clearance rate of the chemotherapy agent. -/
  ψ : ℝ
  /-- Uptake rate of the chemotherapy agent by glial cells. -/
  c₁ : ℝ
  /-- Uptake rate of the chemotherapy agent by sensitive glioma cells. -/
  c₂ : ℝ
  /-- Uptake rate of the anti-angiogenic agent by endothelial cells. -/
  c₄ : ℝ
  /-- Uptake rate of the chemotherapy agent by neurons. -/
  c₅ : ℝ
  /-- Infusion rate of the anti-angiogenic agent. -/
  δ : ℝ
  /-- Clearance rate of the anti-angiogenic agent. -/
  γ : ℝ

namespace Params

variable (P : Params)

/-- **Chemotherapy kill rate on glial cells.** `d₁(g₄, y) = d₁₀ + d₁₁ g₄ + d₁₂ y`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 2, the rates `d_i(g₄, y)` below system (3). -/
def d₁ (g₄ y : ℝ) : ℝ := P.d₁₀ + P.d₁₁ * g₄ + P.d₁₂ * y

/-- **Chemotherapy kill rate on sensitive glioma cells.** `d₂(g₄, y) = d₂₀ + d₂₁ g₄ + d₂₂ y`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 2, the rates `d_i(g₄, y)` below system (3). -/
def d₂ (g₄ y : ℝ) : ℝ := P.d₂₀ + P.d₂₁ * g₄ + P.d₂₂ * y

/-- **Chemotherapy kill rate on neurons.** `d₅(g₄, y) = d₅₀ + d₅₁ g₄ + d₅₂ y`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 2, the rates `d_i(g₄, y)` below system (3). -/
def d₅ (g₄ y : ℝ) : ℝ := P.d₅₀ + P.d₅₁ * g₄ + P.d₅₂ * y

/-- **Glial growth rate.** At a state `x` with `g₁ = x 0`, `g₂ = x 1`, `g₃ = x 2`, `g₄ = x 3`,
`q = x 5` and `y = x 6`, the right-hand side
`g₁' = p₁ g₁ (1 - g₁) - β₁ g₁ (g₂ + g₃) - d₁(g₄, y) g₁ q / (a₁ + g₁)`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 2, system (3), first equation. -/
def glialRate (x : Fin 7 → ℝ) : ℝ :=
  P.p₁ * x 0 * (1 - x 0) - P.β₁ * x 0 * (x 1 + x 2) - P.d₁ (x 3) (x 6) * (x 0 * x 5 / (P.a₁ + x 0))

/-- **The vector field of the glioma model.** States are `x : Fin 7 → ℝ` with glial cells
`g₁ = x 0`, sensitive glioma cells `g₂ = x 1`, resistant glioma cells `g₃ = x 2`, endothelial
cells `g₄ = x 3`, neurons `g₅ = x 4`, chemotherapy agent `q = x 5` and anti-angiogenic agent
`y = x 6`. With the Heaviside function `F = (Ioi 0).indicator 1` (`F s = 1` for `s > 0` and
`F s = 0` for `s ≤ 0`) and `g₁' = glialRate x`, the field is

* `g₂' = p₂ g₂ (1 - (g₂ + g₃) / (1 + τ g₄)) - β₂ g₁ g₂ - u F(q) g₂ - ρ F(y) g₂ - k₂` with
  `k₂ = d₂(g₄, y) g₂ q / (a₂ + g₂)`,
* `g₃' = p₃ g₃ (1 - (g₂ + g₃) / (1 + τ g₄)) - β₃ g₁ g₃ + u F(q) g₂ - ρ F(y) g₃`,
* `g₄' = μ (g₂ + g₃) + p₄ g₄ (1 - g₄) - d₄ g₄ y / (a₄ + g₄)`,
* `g₅' = α g₁' F(-g₁') g₅ - d₅(g₄, y) g₅ q / (a₅ + g₅)`,
* `q' = φ - (ψ + c₁ g₁ / (a₁ + g₁) + c₂ g₂ / (a₂ + g₂) + c₅ g₅ / (a₅ + g₅)) q`,
* `y' = δ - (γ + c₄ g₄ / (a₄ + g₄)) y`.

Division by zero gives `0`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 2, system (3) and the Heaviside function (2). -/
def field (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![P.glialRate x,
    P.p₂ * x 1 * (1 - (x 1 + x 2) / (1 + P.τ * x 3)) - P.β₂ * x 0 * x 1
      - P.u * (Ioi 0).indicator 1 (x 5) * x 1 - P.ρ * (Ioi 0).indicator 1 (x 6) * x 1
      - P.d₂ (x 3) (x 6) * (x 1 * x 5 / (P.a₂ + x 1)),
    P.p₃ * x 2 * (1 - (x 1 + x 2) / (1 + P.τ * x 3)) - P.β₃ * x 0 * x 2
      + P.u * (Ioi 0).indicator 1 (x 5) * x 1 - P.ρ * (Ioi 0).indicator 1 (x 6) * x 2,
    P.μ * (x 1 + x 2) + P.p₄ * x 3 * (1 - x 3) - P.d₄ * (x 3 * x 6 / (P.a₄ + x 3)),
    P.α * P.glialRate x * (Ioi 0).indicator 1 (-P.glialRate x) * x 4
      - P.d₅ (x 3) (x 6) * (x 4 * x 5 / (P.a₅ + x 4)),
    P.φ - (P.ψ + P.c₁ * (x 0 / (P.a₁ + x 0)) + P.c₂ * (x 1 / (P.a₂ + x 1))
      + P.c₅ * (x 4 / (P.a₅ + x 4))) * x 5,
    P.δ - (P.γ + P.c₄ * (x 3 / (P.a₄ + x 3))) * x 6]

/-- **Forward solutions.** `x` solves the glioma model on `[0, ∞)`: at every `t ≥ 0` it has
two-sided derivative `field (x t)`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 2, system (3) with initial values at `t = 0`. -/
def IsSolution (x : ℝ → Fin 7 → ℝ) : Prop := ∀ t, 0 ≤ t → HasDerivAt x (P.field (x t)) t

/-- **Chemotherapy level without cells.** `q₀ = φ / ψ`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.1, the equilibrium `E₀`. -/
def q₀ : ℝ := P.φ / P.ψ

/-- **Anti-angiogenic level without cells.** `y₀ = δ / γ`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.1, the equilibrium `E₀`. -/
def y₀ : ℝ := P.δ / P.γ

/-- **The glioma-free equilibrium** `E₀ = (0, 0, 0, 0, 0, q₀, y₀)`: no cells, with both
agents at their cell-free levels.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.1, the equilibrium `E₀`. -/
def gliomaFree : Fin 7 → ℝ := ![0, 0, 0, 0, 0, P.q₀, P.y₀]

/-- **The Jacobian at the glioma-free equilibrium.** In the variable order
`g₁, g₂, g₃, g₄, g₅, q, y`, the lower-triangular matrix with diagonal
`p₁ - d₁(0, y₀) q₀ / a₁`, `p₂ - u - ρ - d₂(0, y₀) q₀ / a₂`, `p₃ - ρ`, `p₄ - d₄ y₀ / a₄`,
`-d₅(0, y₀) q₀ / a₅`, `-ψ`, `-γ` and off-diagonal entries `u` (row `g₃`, column `g₂`),
`μ` (row `g₄`, columns `g₂, g₃`), `-c₁ q₀ / a₁`, `-c₂ q₀ / a₂`, `-c₅ q₀ / a₅` (row `q`,
columns `g₁, g₂, g₅`) and `-c₄ y₀ / a₄` (row `y`, column `g₄`).

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, proof of Teorema 3.1 (the matrix `Df(E₀)`). -/
def jacobian : Matrix (Fin 7) (Fin 7) ℝ :=
  !![P.p₁ - P.d₁ 0 P.y₀ * P.q₀ / P.a₁, 0, 0, 0, 0, 0, 0;
    0, P.p₂ - P.u - P.ρ - P.d₂ 0 P.y₀ * P.q₀ / P.a₂, 0, 0, 0, 0, 0;
    0, P.u, P.p₃ - P.ρ, 0, 0, 0, 0;
    0, P.μ, P.μ, P.p₄ - P.d₄ * P.y₀ / P.a₄, 0, 0, 0;
    0, 0, 0, 0, -(P.d₅ 0 P.y₀ * P.q₀ / P.a₅), 0, 0;
    -(P.c₁ * P.q₀ / P.a₁), -(P.c₂ * P.q₀ / P.a₂), 0, 0, -(P.c₅ * P.q₀ / P.a₅), -P.ψ, 0;
    0, 0, 0, -(P.c₄ * P.y₀ / P.a₄), 0, 0, -P.γ]

/-! ### The equilibrium and the Jacobian -/

/-- **`E₀` is an equilibrium.** If `ψ ≠ 0` and `γ ≠ 0`, the field vanishes at the glioma-free
equilibrium `E₀ = (0, 0, 0, 0, 0, φ / ψ, δ / γ)`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.1, the equilibrium `E₀`. -/
theorem field_gliomaFree (hψ : P.ψ ≠ 0) (hγ : P.γ ≠ 0) : P.field P.gliomaFree = 0 := by
  funext i
  fin_cases i <;> simp [field, glialRate, gliomaFree, q₀, y₀] <;> field_simp <;> ring

/-- **The Jacobian at `E₀` is lower triangular** in the variable order
`g₁, g₂, g₃, g₄, g₅, q, y`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, proof of Teorema 3.1. -/
theorem jacobian_isLowerTriangular : P.jacobian.IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  fin_cases i <;> fin_cases j <;> simp_all [jacobian]

/-- **Eigenvalues of the Jacobian at `E₀`.** A real number `μ` is an eigenvalue of the
Jacobian `Df(E₀)` exactly when it is one of `p₁ - d₁(0, y₀) q₀ / a₁`,
`p₂ - u - ρ - d₂(0, y₀) q₀ / a₂`, `p₃ - ρ`, `p₄ - d₄ y₀ / a₄`, `-d₅(0, y₀) q₀ / a₅`, `-ψ`
and `-γ`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, proof of Teorema 3.1 (the eigenvalues `λ₁, …, λ₇`). -/
theorem mem_spectrum_jacobian_iff (μ : ℝ) :
    μ ∈ spectrum ℝ P.jacobian ↔
      μ = P.p₁ - P.d₁ 0 P.y₀ * P.q₀ / P.a₁ ∨ μ = P.p₂ - P.u - P.ρ - P.d₂ 0 P.y₀ * P.q₀ / P.a₂ ∨
        μ = P.p₃ - P.ρ ∨ μ = P.p₄ - P.d₄ * P.y₀ / P.a₄ ∨ μ = -(P.d₅ 0 P.y₀ * P.q₀ / P.a₅) ∨
          μ = -P.ψ ∨ μ = -P.γ := by
  rw [P.jacobian_isLowerTriangular.mem_spectrum_iff]
  simp only [Fin.exists_fin_succ]
  simp [jacobian, eq_comm]

/-- **Linear stability of `E₀`.** Suppose `φ, ψ, γ, a₅ > 0` and `d₅(0, y₀) > 0`. Then the
Jacobian at the glioma-free equilibrium is Hurwitz (every complex eigenvalue has negative real
part) exactly when

`p₁ < d₁(0, y₀) q₀ / a₁`, `p₂ - u - ρ < d₂(0, y₀) q₀ / a₂`, `p₃ < ρ` and `p₄ < d₄ y₀ / a₄`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, Teorema 3.1 and its proof (`λ₁, …, λ₄ < 0`, with `λ₅, λ₆, λ₇ < 0`
from positivity). -/
theorem isHurwitz_jacobian_iff (hφ : 0 < P.φ) (hψ : 0 < P.ψ) (hγ : 0 < P.γ) (ha₅ : 0 < P.a₅)
    (hd₅ : 0 < P.d₅ 0 P.y₀) :
    P.jacobian.IsHurwitz ↔
      P.p₁ < P.d₁ 0 P.y₀ * P.q₀ / P.a₁ ∧ P.p₂ - P.u - P.ρ < P.d₂ 0 P.y₀ * P.q₀ / P.a₂ ∧
        P.p₃ < P.ρ ∧ P.p₄ < P.d₄ * P.y₀ / P.a₄ := by
  have hq : 0 < P.q₀ := div_pos hφ hψ
  have h5 : 0 < P.d₅ 0 P.y₀ * P.q₀ / P.a₅ := by positivity
  rw [P.jacobian_isLowerTriangular.isHurwitz_iff]
  have e0 : P.jacobian 0 0 = P.p₁ - P.d₁ 0 P.y₀ * P.q₀ / P.a₁ := rfl
  have e1 : P.jacobian 1 1 = P.p₂ - P.u - P.ρ - P.d₂ 0 P.y₀ * P.q₀ / P.a₂ := rfl
  have e2 : P.jacobian 2 2 = P.p₃ - P.ρ := rfl
  have e3 : P.jacobian 3 3 = P.p₄ - P.d₄ * P.y₀ / P.a₄ := rfl
  have e4 : P.jacobian 4 4 = -(P.d₅ 0 P.y₀ * P.q₀ / P.a₅) := rfl
  have e5 : P.jacobian 5 5 = -P.ψ := rfl
  have e6 : P.jacobian 6 6 = -P.γ := rfl
  constructor
  · intro h
    exact ⟨by linarith [h 0], by linarith [h 1], by linarith [h 2], by linarith [h 3]⟩
  · rintro ⟨h1, h2, h3, h4⟩ i
    fin_cases i
    · change P.jacobian 0 0 < 0; linarith
    · change P.jacobian 1 1 < 0; linarith
    · change P.jacobian 2 2 < 0; linarith
    · change P.jacobian 3 3 < 0; linarith
    · change P.jacobian 4 4 < 0; linarith
    · change P.jacobian 5 5 < 0; linarith
    · change P.jacobian 6 6 < 0; linarith

/-! ### Linearization at the glioma-free equilibrium -/

-- A factor that is only continuous may multiply a function vanishing at the base point: holding
-- that factor fixed changes the product by `o(‖y - x‖)`.
private theorem hasFDerivAt_mul_of_eq_zero {g r : (Fin 7 → ℝ) → ℝ}
    {r' : (Fin 7 → ℝ) →L[ℝ] ℝ} {x : Fin 7 → ℝ} (hg : ContinuousAt g x)
    (hr : HasFDerivAt r r' x) (hr0 : r x = 0) :
    HasFDerivAt (fun y => g y * r y) (g x • r') x := by
  have hg0 : (fun y => g y - g x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (by
      simpa only [sub_self] using hg.tendsto.sub (tendsto_const_nhds (x := g x)))
  have hrO : r =O[𝓝 x] (fun y => ‖y - x‖) := by
    simpa only [hr0, sub_zero] using hr.isBigO_sub.norm_right
  have he : (fun y => (g y - g x) * r y) =o[𝓝 x] (fun y => y - x) :=
    (by simpa only [one_mul] using hg0.mul_isBigO hrO :
      (fun y => (g y - g x) * r y) =o[𝓝 x] (fun y => ‖y - x‖)).of_norm_right
  rw [hasFDerivAt_iff_isLittleO]
  refine (he.add (hr.const_mul (g x)).isLittleO).congr_left fun y => ?_
  simp only [hr0, mul_zero]
  ring

-- The Heaviside factor `F (x i)` is locally constant near a state with `x i > 0`.
private theorem continuousAt_heaviside {x : Fin 7 → ℝ} {i : Fin 7} (hx : 0 < x i) :
    ContinuousAt (fun y : Fin 7 → ℝ => (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (y i)) x := by
  refine continuousAt_const.congr (f := fun _ => (1 : ℝ)) ?_
  filter_upwards [(continuous_apply i).continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
  simp [Set.indicator_of_mem (Set.mem_Ioi.2 hy)]

-- `t F(-t) = min t 0`.
private theorem mul_heaviside_neg (t : ℝ) :
    t * (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (-t) = min t 0 := by
  by_cases ht : t < 0
  · rw [Set.indicator_of_mem (show -t ∈ Ioi 0 by simpa using ht), min_eq_left ht.le]
    simp
  · rw [Set.indicator_of_notMem (show -t ∉ Ioi 0 by simpa using ht),
      min_eq_right (not_lt.1 ht)]
    simp

/-- **Linearization at `E₀`.** If `φ, ψ, δ, γ > 0` and `a₁, a₂, a₄, a₅ ≠ 0`, the field is
differentiable at the glioma-free equilibrium with derivative `jacobian`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, proof of Teorema 3.1 (the matrix `Df(E₀)`). -/
theorem hasFDerivAt_field (hφ : 0 < P.φ) (hψ : 0 < P.ψ) (hδ : 0 < P.δ) (hγ : 0 < P.γ)
    (ha₁ : P.a₁ ≠ 0) (ha₂ : P.a₂ ≠ 0) (ha₄ : P.a₄ ≠ 0) (ha₅ : P.a₅ ≠ 0) :
    HasFDerivAt P.field (LinearMap.toContinuousLinearMap (Matrix.toLin' P.jacobian))
      P.gliomaFree := by
  -- Near `E₀` the Heaviside factors are `1` since `q₀, y₀ > 0`. Each cell component is a cell
  -- variable times a factor continuous at `E₀`; the neuron factor contains
  -- `g₁' F(-g₁') = min g₁' 0`, which is continuous but not differentiable.
  have hq : 0 < P.q₀ := div_pos hφ hψ
  have hy : 0 < P.y₀ := div_pos hδ hγ
  have hφq : P.φ = P.ψ * P.q₀ := by rw [q₀]; field_simp
  have hδy : P.δ = P.γ * P.y₀ := by rw [y₀]; field_simp
  have hF5 : ContinuousAt (fun z : Fin 7 → ℝ => (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (z 5))
      P.gliomaFree :=
    continuousAt_heaviside (by simpa [gliomaFree] using hq)
  have hF6 : ContinuousAt (fun z : Fin 7 → ℝ => (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (z 6))
      P.gliomaFree :=
    continuousAt_heaviside (by simpa [gliomaFree] using hy)
  have v5 : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) P.q₀ = (1 : ℝ) := by
    simp [Set.indicator_of_mem (Set.mem_Ioi.2 hq)]
  have v6 : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) P.y₀ = (1 : ℝ) := by
    simp [Set.indicator_of_mem (Set.mem_Ioi.2 hy)]
  have hπ (i : Fin 7) : HasFDerivAt (fun z : Fin 7 → ℝ => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i) P.gliomaFree :=
    hasFDerivAt_apply i _
  have cp (i : Fin 7) : ContinuousAt (fun z : Fin 7 → ℝ => z i) P.gliomaFree :=
    (continuous_apply i).continuousAt
  have cc (c : ℝ) : ContinuousAt (fun _ : Fin 7 → ℝ => c) P.gliomaFree := continuousAt_const
  have h1ne : P.a₁ + P.gliomaFree 0 ≠ 0 := by simpa [gliomaFree] using ha₁
  have h2ne : P.a₂ + P.gliomaFree 1 ≠ 0 := by simpa [gliomaFree] using ha₂
  have h4ne : P.a₄ + P.gliomaFree 3 ≠ 0 := by simpa [gliomaFree] using ha₄
  have h5ne : P.a₅ + P.gliomaFree 4 ≠ 0 := by simpa [gliomaFree] using ha₅
  have hτne : 1 + P.τ * P.gliomaFree 3 ≠ 0 := by simp [gliomaFree]
  have hd₁ : ContinuousAt (fun z : Fin 7 → ℝ => P.d₁ (z 3) (z 6)) P.gliomaFree :=
    ((cc _).fun_add ((cc _).fun_mul (cp 3))).fun_add ((cc _).fun_mul (cp 6))
  have hd₂ : ContinuousAt (fun z : Fin 7 → ℝ => P.d₂ (z 3) (z 6)) P.gliomaFree :=
    ((cc _).fun_add ((cc _).fun_mul (cp 3))).fun_add ((cc _).fun_mul (cp 6))
  have hd₅ : ContinuousAt (fun z : Fin 7 → ℝ => P.d₅ (z 3) (z 6)) P.gliomaFree :=
    ((cc _).fun_add ((cc _).fun_mul (cp 3))).fun_add ((cc _).fun_mul (cp 6))
  have hr : ContinuousAt (fun z : Fin 7 → ℝ => (z 1 + z 2) / (1 + P.τ * z 3)) P.gliomaFree :=
    ((cp 1).fun_add (cp 2)).div₀ ((cc _).fun_add ((cc _).fun_mul (cp 3))) hτne
  have hglial : ContinuousAt (fun z => P.glialRate z) P.gliomaFree :=
    ((((cc _).fun_mul (cp 0)).fun_mul ((cc _).fun_sub (cp 0))).fun_sub
      (((cc _).fun_mul (cp 0)).fun_mul ((cp 1).fun_add (cp 2)))).fun_sub
      (hd₁.fun_mul (((cp 0).fun_mul (cp 5)).div₀ ((cc _).fun_add (cp 0)) h1ne))
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · -- `g₁' = r₁ g₁`
    have hc : ContinuousAt (fun z : Fin 7 → ℝ => P.p₁ * (1 - z 0) - P.β₁ * (z 1 + z 2)
        - P.d₁ (z 3) (z 6) * (z 5 / (P.a₁ + z 0))) P.gliomaFree :=
      (((cc _).fun_mul ((cc _).fun_sub (cp 0))).fun_sub
        ((cc _).fun_mul ((cp 1).fun_add (cp 2)))).fun_sub
        (hd₁.fun_mul ((cp 5).div₀ ((cc _).fun_add (cp 0)) h1ne))
    refine HasFDerivAt.congr_of_eventuallyEq
      ((hasFDerivAt_mul_of_eq_zero hc (hπ 0) rfl).congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jacobian, dotProduct, Fin.sum_univ_succ, mul_div_assoc, gliomaFree]
    · simp [field, glialRate]
      ring
  · -- `g₂' = r₂ g₂`
    have hc : ContinuousAt (fun z : Fin 7 → ℝ => P.p₂ * (1 - (z 1 + z 2) / (1 + P.τ * z 3))
        - P.β₂ * z 0 - P.u * (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (z 5)
        - P.ρ * (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (z 6)
        - P.d₂ (z 3) (z 6) * (z 5 / (P.a₂ + z 1))) P.gliomaFree :=
      (((((cc _).fun_mul ((cc _).fun_sub hr)).fun_sub ((cc _).fun_mul (cp 0))).fun_sub
        ((cc _).fun_mul hF5)).fun_sub ((cc _).fun_mul hF6)).fun_sub
        (hd₂.fun_mul ((cp 5).div₀ ((cc _).fun_add (cp 1)) h2ne))
    refine HasFDerivAt.congr_of_eventuallyEq
      ((hasFDerivAt_mul_of_eq_zero hc (hπ 1) rfl).congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jacobian, dotProduct, Fin.sum_univ_succ, mul_div_assoc, gliomaFree, v5, v6]
    · simp [field]
      ring
  · -- `g₃' = r₃ g₃ + u F(q) g₂`
    have hc : ContinuousAt (fun z : Fin 7 → ℝ => P.p₃ * (1 - (z 1 + z 2) / (1 + P.τ * z 3))
        - P.β₃ * z 0 - P.ρ * (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (z 6)) P.gliomaFree :=
      (((cc _).fun_mul ((cc _).fun_sub hr)).fun_sub ((cc _).fun_mul (cp 0))).fun_sub
        ((cc _).fun_mul hF6)
    have hc' : ContinuousAt (fun z : Fin 7 → ℝ => P.u * (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (z 5))
        P.gliomaFree :=
      (cc _).fun_mul hF5
    refine HasFDerivAt.congr_of_eventuallyEq
      (((hasFDerivAt_mul_of_eq_zero hc (hπ 2) rfl).add
        (hasFDerivAt_mul_of_eq_zero hc' (hπ 1) rfl)).congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jacobian, dotProduct, Fin.sum_univ_succ, mul_div_assoc, gliomaFree, v5, v6]
      ring
    · simp [field]
      ring
  · -- `g₄' = μ g₂ + μ g₃ + r₄ g₄`
    have hc : ContinuousAt (fun z : Fin 7 → ℝ => P.p₄ * (1 - z 3) - P.d₄ * (z 6 / (P.a₄ + z 3)))
        P.gliomaFree :=
      ((cc _).fun_mul ((cc _).fun_sub (cp 3))).fun_sub
        ((cc _).fun_mul ((cp 6).div₀ ((cc _).fun_add (cp 3)) h4ne))
    refine HasFDerivAt.congr_of_eventuallyEq
      (((((hπ 1).const_mul P.μ).add ((hπ 2).const_mul P.μ)).add
        (hasFDerivAt_mul_of_eq_zero hc (hπ 3) rfl)).congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jacobian, dotProduct, Fin.sum_univ_succ, mul_div_assoc, gliomaFree]
      ring
    · simp [field]
      ring
  · -- `g₅' = r₅ g₅` with `g₁' F(-g₁') = min g₁' 0`
    have hc : ContinuousAt (fun z : Fin 7 → ℝ => P.α * min (P.glialRate z) 0
        - P.d₅ (z 3) (z 6) * (z 5 / (P.a₅ + z 4))) P.gliomaFree :=
      ((cc _).fun_mul ((continuous_id.min continuous_const).continuousAt.comp hglial)).fun_sub
        (hd₅.fun_mul ((cp 5).div₀ ((cc _).fun_add (cp 4)) h5ne))
    refine HasFDerivAt.congr_of_eventuallyEq
      ((hasFDerivAt_mul_of_eq_zero hc (hπ 4) rfl).congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jacobian, dotProduct, Fin.sum_univ_succ, mul_div_assoc, gliomaFree, glialRate]
    · simp only [field]
      simp [mul_assoc, mul_heaviside_neg]
      ring
  · -- `q' = -ψ (q - q₀) - c₁ q / (a₁ + g₁) g₁ - c₂ q / (a₂ + g₂) g₂ - c₅ q / (a₅ + g₅) g₅`
    have h1 : ContinuousAt (fun z : Fin 7 → ℝ => -(P.c₁ * (z 5 / (P.a₁ + z 0)))) P.gliomaFree :=
      ((cc _).fun_mul ((cp 5).div₀ ((cc _).fun_add (cp 0)) h1ne)).fun_neg
    have h2 : ContinuousAt (fun z : Fin 7 → ℝ => -(P.c₂ * (z 5 / (P.a₂ + z 1)))) P.gliomaFree :=
      ((cc _).fun_mul ((cp 5).div₀ ((cc _).fun_add (cp 1)) h2ne)).fun_neg
    have h5 : ContinuousAt (fun z : Fin 7 → ℝ => -(P.c₅ * (z 5 / (P.a₅ + z 4)))) P.gliomaFree :=
      ((cc _).fun_mul ((cp 5).div₀ ((cc _).fun_add (cp 4)) h5ne)).fun_neg
    refine HasFDerivAt.congr_of_eventuallyEq
      ((((((hπ 5).sub_const P.q₀).const_mul (-P.ψ)).add
        (hasFDerivAt_mul_of_eq_zero h1 (hπ 0) rfl)).add
        (hasFDerivAt_mul_of_eq_zero h2 (hπ 1) rfl)).add
        (hasFDerivAt_mul_of_eq_zero h5 (hπ 4) rfl) |>.congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jacobian, dotProduct, Fin.sum_univ_succ, mul_div_assoc, gliomaFree]
      ring
    · simp [field, hφq]
      ring
  · -- `y' = -γ (y - y₀) - c₄ y / (a₄ + g₄) g₄`
    have h4 : ContinuousAt (fun z : Fin 7 → ℝ => -(P.c₄ * (z 6 / (P.a₄ + z 3)))) P.gliomaFree :=
      ((cc _).fun_mul ((cp 6).div₀ ((cc _).fun_add (cp 3)) h4ne)).fun_neg
    refine HasFDerivAt.congr_of_eventuallyEq
      (((((hπ 6).sub_const P.y₀).const_mul (-P.γ)).add
        (hasFDerivAt_mul_of_eq_zero h4 (hπ 3) rfl)).congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jacobian, dotProduct, Fin.sum_univ_succ, mul_div_assoc, gliomaFree]
      ring
    · simp [field, hδy]
      ring

/-! ### Local stability of the glioma-free equilibrium -/

/-- **Local exponential stability of the glioma-free equilibrium.** Suppose `φ, ψ, δ, γ > 0`,
`a₁, a₂, a₄ ≠ 0`, `a₅ > 0`, `d₅(0, y₀) > 0` and

`p₁ < d₁(0, y₀) q₀ / a₁`, `p₂ - u - ρ < d₂(0, y₀) q₀ / a₂`, `p₃ < ρ` and `p₄ < d₄ y₀ / a₄`.

Then there are `r, C, κ > 0` such that every forward solution `x` with `‖x 0 - E₀‖ < r`
satisfies `‖x t - E₀‖ ≤ C e^{-κ t} ‖x 0 - E₀‖` for all `t ≥ 0`. The statement concerns forward
solutions and does not assert that they exist.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, Teorema 3.1. -/
theorem gliomaFree_decay (hφ : 0 < P.φ) (hψ : 0 < P.ψ) (hδ : 0 < P.δ) (hγ : 0 < P.γ)
    (ha₁ : P.a₁ ≠ 0) (ha₂ : P.a₂ ≠ 0) (ha₄ : P.a₄ ≠ 0) (ha₅ : 0 < P.a₅)
    (hd₅ : 0 < P.d₅ 0 P.y₀) (h₁ : P.p₁ < P.d₁ 0 P.y₀ * P.q₀ / P.a₁)
    (h₂ : P.p₂ - P.u - P.ρ < P.d₂ 0 P.y₀ * P.q₀ / P.a₂) (h₃ : P.p₃ < P.ρ)
    (h₄ : P.p₄ < P.d₄ * P.y₀ / P.a₄) :
    ∃ r C κ : ℝ, 0 < r ∧ 0 < C ∧ 0 < κ ∧ ∀ x : ℝ → Fin 7 → ℝ, P.IsSolution x →
      ‖x 0 - P.gliomaFree‖ < r → ∀ t, 0 ≤ t →
        ‖x t - P.gliomaFree‖ ≤ C * Real.exp (-(κ * t)) * ‖x 0 - P.gliomaFree‖ :=
  MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
    (P.field_gliomaFree hψ.ne' hγ.ne') (P.hasFDerivAt_field hφ hψ hδ hγ ha₁ ha₂ ha₄ ha₅.ne')
    ((P.isHurwitz_jacobian_iff hφ hψ hγ ha₅ hd₅).2 ⟨h₁, h₂, h₃, h₄⟩)

/-- **The endothelial condition as a lower bound on the anti-angiogenic infusion.** For
`γ, a₄, d₄ > 0`, the fourth stability condition `p₄ < d₄ y₀ / a₄` is equivalent to
`δ > p₄ γ a₄ / d₄`.

Source: L. Hanum, N. Susyanto and D. Ertiningsih, *Mathematical Model of the Impact of Chemotherapy
and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth*, arXiv:2308.11212 (2023),
Section 3.2, Teorema 3.1 (the condition `δ > p₄ γ a₄ / d₄`). -/
theorem p₄_lt_iff (hγ : 0 < P.γ) (ha₄ : 0 < P.a₄) (hd₄ : 0 < P.d₄) :
    P.p₄ < P.d₄ * P.y₀ / P.a₄ ↔ P.p₄ * P.γ * P.a₄ / P.d₄ < P.δ := by
  rw [y₀, lt_div_iff₀ ha₄, div_lt_iff₀ hd₄, mul_div_assoc', lt_div_iff₀ hγ]
  constructor <;> intro h <;> linarith

end Params

end Domains.Biology.CancerGenomics.GliomaCombinedTherapy
