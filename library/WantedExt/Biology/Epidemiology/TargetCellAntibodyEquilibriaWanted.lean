/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Equilibria of the target-cell model with antibodies

The coordinates are target cells, infected cells, free virus and antibodies, in that order.
-/

public section

namespace WantedExt.Biology.Epidemiology.TargetCellAntibody

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLyapunovStableOn)

/-- **Equilibria with neutralizing and enhancing antibodies.** The ATLAS page states the
following for nonnegative states $(T,I,V,A)$. Take positive real parameters except that
$\beta_1 \ge 0$, with $\delta > \mu$. Write $\beta(A)=\beta_0+\beta_1 A$ and consider
$T'=\Lambda-\mu T-\beta(A)VT$, $I'=\beta(A)VT-\delta I$, $V'=\omega I-cV-bAV$ and
$A'=aVA-\sigma A$. Stability means Lyapunov stability relative to nonnegative initial states:
for every $\varepsilon>0$ there is $r>0$ such that solutions starting within $r$ of the
equilibrium stay within $\varepsilon$ of it in the maximum norm throughout every finite
forward interval on which they solve the system. Instability means failure of this property.

Put $R_0=\beta_0\omega\Lambda/(c\delta\mu)$, $V^{is}=(R_0-1)\mu/\beta_0$ and $V^t=\sigma/a$.
If $V^{is}>V^t$, then $R_0>1$ and both $(\Lambda/\mu,0,0,0)$ and
$(\delta c/(\omega\beta_0),(R_0-1)c\mu/(\omega\beta_0),V^{is},0)$ are unstable equilibria.
There is a unique positive root $A^f$ of
$\omega\beta(A)\Lambda=\delta(c+bA)(\mu+\beta(A)V^t)$. The unique equilibrium with $A>0$ is
$(\delta(c+bA^f)/(\omega\beta(A^f)),(c+bA^f)V^t/\omega,V^t,A^f)$.
When $\beta_1=0$ this is the only stable equilibrium and, writing $m=\mu+\beta_0 V^t$, equals
$(\Lambda/m,\beta_0\Lambda V^t/(\delta m),V^t,c\beta_0(V^{is}-V^t)/(bm))$.

Source: ATLAS, *Equilibria of the target-cell virus model with neutralizing and enhancing
antibodies* (items 1–4, including the page's corrected formulas), citing [A. Danchin,
O. Pagani-Azizi, G. Turinici and G. Yahiaoui, *COVID-19 Adaptive Humoral Immunity Models:
Weakly Neutralizing Versus Antibody-Disease Enhancement Scenarios*, Acta Biotheoretica 70
(2022), 23 (preprint §3, Assumptions 1–2, Propositions 1–2 and stability appendix)
(not read; unverified)][danchin2022humoral]. -/
theorem_wanted equilibria (Λ μ δ ω c b a σ β₀ β₁ : ℝ)
    (hΛ : 0 < Λ) (hμ : 0 < μ) (hδ : μ < δ) (hω : 0 < ω) (hc : 0 < c)
    (hb : 0 < b) (ha : 0 < a) (hσ : 0 < σ) (hβ₀ : 0 < β₀) (hβ₁ : 0 ≤ β₁) :
    let β (A : ℝ) := β₀ + β₁ * A
    let F : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x =>
      let incidence := β (x 3) * x 2 * x 0
      ![Λ - μ * x 0 - incidence, incidence - δ * x 1,
        ω * x 1 - c * x 2 - b * x 3 * x 2, a * x 2 * x 3 - σ * x 3]
    let D := Set.Ici (0 : Fin 4 → ℝ)
    let equilibrium (x : Fin 4 → ℝ) := x ∈ D ∧ F x = 0
    let R₀ := β₀ * ω * Λ / (c * δ * μ)
    let Vis := (R₀ - 1) * μ / β₀
    let Vt := σ / a
    let E₀ := ![Λ / μ, 0, 0, 0]
    let Eis := ![δ * c / (ω * β₀), (R₀ - 1) * c * μ / (ω * β₀), Vis, 0]
    let root (A : ℝ) := ω * β A * Λ = δ * (c + b * A) * (μ + β A * Vt)
    Vt < Vis → 1 < R₀ ∧
      equilibrium E₀ ∧ ¬ IsLyapunovStableOn F D E₀ ∧
      equilibrium Eis ∧ ¬ IsLyapunovStableOn F D Eis ∧
      ∃ Af > 0, root Af ∧ (∀ A > 0, root A → A = Af) ∧
        let Ef := ![δ * (c + b * Af) / (ω * β Af), (c + b * Af) * Vt / ω, Vt, Af]
        equilibrium Ef ∧ (∀ x, equilibrium x → 0 < x 3 → x = Ef) ∧
          (β₁ = 0 →
            let m := μ + β₀ * Vt
            Ef = ![Λ / m, β₀ * Λ * Vt / (δ * m), Vt, c * β₀ * (Vis - Vt) / (b * m)] ∧
            IsLyapunovStableOn F D Ef ∧ ∀ x, equilibrium x → IsLyapunovStableOn F D x → x = Ef)

end WantedExt.Biology.Epidemiology.TargetCellAntibody
