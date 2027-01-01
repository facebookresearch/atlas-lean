/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoSexWolbachia
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Boundary stability and the coexistence threshold in the two-sex Wolbachia model

The target combines forward invariance for the nine equations with the next-generation
calculation, boundary stability and endemic branches for the eight coupled equations.
The closed form of the egg-number ratio is proved in `WolbachiaParameters.eggNumberRatio_eq`.
The endemic stability observations in Section 4.3 are numerical, not analytic conclusions.
-/

public section

namespace WantedExt.Biology.Dynamics.TwoSexWolbachiaWanted

open Domains.Biology.Dynamics.TwoSexWolbachia
open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLocallyAsymptoticallyStableOn)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open Set

/-- **Backward-bifurcation threshold for Wolbachia in a two-sex mosquito model.** Use the
positive rates and capacity, female fraction $0<b_f<1$, male fraction $b_m=1-b_f$ and maternal
transmission $0\le v_w\le1$ of the two-sex model. Write $v_u=1-v_w$, $G_u,G_w$ for the
uninfected and infected egg numbers and $R=G_w/G_u$.

* Suppose $\mu_{fu}\le\mu_{fw}$ and $\mu_{mu}\le\mu_{mw}$. For nonnegative states, bound the
  totals of aquatic stages, unmated females, mated females (including sterile females) and
  males by $K_a$, $B=b_f\psi K_a/(\sigma+\mu_{fu})$, $\sigma B/\mu_{fu}$ and
  $b_m\psi K_a/\mu_{mu}$ respectively. Require $M_u+M_w>0$. Each such initial state has a
  unique forward solution of the nine equations, remaining in this region. Uniqueness concerns
  nonnegative times.
* For the eight coupled equations let $E(a,b)$ denote adult balance at uninfected and infected
  aquatic counts $a,b$. Put $C_i=K_a(1-1/G_i)$ for $G_i>1$. If $G_u>1$, the only nonnegative
  equilibrium with positive uninfected and zero infected aquatic counts is $E(C_u,0)$.
  At this state the spectral radius of the next-generation matrix in infected coordinate order
  $A_w,F_w,F_{pw},M_w$ equals $R$. This equilibrium is locally asymptotically stable for $R<1$.
  An equilibrium with the opposite composition exists exactly for $v_w=1$ and $G_w>1$;
  it is $E(0,C_w)$ and is locally asymptotically stable. Stability in real eight-space means
  Lyapunov stability and existence and convergence of forward solutions from nearby points.
* If male mortalities agree, nonnegative equilibria with both aquatic counts positive require
  $G_w>1$. Their aquatic total is $C_w$. For $G_w>1$ the ratio $r$ of infected to uninfected
  aquatic counts bijects these equilibria with the positive roots of
  $(v_u/v_w)r^2+(v_u/v_w-1)r+(1-R)/R=0$. The state is $E(a,ra)$ with $a=C_w/(1+r)$.
* For $v_w=1$ the only positive root is $(1-R)/R$ if $R<1$; there is none otherwise.
  For $1/2<v_w<1$, put $d=4v_uv_w<1$ and, when $R\ge d$, put
  $r_{\pm}=(2v_w-1\pm\sqrt{1-d/R})/(2v_u)$. There is no positive root below $d$, one double
  root at $d$, two roots $0<r_-<r_+$ for $d<R<1$, and only $r_+$ for $R\ge1$.

Source: [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes
for controlling mosquito-borne diseases*, arXiv (2017) (Section 2, Theorem 2.1 and its proof;
Sections 3.1–3.4, Eqs. 3.1–3.9; Theorems 4.1–4.2)][qu2017wolbachia]. The positive male
population restriction is not in Theorem 2.1. The source reports endemic stability numerically
(Section 4.3, Theorem 4.3); no assertion on basins of attraction is made. -/
theorem_wanted twoSexWolbachia_threshold (p : WolbachiaParameters) :
    let B := p.bf * p.ψ * p.Ka / (p.σ + p.μfu)
    let D : Set (Fin 9 → ℝ) := {x | 0 ≤ x ∧ x 0 + x 1 ≤ p.Ka ∧ x 2 + x 3 ≤ B ∧
      x 4 + x 5 + x 8 ≤ p.σ * B / p.μfu ∧ 0 < x 6 + x 7 ∧
      x 6 + x 7 ≤ (1 - p.bf) * p.ψ * p.Ka / p.μmu}
    let Gu := p.uninfectedEggNumber
    let Gw := p.infectedEggNumber
    let R := Gw / Gu
    let a₀ := p.Ka * (1 - 1 / Gu)
    let ac := p.Ka * (1 - 1 / Gw)
    let F : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 0, p.vw * p.φw * (1 - a₀ / p.Ka), 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    let V : Matrix (Fin 4) (Fin 4) ℝ :=
      !![p.μa + p.ψ, 0, 0, 0; -(p.bf * p.ψ), p.σ + p.μfw, 0, 0;
         0, -p.σ, p.μfw, 0; -((1 - p.bf) * p.ψ), 0, 0, p.μmw]
    let eqm := fun x => 0 ≤ x ∧ p.twoSexCoupledField x = 0
    let endemic := {x | eqm x ∧ 0 < x 0 ∧ 0 < x 1}
    let u := 1 - p.vw
    let roots : Set ℝ := {r | 0 < r ∧ u / p.vw * r ^ 2 + (u / p.vw - 1) * r + (1 - R) / R = 0}
    let d := 4 * u * p.vw
    let lo := (2 * p.vw - 1 - Real.sqrt (1 - d / R)) / (2 * u)
    let hi := (2 * p.vw - 1 + Real.sqrt (1 - d / R)) / (2 * u)
    (p.μfu ≤ p.μfw → p.μmu ≤ p.μmw → ∀ x ∈ D, ∃ y : ℝ → Fin 9 → ℝ,
      y 0 = x ∧ IsIntegralCurveOn y (fun _ => p.twoSexFieldWithSterile) (Ici 0) ∧
      MapsTo y (Ici 0) D ∧ ∀ z, z 0 = x →
        IsIntegralCurveOn z (fun _ => p.twoSexFieldWithSterile) (Ici 0) → EqOn z y (Ici 0)) ∧
    (1 < Gu → R0 F V = R ∧
      (∀ x, eqm x ∧ 0 < x 0 ∧ x 1 = 0 ↔ x = p.adultBalance a₀ 0) ∧
      (R < 1 → IsLocallyAsymptoticallyStableOn p.twoSexCoupledField univ (p.adultBalance a₀ 0))) ∧
    (∀ x, eqm x ∧ x 0 = 0 ∧ 0 < x 1 ↔ p.vw = 1 ∧ 1 < Gw ∧ x = p.adultBalance 0 ac) ∧
    (p.vw = 1 → 1 < Gw → IsLocallyAsymptoticallyStableOn p.twoSexCoupledField univ
      (p.adultBalance 0 ac)) ∧
    (p.μmw = p.μmu →
      (Gw ≤ 1 → endemic = ∅) ∧
      (1 < Gw → BijOn (fun x => x 1 / x 0) endemic roots ∧
        ∀ x ∈ endemic, x 0 + x 1 = ac ∧ x = p.adultBalance (x 0) (x 1))) ∧
    (p.vw = 1 → (R < 1 → roots = {(1 - R) / R}) ∧ (1 ≤ R → roots = ∅)) ∧
    (1 / 2 < p.vw → p.vw < 1 → d < 1 ∧
      (R < d → roots = ∅) ∧
      (R = d → lo = hi ∧ hi = (2 * p.vw - 1) / (2 * u) ∧ roots = {hi}) ∧
      (d < R → R < 1 → 0 < lo ∧ lo < hi ∧ roots = {lo, hi}) ∧
      (1 ≤ R → lo ≤ 0 ∧ 0 < hi ∧ roots = {hi}))

end WantedExt.Biology.Dynamics.TwoSexWolbachiaWanted
