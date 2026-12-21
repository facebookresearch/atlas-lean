/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Algebra.Polynomial.RealRooted
public import MathlibExt.Analysis.ODE.LaSalle

/-! # Competition on three stream patches -/

@[expose] public section

namespace WantedExt.Biology.Ecology.ThreePatchStreamCompetition

open Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability (GloballyStable)
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted (LyapunovStable)
open MathlibExt.Analysis.ODE (IsForwardInvariant)
open Set

/-- **Global competition and the invasion curve on three stream patches.** The claim attributed
to Chen, Liu and Wu is as follows. Number the patches from upstream to downstream. Let the growth
rates $r_i$ be positive and the capacities satisfy $k_1 > k_2 > k_3 > 0$. Two species $u,v$ have
positive dispersal and drift rates $(d_1,q_1),(d_2,q_2)$ respectively. Each species $x$ moves to
each adjacent patch at rate $d$ and additionally downstream at rate $q$, with local growth
$r_i x_i(1-(u_i+v_i)/k_i)$; an absent species is set to zero.

From each nonnegative initial state there is a nonnegative solution on $[0,\infty)$. Stability
means Lyapunov stability for these solutions; global stability includes attraction of every such
solution with each species in the system initially nonzero. Each species alone has a unique positive
equilibrium, globally stable. Write $U=(u^*,0)$ and $V=(0,v^*)$ for the resulting equilibria.
For $(d_2,q_2) \ne (d_1,q_1)$, $U$ is globally stable if $d_2 \ge d_1$ and
$q_2 \ge (q_1/d_1)d_2$, and $V$ is globally stable if both inequalities are reversed.

There is a continuous positive curve $q^*(d)$ on $0 < d < d^*$ through $(d_1,q_1)$. For
$d_2 < d^*$, $U$ is stable above the curve and unstable below it; for $d_2 \ge d^*$ it is
stable. Put $g_i=r_i(1-u_i^*/k_i)$. If $\sum_i g_i \ge 0$ then $d^*=\infty$; otherwise it is
the unique positive $d$ for which the largest real part of an eigenvalue of
$dD+\operatorname{diag}(g)$ is zero, where $D$ has rows $(-1,1,0),(1,-2,1),(0,1,-1)$.

Source: [S. Chen, J. Liu and Y. Wu, *On the impact of spatial heterogeneity and drift rate in a
three-patch two-species Lotka–Volterra competition model over a stream* (Theorem 3.1 and
Corollary 3.12, numbering of arXiv:2301.06640)][chen2023streampatches] (not read; unverified). -/
public theorem_wanted global_competition_and_invasion_curve (r k : Fin 3 → ℝ)
    (hr : ∀ i, 0 < r i) (hk : k 0 > k 1 ∧ k 1 > k 2 ∧ k 2 > 0)
    (d₁ q₁ : ℝ) (hd₁ : 0 < d₁) (hq₁ : 0 < q₁) :
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 0; 1, -2, 1; 0, 1, -1]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 1, -1, 0; 0, 1, 0]
    let growth (z : Fin 3 → ℝ) (i : Fin 3) := r i * (1 - z i / k i)
    let M (d q : ℝ) (z : Fin 3 → ℝ) := d • D + q • Q + Matrix.diagonal (growth z)
    let single (d q : ℝ) (e : Fin 3 → ℝ) :=
      let F (x : Fin 3 → ℝ) := (M d q x).mulVec x
      (∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ F x = 0 ↔ x = e) ∧
        IsForwardInvariant F (Ici 0) ∧ GloballyStable F (Ici 0) {x | x ≠ 0} e
    let field (d q : ℝ) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      ((M d₁ q₁ (z.1 + z.2)).mulVec z.1, (M d q (z.1 + z.2)).mulVec z.2)
    let competing : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := {z | z.1 ≠ 0 ∧ z.2 ≠ 0}
    ∃ u : Fin 3 → ℝ, single d₁ q₁ u ∧
      ∃ (dStar : WithTop ℝ) (qStar : ℝ → ℝ),
        (d₁ : WithTop ℝ) < dStar ∧ qStar d₁ = q₁ ∧
        ContinuousOn qStar {d | 0 < d ∧ (d : WithTop ℝ) < dStar} ∧
        (∀ d > (0 : ℝ), (d : WithTop ℝ) < dStar → 0 < qStar d) ∧
        (if 0 ≤ ∑ i, growth u i then dStar = ⊤ else
          ∃ a > (0 : ℝ), dStar = ↑a ∧ ∀ d > (0 : ℝ),
            ((M d 0 u).map (algebraMap ℝ ℂ)).charpoly.maxRealRoot = 0 ↔ d = a) ∧
        ∀ d₂ q₂ : ℝ, 0 < d₂ → 0 < q₂ →
          let F := field d₂ q₂
          ∃ v : Fin 3 → ℝ, single d₂ q₂ v ∧ F (u, 0) = 0 ∧ F (0, v) = 0 ∧
            IsForwardInvariant F (Ici 0) ∧
            ((d₂, q₂) ≠ (d₁, q₁) → d₁ ≤ d₂ → q₁ / d₁ * d₂ ≤ q₂ →
              GloballyStable F (Ici 0) competing (u, 0)) ∧
            ((d₂, q₂) ≠ (d₁, q₁) → d₂ ≤ d₁ → q₂ ≤ q₁ / d₁ * d₂ →
              GloballyStable F (Ici 0) competing (0, v)) ∧
            (((d₂ : WithTop ℝ) < dStar ∧ qStar d₂ < q₂) ∨ dStar ≤ ↑d₂ →
              LyapunovStable F (Ici 0) (u, 0)) ∧
            ((d₂ : WithTop ℝ) < dStar → q₂ < qStar d₂ → ¬ LyapunovStable F (Ici 0) (u, 0))

end WantedExt.Biology.Ecology.ThreePatchStreamCompetition
