/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CARTLymphoma
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Eradication threshold in a lymphoma lymph node

The target combines the equilibrium classification with forward invariance, stability of the
lymphoma-free state and its exchange of stability with one of the two load branches.
The algebraic parts `equilibrium_iff` and `coexistence_roots` are proved in
`Domains.Biology.CancerGenomics.CARTLymphoma`.
-/

public section

namespace Domains.Biology.CARTLymphoma

open Domains.Biology.Ecology.ConsumerResourceInvasion
  (IsLocallyAsymptoticallyStableOn IsLyapunovStableOn)
open Polynomial (X C)
open scoped Topology

/-- **Equilibria and local eradication threshold.** Take $m_1,m_3\ge0$ and $m_2,m_4,m_5>0$.
The nonnegative quadrant is invariant for the dimensionless CAR T-cell and lymphoma field.
The equilibrium $E_1=(1/m_4,0)$ has Jacobian eigenvalues $-m_4$ and $1-m_5/m_4$ with
multiplicity. Relative to the quadrant it is locally asymptotically stable for $m_5>m_4$
and Lyapunov unstable for $m_5<m_4$.

All other equilibria have CAR T-cell count $1/m_5$ and positive load solving
$aL^2+bL+c=0$, and all such states are equilibria. Here $k=m_2/(1+m_3/m_5)$,
$a=-k$, $c=m_5-m_4$, $b=m_1+c-k$, $D=b^2-4ac$. The roots $L_2,L_3=(-b\mp\sqrt D)/(2a)$
are real exactly for $c\ge0$ or for $c<0$ with $k$ outside the open interval bounded by
$m_1-c\pm2\sqrt{m_1(-c)}$. For real roots, $L_2\ge0$ iff $c\ge0$ or $b\ge0$;
$L_3\ge0$ iff $b\ge0$ and $c\le0$. Only $L_2$ is positive for $c>0$. For $c<0$ there
are zero, one double or two distinct positive roots.

At $m_4=m_5$, varying $m_4$, the branch $(1/m_5,L_2)$ if $k>m_1$, or $(1/m_5,L_3)$
if $k<m_1$, meets $E_1$ with nonzero load derivative. In the plane, allowing signed loads,
the meeting branch is unstable just below the crossing and locally asymptotically stable just
above it, with the opposite behaviour for $E_1$. Stability tests all finite forward segments;
local asymptotic stability also requires forward existence and convergence for nearby starts.

Source: [S. Sabir et al., *Mathematical Model of CAR T-Cell Therapy for a B-Cell Lymphoma
Lymph Node*, Bulletin of Mathematical Biology 87 (2025), 40
(Eqs. (2)–(8), Propositions 1–4 and Theorem 5) (not read; unverified)][sabir2025lymphoma]. -/
theorem_wanted equilibria_and_eradication_threshold (m₁ m₂ m₃ m₄ m₅ : ℝ)
    (h₁ : 0 ≤ m₁) (h₂ : 0 < m₂) (h₃ : 0 ≤ m₃) (h₄ : 0 < m₄) (h₅ : 0 < m₅) :
    let F := fun r => vectorField m₁ m₂ m₃ r m₅
    let Q := Set.Ici (0 : Fin 2 → ℝ)
    let E₁ := fun r : ℝ => ![1 / r, 0]
    let J := (fderiv ℝ (F m₄) (E₁ m₄)).toLinearMap.toMatrix'
    let k := m₂ / (1 + m₃ / m₅)
    let a := -k
    let c := fun r : ℝ => m₅ - r
    let b := fun r => m₁ + c r - k
    let D := fun r => discrim a (b r) (c r)
    let L₂ := fun r => (-b r - √(D r)) / (2 * a)
    let L₃ := fun r => (-b r + √(D r)) / (2 * a)
    let loads := {L : ℝ | 0 < L ∧ F m₄ ![1 / m₅, L] = 0}
    let exchange := fun L : ℝ → ℝ =>
      L m₅ = 0 ∧ (∃ d ≠ 0, HasDerivAt L d m₅) ∧
      ∀ᶠ r in 𝓝[≠] m₅, let e := ![1 / m₅, L r]
        0 < r ∧ 0 < D r ∧ F r e = 0 ∧ e ≠ E₁ r ∧
        (r < m₅ → IsLocallyAsymptoticallyStableOn (F r) Set.univ (E₁ r) ∧
          ¬ IsLyapunovStableOn (F r) Set.univ e) ∧
        (m₅ < r → ¬ IsLyapunovStableOn (F r) Set.univ (E₁ r) ∧
          IsLocallyAsymptoticallyStableOn (F r) Set.univ e)
    (∀ T ≥ 0, ∀ x : ℝ → Fin 2 → ℝ, IsIntegralCurveOn x (fun _ => F m₄) (Set.Icc 0 T) →
      x 0 ∈ Q → Set.MapsTo x (Set.Icc 0 T) Q) ∧
    F m₄ (E₁ m₄) = 0 ∧
    J.charpoly = (X - C (-m₄)) * (X - C (1 - m₅ / m₄)) ∧
    (m₄ < m₅ → IsLocallyAsymptoticallyStableOn (F m₄) Q (E₁ m₄)) ∧
    (m₅ < m₄ → ¬ IsLyapunovStableOn (F m₄) Q (E₁ m₄)) ∧
    (∀ x ∈ Q, F m₄ x = 0 ↔ x = E₁ m₄ ∨ x 0 = 1 / m₅ ∧
      a * x 1 ^ 2 + b m₄ * x 1 + c m₄ = 0) ∧
    (∀ L : ℝ, a * L ^ 2 + b m₄ * L + c m₄ = 0 ↔
      0 ≤ D m₄ ∧ (L = L₂ m₄ ∨ L = L₃ m₄)) ∧
    (0 ≤ D m₄ ↔ m₄ ≤ m₅ ∨ m₅ < m₄ ∧
      (k ≤ m₁ - c m₄ - 2 * √(m₁ * -c m₄) ∨ m₁ - c m₄ + 2 * √(m₁ * -c m₄) ≤ k)) ∧
    (0 ≤ D m₄ → (0 ≤ L₂ m₄ ↔ m₄ ≤ m₅ ∨ k ≤ m₁ + c m₄) ∧
      (0 ≤ L₃ m₄ ↔ k ≤ m₁ + c m₄ ∧ m₅ ≤ m₄)) ∧
    (m₄ < m₅ → loads = {L₂ m₄}) ∧
    (m₅ < m₄ → loads = ∅ ∨ (D m₄ = 0 ∧ loads = {L₂ m₄}) ∨
      (L₃ m₄ < L₂ m₄ ∧ loads = {L₂ m₄, L₃ m₄})) ∧
    (m₄ = m₅ → (m₁ * (1 + m₃ / m₅) < m₂ → exchange L₂) ∧
      (m₂ < m₁ * (1 + m₃ / m₅) → exchange L₃))

end Domains.Biology.CARTLymphoma
