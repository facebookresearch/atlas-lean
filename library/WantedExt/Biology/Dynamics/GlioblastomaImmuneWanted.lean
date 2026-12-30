/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.GlioblastomaImmune
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tumour-free threshold in the glioblastoma–immune model

The target combines forward bounds, the equilibrium and its parameter dependence, the Jacobian
spectrum and local dynamics. `Domains.Biology.Dynamics.GlioblastomaImmune.tumourFree_equilibrium`
proves the equilibrium and parameter comparison clauses.
-/

public section

namespace Domains.Biology.Dynamics.GlioblastomaImmune

open Domains.Biology.Ecology.ConsumerResourceInvasion
  (IsHyperbolic IsLocallyAsymptoticallyStableOn IsLyapunovStableOn)
open Polynomial (X C)
open scoped Manifold

/-- **Tumour-free equilibrium of the glioblastoma–immune model.** For positive parameters,
from every strictly positive initial state of the glioma, activated T-cell and suppressor-cell
system `field` there is a solution on $[0,∞)$. On every such solution all three counts stay
strictly positive and bounded above by a constant that may depend on the solution. The glioma
count never exceeds the larger of its initial value and the carrying capacity.

The sole equilibrium with no glioma cells is $(0,t,0)$, where $t$ is the unique positive root
of $d_T ρ t^3+d_T t=a_T$. It increases strictly with $a_T$ and decreases strictly with $d_T$
and $ρ$, varying one parameter at a time. The Jacobian eigenvalues with algebraic multiplicity
are $λ_C-ηt$, $-2a_T ρt/(1+ρt^2)^2-d_T$ and $-d_M$. The last two are negative. In the ambient
real state space, $λ_C<ηt$ gives local asymptotic stability: the equilibrium is Lyapunov stable,
every sufficiently close initial state admits a solution for all forward times, and every such
solution converges to the equilibrium. For $λ_C>ηt$ it is a Lyapunov-unstable hyperbolic saddle
with one positive eigenvalue. Neither test classifies equality.

Source: [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§2, equation (1) and Theorems 1–4)
(not read; unverified)][anderson2024glioblastoma]. -/
theorem_wanted tumourFree_dynamics (lam cMax η aT sT ρ εC r dT sM α q dM : ℝ)
    (hlam : 0 < lam) (hcMax : 0 < cMax) (hη : 0 < η) (haT : 0 < aT) (hsT : 0 < sT)
    (hρ : 0 < ρ) (hεC : 0 < εC) (hr : 0 < r) (hdT : 0 < dT) (hsM : 0 < sM)
    (hα : 0 < α) (hq : 0 < q) (hdM : 0 < dM) :
    let F := field lam cMax η aT sT ρ εC r dT sM α q dM
    let Sol := fun x : ℝ → Fin 3 → ℝ =>
      IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) x F (Set.Ici 0)
    (∀ y : Fin 3 → ℝ, (∀ i, 0 < y i) →
      (∃ x, x 0 = y ∧ Sol x) ∧
      ∀ x, x 0 = y → Sol x → ∃ B : ℝ, 0 < B ∧ ∀ s ≥ 0,
        (∀ i, 0 < x s i ∧ x s i ≤ B) ∧ x s 0 ≤ max (y 0) cMax) ∧
    ∃ t : ℝ, 0 < t ∧ dT * ρ * t ^ 3 + dT * t = aT ∧
      (∀ u : ℝ, 0 < u → dT * ρ * u ^ 3 + dT * u = aT → u = t) ∧
      (∀ x, x 0 = 0 ∧ F x = 0 ↔ x = ![0, t, 0]) ∧
      (∀ a u : ℝ, aT < a → 0 < u → dT * ρ * u ^ 3 + dT * u = a → t < u) ∧
      (∀ d u : ℝ, dT < d → 0 < u → d * ρ * u ^ 3 + d * u = aT → u < t) ∧
      (∀ b u : ℝ, ρ < b → 0 < u → dT * b * u ^ 3 + dT * u = aT → u < t) ∧
      let E := ![0, t, 0]
      let J := (fderiv ℝ F E).toLinearMap.toMatrix'
      let μ₁ := lam - η * t
      let μ₂ := -(2 * aT * ρ * t) / (1 + ρ * t ^ 2) ^ 2 - dT
      let μ₃ := -dM
      J.charpoly = (X - C μ₁) * (X - C μ₂) * (X - C μ₃) ∧ μ₂ < 0 ∧ μ₃ < 0 ∧
      (lam < η * t → IsLocallyAsymptoticallyStableOn F Set.univ E) ∧
      (η * t < lam → 0 < μ₁ ∧ IsHyperbolic F E ∧ ¬ IsLyapunovStableOn F Set.univ E)

end Domains.Biology.Dynamics.GlioblastomaImmune
