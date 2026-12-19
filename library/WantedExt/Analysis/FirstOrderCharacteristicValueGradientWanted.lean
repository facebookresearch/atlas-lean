/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Geometry.LiouvilleArnold
public import WantedExt.Physics.LiouvilleHamiltonianFlowWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Value and gradient along a first-order characteristic

A $C^2$ solution of a first-order equation $F(x,u,\nabla u) = 0$ lifts a spatial
characteristic curve to equations for its value and gradient; when $F$ does not
depend on the value, the spatial and gradient components form a Hamiltonian system.
-/

@[expose] public section

open scoped BigOperators
open Set MeasureTheory
open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold

namespace WantedExt.Analysis.FirstOrderCharacteristicValueGradientWanted

/-- **Value and gradient along a first-order characteristic.** Let $u$ be a real $C^2$ function on
an open set $U$ in $\mathbb{R}^n$, and let $F(x,v,p)$ be of class $C^1$ on an open neighbourhood $W$
of the graph $\{(x,u(x),\nabla u(x)) : x \in U\}$, with $F(x,u(x),\nabla u(x)) = 0$ for every
$x \in U$. Let $x(t)$ be a spatial curve on an open interval $I$ with values in $U$,
parameterized by $\dot{x} = F_p(x,u(x),\nabla u(x))$. Writing $v(t) = u(x(t))$ and
$p(t) = \nabla u(x(t))$, the lift $(x(t),v(t),p(t))$ satisfies $\dot{x} = F_p$,
$\dot{p} = -F_x - F_v p$ and $\dot{v} = p \cdot F_p$, with all partial derivatives of $F$
evaluated at $(x(t),v(t),p(t))$. If $F$ is independent of the value variable $v$, so
$F(x,v,p) = G(x,p)$ for some $G$, then the first two equations close on $(x,p)$ as Hamilton's
equations for the Hamiltonian $G$, realized as the Hamiltonian vector field flow, and the last
equation recovers $v(t)$ from its initial value $v(s)$ by integration of $p \cdot F_p$ along the
curve.

Sources: Victor Ivrii, _Partial Differential Equations_, University of Toronto APM346, snapshot
of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.2.2, equation (2.2.2), p. 42;
(2.2.5)–(2.2.9), pp. 42–43; Remark 2.2.3 and (2.2.10)–(2.2.12), p. 44
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=53). -/
theorem_wanted first_order_characteristic_value_gradient
    {n : ℕ}
    (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (u : (Fin n → ℝ) → ℝ) (hu : ContDiffOn ℝ 2 u U)
    (F : (Fin n → ℝ) × ℝ × (Fin n → ℝ) → ℝ)
    (W : Set ((Fin n → ℝ) × ℝ × (Fin n → ℝ))) (hW : IsOpen W)
    (hWgraph : ∀ x ∈ U, (x, u x, fun i => MetaMathlibExt.partialDeriv u i x) ∈ W)
    (hF : ContDiffOn ℝ 1 F W)
    (hPDE : ∀ x ∈ U, F (x, u x, fun i => MetaMathlibExt.partialDeriv u i x) = 0)
    (I : Set ℝ) (hI : IsOpen I ∧ I.OrdConnected)
    (x : ℝ → (Fin n → ℝ)) (hxU : ∀ t ∈ I, x t ∈ U)
    (hx : ∀ t ∈ I, HasDerivAt x
      (fun i => fderiv ℝ F (x t, u (x t), fun j => MetaMathlibExt.partialDeriv u j (x t))
        (0, 0, Pi.single i (1 : ℝ))) t)
    (v : ℝ → ℝ) (hv : ∀ t, v t = u (x t))
    (p : ℝ → (Fin n → ℝ)) (hp : ∀ t i, p t i = MetaMathlibExt.partialDeriv u i (x t)) :
    (∀ t ∈ I, HasDerivAt x
      (fun i => fderiv ℝ F (x t, v t, p t) (0, 0, Pi.single i (1 : ℝ))) t)
    ∧ (∀ t ∈ I, HasDerivAt p
      (fun i => -(fderiv ℝ F (x t, v t, p t) (Pi.single i (1 : ℝ), 0, 0))
        - (fderiv ℝ F (x t, v t, p t) (0, (1 : ℝ), 0)) * p t i) t)
    ∧ (∀ t ∈ I, HasDerivAt v
      (∑ i : Fin n, p t i * fderiv ℝ F (x t, v t, p t) (0, 0, Pi.single i (1 : ℝ))) t)
    ∧ (∀ G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ,
      (∀ (xx : Fin n → ℝ) (vv : ℝ) (pp : Fin n → ℝ), F (xx, vv, pp) = G (xx, pp)) →
      ∃ H : E n × ℝ → ℝ,
        (∀ (y : E n) (tt : ℝ),
          H (y, tt) = G ((fun i => y (idxQ i)), (fun i => y (idxP i)))) ∧
        ∃ z : ℝ → E n,
          (∀ (t : ℝ) (i : Fin n),
            z t (idxP i) = p t i ∧ z t (idxQ i) = x t i) ∧
          (∀ t ∈ I, HasDerivAt z
            (WantedExt.Physics.LiouvilleHamiltonianFlow.hamiltonianVectorField H t (z t)) t) ∧
          (∀ s ∈ I, ∀ t ∈ I, v t = v s + ∫ τ in s..t,
            ∑ i : Fin n, p τ i * fderiv ℝ F (x τ, v τ, p τ) (0, 0, Pi.single i (1 : ℝ))))

end WantedExt.Analysis.FirstOrderCharacteristicValueGradientWanted
