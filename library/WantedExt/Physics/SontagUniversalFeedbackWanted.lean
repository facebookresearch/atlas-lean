/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.ControlTheory.ControlLyapunovFunction

/-! # Sontag's universal stabilizing feedback formula -/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace WantedExt.Physics

/-- **Sontag's universal stabilizing feedback formula.** E. D. Sontag (1989, universal
stabilizing feedback formula; not read; unverified) states the following. Let
`V : ℝⁿ → [0, ∞)` be a smooth proper control Lyapunov function for the smooth control-affine
system $\dot x = f(x) + g(x) u$ with $f(0) = 0$, and write $a(x) = L_f V(x)$ and
$b(x) = L_g V(x)^\top \in \mathbb{R}^m$. Sontag's universal feedback
$k : \mathbb{R}^n \to \mathbb{R}^m$ is
$k(x) = -\frac{a(x) + \sqrt{a(x)^2 + \|b(x)\|^4}}{\|b(x)\|^2}\, b(x)$ if $b(x) \ne 0$, and
$k(x) = 0$ if $b(x) = 0$. Then, for every $x \ne 0$, the closed-loop derivative of `V` is
$L_f V(x) + L_g V(x)\, k(x) = -\sqrt{a(x)^2 + \|b(x)\|^4} < 0$; the feedback `k` is
$C^\infty$ on $\mathbb{R}^n \setminus \{0\}$; and if `V` has the small control property, then
`k` is continuous at `0` with $k(0) = 0$, and the origin is globally asymptotically stable for
$\dot x = f(x) + g(x)\, k(x)$.

In this statement the state and control spaces are `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin m)`; `V` is a control Lyapunov function, and has the small control
property, in the sense of `ControlTheory.IsControlLyapunovFunction` and
`ControlTheory.HasSmallControlProperty`; $L_f V(x) = DV(x)\, f(x)$; the linear functional
$L_g V(x) = DV(x) \circ g(x)$ is represented by the vector `b x` through the inner product; and
global asymptotic stability of the origin for $\dot x = F(x)$ means
`MathlibExt.Analysis.ODE.IsLyapunovStable F 0` together with the convergence to `0` of every
forward solution (`MathlibExt.Analysis.ODE.IsForwardSolution F`). Both notions are relative to
forward solutions: they do not assert that forward solutions exist.

Source: [E. D. Sontag, *A 'Universal' Construction of Artstein's Theorem on Nonlinear
Stabilization* (universal stabilizing feedback formula (not read;
unverified))][sontag1989universal].

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(Chapter 5, Sontag's universal formula (not read; unverified))][sontag1998mathematical]. -/
public theorem_wanted sontag_universal_feedback {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (hV : ControlTheory.IsControlLyapunovFunction f g V) :
    let a : EuclideanSpace ℝ (Fin n) → ℝ := fun x => fderiv ℝ V x (f x)
    let b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ V x).comp (g x))
    let k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x =>
      if b x = 0 then 0 else -((a x + Real.sqrt (a x ^ 2 + ‖b x‖ ^ 4)) / ‖b x‖ ^ 2) • b x
    (∀ x, x ≠ 0 →
      a x + (fderiv ℝ V x).comp (g x) (k x) = -Real.sqrt (a x ^ 2 + ‖b x‖ ^ 4) ∧
        -Real.sqrt (a x ^ 2 + ‖b x‖ ^ 4) < 0) ∧
    ContDiffOn ℝ ∞ k {0}ᶜ ∧
    (ControlTheory.HasSmallControlProperty f g V →
      ContinuousAt k 0 ∧ k 0 = 0 ∧
        MathlibExt.Analysis.ODE.IsLyapunovStable (fun x => f x + g x (k x)) 0 ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          MathlibExt.Analysis.ODE.IsForwardSolution (fun x => f x + g x (k x)) x →
            Tendsto x atTop (𝓝 0))

end WantedExt.Physics
