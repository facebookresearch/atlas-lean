/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import WantedExt.Analysis.ContinuumLimsupConstantWanted

/-!
# Entire spectral dependence for prescribed interior data

`entire_spectral_dependence_for_prescribed_interior_data` states that the Sturm–Liouville
initial value problem `(τ - z) u = g`, `u(c) = α`, `(p u')(c) = β` at an interior point `c` of an
open interval, with real coefficients `p⁻¹, q, r` locally integrable there and `p, r > 0` almost
everywhere, has exactly one solution for every complex `z`, and that its value at each point of
the interval is an entire function of `z`.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics*][teschl2014mathematical]
-/

@[expose] public section

namespace WantedExt.Analysis.ODE.SturmLiouvilleEntireSpectralDependenceWanted

open MeasureTheory Set
open MathlibExt.Analysis.ContinuumLimsupConstantWanted (Entire)

/-- **Entire spectral dependence for prescribed interior data.**
Let $I \subseteq \mathbb R$ be an open interval (possibly unbounded) and let
$p, q, r : \mathbb R \to \mathbb R$ be real coefficients such that $p^{-1}$, $q$ and $r$ lie in
$L^1$ of every compact interval $[s, t] \subseteq I$ (that is, in $L^1_{\mathrm{loc}}(I)$), with
$p > 0$ and $r > 0$ almost everywhere on $I$. Write $u^{[1]} = p u'$ and
$\tau u = r^{-1}\bigl(-(u^{[1]})' + q u\bigr)$. Fix $c \in I$, complex numbers $\alpha, \beta$
and a forcing $g : \mathbb R \to \mathbb C$ with $r g \in L^1_{\mathrm{loc}}(I)$, none of them
depending on $z$.

For $z \in \mathbb C$, a solution of $(\tau - z) u = g$ is a function $u : \mathbb R \to \mathbb C$
together with a representative $v : \mathbb R \to \mathbb C$ of its quasi-derivative $u^{[1]}$
such that $u$ and $v$ are absolutely continuous on every compact interval $[s, t] \subseteq I$,
$v = p u'$ almost everywhere on $I$, and
$r^{-1}\bigl(-v' + q u\bigr) - z u = g$ almost everywhere on $I$. Then there are
$U, V : \mathbb C \to \mathbb R \to \mathbb C$ such that:

1. for every $z \in \mathbb C$, $(U(z, \cdot), V(z, \cdot))$ is a solution with
   $U(z, c) = \alpha$ and $V(z, c) = \beta$;
2. every solution $(u, v)$ for $z$ with $u(c) = \alpha$ and $v(c) = \beta$ satisfies
   $u = U(z, \cdot)$ on $I$, so the solution with these initial data is unique;
3. for every $x \in I$, the function $z \mapsto U(z, x)$ is entire.

Only values on $I$ matter: the solution is determined on $I$, and no square-integrability or
boundary condition at either endpoint of $I$ is imposed.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §9.1, (9.1)–(9.2),
pp. 217–218, and Theorem 9.1, (9.8)–(9.9), pp. 218–219)][teschl2014mathematical]. -/
theorem_wanted entire_spectral_dependence_for_prescribed_interior_data
    {I : Set ℝ} (hI : IsOpen I) [I.OrdConnected] {p q r : ℝ → ℝ}
    (hp : ∀ s ∈ I, ∀ t ∈ I, MemLp (fun x => (p x)⁻¹) 1 (volume.restrict (uIcc s t)))
    (hq : ∀ s ∈ I, ∀ t ∈ I, MemLp q 1 (volume.restrict (uIcc s t)))
    (hr : ∀ s ∈ I, ∀ t ∈ I, MemLp r 1 (volume.restrict (uIcc s t)))
    (hp_pos : ∀ᵐ x ∂volume.restrict I, 0 < p x)
    (hr_pos : ∀ᵐ x ∂volume.restrict I, 0 < r x)
    {c : ℝ} (hc : c ∈ I) (α β : ℂ) {g : ℝ → ℂ}
    (hg : ∀ s ∈ I, ∀ t ∈ I, MemLp (fun x => (r x : ℂ) * g x) 1 (volume.restrict (uIcc s t))) :
    let IsSolution : ℂ → (ℝ → ℂ) → (ℝ → ℂ) → Prop := fun z u v =>
      (∀ s ∈ I, ∀ t ∈ I,
        AbsolutelyContinuousOnInterval u s t ∧ AbsolutelyContinuousOnInterval v s t) ∧
      (∀ᵐ x ∂volume.restrict I, v x = (p x : ℂ) * deriv u x) ∧
      ∀ᵐ x ∂volume.restrict I, (r x : ℂ)⁻¹ * (-deriv v x + (q x : ℂ) * u x) - z * u x = g x
    ∃ U V : ℂ → ℝ → ℂ,
      (∀ z, IsSolution z (U z) (V z) ∧ U z c = α ∧ V z c = β) ∧
      (∀ z u v, IsSolution z u v → u c = α → v c = β → EqOn u (U z) I) ∧
      ∀ x ∈ I, Entire fun z => U z x

end WantedExt.Analysis.ODE.SturmLiouvilleEntireSpectralDependenceWanted
