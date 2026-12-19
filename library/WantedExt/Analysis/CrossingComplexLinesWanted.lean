/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.MvPolynomial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open scoped BigOperators Topology

namespace WantedExt.Analysis.CrossingComplexLinesWanted

/-- **Three defining equations for two crossing complex lines.** In $\mathbb C^2$, let
$f(z,w)=z^2-w^2$, $X=\{(z,w):f(z,w)=0\}$, $\phi=f^2$, and
$\psi(z,w)=(z-w)^2(z+w)$. All three equations have zero set $X$, whose branches
are $z=w$ and $z=-w$. Every nonzero point of $X$ is regular, and the origin is
singular. Here regular means that, after possibly reordering the coordinates,
$X$ agrees on an open product neighbourhood with the graph
of a holomorphic function of one complex variable.

Both first partial derivatives of $\phi$ vanish on $X$, and its differential
is zero there. At each nonzero point of $X$, either first partial derivative
of $\phi$ is a local defining equation with nonzero differential.
Along $z=-w$ away from the origin, $\psi$ itself is such an equation.
Along $z=w$ away from the origin, its differential is zero, but either first
partial derivative of $\psi$ is such an equation. A local defining equation
has the same zero set as $X$ on some neighbourhood of the point.

Source: Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5
(December 9, 2026), §1.6, [Example 1.6.3, p. 43](https://www.jirka.org/scv/scv.pdf#page=43)
and [Theorem 1.6.2, pp. 42–43](https://www.jirka.org/scv/scv.pdf#page=42).
Regularity follows the source's convention, which permits only reordering the
variables: locally the set is a holomorphic graph $z_n=g(z_1,\ldots,z_{n-1})$.
The example shows that at the origin neither $z_1$ nor $z_2$ can be solved for
uniquely. -/
theorem_wanted three_defining_equations_for_two_crossing_complex_lines :
    let f : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
    let φ := f ^ 2
    let ψ : MvPolynomial (Fin 2) ℂ :=
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 1)
    let X : Set (Fin 2 → ℂ) := {p | MvPolynomial.eval p f = 0}
    let D (q : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
        (Fin 2 → ℂ) →L[ℂ] ℂ :=
      ∑ i : Fin 2, MvPolynomial.eval p (MvPolynomial.pderiv i q) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i
    let localEquation (q : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) : Prop :=
      (∀ᶠ x in 𝓝 p, MvPolynomial.eval x q = 0 ↔ x ∈ X) ∧
      HasFDerivAt (𝕜 := ℂ) (fun x => MvPolynomial.eval x q) (D q p) p ∧
      Function.Surjective (D q p)
    let localGraph (p : Fin 2 → ℂ) : Prop :=
      ∃ σ : Equiv.Perm (Fin 2),
        ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ p (σ 0) ∈ U ∧ p (σ 1) ∈ V ∧
          ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ Set.MapsTo g U V ∧
            ∀ x : Fin 2 → ℂ, x (σ 0) ∈ U → x (σ 1) ∈ V →
              (x ∈ X ↔ x (σ 1) = g (x (σ 0)))
    (∀ p : Fin 2 → ℂ,
      (p ∈ X ↔ p 0 = p 1 ∨ p 0 = -p 1) ∧
      (MvPolynomial.eval p φ = 0 ↔ p ∈ X) ∧
      (MvPolynomial.eval p ψ = 0 ↔ p ∈ X)) ∧
    (∀ p : Fin 2 → ℂ, p ∈ X → p ≠ 0 → localGraph p) ∧
    ¬ localGraph 0 ∧
    (∀ p : Fin 2 → ℂ, p ∈ X →
      (∀ i : Fin 2, MvPolynomial.eval p (MvPolynomial.pderiv i φ) = 0) ∧
      HasFDerivAt (𝕜 := ℂ) (fun x => MvPolynomial.eval x φ) 0 p) ∧
    (∀ p : Fin 2 → ℂ, p ∈ X → p ≠ 0 →
      ∀ i : Fin 2, localEquation (MvPolynomial.pderiv i φ) p) ∧
    (∀ p : Fin 2 → ℂ, p ≠ 0 → p 0 = -p 1 → localEquation ψ p) ∧
    (∀ p : Fin 2 → ℂ, p ≠ 0 → p 0 = p 1 →
      HasFDerivAt (𝕜 := ℂ) (fun x => MvPolynomial.eval x ψ) 0 p ∧
      ∀ i : Fin 2, localEquation (MvPolynomial.pderiv i ψ) p)

end WantedExt.Analysis.CrossingComplexLinesWanted
