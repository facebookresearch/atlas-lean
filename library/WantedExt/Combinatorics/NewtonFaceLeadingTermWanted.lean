/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Convex.NewtonPolygon

/-! # Leading terms from a Newton face -/

namespace WantedExt.Combinatorics.NewtonFaceLeadingTermWanted

open Filter Set
open scoped Topology

/-- Let $Q(x,Y)=\sum_{i,j}q_{ij}x^iY^j$ be a nonzero complex polynomial after shifting, with
repeated monomials combined. Suppose $Q(x,Y(x))=0$ for all sufficiently small positive real $x$,
and $Y(x)/x^s\to b$ as $x\to0^+$, with $s>0$ and $b\ne0$. This limit is the convention for
$Y(x)=b x^s(1+o(1))$; the real power is taken on the positive ray.

The least support weight $w=\min_{q_{ij}\ne0}(i+s j)$ is a lower bound on the weight over the
Newton polygon. At least two distinct support exponents have weight $w$. The restriction of
$Q$ to the face $\{(i,j)\text{ in the polygon}:i+s j=w\}$ evaluated at $(1,b)$ is zero, i.e.
$\sum_{i+s j=w}q_{ij}b^j=0$. The hypothesis $s>0$ describes a leading term tending to zero
after shifting; the cancellation argument itself also works for other real exponents.

Source: Newton's polygon method as reported in P. Flajolet and R. Sedgewick,
*Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, §VII.7.1, discussion
following (81), pp. 498–500, <https://ac.cs.princeton.edu/home/AC.pdf>; see the authors'
[errata](https://ac.cs.princeton.edu/errata/) for p. 499, line 10. The source does not prove
the general right-limit formulation for a function given only on the positive ray. -/
public theorem_wanted leading_term_from_newton_face
    (Q : MvPolynomial (Fin 2) ℂ) (hQ : Q ≠ 0) (Y : ℝ → ℂ) (b : ℂ) (hb : b ≠ 0)
    (s : ℝ) (_hs : 0 < s)
    (hroot : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), Q.eval ![Complex.ofReal x, Y x] = 0)
    (hlead : Tendsto (fun x : ℝ ↦ Y x / (Real.rpow x s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    let weight : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 + s * p 1
    let supportWeight : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ weight (fun i ↦ (e i : ℝ))
    ∃ w : ℝ,
      IsLeast (supportWeight '' (Q.support : Set (Fin 2 →₀ ℕ))) w ∧
      (∀ p ∈ NewtonPolygon.newtonPolygon Q, w ≤ weight p) ∧
      (∃ e₁ ∈ Q.support, ∃ e₂ ∈ Q.support,
        e₁ ≠ e₂ ∧ supportWeight e₁ = w ∧ supportWeight e₂ = w) ∧
      (NewtonPolygon.edgeRestriction Q {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w}).eval
        ![(1 : ℂ), b] = 0

end WantedExt.Combinatorics.NewtonFaceLeadingTermWanted
