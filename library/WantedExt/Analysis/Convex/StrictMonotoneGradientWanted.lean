/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import MathlibExt.Analysis.Calculus.DotProductGradient
public import MathlibExt.Analysis.Calculus.Hessian

/-!
# Strict monotonicity of the gradient
-/

open scoped Matrix

namespace MathlibExt.Analysis.Convex

/-- **Strict monotonicity of the gradient.** Let $\Omega \subseteq \mathbb{R}^n$ be open and
convex, and let $f : \mathbb{R}^n \to \mathbb{R}$ be $C^2$ on $\Omega$. Suppose its Hessian
matrix $H_f(z)$ satisfies $v \cdot (H_f(z)v) > 0$ for every $z \in \Omega$ and every nonzero
$v \in \mathbb{R}^n$. Write $\nabla f(z)$ for the vector representing $Df(z)$ under the Euclidean
dot product, with coordinates $Df(z)[e_i]$ in the standard basis. Hunter and Nachtergaele state
that for any distinct $x,y \in \Omega$,

$$
(\nabla f(x) - \nabla f(y)) \cdot (x-y) > 0.
$$

There are no such pairs when $n = 0$ or $\Omega$ is empty.

Source: John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific, 2001 (§13.8, Hessian hypothesis
and (13.73), p. 417; segment identities and strict inequality in the proof of Lemma 13.41,
p. 418) (not read; unverified). -/
public theorem_wanted gradient_sub_dotProduct_sub_pos_of_hessianMatrix_pos {n : ℕ}
    {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 2 f Ω)
    (hpos : ∀ z ∈ Ω, ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < v ⬝ᵥ (MetaMathlibExt.hessianMatrix f z *ᵥ v))
    {x y : Fin n → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    let g (z : Fin n → ℝ) (i : Fin n) := fderiv ℝ f z (Pi.single i 1)
    0 < Real.dotL (x - y) (g x - g y)

end MathlibExt.Analysis.Convex
