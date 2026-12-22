/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.FenchelMoreau
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weak Fenchel duality

For functions $f : E \to [-\infty, \infty]$ and $g : F \to [-\infty, \infty]$ on real vector
spaces with topologies and a continuous linear map $A : E \to F$, every value
$-g^*(z) - f^*(-z \circ A)$ of the Fenchel dual objective is at most every value $f(x) + g(Ax)$
of the primal objective, where $f^*$ and $g^*$ are the Fenchel conjugates
(`MathlibExt.Analysis.Convex.FenchelMoreau.fenchelConj`). The proof adds the two Fenchel
inequalities and uses no convexity.

## Main results

* `MathlibExt.Analysis.Convex.FenchelDuality.weak_duality`: weak duality for a continuous linear
  map, for all functions valued in $[-\infty, \infty]$.
* `MathlibExt.Analysis.Convex.FenchelDuality.weak_duality_matrix`: weak duality on
  $\mathbb{R}^n$ and $\mathbb{R}^m$ for a real $m \times n$ matrix, with the conjugates taken at
  the inner-product functionals, for all functions valued in $[-\infty, \infty]$.

## References

* [L. Vandenberghe, *ECE236C Optimization methods for large-scale systems*, lecture
  "Conjugate functions" (slide "Duality", 5.21)][vandenberghe2022conjugate]
* [S. Boyd and L. Vandenberghe, *Convex Optimization*
  (§3.3.2, Fenchel's inequality)][boyd2004convex]
-/

public section

namespace MathlibExt.Analysis.Convex.FenchelDuality

open MathlibExt.Analysis.Convex.FenchelMoreau
open scoped Matrix

/-- If `↑(-c) - p ≤ a` and `↑c - q ≤ b` in `EReal`, then `-b - a ≤ p + q`, whichever of `p`, `q`,
`a` and `b` are infinite. -/
private theorem neg_sub_le_add_of_coe_sub_le {p q a b : EReal} {c : ℝ}
    (ha : ((-c : ℝ) : EReal) - p ≤ a) (hb : (c : EReal) - q ≤ b) : -b - a ≤ p + q := by
  induction p using EReal.rec with
  | bot =>
    rw [EReal.coe_sub_bot, top_le_iff] at ha
    simp [ha]
  | top =>
    induction q using EReal.rec with
    | bot =>
      rw [EReal.coe_sub_bot, top_le_iff] at hb
      simp [hb]
    | top => simp
    | coe s => simp
  | coe r =>
    induction q using EReal.rec with
    | bot =>
      rw [EReal.coe_sub_bot, top_le_iff] at hb
      simp [hb]
    | top => simp
    | coe s =>
      rw [← EReal.coe_sub] at ha hb
      have h1 : -b ≤ ((s - c : ℝ) : EReal) := by
        rw [EReal.neg_le, ← EReal.coe_neg, neg_sub]
        exact hb
      have h2 : -a ≤ ((c + r : ℝ) : EReal) := by
        rw [EReal.neg_le, ← EReal.coe_neg, neg_add']
        exact ha
      calc -b - a = -b + -a := sub_eq_add_neg _ _
        _ ≤ ((s - c : ℝ) : EReal) + ((c + r : ℝ) : EReal) := add_le_add h1 h2
        _ = (r : EReal) + s := by
          rw [← EReal.coe_add, ← EReal.coe_add]
          congr 1
          ring

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- **Weak Fenchel duality for a continuous linear map.** Let $E$ and $F$ be real vector spaces
with topologies, let $f : E \to [-\infty, \infty]$ and $g : F \to [-\infty, \infty]$ be any
functions, and let $A : E \to F$ be a continuous linear map. Write
$f^*(L) = \sup_{x \in E} \big(L(x) - f(x)\big)$ and
$g^*(\ell) = \sup_{y \in F} \big(\ell(y) - g(y)\big)$ for their Fenchel conjugates at continuous
linear functionals $L : E \to \mathbb{R}$ and $\ell : F \to \mathbb{R}$. Then, with values and
arithmetic in $[-\infty, \infty]$, where $a - b = a + (-b)$ and
$(-\infty) + (+\infty) = (+\infty) + (-\infty) = -\infty$, every continuous linear functional
$z : F \to \mathbb{R}$ and every $x \in E$ satisfy

$$-g^*(z) - f^*(-z \circ A) \le f(x) + g(Ax).$$

For $E = \mathbb{R}^n$, $F = \mathbb{R}^m$ and $f$, $g$ valued in $(-\infty, \infty]$ and not
identically $+\infty$, this is the weak duality of the sources' primal and dual problems (see
weak Fenchel duality in finite dimensions); the general form is derived here.

Sources:
- [L. Vandenberghe, *ECE236C Optimization methods for large-scale systems*, lecture
  "Conjugate functions" (slide "Duality", 5.21)][vandenberghe2022conjugate]
- [S. Boyd and L. Vandenberghe, *Convex Optimization*
  (§3.3.2, Fenchel's inequality)][boyd2004convex] -/
theorem weak_duality (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (z : F →L[ℝ] ℝ)
    (x : E) :
    -fenchelConj g z - fenchelConj f (-(z ∘L A)) ≤ f x + g (A x) :=
  neg_sub_le_add_of_coe_sub_le (c := z (A x))
    (le_iSup (fun y ↦ (((-(z ∘L A)) y : ℝ) : EReal) - f y) x)
    (le_iSup (fun y ↦ ((z y : ℝ) : EReal) - g y) (A x))

/-- **Weak Fenchel duality in finite dimensions.** Let $f : \mathbb{R}^n \to [-\infty, \infty]$
and $g : \mathbb{R}^m \to [-\infty, \infty]$ be any functions, convex or not, and let $A$ be a
real $m \times n$ matrix. Write $f^*(w) = \sup_{x \in \mathbb{R}^n} \big(w^{\mathsf T}x - f(x)\big)$
and $g^*(z) = \sup_{y \in \mathbb{R}^m} \big(z^{\mathsf T}y - g(y)\big)$ for their conjugates.
Then, with values and arithmetic in $[-\infty, \infty]$, where $a - b = a + (-b)$ and
$(-\infty) + (+\infty) = (+\infty) + (-\infty) = -\infty$, all $x \in \mathbb{R}^n$ and
$z \in \mathbb{R}^m$ satisfy

$$-g^*(z) - f^*(-A^{\mathsf T}z) \le f(x) + g(Ax).$$

Here $\mathbb{R}^k$ is the Euclidean space of real $k$-vectors, $w^{\mathsf T}x$ is its standard
inner product, $Ax$ and $A^{\mathsf T}z$ are matrix–vector products with $A$ and its transpose,
and $f^*(w)$ is the Fenchel conjugate of $f$ at the linear functional $x \mapsto w^{\mathsf T}x$.

For $f$ and $g$ valued in $(-\infty, \infty]$ and not identically $+\infty$, as in the sources,
this is the weak duality of their primal and dual problems; the extension to all functions valued
in $[-\infty, \infty]$, with the conventions above, is derived here.

Sources:
- [L. Vandenberghe, *ECE236C Optimization methods for large-scale systems*, lecture
  "Conjugate functions" (slide "Duality", 5.21)][vandenberghe2022conjugate]
- [S. Boyd and L. Vandenberghe, *Convex Optimization*
  (§3.3.2, Fenchel's inequality)][boyd2004convex] -/
theorem weak_duality_matrix {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    -fenchelConj g (innerSL ℝ z) - fenchelConj f (innerSL ℝ (-Matrix.toEuclideanLin Aᵀ z)) ≤
      f x + g (Matrix.toEuclideanLin A x) := by
  have h : innerSL ℝ (-Matrix.toEuclideanLin Aᵀ z) =
      -(innerSL ℝ z ∘L LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) := by
    ext y
    rw [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
      LinearMap.coe_toContinuousLinearMap', inner_neg_left,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [h]
  exact weak_duality f g _ (innerSL ℝ z) x

end MathlibExt.Analysis.Convex.FenchelDuality
