/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.StableUnstableManifolds
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The stable projection formula for toral homoclinic points

This module states, as a wanted theorem, Manning and Schmidt's description of the points of the
torus $\mathbb T^n$ homoclinic to $0$ under a hyperbolic automorphism $T_A$: they are exactly the
images $\pi(P_s m)$ of the integer vectors $m$ under the projection $P_s$ onto the stable
subspace along the unstable one.

## Main statements

* `toral_homoclinic_iff_stable_projection`: the statement above.

## References

* [A. Manning and K. Schmidt, *Common Homoclinic Points of Commuting Toral Automorphisms* (ESI
  Preprint 503 (1997), §1, printed p. 1 (PDF p. 2), display immediately before
  (1.1))][manning1999common] (not read; unverified)
-/

public section

namespace WantedExt.Dynamics.ToralHomoclinicWanted

open Filter
open MathlibExt.Dynamics.StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem
open scoped Topology

/-- **Stable projection formula for toral homoclinic points.** Let $n \ge 2$ and let
$A \in \mathrm{GL}(n, \mathbb Z)$ be hyperbolic, meaning that no eigenvalue of $A$ has modulus
one. Write $\pi : \mathbb R^n \to \mathbb T^n = \mathbb R^n / \mathbb Z^n$ for the quotient map and
$T_A$ for the torus automorphism defined by $T_A(\pi(v)) = \pi(A v)$. Let
$S_A = \{v : A^j v \to 0 \text{ as } j \to +\infty\}$ and
$U_A = \{v : A^{-j} v \to 0 \text{ as } j \to +\infty\}$ be the stable and unstable subspaces of
$\mathbb R^n$, respectively, and let $P_s$ be the projection onto $S_A$ along $U_A$ in the
splitting $\mathbb R^n = S_A \oplus U_A$. A point $x \in \mathbb T^n$ satisfies
$T_A^j x \to 0$ as $|j| \to \infty$ if and only if $x = \pi(P_s m)$ for some $m \in \mathbb Z^n$.

Here $\mathbb R^n$ is main's `E n` (`EuclideanSpace ℝ (Fin n)`), $A$ is an integer matrix with
`IsUnit A`, acting on $\mathbb R^n$ as the continuous linear map `L` of `Matrix.toEuclideanLin`
of its real cast, with `Linv` that of the inverse real matrix, and hyperbolicity is main's
`IsHyperbolicLinear L`. The torus is `Fin n → UnitAddCircle`
with $\pi(v)_i = v_i \bmod 1$, $T_A$ is a permutation of it with $T_A(\pi(v)) = \pi(L v)$, and
$T_A^j$ for $j \in \mathbb Z$ is its $j$-th power; $|j| \to \infty$ is the cofinite filter on
$\mathbb Z$. $P_s$ is a linear map with $P_s v \in S_A$ and $v - P_s v \in U_A$ for every $v$, which
determines the projection along the splitting.

Source: as stated on the repository page `graph/roadmap/Dynamics/smooth-dynamics/`
`stable-manifold-theorem/stable-projection-formula-for-toral-homoclinic-points.md`, which credits
[A. Manning and K. Schmidt, *Common Homoclinic Points of Commuting Toral Automorphisms* (ESI
Preprint 503 (1997), §1, printed p. 1 (PDF p. 2), display immediately before
(1.1))][manning1999common] (not read; unverified). -/
public theorem_wanted toral_homoclinic_iff_stable_projection (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A) (L Linv : E n →L[ℝ] E n)
    (hL : L = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map (Int.cast : ℤ → ℝ))))
    (hLinv : Linv =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ((A.map (Int.cast : ℤ → ℝ))⁻¹)))
    (hhyp : IsHyperbolicLinear L)
    (T : Equiv.Perm (Fin n → UnitAddCircle))
    (hT : ∀ v : E n, T (fun i => ((v i : ℝ) : UnitAddCircle)) =
      fun i => ((L v i : ℝ) : UnitAddCircle))
    (P : E n →ₗ[ℝ] E n)
    (hP : ∀ v : E n, Tendsto (fun j : ℕ => (L ^ j) (P v)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => (Linv ^ j) (v - P v)) atTop (𝓝 0))
    (x : Fin n → UnitAddCircle) :
    Tendsto (fun j : ℤ => (T ^ j) x) cofinite (𝓝 0) ↔
      ∃ m : Fin n → ℤ, x = fun i => ((P (WithLp.toLp 2 fun k => (m k : ℝ)) i : ℝ) : UnitAddCircle)

end WantedExt.Dynamics.ToralHomoclinicWanted
