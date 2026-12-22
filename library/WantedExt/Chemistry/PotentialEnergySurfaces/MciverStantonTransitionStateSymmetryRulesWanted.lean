/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # McIver–Stanton symmetry rules for chemical transition states -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces MathlibExt.Geometry.MorseTheoryShared

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology
open scoped Manifold

/-- **McIver–Stanton rules, reactant and product.** As stated by Stanton and McIver (1975, p. 3632)
and summarized by Pechukas (1976, abstract p. 1516), the target statement to prove here: let a
finite group $G$ act on $\mathbb R^m$ by additive isometries commuting with real scalars (orthogonal
maps), let $U\subseteq\mathbb R^m$ be open and $G$-invariant, and let $V$ be of class $C^2$ on $U$
with $V(gy)=V(y)$ for $g\in G$, $y\in U$. Let $x^\ast\in U$ be a transition state of $V$ with
transition vector $v$, and let $\gamma_+,\gamma_-:\mathbb R\to\mathbb R^m$ be steepest-descent
curves of $V$ in $U$ for all times that leave $x^\ast$ along $v$ and $-v$ respectively and converge,
as $t\to\infty$, to points $x_+,x_-\in U$. Write $G_{x^\ast}$ for the stabilizer of $x^\ast$. Then:

* every $g\in G_{x^\ast}$ with $gv=v$ fixes $x_+$ and $x_-$;
* every $g\in G_{x^\ast}$ with $gv=-v$ satisfies $gx_+=x_-$ and $gx_-=x_+$;
* if $x_+\ne x_-$: some $g\in G_{x^\ast}$ has $gv=-v$ exactly when some $g\in G_{x^\ast}$ maps
  $x_+$ to $x_-$, and when no $g\in G_{x^\ast}$ maps $x_+$ to $x_-$, every $g\in G_{x^\ast}$ fixes
  $x_+$ and $x_-$.

Source: R. E. Stanton and J. W. McIver, *Group theoretical selection rules for the transition
states of chemical reactions*, Journal of the American Chemical Society 97 (1975), p. 3632
(not read; unverified), <https://doi.org/10.1021/ja00846a012>; as stated in P. Pechukas, *On
simple saddle points of a potential surface, the conservation of nuclear symmetry along paths of
steepest descent, and the symmetry of transition states*, The Journal of Chemical Physics 64
(1976) (abstract, p. 1516): each symmetry of such a transition state is shared by reactant and
product, apart from symmetries that exchange a reactant and a product related by symmetry,
<https://doi.org/10.1063/1.432370>. -/
public theorem_wanted mciverStanton_endpoint_rules {m : ℕ} {G : Type*} [Group G] [Finite G]
    [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (xstar v xp xm : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U)
    (hts : IsTransitionState V xstar) (hv : IsTransitionVector V xstar v)
    (γp γm : ℝ → EuclideanSpace ℝ (Fin m))
    (hγp : IsSteepestDescentOn V U Set.univ γp) (hγp' : LeavesAlong xstar v Set.univ γp)
    (hγpl : Tendsto γp atTop (𝓝 xp)) (hxpU : xp ∈ U)
    (hγm : IsSteepestDescentOn V U Set.univ γm) (hγm' : LeavesAlong xstar (-v) Set.univ γm)
    (hγml : Tendsto γm atTop (𝓝 xm)) (hxmU : xm ∈ U) :
    (∀ g ∈ MulAction.stabilizer G xstar, g • v = v → g • xp = xp ∧ g • xm = xm) ∧
    (∀ g ∈ MulAction.stabilizer G xstar, g • v = -v → g • xp = xm ∧ g • xm = xp) ∧
    (xp ≠ xm →
      ((∃ g ∈ MulAction.stabilizer G xstar, g • v = -v) ↔
        ∃ g ∈ MulAction.stabilizer G xstar, g • xp = xm) ∧
      ((¬ ∃ g ∈ MulAction.stabilizer G xstar, g • xp = xm) →
        ∀ g ∈ MulAction.stabilizer G xstar, g • xp = xp ∧ g • xm = xm))

/-- **McIver–Stanton rules, degenerate negative modes.** As stated by Stanton and McIver (1975,
p. 3632), the target statement to prove here: with $G$, $U$ and $V$ as in the reactant-and-product
rules, let $x\in U$ be a nondegenerate critical point of $V$ and $W$ a subspace of $\mathbb R^m$ of
dimension at least $2$, invariant under the stabilizer $G_x$, with no $G_x$-invariant subspaces
other than $\{0\}$ and $W$, and contained in the span of the eigenvectors of the Hessian of $V$ at
$x$ for negative eigenvalues (vectors $w$ with $D^2V(x)[w,u]=\mu\,\langle w,u\rangle$ for all $u$,
for some $\mu<0$). Then the Morse index of $x$ is at least $2$, so $x$ is not a transition state.

Source: R. E. Stanton and J. W. McIver, *Group theoretical selection rules for the transition
states of chemical reactions*, Journal of the American Chemical Society 97 (1975), p. 3632
(not read; unverified), <https://doi.org/10.1021/ja00846a012>. -/
public theorem_wanted morseIndex_ge_two_of_degenerate_negative_irrep {m : ℕ} {G : Type*}
    [Group G] [Finite G] [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (x : EuclideanSpace ℝ (Fin m)) (hxU : x ∈ U)
    (hcrit : IsNondegenerateCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (hWneg : W ≤ Submodule.span ℝ {w | ∃ μ : ℝ, μ < 0 ∧ ∀ u : EuclideanSpace ℝ (Fin m),
      localHessian 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x ![w, u] = μ * inner ℝ w u})
    (hWinv : ∀ g ∈ MulAction.stabilizer G x, ∀ w ∈ W, g • w ∈ W)
    (hWirr : ∀ W' : Submodule ℝ (EuclideanSpace ℝ (Fin m)), W' ≤ W →
      (∀ g ∈ MulAction.stabilizer G x, ∀ w ∈ W', g • w ∈ W') → W' = ⊥ ∨ W' = W)
    (hWdim : 2 ≤ Module.finrank ℝ W) :
    2 ≤ morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x ∧ ¬ IsTransitionState V x

end WantedExt.Chemistry.PotentialEnergySurfaces
