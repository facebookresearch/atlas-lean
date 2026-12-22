/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Pechukas symmetry-conservation theorem for steepest-descent reaction paths -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology

/-- **Pechukas theorem, conservation of symmetry.** As stated by Pechukas (1976, body of the
article), the target statement to prove here: let a finite group $G$ act on $\mathbb R^m$ by
additive isometries commuting with real scalars (orthogonal maps), let $U\subseteq\mathbb R^m$ be
open and $G$-invariant, and let $V$ be of class $C^2$ on $U$ with $V(gy)=V(y)$ for $g\in G$,
$y\in U$. Let $I\ni0$ be an open interval (an open preconnected subset of $\mathbb R$) and
$x:\mathbb R\to\mathbb R^m$ a steepest-descent curve of $V$ in $U$ on $I$. Then the stabilizer
$G_{x(t)}=\{g : gx(t)=x(t)\}$ equals $G_{x(0)}$ for every $t\in I$; and if $[0,\infty)\subseteq I$
and $x(t)\to x_\infty\in U$ as $t\to\infty$, then $\nabla V(x_\infty)=0$ and
$G_{x(0)}\subseteq G_{x_\infty}$.

Source: P. Pechukas, *On simple saddle points of a potential surface, the conservation of
nuclear symmetry along paths of steepest descent, and the symmetry of transition states*, The
Journal of Chemical Physics 64 (1976) (abstract, p. 1516), <https://doi.org/10.1063/1.432370>; the
conservation of the stabilizer along a path, named in the title, is credited to the body of the
same article (not read; unverified). -/
public theorem_wanted pechukas_stabilizer_conserved {m : ℕ} {G : Type*} [Group G] [Finite G]
    [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (x : ℝ → EuclideanSpace ℝ (Fin m)) (I : Set ℝ) (hIo : IsOpen I) (hIc : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) (hx : IsSteepestDescentOn V U I x) :
    (∀ t ∈ I, MulAction.stabilizer G (x t) = MulAction.stabilizer G (x 0)) ∧
      ∀ xinf : EuclideanSpace ℝ (Fin m), Set.Ici (0 : ℝ) ⊆ I → Tendsto x atTop (𝓝 xinf) →
        xinf ∈ U → gradient V xinf = 0 ∧
          MulAction.stabilizer G (x 0) ≤ MulAction.stabilizer G xinf

/-- **Pechukas theorem, branches from a transition state.** As stated by Pechukas (1976, body of the
article), the target statement to prove here: with $G$, $U$ and $V$ as in the conservation
statement, let $x^\ast\in U$ be a transition state of $V$ with transition vector $v$. For a vector
$w$, let the branch $B_w$ be the set of points $\gamma(t)$, $t<b$, of steepest-descent curves
$\gamma$ of $V$ in $U$ on a half-line $(-\infty,b)$ that leave $x^\ast$ along $w$ there; and let the
unstable set be $x^\ast$ together with the points $\gamma(t)$, $t<b$, of steepest-descent curves in
$U$ on a half-line $(-\infty,b)$ with $\gamma(t)\to x^\ast$ as $t\to-\infty$. Then there is a
homomorphism $\chi$ from the stabilizer $G_{x^\ast}$ to $\{\pm1\}$ with $gv=\chi(g)v$, and:

* the unstable set is $\{x^\ast\}\cup B_v\cup B_{-v}$, the branches $B_v$ and $B_{-v}$ are disjoint
  and neither contains $x^\ast$;
* each of $B_v$ and $B_{-v}$ is the image $\gamma(I)$ of one steepest-descent curve on an open
  interval $I$ that is nonempty and unbounded below;
* near $x^\ast$ the unstable set coincides with the image of $(-\delta,\delta)$ under a $C^1$ curve
  $c:\mathbb R\to\mathbb R^m$ with $c(0)=x^\ast$ and $c'(0)=v$;
* every $g\in G_{x^\ast}$ maps $B_v$ onto $B_{\chi(g)v}$;
* every point of $B_v\cup B_{-v}$ has stabilizer equal to the kernel of $\chi$.

Source: P. Pechukas, *On simple saddle points of a potential surface, the conservation of
nuclear symmetry along paths of steepest descent, and the symmetry of transition states*, The
Journal of Chemical Physics 64 (1976) (abstract, p. 1516), which considers a transition state that
is a simple saddle point joined to reactant and product by steepest-descent paths,
<https://doi.org/10.1063/1.432370>; the description of the two branches and of their stabilizers
is credited to the body of the same article (not read; unverified). -/
public theorem_wanted pechukas_transitionState_branches {m : ℕ} {G : Type*} [Group G]
    [Finite G] [DistribMulAction G (EuclideanSpace ℝ (Fin m))]
    [SMulCommClass ℝ G (EuclideanSpace ℝ (Fin m))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin m))]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) (hUG : ∀ g : G, ∀ y ∈ U, g • y ∈ U)
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hVG : ∀ g : G, ∀ y ∈ U, V (g • y) = V y)
    (xstar v : EuclideanSpace ℝ (Fin m)) (hxU : xstar ∈ U) (hts : IsTransitionState V xstar)
    (hv : IsTransitionVector V xstar v) :
    let branch : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)) := fun w =>
      {y | ∃ (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ), t < b ∧
        IsSteepestDescentOn V U (Set.Iio b) γ ∧ LeavesAlong xstar w (Set.Iio b) γ ∧ γ t = y}
    let unstable : Set (EuclideanSpace ℝ (Fin m)) :=
      insert xstar {y | ∃ (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ), t < b ∧
        IsSteepestDescentOn V U (Set.Iio b) γ ∧ Tendsto γ atBot (𝓝 xstar) ∧ γ t = y}
    ∃ χ : MulAction.stabilizer G xstar →* ℤˣ,
      (∀ g : MulAction.stabilizer G xstar, (g : G) • v = ((χ g : ℤ) : ℝ) • v) ∧
      unstable = insert xstar (branch v ∪ branch (-v)) ∧
      Disjoint (branch v) (branch (-v)) ∧
      xstar ∉ branch v ∪ branch (-v) ∧
      (∀ w ∈ ({v, -v} : Set (EuclideanSpace ℝ (Fin m))),
        ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin m)), IsOpen I ∧ IsPreconnected I ∧
          I.Nonempty ∧ (∀ t ∈ I, ∀ s ≤ t, s ∈ I) ∧ IsSteepestDescentOn V U I γ ∧
          branch w = γ '' I) ∧
      (∃ c : ℝ → EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 c ∧ c 0 = xstar ∧ HasDerivAt c v 0 ∧
        ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧
          Metric.ball xstar ε ∩ unstable = Metric.ball xstar ε ∩ c '' Set.Ioo (-δ) δ) ∧
      (∀ g : MulAction.stabilizer G xstar,
        (fun y => (g : G) • y) '' branch v = branch (((χ g : ℤ) : ℝ) • v)) ∧
      ∀ y ∈ branch v ∪ branch (-v),
        MulAction.stabilizer G y = χ.ker.map (MulAction.stabilizer G xstar).subtype

end WantedExt.Chemistry.PotentialEnergySurfaces
