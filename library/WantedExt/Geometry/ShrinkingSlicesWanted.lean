/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibExt.Geometry.Euclidean.HypersurfaceCurvature

public section

open Filter Set
open scoped ContDiff Topology

namespace EuclideanGeometry

/-- **Shrinking slices in a smooth real hypersurface.** Let $n \ge 2$ and let
$g : \mathbb R \to \mathbb R$ be smooth, zero on $[-1,1]$ and positive elsewhere.
On the Euclidean space $\mathbb C^{n-1} \times \mathbb C$ put

$$\rho(z,w) = \operatorname{Im} w - g(\|z\|^2 + (\operatorname{Re} w)^2).$$

Then $\rho$ is smooth and is a regular defining function at every point of its zero set
$M$. Write $q_s=(0,s)$ for real $s$. The point $p=q_1$ lies in $M$. For $0<s<1$ the
hyperplane $H_s=\{w=s\}$ lies in $M$ near $q_s$, and its slice $X_s=M\cap H_s$ is
exactly the closed ball $\|z\|^2\le 1-s^2$ in that hyperplane. No complex subvariety of
an open set containing $X_s$ can lie in $M$ and contain the germ of $H_s$ at $q_s$.
The diameters of $X_s$ tend to zero as $s$ tends to $1$ from below.

There is no open neighborhood $U$ of $p$ such that for every $q\in M\cap U$ and every
complex subvariety $X$ through $q$ in some open neighborhood of $q$, if $X$ lies in $M$
near $q$, then some complex subvariety $Y$ of $U$ lies in $M$ and contains $X$ near $q$.
Containment near $q$ means inclusion on some neighborhood of $q$. A complex subvariety
of an open set is a subset given locally at every point of that open set by the
simultaneous vanishing of a family of holomorphic functions.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, Definition 6.5.1,
p. 182, Theorem 6.8.5 and Example 6.8.7, pp. 201-202)][lebl2026scv]. -/
theorem_wanted shrinking_slices_no_fixed_neighborhood (n : ℕ) (hn : 2 ≤ n)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hzero : ∀ t : ℝ, |t| ≤ 1 → g t = 0)
    (hpos : ∀ t : ℝ, 1 < |t| → 0 < g t) :
    let E := WithLp 2 (EuclideanSpace ℂ (Fin (n - 1)) × ℂ)
    let ρ : E → ℝ := fun x ↦ x.snd.im - g (‖x.fst‖ ^ 2 + x.snd.re ^ 2)
    let M := {x | ρ x = 0}
    let q : ℝ → E := fun s ↦ WithLp.toLp 2 (0, (s : ℂ))
    let H : ℝ → Set E := fun s ↦ {x | x.snd = (s : ℂ)}
    let X := fun s ↦ M ∩ H s
    let germLE := fun (a : E) (A B : Set E) ↦ ∀ᶠ x in 𝓝 a, x ∈ A → x ∈ B
    let variety := fun (U Y : Set E) ↦ IsOpen U ∧ Y ⊆ U ∧ ∀ a ∈ U,
      ∃ W : Set E, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧ ∃ F : Set (E → ℂ),
        (∀ f ∈ F, DifferentiableOn ℂ f W) ∧ ∀ x ∈ W, x ∈ Y ↔ ∀ f ∈ F, f x = 0
    ContDiff ℝ ∞ ρ ∧ (∀ a ∈ M, IsLocalDefiningFunction M ρ a) ∧ q 1 ∈ M ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, q s ∈ X s ∧ germLE (q s) (H s) M ∧
      X s = {x : E | x.snd = (s : ℂ) ∧ ‖x.fst‖ ^ 2 ≤ 1 - s ^ 2} ∧
      ¬ ∃ U Y, X s ⊆ U ∧ variety U Y ∧ Y ⊆ M ∧ germLE (q s) (H s) Y) ∧
    Tendsto (fun s ↦ Metric.diam (X s)) (𝓝[<] 1) (𝓝 0) ∧
    ¬ ∃ U : Set E, IsOpen U ∧ q 1 ∈ U ∧ ∀ a ∈ M ∩ U, ∀ V A,
      variety V A → a ∈ A → germLE a A M → ∃ Y, variety U Y ∧ Y ⊆ M ∧ germLE a A Y

end EuclideanGeometry
