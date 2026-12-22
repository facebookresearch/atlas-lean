/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ConwayKnotShared
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Polygonal spatial graphs in three-space

Polygonal embeddings of finite simple graphs in Euclidean three-space, orientation-reversing
homeomorphisms, topological achirality of graphs with labelled vertices, Gauss linking integrals
of edge cycles, unknotted curves, and Möbius ladders with their loops.

## References

E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283
(Introduction, pp. 271–273; §2, Definition, p. 274), https://doi.org/10.1007/bf01446435.

H. Morishita and R. Nikkuni, *Generalizations of the Conway–Gordon theorems and intrinsic
knotting on complete graphs*, arXiv:1807.02805v2 (2018) (§1, p. 1).

D. DeTurck and H. Gluck, *The Gauss linking integral on the 3-sphere and in hyperbolic 3-space*,
arXiv:math/0406276 (§2, p. 4).
-/

@[expose] public section

namespace Domains.Chemistry.EnumerationTopology

open MathlibExt.Topology.ConwayKnotShared.KnotTheory (R3 reflectZ)

/-- **Polygonal path.** A map $\gamma : \mathbb{R} \to \mathbb{R}^3$ is polygonal on $[0, 1]$
if there are a natural number $k$ and reals $0 = t_0 < t_1 < \dots < t_{k+1} = 1$ such that
$\gamma$ is affine on each interval $[t_i, t_{i+1}]$:
$\gamma(s) = \gamma(t_i) + \frac{s - t_i}{t_{i+1} - t_i}\,(\gamma(t_{i+1}) - \gamma(t_i))$ for
$t_i \le s \le t_{i+1}$. Nothing is required outside $[0, 1]$.

Source: derived here. -/
def IsPolygonalPath (γ : ℝ → R3) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 2) → ℝ), t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
    ∀ i : Fin (k + 1), ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
      γ s = γ (t i.castSucc) + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
        (γ (t i.succ) - γ (t i.castSucc))

/-- **Polygonal spatial graph.** For a simple graph $\Gamma$ on a vertex type $V$, a polygonal
embedding $f$ of $\Gamma$ in $\mathbb{R}^3$ consists of pairwise distinct points $f(v)$ for the
vertices and, for each ordered pair of adjacent vertices $u, v$, a map
$f_{uv} : \mathbb{R} \to \mathbb{R}^3$, polygonal on $[0, 1]$, with $f_{uv}(0) = f(u)$ and
$f_{uv}(1) = f(v)$, injective on $[0, 1]$, and with $f_{vu}(s) = f_{uv}(1 - s)$ for every real
$s$. The arc $f_{uv}$ meets no vertex point at a parameter in the open interval $(0, 1)$, and two
arcs of distinct edges meet, on $[0, 1]$, only at vertex points.

Source: H. Morishita and R. Nikkuni, *Generalizations of the Conway–Gordon theorems and
intrinsic knotting on complete graphs*, arXiv:1807.02805v2 (2018) (§1, p. 1), which works with
piecewise-linear embeddings of finite simple graphs in $\mathbb{R}^3$; the parametrization by
polygonal arcs is derived here. -/
structure SpatialGraph {V : Type} (Γ : SimpleGraph V) where
  /-- The point of each vertex. -/
  vertex : V → R3
  /-- The arc of each ordered pair of vertices, used on the unit interval. -/
  arc : V → V → ℝ → R3
  /-- Distinct vertices have distinct points. -/
  vertex_injective : Function.Injective vertex
  /-- The arc of an edge is polygonal on the unit interval. -/
  arc_polygonal : ∀ u v, Γ.Adj u v → IsPolygonalPath (arc u v)
  /-- The arc from the first vertex starts at its point. -/
  arc_zero : ∀ u v, Γ.Adj u v → arc u v 0 = vertex u
  /-- The arc to the second vertex ends at its point. -/
  arc_one : ∀ u v, Γ.Adj u v → arc u v 1 = vertex v
  /-- The arc of the reversed pair is the reversed arc. -/
  arc_symm : ∀ u v, Γ.Adj u v → ∀ s, arc v u s = arc u v (1 - s)
  /-- The arc of an edge is injective on the unit interval. -/
  arc_injOn : ∀ u v, Γ.Adj u v → Set.InjOn (arc u v) (Set.Icc 0 1)
  /-- The interior of an arc meets no vertex point. -/
  arc_avoids_vertices : ∀ u v, Γ.Adj u v → ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v s ≠ vertex w
  /-- Arcs of distinct edges meet only at vertex points. -/
  arc_disjoint : ∀ u v u' v', Γ.Adj u v → Γ.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, arc u v s = arc u' v' s' →
      ∃ w, arc u v s = vertex w

namespace SpatialGraph

variable {V : Type} {Γ : SimpleGraph V}

/-- **Image of a spatial graph.** The image of a polygonal embedding $f$ of a graph $\Gamma$ is
the subset of $\mathbb{R}^3$ made of the vertex points and of the arcs $f_{uv}([0, 1])$ of all
ordered pairs of adjacent vertices $u, v$.

Source: derived here. -/
def image (f : SpatialGraph Γ) : Set R3 :=
  Set.range f.vertex ∪ ⋃ u, ⋃ v, ⋃ (_ : Γ.Adj u v), f.arc u v '' Set.Icc 0 1

end SpatialGraph

/-- **Orientation-reversing homeomorphism.** A homeomorphism $h$ of $\mathbb{R}^3$ is
orientation-reversing here if it is isotopic to the reflection $(x, y, z) \mapsto (x, y, -z)$:
there is a family $(\Phi_t)_{t \in \mathbb{R}}$ of homeomorphisms of $\mathbb{R}^3$ such that
$(t, x) \mapsto \Phi_t(x)$ and $(t, x) \mapsto \Phi_t^{-1}(x)$ are continuous on
$[0, 1] \times \mathbb{R}^3$, $\Phi_0 = h$ and $\Phi_1$ is the reflection.

Source: E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283
(Introduction, p. 272), for orientation-reversing maps of three-space; the encoding by an isotopy
to a reflection is derived here. -/
def IsOrientationReversing (h : R3 ≃ₜ R3) : Prop :=
  ∃ Φ : ℝ → R3 ≃ₜ R3,
    ContinuousOn (fun p : ℝ × R3 => Φ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set R3)) ∧
    ContinuousOn (fun p : ℝ × R3 => (Φ p.1).symm p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set R3)) ∧
    (∀ x, Φ 0 x = h x) ∧ ∀ x, Φ 1 x = reflectZ x

/-- **Achiral with labelled vertices.** A polygonal embedding $f$ of a graph $\Gamma$ is
topologically achiral with labelled vertices if some orientation-reversing homeomorphism $h$ of
$\mathbb{R}^3$, in the sense of isotopy to a reflection, maps the image of $f$ onto itself and
fixes the point of every vertex.

Source: E. Flapan, W. R. Fletcher and R. Nikkuni, *Reduced Wu and generalized Simon invariants
for spatial graphs*, arXiv:1309.2886v2 (2014) (Introduction, p. 1), for orientation-reversing
homeomorphisms of the three-sphere that map an embedded graph onto itself and fix every vertex;
E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283 (Introduction,
pp. 271–272), for topological achirality. -/
def SpatialGraph.IsAchiralLabeled {V : Type} {Γ : SimpleGraph V} (f : SpatialGraph Γ) : Prop :=
  ∃ h : R3 ≃ₜ R3, IsOrientationReversing h ∧ h '' f.image = f.image ∧
    ∀ v, h (f.vertex v) = f.vertex v

/-- **Gauss linking integral of two arcs.** For maps $\alpha$ and $\beta$ from $\mathbb{R}$ to
$\mathbb{R}^3$ this is the number

$$\frac{1}{4\pi}\int_0^1\int_0^1
\frac{\det\big(\alpha'(s), \beta'(t), \alpha(s) - \beta(t)\big)}{|\alpha(s) - \beta(t)|^3}
\,dt\,ds,$$

where the derivative of a map at a point where it is not differentiable is taken to be $0$, the
quotient by $0$ is $0$, and the integral of a non-integrable function is $0$.

Source: D. DeTurck and H. Gluck, *The Gauss linking integral on the 3-sphere and in hyperbolic
3-space*, arXiv:math/0406276 (§2, p. 4), crediting C. F. Gauss (1833), where the integral is
taken over two closed curves; its restriction to a pair of arcs is derived here. -/
noncomputable def gaussLinkingIntegral (α β : ℝ → R3) : ℝ :=
  (4 * Real.pi)⁻¹ * intervalIntegral (fun s => intervalIntegral (fun t =>
    dotProduct (deriv α s).ofLp (crossProduct (deriv β t).ofLp (α s - β t).ofLp) /
      ‖α s - β t‖ ^ 3) 0 1 MeasureTheory.volume) 0 1 MeasureTheory.volume

/-- **Darts of a cyclic list.** For a list $v_1, \dots, v_k$ of vertices, the list of consecutive
pairs $(v_1, v_2), \dots, (v_{k-1}, v_k), (v_k, v_1)$, read cyclically; it is empty for the empty
list.

Source: derived here. -/
def cycleDarts {V : Type} (c : List V) : List (V × V) := c.zip (c.rotate 1)

/-- **Linking integral of two edge cycles.** For a polygonal embedding $f$ of a graph and two
cyclic lists of vertices $c$ and $d$, the sum, over the consecutive pairs $(u, v)$ of $c$ and
$(u', v')$ of $d$, of the Gauss linking integrals of the arcs $f_{uv}$ and $f_{u'v'}$.

Source: D. DeTurck and H. Gluck, *The Gauss linking integral on the 3-sphere and in hyperbolic
3-space*, arXiv:math/0406276 (§2, p. 4), for the linking integral of two closed curves; the sum
over the arcs of edge cycles is derived here. -/
noncomputable def SpatialGraph.cycleLinking {V : Type} {Γ : SimpleGraph V} (f : SpatialGraph Γ)
    (c d : List V) : ℝ :=
  ((cycleDarts c).map fun e =>
    ((cycleDarts d).map fun e' => gaussLinkingIntegral (f.arc e.1 e.2) (f.arc e'.1 e'.2)).sum).sum

/-- **Image of an edge cycle.** For a polygonal embedding $f$ of a graph and a cyclic list of
vertices $c$, the union of the arcs $f_{uv}([0, 1])$ over the consecutive pairs $(u, v)$ of $c$.

Source: derived here. -/
def SpatialGraph.cycleImage {V : Type} {Γ : SimpleGraph V} (f : SpatialGraph Γ) (c : List V) :
    Set R3 :=
  ⋃ e ∈ cycleDarts c, f.arc e.1 e.2 '' Set.Icc 0 1

/-- **Planar unit circle.** The circle $\{(x, y, 0) : x^2 + y^2 = 1\}$ in $\mathbb{R}^3$.

Source: derived here. -/
def unitCircleXY : Set R3 := {x | x.ofLp 2 = 0 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1}

/-- **Unknotted curve.** A subset $C$ of $\mathbb{R}^3$ is unknotted here if some homeomorphism of
$\mathbb{R}^3$ maps it onto the planar unit circle $\{(x, y, 0) : x^2 + y^2 = 1\}$.

Source: H. Morishita and R. Nikkuni, *Generalizations of the Conway–Gordon theorems and
intrinsic knotting on complete graphs*, arXiv:1807.02805v2 (2018) (§1, p. 2), for knotted and
unknotted cycles of spatial graphs, up to homeomorphism of $\mathbb{R}^3$; the comparison with
the planar unit circle is derived here. -/
def IsUnknottedCurve (C : Set R3) : Prop := ∃ h : R3 ≃ₜ R3, h '' C = unitCircleXY

/-- **Möbius ladder.** For a natural number $n$, the Möbius ladder $M_n$ is the simple graph on
the vertices $v_0, \dots, v_{2n-1}$ whose edges are the $2n$ sides $v_i v_{i+1}$ of the loop and
the $n$ rungs $v_i v_{i+n}$, indices taken modulo $2n$ (self-pairs are not edges).

Source: E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283 (§2,
Definition, p. 274), up to homeomorphism of graphs. -/
def mobiusLadder (n : ℕ) : SimpleGraph (Fin (2 * n)) :=
  SimpleGraph.fromRel fun i j =>
    j.val = (i.val + 1) % (2 * n) ∨ j.val = (i.val + n) % (2 * n)

/-- **Loop of an embedded Möbius ladder.** For a polygonal embedding $f$ of the Möbius ladder
$M_n$, the union of the arcs $f_{v_i v_{i+1}}([0, 1])$ of the $2n$ sides of its loop, indices
modulo $2n$.

Source: E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283 (§2,
Definition, p. 274). -/
def loopImage {n : ℕ} (f : SpatialGraph (mobiusLadder n)) : Set R3 :=
  ⋃ i : Fin (2 * n), ⋃ j : Fin (2 * n), ⋃ (_ : j.val = (i.val + 1) % (2 * n)),
    f.arc i j '' Set.Icc 0 1

end Domains.Chemistry.EnumerationTopology
