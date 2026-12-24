/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HarmonicDecay

/-!
# Dirichlet data on the open edges of a rectangle

For $a, b > 0$, the open rectangle $R = (0, a) \times (0, b)$ in the plane has four open edges:
the bottom $\{(x, 0) : 0 < x < a\}$, the top $\{(x, b) : 0 < x < a\}$, the left
$\{(0, y) : 0 < y < b\}$ and the right $\{(a, y) : 0 < y < b\}$; no corner belongs to any of them.
A solution with prescribed data on the four open edges, in the pointwise edge-value convention, is
a function that is harmonic on $R$ and equal to the data at every point of each open edge; the
values on an open edge are not required to be limits of interior values. In the one-edge problem
the data are $f(x)$ at $(x, 0)$ on the bottom edge and zero on the other three open edges.

## Main definitions

* `MathlibExt.Analysis.PDE.RectangleEdgeDirichlet.openRectangle` and the four open edges
  `bottomEdge`, `topEdge`, `leftEdge` and `rightEdge`.
* `MathlibExt.Analysis.PDE.RectangleEdgeDirichlet.IsEdgeDirichletSolution`: a solution with data
  on the four open edges, in the pointwise edge-value convention.
* `MathlibExt.Analysis.PDE.RectangleEdgeDirichlet.IsOneEdgeDirichletSolution`: a solution of the
  one-edge problem.

## Implementation notes

Points of the plane are those of `EuclideanSpace ℝ (Fin 2)`, with coordinates $x = p_0$ and
$y = p_1$, so that harmonicity on $R$ is
`MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn`: twice continuously differentiable on
$R$, with $u_{xx} + u_{yy} = 0$ at every point of $R$. The solution and the data are functions on
the whole plane: the definitions read the solution only on $R$ and on the four open edges, and the
datum of each edge only on that edge, so their other values do not matter. The definitions take
every real $a$ and $b$; for $a \le 0$ or $b \le 0$ the rectangle is empty, the bottom and top
edges are empty when $a \le 0$, and the left and right edges when $b \le 0$.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9, Eqs. (4.20)–(4.24),
  p. 259)][lebl2026diffyqs] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.RectangleEdgeDirichlet

open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)

/-- **Open rectangle.** For real numbers $a$ and $b$, the open rectangle $R = (0, a) \times (0, b)$
is the set of points $(x, y)$ of the plane with $0 < x < a$ and $0 < y < b$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9,
Eqs. (4.20)–(4.24), p. 259)][lebl2026diffyqs] (not read; unverified). -/
def openRectangle (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < b}

/-- **Bottom open edge of a rectangle.** For a real number $a$, the bottom open edge of the
rectangle $(0, a) \times (0, b)$ is the set of points $(x, 0)$ with $0 < x < a$, without its end
corners.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9,
Eqs. (4.20)–(4.24), p. 259)][lebl2026diffyqs] (not read; unverified). -/
def bottomEdge (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < a ∧ p 1 = 0}

/-- **Top open edge of a rectangle.** For real numbers $a$ and $b$, the top open edge of the
rectangle $(0, a) \times (0, b)$ is the set of points $(x, b)$ with $0 < x < a$, without its end
corners.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9,
Eqs. (4.20)–(4.24), p. 259)][lebl2026diffyqs] (not read; unverified). -/
def topEdge (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < a ∧ p 1 = b}

/-- **Left open edge of a rectangle.** For a real number $b$, the left open edge of the rectangle
$(0, a) \times (0, b)$ is the set of points $(0, y)$ with $0 < y < b$, without its end corners.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9,
Eqs. (4.20)–(4.24), p. 259)][lebl2026diffyqs] (not read; unverified). -/
def leftEdge (b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = 0 ∧ 0 < p 1 ∧ p 1 < b}

/-- **Right open edge of a rectangle.** For real numbers $a$ and $b$, the right open edge of the
rectangle $(0, a) \times (0, b)$ is the set of points $(a, y)$ with $0 < y < b$, without its end
corners.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9,
Eqs. (4.20)–(4.24), p. 259)][lebl2026diffyqs] (not read; unverified). -/
def rightEdge (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = a ∧ 0 < p 1 ∧ p 1 < b}

/-- **Solution with Dirichlet data on the open edges of a rectangle.** For real numbers $a$ and
$b$, data $g_{\mathrm{bottom}}$, $g_{\mathrm{top}}$, $g_{\mathrm{left}}$ and $g_{\mathrm{right}}$ on
the four open edges of the rectangle $R = (0, a) \times (0, b)$, and a real function $u$, the
function $u$ is a solution in the pointwise edge-value convention if it is harmonic on $R$ (twice
continuously differentiable on $R$, with $u_{xx} + u_{yy} = 0$ at every point of $R$) and equal to
the datum of each open edge at every point of that edge. No corner belongs to an open edge, and
the values of $u$ on an open edge are not required to be limits of its interior values. The data
and $u$ are functions on the plane; only the values of $u$ on $R$ and the open edges, and those of
each datum on its edge, enter.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9,
Eqs. (4.20)–(4.24), p. 259)][lebl2026diffyqs] (not read; unverified). -/
def IsEdgeDirichletSolution (a b : ℝ) (gBottom gTop gLeft gRight u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Prop :=
  IsHarmonicOn (openRectangle a b) u ∧
    (∀ p ∈ bottomEdge a, u p = gBottom p) ∧ (∀ p ∈ topEdge a b, u p = gTop p) ∧
    (∀ p ∈ leftEdge b, u p = gLeft p) ∧ (∀ p ∈ rightEdge a b, u p = gRight p)

/-- **Solution of the one-edge Dirichlet problem on a rectangle.** For real numbers $a$ and $b$, a
real function $f$ and a real function $u$, the function $u$ solves the one-edge problem in the
pointwise edge-value convention if it is a solution with the bottom data $u(x, 0) = f(x)$ for
$0 < x < a$ and zero data on the top, left and right open edges of $(0, a) \times (0, b)$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.9,
Eqs. (4.20)–(4.24), p. 259)][lebl2026diffyqs] (not read; unverified). -/
def IsOneEdgeDirichletSolution (a b : ℝ) (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsEdgeDirichletSolution a b (fun p => f (p 0)) 0 0 0 u

end MathlibExt.Analysis.PDE.RectangleEdgeDirichlet
