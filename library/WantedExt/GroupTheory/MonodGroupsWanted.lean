/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace MathlibExt.GroupTheory.MonodGroupsWanted

noncomputable section

/-- **The real projective line.** The projectivization $\mathbb{P}^1(\mathbb{R})$ of $\mathbb{R}^2$,
whose points are the lines through the origin, written $[x : y]$ for $(x, y) \ne (0, 0)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
abbrev RealProjectiveLine := Projectivization ℝ (Fin 2 → ℝ)

/-- **Finite points of the real projective line.** For $t \in \mathbb{R}$, the point $[t : 1]$, the
class of the nonzero vector $(t, 1)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def finitePoint (t : ℝ) : RealProjectiveLine :=
  Projectivization.mk ℝ ![t, 1] (by
    intro h
    have := congrFun h 1
    simp at this)

/-- **The point at infinity of the real projective line.** The point $\infty = [1 : 0]$, the class
of the nonzero vector $(1, 0)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def infinity : RealProjectiveLine :=
  Projectivization.mk ℝ ![1, 0] (by
    intro h
    have := congrFun h 0
    simp at this)

/-- **Projective action of SL₂(A) on the real projective line.**


For a subring $A$ of $\mathbb{R}$, a matrix $m \in \mathrm{SL}_2(A)$ and a point $p$ of the real
projective line $\mathbb{P}^1(\mathbb{R})$, the image of $p$ under $m$ with its entries read in
$\mathbb{R}$: the class of $m$ in $\mathrm{PSL}_2(\mathbb{R})$ acts on homogeneous coordinates by
$[v] \mapsto [mv]$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def projectiveMap (A : Subring ℝ) (m : Matrix.SpecialLinearGroup (Fin 2) A)
    (p : RealProjectiveLine) : RealProjectiveLine :=
  (Matrix.SpecialLinearGroup.map A.subtype m :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p

/-- **Hyperbolic fixed points of PSL₂(A) on the real projective line.**


For a subring $A$ of $\mathbb{R}$, the set of points $p$ of the real projective line with
$m \cdot p = p$ for some $m \in \mathrm{SL}_2(A)$ whose trace, read in $\mathbb{R}$, satisfies
$2 < |m_{00} + m_{11}|$, where $m \cdot p$ is the projective action of $m$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def hyperbolicFixedPoints (A : Subring ℝ) : Set RealProjectiveLine :=
  {p | ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
    2 < |(m 0 0 : ℝ) + (m 1 1 : ℝ)| ∧ projectiveMap A m p = p}

/-- **Determinant of two plane vectors.** For $v, w \in \mathbb{R}^2$, the determinant
$\det(v, w) = v_0 w_1 - v_1 w_0$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def detPair (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- **Positive cyclic order on the real projective line.**


For points $x, y, z$ of the real projective line with chosen representatives
$\hat x, \hat y, \hat z \in \mathbb{R}^2 \setminus \{0\}$, the triple $(x, y, z)$ is positively
ordered when $0 < \det(\hat x, \hat y)\,\det(\hat y, \hat z)\,\det(\hat z, \hat x)$, where
$\det(v, w) = v_0 w_1 - v_1 w_0$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def PositivelyOrdered (x y z : RealProjectiveLine) : Prop :=
  0 < detPair x.rep y.rep * detPair y.rep z.rep * detPair z.rep x.rep

/-- **Orientation-preserving homeomorphisms of the real projective line.** A homeomorphism $g$ of
the real projective line preserves orientation when, for all points $x, y, z$, if $(x, y, z)$ is
positively ordered then so is $(g(x), g(y), g(z))$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def PreservesOrientation (g : RealProjectiveLine ≃ₜ RealProjectiveLine) : Prop :=
  ∀ x y z, PositivelyOrdered x y z → PositivelyOrdered (g x) (g y) (g z)

/-- **Closed arcs of the real projective line.** For points $a, b$ of the real projective line, the
set of the points $x$ with $x = a$, $x = b$ or $(a, x, b)$ positively ordered.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def closedArc (a b : RealProjectiveLine) : Set RealProjectiveLine :=
  {x | x = a ∨ x = b ∨ PositivelyOrdered a x b}

/-- **Projectively piecewise homeomorphisms of the real projective line.**


For a subring $A$ of $\mathbb{R}$, a homeomorphism $g$ of the real projective line is projectively
piecewise over $A$ when either $g(x) = m \cdot x$ for every $x$, for some $m \in \mathrm{SL}_2(A)$,
or there are $n$ and points $a_i \ne b_i$ for $i < n$, all hyperbolic fixed points of $A$, such
that: the closed arcs consisting of $a_i$, $b_i$ and the points $x$ with $(a_i, x, b_i)$ positively
ordered cover the line; no point $x$ has both $(a_i, x, b_i)$ and $(a_j, x, b_j)$ positively ordered
for $i \ne j$; and on each closed arc $g$ agrees with $x \mapsto m \cdot x$ for some
$m \in \mathrm{SL}_2(A)$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def ProjectivelyPiecewise (A : Subring ℝ)
    (g : RealProjectiveLine ≃ₜ RealProjectiveLine) : Prop :=
  (∃ m : Matrix.SpecialLinearGroup (Fin 2) A, ∀ x, g x = projectiveMap A m x) ∨
  ∃ (n : ℕ) (a b : Fin n → RealProjectiveLine),
    (∀ i, a i ≠ b i ∧ a i ∈ hyperbolicFixedPoints A ∧ b i ∈ hyperbolicFixedPoints A) ∧
    (∀ x, ∃ i, x ∈ closedArc (a i) (b i)) ∧
    (∀ i j, i ≠ j → ∀ x,
      ¬ (PositivelyOrdered (a i) x (b i) ∧ PositivelyOrdered (a j) x (b j))) ∧
    (∀ i, ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
      ∀ x ∈ closedArc (a i) (b i), g x = projectiveMap A m x)

/-- **Points in the same piece of the real line cut at a finite set.**


For a finite set $B$ of reals and reals $x, y$, the points $x$ and $y$ lie in the same piece when
$x < b$ if and only if $y < b$, for every $b \in B$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def SameRealPiece (B : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ b ∈ B, (x < b ↔ y < b)

/-- **Piecewise projective homeomorphisms of the real line.**


For a subring $A$ of $\mathbb{R}$, a homeomorphism $h$ of $\mathbb{R}$ is real-piecewise over $A$
when there is a finite set $B$ of reals such that $[b : 1]$ is a hyperbolic fixed point of $A$ for
every $b \in B$, and for every $x \notin B$ there is $m \in \mathrm{SL}_2(A)$ with
$[h(y) : 1] = m \cdot [y : 1]$ for every $y \notin B$ in the same piece as $x$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def RealPiecewise (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  ∃ B : Finset ℝ,
    (∀ b ∈ B, finitePoint b ∈ hyperbolicFixedPoints A) ∧
    ∀ x, x ∉ B → ∃ m : Matrix.SpecialLinearGroup (Fin 2) A,
      ∀ y, y ∉ B → SameRealPiece B x y →
        finitePoint (h y) = projectiveMap A m (finitePoint y)

/-- **Compatibility at infinity of a real-line homeomorphism.**


For a subring $A$ of $\mathbb{R}$, a homeomorphism $h$ of $\mathbb{R}$ is compatible at infinity
when, if $[1 : 0]$ is not a hyperbolic fixed point of $A$, there are $m \in \mathrm{SL}_2(A)$
and $R > 0$ with $[h(t) : 1] = m \cdot [t : 1]$ for every real $t$ with $R < |t|$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def CompatibleAtInfinity (A : Subring ℝ) (h : ℝ ≃ₜ ℝ) : Prop :=
  infinity ∉ hyperbolicFixedPoints A →
    ∃ (m : Matrix.SpecialLinearGroup (Fin 2) A) (R : ℝ), 0 < R ∧
      ∀ t, R < |t| → finitePoint (h t) = projectiveMap A m (finitePoint t)

/-- **Stabilizer of infinity in a group of homeomorphisms.**


For a subgroup $G$ of the homeomorphisms of the real projective line, the subgroup of the elements
$g \in G$ with $g([1 : 0]) = [1 : 0]$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
def infinityStabilizer (G : Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine)) :
    Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine) :=
  G ⊓ MulAction.stabilizer (RealProjectiveLine ≃ₜ RealProjectiveLine) infinity

/-- **Monod's groups as a bundle.**


For each subring $A$ of $\mathbb{R}$, a subgroup $G(A)$ of the homeomorphisms of the real projective
line, a subgroup $H(A)$ of the homeomorphisms of $\mathbb{R}$, and a group isomorphism $\rho_A$ from
the stabilizer of $[1 : 0]$ in $G(A)$ onto $H(A)$, such that: $g \in G(A)$ exactly when $g$
preserves orientation (for all $x, y, z$, if $(x, y, z)$ is positively ordered then so is
$(g(x), g(y), g(z))$) and $g$ is projectively piecewise over $A$; $h \in H(A)$ exactly when $h$ is
strictly increasing, real-piecewise over $A$ and compatible at infinity;
$[\rho_A(g)(t) : 1] = g([t : 1])$ for every $g$ and every real $t$; and $h \in H(\mathbb{R})$
exactly when $h$ is strictly increasing and real-piecewise over $\mathbb{R}$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
structure MonodGroups where
  G : Subring ℝ → Subgroup (RealProjectiveLine ≃ₜ RealProjectiveLine)
  mem_G : ∀ (A : Subring ℝ) (g : RealProjectiveLine ≃ₜ RealProjectiveLine),
    g ∈ G A ↔ PreservesOrientation g ∧ ProjectivelyPiecewise A g
  H : Subring ℝ → Subgroup (ℝ ≃ₜ ℝ)
  mem_H : ∀ (A : Subring ℝ) (h : ℝ ≃ₜ ℝ),
    h ∈ H A ↔ StrictMono h ∧ RealPiecewise A h ∧ CompatibleAtInfinity A h
  restriction : ∀ A : Subring ℝ, infinityStabilizer (G A) ≃* H A
  restriction_apply : ∀ (A : Subring ℝ) (g : infinityStabilizer (G A)) (t : ℝ),
    finitePoint ((restriction A g : ℝ ≃ₜ ℝ) t) =
      (g : RealProjectiveLine ≃ₜ RealProjectiveLine) (finitePoint t)
  mem_ambient : ∀ h : ℝ ≃ₜ ℝ,
    h ∈ H ⊤ ↔ StrictMono h ∧ RealPiecewise ⊤ h

/-- **The ambient group of Monod's groups.** For a bundle of Monod's groups, its group
$H(\mathbb{R})$, which by the bundle's conditions consists exactly of the strictly increasing
homeomorphisms of $\mathbb{R}$ that are real-piecewise over $\mathbb{R}$.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction". -/
abbrev ambientH (groups : MonodGroups) : Subgroup (ℝ ≃ₜ ℝ) := groups.H ⊤

/-- **Monod's groups of piecewise projective homeomorphisms.** For every unital subring
A of ℝ, G(A) consists exactly of the orientation-preserving homeomorphisms of the real
projective line that are PSL₂(A) on a finite interval partition with endpoints at hyperbolic
fixed points. H(A) is its infinity stabilizer, identified by restriction with a subgroup of
orientation-preserving real-line homeomorphisms having finitely many permitted breakpoints.
The notation H means H(ℝ).

SL representatives are mapped into ℝ before applying Mathlib's PSL action; hyperbolicity
means absolute trace greater than 2. The empty-breakpoint case is a global projective map.
The real-line description includes the infinity convention from the projective definition:
when infinity is not a hyperbolic fixed point, the two tails must share one PSL₂(A) formula.
For A = ℝ this condition is unnecessary, as stated by `mem_ambient`.

Source: Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad.
Sci. USA 110 (2013), no. 12, 4524–4527, Section "Construction".
https://doi.org/10.1073/pnas.1218426110; https://arxiv.org/abs/1209.5229v2. -/
public def_wanted monodGroups : MonodGroups

end

end MathlibExt.GroupTheory.MonodGroupsWanted
