/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Manifold.Bordism
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import WantedExt.Geometry.OutwardFirstBoundaryOrientationWanted

/-!
# Unoriented and oriented smooth cobordism rings

Closed smooth manifolds up to cobordism: the unoriented and oriented cobordism relations, the sets
of cobordism classes, and the graded rings that disjoint union and Cartesian product make of them.

A closed manifold is a singular manifold on the one-point space (Mathlib's `SingularManifold`)
that is Hausdorff. Mathlib gives the boundary of a manifold with boundary no smooth structure, so
"the boundary of `W` is diffeomorphic to `M`" is stated as a smooth embedding of `M` into `W`
whose image is the boundary. Orientations are the smooth orientation fields of
`IsSmoothOrientation`, and a boundary is oriented by the outward-first convention of
`outward_first_boundary_orientation`. Mathlib models a product `M × N` on a product of model
spaces, so the class of `M × N` is described through a closed manifold diffeomorphic to it.

## References

* [R. Thom, *Quelques propriétés globales des variétés différentiables*
  (Ch. IV, pp. 64–65)][thom1954quelques]
-/

@[expose] public section

namespace MathlibExt.Geometry.SmoothCobordismRingsWanted

open scoped Manifold ContDiff
open Manifold MathlibExt.Geometry.OutwardFirstBoundaryOrientationWanted

universe u

/-- **Closed smooth manifold.** For $n \ge 0$, a closed smooth $n$-manifold: a compact Hausdorff
smooth ($C^\infty$) manifold without boundary modelled on $\mathbb{R}^n$, the empty manifold
included. It is a singular manifold on the one-point space, whose map to the point carries no
information.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. I, p. 18; Ch. IV, p. 64)][thom1954quelques], whose manifolds are paracompact and of class
$C^\infty$, and whose cobordism classes are formed from compact manifolds. The Hausdorff
condition is the usual convention for manifolds, which the source leaves implicit. -/
structure ClosedManifold (n : ℕ) extends SingularManifold.{u} Unit ∞ (𝓡 n) where
  [t2Space : T2Space M]

attribute [instance] ClosedManifold.t2Space

namespace ClosedManifold

variable {n : ℕ}

noncomputable def sum (M N : ClosedManifold.{u} n) : ClosedManifold.{u} n where
  toSingularManifold := M.toSingularManifold.sum N.toSingularManifold
  t2Space := inferInstanceAs (T2Space (M.M ⊕ N.M))

end ClosedManifold

/-- **Unoriented cobordism.** Two closed smooth $n$-manifolds $M_1$ and $M_2$ are unorientedly
cobordant, $M_1 \sim_O M_2$, when there are a compact Hausdorff smooth $(n+1)$-manifold $W$ with
boundary, modelled on the closed half-space $\lbrace x \in \mathbb{R}^{n+1} : x_0 \ge 0 \rbrace$,
and a diffeomorphism from $M_1 \sqcup M_2$ onto its boundary $\partial W$. The diffeomorphism is
stated as a smooth embedding $f : M_1 \sqcup M_2 \to W$, a smooth immersion that is a topological
embedding, whose image is exactly $\partial W$, since $\partial W$ carries no smooth structure of
its own here. The manifold $W$ is taken in the universe of $M_1$ and $M_2$.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, pp. 64–65)][thom1954quelques]: the definition of cobordant manifolds (p. 64), with the
conditions of orientability dropped (p. 65). -/
def UnorientedCobordant {n : ℕ} (M₁ M₂ : ClosedManifold.{u} n) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W)
    (f : M₁.M ⊕ M₂.M → W),
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ f ∧ Set.range f = (𝓡∂ (n + 1)).boundary W

/-- **Unoriented cobordism classes.** The set $\Omega_n^O$ of unoriented cobordism classes of
closed smooth $n$-manifolds: the closed smooth $n$-manifolds up to the equivalence relation that
unoriented cobordism generates.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, pp. 64–65)][thom1954quelques]: the classes of cobordant manifolds (p. 64), with the
conditions of orientability dropped (p. 65). -/
def UnorientedCobordismGroup (n : ℕ) : Type (u + 1) :=
  Quot (UnorientedCobordant.{u} (n := n))

def UnorientedCobordismGroup.mk {n : ℕ} (M : ClosedManifold.{u} n) :
    UnorientedCobordismGroup.{u} n :=
  Quot.mk _ M

/-- **Closed oriented smooth manifold.** For $n \ge 0$, a closed oriented smooth $n$-manifold: a
closed smooth $n$-manifold $M$ with an orientation $o_p$ of each tangent space $T_pM$ that is
smooth: near each point, $o$ is the orientation of a smooth local frame of the tangent bundle, or
the opposite one. For $n = 0$ the orientation gives each point a sign.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, p. 64)][thom1954quelques], whose oriented cobordism classes are formed from compact
oriented manifolds. -/
structure OrientedClosedManifold (n : ℕ) extends ClosedManifold.{u} n where
  orientation : (p : M) → Orientation ℝ (TangentSpace (𝓡 n) p) (Fin n)
  isSmoothOrientation : IsSmoothOrientation (𝓡 n) M n orientation

namespace OrientedClosedManifold

variable {n : ℕ}

noncomputable def reverse (M : OrientedClosedManifold.{u} n) : OrientedClosedManifold.{u} n where
  toClosedManifold := M.toClosedManifold
  orientation p := -M.orientation p
  isSmoothOrientation p := by
    obtain ⟨U, hU, hp, s, hs, positive, h⟩ := M.isSmoothOrientation p
    refine ⟨U, hU, hp, s, hs, !positive, fun q hq => ?_⟩
    cases positive with
    | true => simp [h q hq]
    | false =>
      change -M.orientation q = _
      rw [h q hq]
      exact neg_neg (hs.toBasisAt hq).orientation

noncomputable def sumOrientation (M N : OrientedClosedManifold.{u} n) :
    (p : M.M ⊕ N.M) → Orientation ℝ (TangentSpace (𝓡 n) p) (Fin n)
  | .inl x => M.orientation x
  | .inr y => N.orientation y

end OrientedClosedManifold

open OrientedClosedManifold in
/-- **Oriented cobordism.** Two closed oriented smooth $n$-manifolds $M_1$ and $M_2$ are orientedly
cobordant, $M_1 \sim_{SO} M_2$, when there are a compact Hausdorff smooth $(n+1)$-manifold $W$ with
boundary, modelled on the closed half-space $\lbrace x \in \mathbb{R}^{n+1} : x_0 \ge 0 \rbrace$,
a smooth orientation $o$ of $W$, and a smooth embedding $f : M_1 \sqcup M_2 \to W$, a smooth
immersion that is a topological embedding, whose image is exactly the boundary $\partial W$, such
that $f$ carries the orientation of $M_1 \sqcup (-M_2)$ to the orientation that $\partial W$
inherits from $o$. Here $-M_2$ is $M_2$ with the opposite orientation, and $\partial W$ is
oriented outward first: for every point $p$ of $M_1 \sqcup M_2$, every ordered basis
$w_1, \dots, w_n$ of $T_p(M_1 \sqcup M_2)$ and every outward vector $v$ at $f(p)$, the vectors
$v, df_p(w_1), \dots, df_p(w_n)$ form a basis of $T_{f(p)}W$ whose sign for $o$ is the sign of
$w_1, \dots, w_n$ for the orientation of $M_1 \sqcup (-M_2)$ at $p$. A vector $v$ at a boundary
point is outward when $dt(v) < 0$, where $t \ge 0$ is the first coordinate of the preferred
half-space chart at that point. The sign of a basis for an orientation is $1$ when the basis
induces that orientation and $-1$ otherwise; for $n = 0$ the basis $w$ is empty and its sign is
the sign of the point $p$. Stating the diffeomorphism from $M_1 \sqcup M_2$ onto $\partial W$ as
the embedding $f$ is needed because $\partial W$ carries no smooth structure of its own here, and
$W$ is taken in the universe of $M_1$ and $M_2$.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, p. 64)][thom1954quelques]: the definition of cobordant oriented manifolds, where the
boundary is oriented through the homology boundary map
$\partial : H_{n+1}(W, \partial W) \to H_n(\partial W)$. The outward-first convention used here is
the one of the outward-first orientation of a smooth boundary. -/
def OrientedCobordant {n : ℕ} (M₁ M₂ : OrientedClosedManifold.{u} n) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W)
    (o : (p : W) → Orientation ℝ (TangentSpace (𝓡∂ (n + 1)) p) (Fin (n + 1)))
    (_ : IsSmoothOrientation (𝓡∂ (n + 1)) W (n + 1) o)
    (f : M₁.M ⊕ M₂.M → W) (hf : Set.range f = (𝓡∂ (n + 1)).boundary W),
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ f ∧
    ∀ (p : M₁.M ⊕ M₂.M) (w : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p))
      (v : TangentSpace (𝓡∂ (n + 1)) (f p)),
      IsOutward (k := n) ⟨f p, hf ▸ Set.mem_range_self p⟩ v →
      ∃ b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) (f p)),
        (fun i => b i) = Fin.cons v (fun i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) f p (w i)) ∧
        basisSign b (o (f p)) = basisSign w (sumOrientation M₁ M₂.reverse p)

/-- **Oriented cobordism classes.** The set $\Omega_n^{SO}$ of oriented cobordism classes of closed
oriented smooth $n$-manifolds: the closed oriented smooth $n$-manifolds up to the equivalence
relation that oriented cobordism generates.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, p. 64)][thom1954quelques]: the classes of cobordant oriented manifolds. -/
def OrientedCobordismGroup (n : ℕ) : Type (u + 1) :=
  Quot (OrientedCobordant.{u} (n := n))

def OrientedCobordismGroup.mk {n : ℕ} (M : OrientedClosedManifold.{u} n) :
    OrientedCobordismGroup.{u} n :=
  Quot.mk _ M

open OrientedClosedManifold in
def SumOrientationPreserving {n : ℕ} (M N P : OrientedClosedManifold.{u} n)
    (φ : M.M ⊕ N.M → P.M) : Prop :=
  ∀ (q : M.M ⊕ N.M) (w : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q)),
    ∃ b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) (φ q)),
      (fun i => b i) = (fun i => mfderiv (𝓡 n) (𝓡 n) φ q (w i)) ∧
      basisSign b (P.orientation (φ q)) = basisSign w (sumOrientation M N q)

def ProductOrientationPreserving {m n : ℕ} (M : OrientedClosedManifold.{u} m)
    (N : OrientedClosedManifold.{u} n) (P : OrientedClosedManifold.{u} (m + n))
    (φ : M.M × N.M → P.M) : Prop :=
  ∀ (x : M.M) (y : N.M) (b : Module.Basis (Fin m) ℝ (TangentSpace (𝓡 m) x))
    (c : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)),
    ∃ d : Module.Basis (Fin (m + n)) ℝ (TangentSpace (𝓡 (m + n)) (φ (x, y))),
      (fun i => d i) = (fun i => mfderiv ((𝓡 m).prod (𝓡 n)) (𝓡 (m + n)) φ (x, y)
        (((b.prod c).reindex finSumFinEquiv) i)) ∧
      basisSign d (P.orientation (φ (x, y))) =
        basisSign b (M.orientation x) * basisSign c (N.orientation y)

/-- **Unoriented cobordism is an equivalence relation.** For every $n \ge 0$, unoriented
cobordism of closed smooth $n$-manifolds is reflexive, symmetric and transitive.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, pp. 64–65)][thom1954quelques]: cobordism splits the compact oriented manifolds of each
dimension into equivalence classes, transitivity coming from gluing along $V''$ the two manifolds
with boundary that make $V$ and $V'$ cobordant to $V''$ (p. 64), and $V \sqcup (-V)$ is the
boundary of $V \times I$ (p. 65); the same definitions with the conditions of orientability
dropped give the mod 2 classes (p. 65). -/
theorem_wanted unorientedCobordant_equivalence (n : ℕ) :
    Equivalence (UnorientedCobordant.{u} (n := n))

/-- **The unoriented cobordism ring.** Write $\Omega_n^O$ for the set of unoriented cobordism
classes of closed smooth $n$-manifolds and $[M]$ for the class of $M$. Then there are an abelian
group structure and an $\mathbb{F}_2$-vector space structure on each $\Omega_n^O$, and a
commutative graded ring structure on $\Omega_*^O = \bigoplus_{n \ge 0} \Omega_n^O$ with these
groups as graded pieces, such that:

1. $[M \sqcup N] = [M] + [N]$ for all closed smooth $n$-manifolds $M$ and $N$;
2. for all closed smooth manifolds $M$ and $N$ of dimensions $m$ and $n$, some closed smooth
   $(m+n)$-manifold $P$ is diffeomorphic to $M \times N$, where $M \times N$ is modelled on
   $\mathbb{R}^m \times \mathbb{R}^n$;
3. $[M] \cdot [N] = [P]$ for every closed smooth $(m+n)$-manifold $P$ diffeomorphic to $M \times N$.

So each $\Omega_n^O$ is an $\mathbb{F}_2$-vector space under disjoint union, and Cartesian product
makes $\Omega_*^O$ a commutative graded ring whose graded pieces are $\mathbb{F}_2$-vector spaces,
that is, a commutative graded $\mathbb{F}_2$-algebra.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, p. 65)][thom1954quelques]: the classes form abelian groups under disjoint union, and the
product of manifolds defines a multiplication, anticommutative and distributive over addition, on
their direct sum; with the conditions of orientability dropped, this gives the ring $\mathfrak{N}$
of mod 2 cobordism classes, every element of which has order 2, so that anticommutativity there
is commutativity. The source does not prove item 2, which says that $M \times N$ is a closed
smooth $(m+n)$-manifold in the sense used here. -/
theorem_wanted unorientedCobordismRing :
    ∃ (_ : ∀ n, AddCommGroup (UnorientedCobordismGroup.{u} n))
      (_ : ∀ n, Module (ZMod 2) (UnorientedCobordismGroup.{u} n))
      (_ : DirectSum.GCommRing fun n => UnorientedCobordismGroup.{u} n),
      (∀ n (M N : ClosedManifold.{u} n),
        UnorientedCobordismGroup.mk (M.sum N) =
          UnorientedCobordismGroup.mk M + UnorientedCobordismGroup.mk N) ∧
      (∀ m n (M : ClosedManifold.{u} m) (N : ClosedManifold.{u} n),
        ∃ P : ClosedManifold.{u} (m + n),
          Nonempty ((M.M × N.M) ≃ₘ⟮(𝓡 m).prod (𝓡 n), 𝓡 (m + n)⟯ P.M)) ∧
      ∀ m n (M : ClosedManifold.{u} m) (N : ClosedManifold.{u} n) (P : ClosedManifold.{u} (m + n)),
        Nonempty ((M.M × N.M) ≃ₘ⟮(𝓡 m).prod (𝓡 n), 𝓡 (m + n)⟯ P.M) →
        GradedMonoid.GMul.mul (A := fun n => UnorientedCobordismGroup.{u} n)
          (UnorientedCobordismGroup.mk M) (UnorientedCobordismGroup.mk N) =
          UnorientedCobordismGroup.mk P

/-- **Oriented cobordism is an equivalence relation.** For every $n \ge 0$, oriented cobordism of
closed oriented smooth $n$-manifolds is reflexive, symmetric and transitive.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, pp. 64–65)][thom1954quelques]: cobordism splits the compact oriented manifolds of each
dimension into equivalence classes, transitivity coming from gluing along $V''$ the two manifolds
with boundary that make $V$ and $V'$ cobordant to $V''$ (p. 64), and $V \sqcup (-V)$ is the
boundary of $V \times I$ (p. 65). -/
theorem_wanted orientedCobordant_equivalence (n : ℕ) :
    Equivalence (OrientedCobordant.{u} (n := n))

/-- **The oriented cobordism ring.** Write $\Omega_n^{SO}$ for the set of oriented cobordism
classes of closed oriented smooth $n$-manifolds, $[M]$ for the class of $M$, and $-M$ for $M$ with
the opposite orientation. Then there are an abelian group structure on each $\Omega_n^{SO}$ and a
graded ring structure on $\Omega_*^{SO} = \bigoplus_{n \ge 0} \Omega_n^{SO}$ with these groups as
graded pieces, such that:

1. for all closed oriented smooth $n$-manifolds $M$ and $N$, some closed oriented smooth
   $n$-manifold $P$ has a diffeomorphism $\varphi : M \sqcup N \to P$ preserving orientations,
   where $M \sqcup N$ carries the orientation of $M$ on $M$ and that of $N$ on $N$;
2. $[P] = [M] + [N]$ for every such $P$ and $\varphi$;
3. $-[M] = [-M]$ for every closed oriented smooth $n$-manifold $M$;
4. for all closed oriented smooth manifolds $M$ and $N$ of dimensions $m$ and $n$, some closed
   oriented smooth $(m+n)$-manifold $P$ has a diffeomorphism $\varphi : M \times N \to P$
   preserving orientations, where $M \times N$, modelled on $\mathbb{R}^m \times \mathbb{R}^n$,
   carries the product orientation;
5. $[M] \cdot [N] = [P]$ for every such $P$ and $\varphi$;
6. $x \cdot y = (-1)^{mn}\, y \cdot x$ for all $x \in \Omega_m^{SO}$ and $y \in \Omega_n^{SO}$.

A diffeomorphism $\varphi$ preserves orientations when, at each point $q$, the differential
$d\varphi_q$ maps each ordered basis to one with the same sign; in the product orientation, the
sign of the basis $b_1, \dots, b_m, c_1, \dots, c_n$ of $T_{(x,y)}(M \times N)$, for ordered bases
$b$ of $T_xM$ and $c$ of $T_yN$, is the sign of $b$ times the sign of $c$. The sign of a basis for
an orientation is $1$ when the basis induces that orientation and $-1$ otherwise. So disjoint union
and Cartesian product make $\Omega_*^{SO}$ a graded-commutative ring, in which $-[M] = [-M]$.

Source: [R. Thom, *Quelques propriétés globales des variétés différentiables*
(Ch. IV, p. 65)][thom1954quelques]: $[V] + [V'] = [V \sqcup V']$ and $[V] + [-V] = 0$, so the
classes form abelian groups, and the product of manifolds defines a multiplication on their direct
sum, anticommutative (item 6) and distributive over addition. The source does not prove items 1
and 4, which say that $M \sqcup N$ and $M \times N$ are closed oriented smooth manifolds in the
sense used here. -/
theorem_wanted orientedCobordismRing :
    ∃ (_ : ∀ n, AddCommGroup (OrientedCobordismGroup.{u} n))
      (_ : DirectSum.GRing fun n => OrientedCobordismGroup.{u} n),
      (∀ n (M N : OrientedClosedManifold.{u} n),
        ∃ (P : OrientedClosedManifold.{u} n) (φ : (M.M ⊕ N.M) ≃ₘ⟮𝓡 n, 𝓡 n⟯ P.M),
          SumOrientationPreserving M N P ⇑φ) ∧
      (∀ n (M N P : OrientedClosedManifold.{u} n) (φ : (M.M ⊕ N.M) ≃ₘ⟮𝓡 n, 𝓡 n⟯ P.M),
        SumOrientationPreserving M N P ⇑φ →
        OrientedCobordismGroup.mk P =
          OrientedCobordismGroup.mk M + OrientedCobordismGroup.mk N) ∧
      (∀ n (M : OrientedClosedManifold.{u} n),
        -OrientedCobordismGroup.mk M = OrientedCobordismGroup.mk M.reverse) ∧
      (∀ m n (M : OrientedClosedManifold.{u} m) (N : OrientedClosedManifold.{u} n),
        ∃ (P : OrientedClosedManifold.{u} (m + n))
          (φ : (M.M × N.M) ≃ₘ⟮(𝓡 m).prod (𝓡 n), 𝓡 (m + n)⟯ P.M),
          ProductOrientationPreserving M N P ⇑φ) ∧
      (∀ m n (M : OrientedClosedManifold.{u} m) (N : OrientedClosedManifold.{u} n)
        (P : OrientedClosedManifold.{u} (m + n))
        (φ : (M.M × N.M) ≃ₘ⟮(𝓡 m).prod (𝓡 n), 𝓡 (m + n)⟯ P.M),
        ProductOrientationPreserving M N P ⇑φ →
        GradedMonoid.GMul.mul (A := fun n => OrientedCobordismGroup.{u} n)
          (OrientedCobordismGroup.mk M) (OrientedCobordismGroup.mk N) =
          OrientedCobordismGroup.mk P) ∧
      ∀ m n (x : OrientedCobordismGroup.{u} m) (y : OrientedCobordismGroup.{u} n),
        (⟨m + n, GradedMonoid.GMul.mul x y⟩ : GradedMonoid fun n => OrientedCobordismGroup.{u} n) =
          ⟨n + m, ((-1 : ℤ) ^ (m * n)) • GradedMonoid.GMul.mul y x⟩

end MathlibExt.Geometry.SmoothCobordismRingsWanted
