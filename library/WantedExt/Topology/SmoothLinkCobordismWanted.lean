/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import MathlibExt.Geometry.MorseTheorySharedDefs
public import MathlibExt.Topology.Knot.EuclideanLink
public import MathlibExt.Geometry.OutwardFirstBoundaryOrientation

/-!
# Smooth link cobordisms and elementary Morse pieces

Smooth oriented link cobordisms between oriented links in $\mathbb{R}^3$: compact oriented
surfaces in $\mathbb{R}^3 \times [0, 1]$ that agree with product collars over the two links near
the ends, taken up to smooth ambient isotopy fixing the ends. Vertical stacking, the identity
cylinders and the Euler characteristic of a cobordism, and the elementary Morse cobordisms
(births, saddles and deaths) that the height function cuts a cobordism into after it has been put in
generic Morse position.

A cobordism is an abstract compact smooth surface with boundary together with a smooth embedding
into $\mathbb{R}^3 \times \mathbb{R}$, since Mathlib has no embedded submanifolds. Orientations
are the smooth orientation fields of `IsSmoothOrientation`, and the boundary is oriented outward
first, with `IsOutward` and `basisSign`. Links are the parametrized links of `ParametrizedLink`,
and critical points, nondegeneracy, Morse indices and Betti numbers are those of
`MathlibExt.Geometry.MorseTheoryShared`.

## References

* [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
  (§6, p. 1468; §8.1, pp. 1471–1473; §8.2, p. 1475)][barnatan2005khovanov]
* [J. S. Carter and M. Saito, *Knotted Surfaces and Their Diagrams*
  (Chapters 1 and 2)][carter1998knotted] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Topology.SmoothLinkCobordismWanted

open scoped Manifold ContDiff
open Manifold MathlibExt.Topology.Knot.Euclidean MathlibExt.Geometry.Euclidean.Ropelength
  MathlibExt.Geometry.OutwardFirstBoundaryOrientationWanted MathlibExt.Geometry.MorseTheoryShared

/-- **Smooth ambient isotopy of $\mathbb{R}^3 \times [0, 1]$ fixing the ends.** Write
$X = \mathbb{R}^3 \times [0, 1]$, the points $(x, t)$ of $\mathbb{R}^3 \times \mathbb{R}$ with
$0 \le t \le 1$. A smooth ambient isotopy of $X$ fixing $\mathbb{R}^3 \times \lbrace 0 \rbrace$
and $\mathbb{R}^3 \times \lbrace 1 \rbrace$ pointwise consists of two families of maps
$H_s, G_s \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3 \times \mathbb{R}$, indexed by
times $s \in \mathbb{R}$, such that $(s, y) \mapsto H_s(y)$ and $(s, y) \mapsto G_s(y)$ are
$C^\infty$ on $\mathbb{R} \times X$, with derivatives taken within $\mathbb{R} \times X$; $H_s$
and $G_s$ map $X$ into $X$, and $G_s(H_s(y)) = y$ and $H_s(G_s(y)) = y$ for all $s$ and all
$y \in X$; $H_0$ is the identity on $X$; and $H_s(y) = y$ for all $s$ and all $y = (x, t)$ with
$t = 0$ or $t = 1$. Values outside $X$ play no role.

Source: the smooth ambient isotopy of $\mathbb{R}^3 \times [0, 1]$ fixing
$\mathbb{R}^3 \times \lbrace 0, 1 \rbrace$ pointwise of [J. S. Carter and M. Saito, *Knotted
Surfaces and Their Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read; unverified).
[D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1471)][barnatan2005khovanov] takes cobordisms modulo isotopies without defining them.
The description by two families of maps indexed by all real times is added here. -/
structure SlabIsotopy where
  H : ℝ → R3 × ℝ → R3 × ℝ
  Hinv : ℝ → R3 × ℝ → R3 × ℝ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry H) (Set.univ ×ˢ {y : R3 × ℝ | y.2 ∈ Set.Icc 0 1})
  smooth_inv :
    ContDiffOn ℝ ∞ (Function.uncurry Hinv) (Set.univ ×ˢ {y : R3 × ℝ | y.2 ∈ Set.Icc 0 1})
  mapsTo : ∀ s, Set.MapsTo (H s) {y : R3 × ℝ | y.2 ∈ Set.Icc 0 1} {y | y.2 ∈ Set.Icc 0 1}
  mapsTo_inv : ∀ s, Set.MapsTo (Hinv s) {y : R3 × ℝ | y.2 ∈ Set.Icc 0 1} {y | y.2 ∈ Set.Icc 0 1}
  inv_left : ∀ s (y : R3 × ℝ), y.2 ∈ Set.Icc (0 : ℝ) 1 → Hinv s (H s y) = y
  inv_right : ∀ s (y : R3 × ℝ), y.2 ∈ Set.Icc (0 : ℝ) 1 → H s (Hinv s y) = y
  start : ∀ y : R3 × ℝ, y.2 ∈ Set.Icc (0 : ℝ) 1 → H 0 y = y
  fix_ends : ∀ s (y : R3 × ℝ), y.2 = 0 ∨ y.2 = 1 → H s y = y

/-- **Smooth oriented link cobordism.** Let $L_0$ and $L_1$ be oriented smooth links in
$\mathbb{R}^3$, possibly empty, given as parametrized links with $n_0$ and $n_1$ components
(`ParametrizedLink`: families of smooth $2\pi$-periodic immersed curves, injective on a period,
with pairwise disjoint traces, oriented by their parametrizations); write $L_0$ and $L_1$ also for
their traces. A smooth oriented link cobordism $\Sigma \colon L_0 \to L_1$ is a compact oriented
$2$-dimensional smooth submanifold $\Sigma$ of $\mathbb{R}^3 \times [0, 1]$, given by:

1. a compact smooth surface $S$ with boundary, modelled on the half-plane
   $\lbrace x \in \mathbb{R}^2 : x_0 \ge 0 \rbrace$, possibly empty;
2. a smooth orientation $o$ of $S$ (`IsSmoothOrientation`): near each point, $o$ is the
   orientation of a smooth local frame of the tangent bundle or its opposite;
3. a smooth embedding $f \colon S \to \mathbb{R}^3 \times \mathbb{R}$, a smooth immersion that
   is a topological embedding, with every $f(p) = (x, t)$ satisfying $0 \le t \le 1$; then
   $\Sigma = f(S)$;
4. boundary $f(\partial S) = (L_0 \times \lbrace 0 \rbrace) \cup (L_1 \times \lbrace 1 \rbrace)$;
5. product collars at the ends: for some $\varepsilon > 0$, the points of $\Sigma$ with
   $t < \varepsilon$ are exactly $L_0 \times [0, \varepsilon)$, and the points of $\Sigma$ with
   $t > 1 - \varepsilon$ are exactly $L_1 \times (1 - \varepsilon, 1]$;
6. oriented boundary $\partial \Sigma = (-L_0 \times \lbrace 0 \rbrace) \sqcup
   (L_1 \times \lbrace 1 \rbrace)$, where $\partial S$ is oriented outward first. Precisely, let
   $p \in \partial S$, let $v \in T_pS$ be outward (`IsOutward`: $d\tau(v) < 0$ for the first
   coordinate $\tau \ge 0$ of the preferred half-plane chart at $p$), and let $w \in T_pS$ with
   $df_p(w) = (\gamma'(s), 0)$, where $f(p) = (\gamma(s), t)$ for a component curve $\gamma$ of
   $L_0$ with $t = 0$, or of $L_1$ with $t = 1$. Then $(v, w)$ is a basis of $T_pS$ whose sign
   for $o$ (`basisSign`: $1$ if it induces $o$, $-1$ otherwise) is $-1$ when $\gamma$ is a
   component of $L_0$ and $1$ when $\gamma$ is a component of $L_1$.

The surface $S$ lies in the lowest universe, `Type`.

Source: the smooth oriented link cobordisms of [J. S. Carter and M. Saito, *Knotted Surfaces and
Their Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read; unverified).
[D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1471)][barnatan2005khovanov] takes $2$-dimensional cobordisms between oriented based
knot or link diagrams in the plane, generically embedded in $\mathbb{R}^3 \times [0, 1]$; it does
not state the product collars or the orientation of the boundary. The description by an abstract
surface and a smooth embedding, the outward-first convention and the parametrized links are added
here. -/
structure SmoothLinkCobordism {n₀ n₁ : ℕ} (L₀ : ParametrizedLink n₀)
    (L₁ : ParametrizedLink n₁) where
  S : Type
  [topologicalSpace : TopologicalSpace S]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) S]
  [isManifold : IsManifold (𝓡∂ 2) ∞ S]
  [compactSpace : CompactSpace S]
  o : (p : S) → Orientation ℝ (TangentSpace (𝓡∂ 2) p) (Fin 2)
  isSmoothOrientation : IsSmoothOrientation (𝓡∂ 2) S 2 o
  f : S → R3 × ℝ
  isSmoothEmbedding : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) ∞ f
  mem_slab : ∀ p, (f p).2 ∈ Set.Icc (0 : ℝ) 1
  boundary_image :
    f '' (𝓡∂ 2).boundary S = L₀.trace ×ˢ ({0} : Set ℝ) ∪ L₁.trace ×ˢ ({1} : Set ℝ)
  collar : ∃ ε > (0 : ℝ),
    Set.range f ∩ {y | y.2 < ε} = L₀.trace ×ˢ Set.Ico 0 ε ∧
      Set.range f ∩ {y | 1 - ε < y.2} = L₁.trace ×ˢ Set.Ioc (1 - ε) 1
  orientation_bottom : ∀ (p : (𝓡∂ 2).boundary S) (v w : TangentSpace (𝓡∂ 2) (p : S))
    (i : Fin n₀) (s : ℝ), IsOutward (k := 1) p v →
    f p = ((L₀.component i).curve s, 0) →
    mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) f p w = (deriv (L₀.component i).curve s, 0) →
    ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (p : S)),
      (fun j => b j) = ![v, w] ∧ basisSign b (o p) = -1
  orientation_top : ∀ (p : (𝓡∂ 2).boundary S) (v w : TangentSpace (𝓡∂ 2) (p : S))
    (i : Fin n₁) (s : ℝ), IsOutward (k := 1) p v →
    f p = ((L₁.component i).curve s, 1) →
    mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) f p w = (deriv (L₁.component i).curve s, 0) →
    ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (p : S)),
      (fun j => b j) = ![v, w] ∧ basisSign b (o p) = 1

attribute [instance] SmoothLinkCobordism.topologicalSpace SmoothLinkCobordism.chartedSpace
  SmoothLinkCobordism.isManifold SmoothLinkCobordism.compactSpace

namespace SmoothLinkCobordism

variable {n₀ n₁ n₂ : ℕ} {L₀ : ParametrizedLink n₀} {L₁ : ParametrizedLink n₁}
  {L₂ : ParametrizedLink n₂}

/-- **Isotopy rel boundary of link cobordisms.** Two smooth oriented link cobordisms
$\Sigma, \Sigma' \colon L_0 \to L_1$, with surfaces $S, S'$, orientations $o, o'$ and embeddings
$f, f'$, are isotopic rel boundary when there is a smooth ambient isotopy $(H_s)$ of
$\mathbb{R}^3 \times [0, 1]$ fixing $\mathbb{R}^3 \times \lbrace 0 \rbrace$ and
$\mathbb{R}^3 \times \lbrace 1 \rbrace$ pointwise (`SlabIsotopy`) such that $H_1$ carries
$\Sigma = f(S)$ onto $\Sigma' = f'(S')$, $H_1(f(S)) = f'(S')$, preserving orientation: whenever
$f'(p') = H_1(f(p))$, every basis $b$ of $T_pS$ has a basis $b'$ of $T_{p'}S'$ with
$df'_{p'}(b'_j) = dH_1(df_p(b_j))$ for each $j$ and with the same sign for $o'$ as $b$ has for
$o$ (`basisSign`). Here $dH_1$ is the derivative of $H_1$ at $f(p)$ within
$\mathbb{R}^3 \times [0, 1]$.

Source: isotopy rel boundary in [J. S. Carter and M. Saito, *Knotted Surfaces and Their
Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read; unverified).
[D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1471)][barnatan2005khovanov] forms the quotient of its category of cobordisms by
isotopies without defining them. The orientation condition through bases is added here. -/
def IsotopicRelBoundary (C C' : SmoothLinkCobordism L₀ L₁) : Prop :=
  ∃ Φ : SlabIsotopy, Φ.H 1 '' Set.range C.f = Set.range C'.f ∧
    ∀ (p : C.S) (p' : C'.S), C'.f p' = Φ.H 1 (C.f p) →
      ∀ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) p),
        ∃ b' : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) p'),
          (∀ j, mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) C'.f p' (b' j) =
            fderivWithin ℝ (Φ.H 1) {y : R3 × ℝ | y.2 ∈ Set.Icc 0 1} (C.f p)
              (mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) C.f p (b j))) ∧
          basisSign b' (C'.o p') = basisSign b (C.o p)

/-- **Vertical stacking of link cobordisms.** For smooth oriented link cobordisms
$\Sigma_1 \colon L_0 \to L_1$ and $\Sigma_2 \colon L_1 \to L_2$, with surfaces $S_1, S_2$,
orientations $o_1, o_2$ and embeddings $f_1, f_2$, a smooth oriented link cobordism
$\Sigma \colon L_0 \to L_2$, with surface $S$, orientation $o$ and embedding $f$, is their
vertical stacking $\Sigma_2 \circ \Sigma_1$ when the time coordinate is rescaled onto the two
halves of $[0, 1]$: with $\lambda(x, t) = (x, t/2)$ and $\mu(x, t) = (x, (1 + t)/2)$,
$\Sigma = \lambda(\Sigma_1) \cup \mu(\Sigma_2)$, and the orientations agree: whenever
$f(p) = \lambda(f_1(p_1))$, every basis $b$ of $T_{p_1}S_1$ has a basis $c$ of $T_pS$ with
$df_p(c_j) = \delta(d(f_1)_{p_1}(b_j))$ for each $j$, where $\delta(u, \tau) = (u, \tau/2)$ is
the derivative of $\lambda$ and of $\mu$, and with the same sign for $o$ as $b$ has for $o_1$
(`basisSign`); and the same holds with $\mu$, $\Sigma_2$, $f_2$ and $o_2$.

Source: [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1473)][barnatan2005khovanov], where movies of cobordisms are concatenated when the last
frame of one is the first frame of the next; the rescaling of the time coordinate and the
orientation condition through bases are added here. -/
def IsStacking (C : SmoothLinkCobordism L₀ L₂) (C₁ : SmoothLinkCobordism L₀ L₁)
    (C₂ : SmoothLinkCobordism L₁ L₂) : Prop :=
  Set.range C.f = Prod.map id (fun t : ℝ => t / 2) '' Set.range C₁.f ∪
      Prod.map id (fun t : ℝ => (1 + t) / 2) '' Set.range C₂.f ∧
    (∀ (p : C.S) (p₁ : C₁.S), C.f p = Prod.map id (fun t : ℝ => t / 2) (C₁.f p₁) →
      ∀ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) p₁),
        ∃ c : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) p),
          (∀ j, mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) C.f p (c j) =
            Prod.map id (fun τ : ℝ => τ / 2) (mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) C₁.f p₁ (b j))) ∧
          basisSign c (C.o p) = basisSign b (C₁.o p₁)) ∧
    ∀ (p : C.S) (p₂ : C₂.S), C.f p = Prod.map id (fun t : ℝ => (1 + t) / 2) (C₂.f p₂) →
      ∀ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) p₂),
        ∃ c : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) p),
          (∀ j, mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) C.f p (c j) =
            Prod.map id (fun τ : ℝ => τ / 2) (mfderiv (𝓡∂ 2) 𝓘(ℝ, R3 × ℝ) C₂.f p₂ (b j))) ∧
          basisSign c (C.o p) = basisSign b (C₂.o p₂)

/-- **Identity cylinder.** A smooth oriented link cobordism $\Sigma \colon L \to L$ is the
identity cylinder over $L$ when $\Sigma = L \times [0, 1]$, where $L$ also denotes the trace of
the link.

Source: [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1473)][barnatan2005khovanov], whose cobordisms form a category; the source does not
describe its identity morphisms. -/
def IsCylinder (C : SmoothLinkCobordism L₀ L₀) : Prop :=
  Set.range C.f = L₀.trace ×ˢ Set.Icc 0 1

/-- **Euler characteristic of a link cobordism.** For a smooth oriented link cobordism $\Sigma$
with surface $S$, $\chi(\Sigma) = b_0(S) - b_1(S) + b_2(S)$, where $b_k(S)$ is the dimension of
the $k$-th singular homology group of $S$ with real coefficients (`bettiNumber`, which is $0$
when that dimension is infinite).

Source: [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms* (§6, Definition 6.2,
p. 1468)][barnatan2005khovanov] uses the Euler characteristic $\chi(C)$ of a cobordism $C$
without a formula; the formula through real Betti numbers is added here. -/
noncomputable def eulerChar (C : SmoothLinkCobordism L₀ L₁) : ℤ :=
  (bettiNumber C.S 0 : ℤ) - bettiNumber C.S 1 + bettiNumber C.S 2

/-- **Height function of a link cobordism.** For a smooth oriented link cobordism $\Sigma$ with
surface $S$ and embedding $f$, the height function $h \colon S \to \mathbb{R}$ is the time
coordinate: $h(p) = t$ where $f(p) = (x, t)$.

Source: the height projection $t \colon \Sigma \to [0, 1]$ of [J. S. Carter and M. Saito,
*Knotted Surfaces and Their Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read;
unverified); [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1472)][barnatan2005khovanov] thinks of the last coordinate of
$\mathbb{R}^3 \times [0, 1]$ as time. -/
def height (C : SmoothLinkCobordism L₀ L₁) : C.S → ℝ :=
  fun p => (C.f p).2

/-- **Morse height function with distinct critical values.** A smooth oriented link cobordism
$\Sigma$ with surface $S$ has this property when its height function $h \colon S \to \mathbb{R}$
(`height`) is a Morse function, that is, $h$ is smooth, has finitely many critical points (points
$p$ with $dh_p = 0$) and each critical point $p$ is nondegenerate: the Hessian of $h$ in the
preferred chart at $p$ is a nondegenerate bilinear form; and $h$ takes distinct values at distinct
critical points.

Source: the Morse height functions with distinct critical values of [J. S. Carter and M. Saito,
*Knotted Surfaces and Their Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read;
unverified). -/
def HasMorseHeight (C : SmoothLinkCobordism L₀ L₁) : Prop :=
  IsMorseFunction (𝓡∂ 2) C.height ∧
    Set.InjOn C.height {p | IsCriticalPoint (𝓡∂ 2) C.height p}

/-- **Elementary Morse cobordism.** For $k \in \mathbb{N}$, a smooth oriented link cobordism
$\Sigma$ with surface $S$ is an elementary Morse cobordism of index $k$ when its height function
$h$ (`height`) has exactly one critical point $p$ (a point with $dh_p = 0$), and $p$ is an
interior point of $S$, nondegenerate (the Hessian of $h$ in the preferred chart at $p$ is a
nondegenerate bilinear form) and of Morse index $k$ (the largest dimension of a subspace on which
that Hessian is negative definite). Index $0$ is a birth (a cup), index $1$ a saddle, and index $2$
a death (a cap).

Source: the elementary Morse cobordisms of [J. S. Carter and M. Saito, *Knotted Surfaces and
Their Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read; unverified);
[D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1472, Figure 10)][barnatan2005khovanov] shows the cup, the cap and the saddle as
elementary string interactions. The description through the critical points of the height
function is added here. -/
def IsElementaryMorse (C : SmoothLinkCobordism L₀ L₁) (k : ℕ) : Prop :=
  ∃ p : C.S, {q | IsCriticalPoint (𝓡∂ 2) C.height q} = {p} ∧ p ∈ (𝓡∂ 2).interior C.S ∧
    IsNondegenerateCritical (𝓡∂ 2) C.height p ∧ morseIndex (𝓡∂ 2) C.height p = k

/-- **Trace of an ambient isotopy.** A smooth oriented link cobordism $\Sigma \colon L_0 \to L_1$
is the trace of an ambient isotopy when, for some smooth ambient isotopy $(H_t)$ of
$\mathbb{R}^3$ (`AmbientIsotopy`), $\Sigma$ is the set of points $(H_t(y), t)$ with $y \in L_0$ and
$0 \le t \le 1$, where $L_0$ also denotes the trace of the link.

Source: the ambient isotopies of [J. S. Carter and M. Saito, *Knotted Surfaces and Their
Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read; unverified);
[D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1472)][barnatan2005khovanov] lists Reidemeister moves between link diagrams among the
elementary string interactions of a movie. The description as the set of points $(H_t(y), t)$ is
added here. -/
def IsIsotopyTrace (C : SmoothLinkCobordism L₀ L₁) : Prop :=
  ∃ Φ : AmbientIsotopy,
    Set.range C.f = {z | ∃ y ∈ L₀.trace, ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (Φ.H t y, t)}

end SmoothLinkCobordism

open SmoothLinkCobordism

/-- **Stack of ambient isotopies and elementary Morse cobordisms.** The smallest property of
smooth oriented link cobordisms that holds for every trace of an ambient isotopy
(`IsIsotopyTrace`) and for every elementary Morse cobordism of any index (`IsElementaryMorse`),
and that holds for a vertical stacking $\Sigma_2 \circ \Sigma_1$ (`IsStacking`) whenever it holds
for $\Sigma_1$ and for $\Sigma_2$.

Source: [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1472)][barnatan2005khovanov], where, after passage to a generic movie with distinct event
times, sufficiently fine frames isolate the Reidemeister moves, cups, caps and saddles; [J. S.
Carter and M. Saito, *Knotted Surfaces and Their Diagrams* (Chapters 1 and 2)][carter1998knotted]
(not read; unverified). The description by vertical stacking is added here. -/
inductive IsMorseStack :
    {n₀ n₁ : ℕ} → {L₀ : ParametrizedLink n₀} → {L₁ : ParametrizedLink n₁} →
      SmoothLinkCobordism L₀ L₁ → Prop where
  | trace {n₀ n₁ : ℕ} {L₀ : ParametrizedLink n₀} {L₁ : ParametrizedLink n₁}
      {C : SmoothLinkCobordism L₀ L₁} : C.IsIsotopyTrace → IsMorseStack C
  | elementary {n₀ n₁ : ℕ} {L₀ : ParametrizedLink n₀} {L₁ : ParametrizedLink n₁}
      {C : SmoothLinkCobordism L₀ L₁} (k : ℕ) : C.IsElementaryMorse k → IsMorseStack C
  | stack {n₀ n₁ n₂ : ℕ} {L₀ : ParametrizedLink n₀} {L₁ : ParametrizedLink n₁}
      {L₂ : ParametrizedLink n₂} {C : SmoothLinkCobordism L₀ L₂}
      {C₁ : SmoothLinkCobordism L₀ L₁} {C₂ : SmoothLinkCobordism L₁ L₂} :
      IsStacking C C₁ C₂ → IsMorseStack C₁ → IsMorseStack C₂ → IsMorseStack C

/-- **Link cobordisms up to isotopy form a category under vertical stacking.** For smooth
oriented link cobordisms between parametrized links (`SmoothLinkCobordism`):

1. isotopy rel boundary (`IsotopicRelBoundary`) is an equivalence relation on the cobordisms
   $L_0 \to L_1$;
2. any $\Sigma_1 \colon L_0 \to L_1$ and $\Sigma_2 \colon L_1 \to L_2$ have a vertical stacking
   $\Sigma_2 \circ \Sigma_1 \colon L_0 \to L_2$ (`IsStacking`);
3. if $\Sigma_1$ is isotopic rel boundary to $\Sigma_1'$ and $\Sigma_2$ to $\Sigma_2'$, then every
   vertical stacking of $\Sigma_1$ and $\Sigma_2$ is isotopic rel boundary to every vertical
   stacking of $\Sigma_1'$ and $\Sigma_2'$;
4. stacking is associative up to isotopy: for $\Sigma_1 \colon L_0 \to L_1$,
   $\Sigma_2 \colon L_1 \to L_2$ and $\Sigma_3 \colon L_2 \to L_3$, a vertical stacking
   $\Sigma_{12}$ of $\Sigma_1$ and $\Sigma_2$, and a vertical stacking $\Sigma_{23}$ of $\Sigma_2$
   and $\Sigma_3$, every vertical stacking of $\Sigma_{12}$ and $\Sigma_3$ is isotopic rel boundary
   to every vertical stacking of $\Sigma_1$ and $\Sigma_{23}$;
5. every link $L$ has an identity cylinder $L \times [0, 1]$ (`IsCylinder`);
6. a vertical stacking of an identity cylinder $L_0 \times [0, 1]$, below, and a cobordism
   $\Sigma \colon L_0 \to L_1$, above, is isotopic rel boundary to $\Sigma$;
7. a vertical stacking of a cobordism $\Sigma \colon L_0 \to L_1$, below, and an identity
   cylinder $L_1 \times [0, 1]$, above, is isotopic rel boundary to $\Sigma$.

Source: [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, pp. 1471 and 1473)][barnatan2005khovanov], where cobordisms between link diagrams form a
category, taken modulo isotopies, and concatenation of movies composes cobordisms between tangle
diagrams; [J. S. Carter and M. Saito, *Knotted Surfaces and Their Diagrams*
(Chapters 1 and 2)][carter1998knotted] (not read; unverified). The source does not prove these
statements. -/
public theorem_wanted stacking_category :
    (∀ (n₀ n₁ : ℕ) (L₀ : ParametrizedLink n₀) (L₁ : ParametrizedLink n₁),
      Equivalence (IsotopicRelBoundary (L₀ := L₀) (L₁ := L₁))) ∧
    (∀ (n₀ n₁ n₂ : ℕ) (L₀ : ParametrizedLink n₀) (L₁ : ParametrizedLink n₁)
      (L₂ : ParametrizedLink n₂) (C₁ : SmoothLinkCobordism L₀ L₁)
      (C₂ : SmoothLinkCobordism L₁ L₂), ∃ C : SmoothLinkCobordism L₀ L₂, IsStacking C C₁ C₂) ∧
    (∀ (n₀ n₁ n₂ : ℕ) (L₀ : ParametrizedLink n₀) (L₁ : ParametrizedLink n₁)
      (L₂ : ParametrizedLink n₂) (C C' : SmoothLinkCobordism L₀ L₂)
      (C₁ C₁' : SmoothLinkCobordism L₀ L₁) (C₂ C₂' : SmoothLinkCobordism L₁ L₂),
      C₁.IsotopicRelBoundary C₁' → C₂.IsotopicRelBoundary C₂' → IsStacking C C₁ C₂ →
        IsStacking C' C₁' C₂' → C.IsotopicRelBoundary C') ∧
    (∀ (n₀ n₁ n₂ n₃ : ℕ) (L₀ : ParametrizedLink n₀) (L₁ : ParametrizedLink n₁)
      (L₂ : ParametrizedLink n₂) (L₃ : ParametrizedLink n₃) (C₁ : SmoothLinkCobordism L₀ L₁)
      (C₂ : SmoothLinkCobordism L₁ L₂) (C₃ : SmoothLinkCobordism L₂ L₃)
      (C₁₂ : SmoothLinkCobordism L₀ L₂) (C₂₃ : SmoothLinkCobordism L₁ L₃)
      (C C' : SmoothLinkCobordism L₀ L₃),
      IsStacking C₁₂ C₁ C₂ → IsStacking C C₁₂ C₃ → IsStacking C₂₃ C₂ C₃ →
        IsStacking C' C₁ C₂₃ → C.IsotopicRelBoundary C') ∧
    (∀ (n : ℕ) (L : ParametrizedLink n), ∃ E : SmoothLinkCobordism L L, E.IsCylinder) ∧
    (∀ (n₀ n₁ : ℕ) (L₀ : ParametrizedLink n₀) (L₁ : ParametrizedLink n₁)
      (E : SmoothLinkCobordism L₀ L₀) (D C : SmoothLinkCobordism L₀ L₁),
      E.IsCylinder → IsStacking C E D → C.IsotopicRelBoundary D) ∧
    (∀ (n₀ n₁ : ℕ) (L₀ : ParametrizedLink n₀) (L₁ : ParametrizedLink n₁)
      (E : SmoothLinkCobordism L₁ L₁) (D C : SmoothLinkCobordism L₀ L₁),
      E.IsCylinder → IsStacking C D E → C.IsotopicRelBoundary D)

/-- **Euler characteristic is additive under vertical stacking.** If a smooth oriented link
cobordism $\Sigma \colon L_0 \to L_2$ is a vertical stacking $\Sigma_2 \circ \Sigma_1$ of
$\Sigma_1 \colon L_0 \to L_1$ and $\Sigma_2 \colon L_1 \to L_2$ (`IsStacking`), then
$\chi(\Sigma) = \chi(\Sigma_2) + \chi(\Sigma_1)$, where $\chi$ is the Euler characteristic of
the surface, $b_0 - b_1 + b_2$ with real Betti numbers (`eulerChar`).

Source: [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms* (§6, Definition 6.2 and
Exercise 6.3, p. 1468; §8.2, p. 1475)][barnatan2005khovanov]: the degree
$\chi(C) - \frac{1}{2}|B|$ of a cobordism $C$ with $|B|$ vertical boundary components is additive
under vertical compositions (Exercise 6.3, for cobordisms in a cylinder; applied to
$4$-dimensional cobordisms on p. 1475), and a cobordism between links has $|B| = 0$. The source
leaves the proof as an exercise. -/
public theorem_wanted eulerChar_stacking {n₀ n₁ n₂ : ℕ} {L₀ : ParametrizedLink n₀}
    {L₁ : ParametrizedLink n₁} {L₂ : ParametrizedLink n₂} (C : SmoothLinkCobordism L₀ L₂)
    (C₁ : SmoothLinkCobordism L₀ L₁) (C₂ : SmoothLinkCobordism L₁ L₂)
    (h : IsStacking C C₁ C₂) :
    C.eulerChar = C₂.eulerChar + C₁.eulerChar

/-- **Euler characteristics of births, saddles and deaths.** For an elementary Morse cobordism
$\Sigma$ (`IsElementaryMorse`: its height function has exactly one critical point, interior and
nondegenerate, of Morse index $k$), the Euler characteristic $\chi(\Sigma) = b_0 - b_1 + b_2$ of
its surface, with real Betti numbers (`eulerChar`), is $1$ for a birth (index $0$, a cup), $-1$
for a saddle (index $1$) and $1$ for a death (index $2$, a cap).

Source: [D. Bar-Natan, *Khovanov's homology for tangles and cobordisms* (§6, Exercise 6.3,
p. 1468)][barnatan2005khovanov] gives the degree $\chi(C) - \frac{1}{2}|B|$ of a saddle as $-1$
and of a cup or a cap as $1$, for the local pieces in a cylinder with $|B|$ vertical boundary
components; [J. S. Carter and M. Saito, *Knotted Surfaces and Their Diagrams*
(Chapters 1 and 2)][carter1998knotted] (not read; unverified). The source does not prove these
values for elementary Morse cobordisms between links. -/
public theorem_wanted eulerChar_of_isElementaryMorse {n₀ n₁ : ℕ} {L₀ : ParametrizedLink n₀}
    {L₁ : ParametrizedLink n₁} (C : SmoothLinkCobordism L₀ L₁) :
    (C.IsElementaryMorse 0 → C.eulerChar = 1) ∧ (C.IsElementaryMorse 1 → C.eulerChar = -1) ∧
      (C.IsElementaryMorse 2 → C.eulerChar = 1)

/-- **Morse decomposition of a link cobordism.** Every smooth oriented link cobordism
$\Sigma \colon L_0 \to L_1$ is isotopic rel boundary (`IsotopicRelBoundary`) to a cobordism
$\Sigma' \colon L_0 \to L_1$ whose height function is a Morse function with distinct critical
values (`HasMorseHeight`) and which is a vertical stack of traces of ambient isotopies and
elementary Morse cobordisms: births, saddles and deaths (`IsMorseStack`).

Source: Morse theory applied to the height projection in [J. S. Carter and M. Saito, *Knotted
Surfaces and Their Diagrams* (Chapters 1 and 2)][carter1998knotted] (not read; unverified);
[D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*
(§8.1, p. 1472)][barnatan2005khovanov]: after passage to a generic movie with distinct event times,
sufficiently fine frames isolate the events, which are Reidemeister moves, cups, caps and saddles.
(Without that passage two births at the same height stay together at every frame rate.) The source
does not prove this statement. -/
public theorem_wanted exists_isotopic_morse_stack {n₀ n₁ : ℕ} {L₀ : ParametrizedLink n₀}
    {L₁ : ParametrizedLink n₁} (C : SmoothLinkCobordism L₀ L₁) :
    ∃ C' : SmoothLinkCobordism L₀ L₁,
      C.IsotopicRelBoundary C' ∧ C'.HasMorseHeight ∧ IsMorseStack C'

end MathlibExt.Topology.SmoothLinkCobordismWanted
