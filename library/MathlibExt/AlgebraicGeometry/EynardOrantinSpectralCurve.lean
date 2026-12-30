/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import MathlibExt.Geometry.Manifold.RiemannSurfaceGenus

/-! # Regular Eynard–Orantin spectral curves -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace WantedExt.AlgebraicGeometry.EynardOrantinSpectralCurve

universe u

/-- **Coordinate function of a map to the projective line.** For a map $f$ to the projective line
and a chart $e$, the coordinate function sends $z$ to the affine value of $f(e^{-1}(z))$, using $0$
at infinity. Its value outside the target of $e$ is unspecified by the chart. The value chosen at a
pole does not affect the meromorphic order. -/
def coordinateFunction {S : Type u} [TopologicalSpace S]
    (f : S → OnePoint ℂ) (e : OpenPartialHomeomorph S ℂ) : ℂ → ℂ :=
  fun z ↦ (f (e.symm z)).elim 0 id

/-- **Meromorphic map to the projective line.** A map specified by its scalar meromorphic germs.
Nonnegative order uses the holomorphic value; negative order uses the point at infinity. -/
def IsMeromorphicMap {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (f : S → OnePoint ℂ) : Prop :=
  ∀ e ∈ atlas ℂ S, ∀ a ∈ e.source, ∃ g : ℂ → ℂ,
    MeromorphicAt g (e a) ∧
    (∀ᶠ z in 𝓝[≠] (e a), f (e.symm z) = (g z : OnePoint ℂ)) ∧
    ((0 ≤ meromorphicOrderAt g (e a) ∧ AnalyticAt ℂ g (e a) ∧
        f a = (g (e a) : OnePoint ℂ)) ∨
      (meromorphicOrderAt g (e a) < 0 ∧ f a = OnePoint.infty))

/-- **Ramification locus in source charts.** For a map $x$ to the projective line, take the points
where, in some chart containing the point, the derivative of the affine coordinate function of $x$
has positive meromorphic order. For meromorphic $x$ these are the zeros of $dx$, including points
where $dx$ vanishes locally; a simple zero instead has order $1$. -/
def ramificationLocus {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (x : S → OnePoint ℂ) : Set S :=
  {a | ∃ e ∈ atlas ℂ S, a ∈ e.source ∧
    0 < meromorphicOrderAt (deriv (coordinateFunction x e)) (e a)}

/-- **Chart-indexed bidifferential coefficients.** A family of functions on $\mathbb C^2$, one for
each pair of charts $e_1,e_2$. The value $B_{e_1,e_2}(z_1,z_2)$ is the coefficient of $dz_1\,dz_2$.
The family itself satisfies no compatibility condition; the fundamental bidifferential predicate
imposes the tensor transformation law on chart overlaps. -/
abbrev Bidifferential (S : Type u) [TopologicalSpace S] :=
  OpenPartialHomeomorph S ℂ → OpenPartialHomeomorph S ℂ → (ℂ × ℂ) → ℂ

/-- **Symmetric fundamental bidifferential.** Off the diagonal the coefficients are symmetric, are
holomorphic, and transform by the derivatives of both chart changes. In a common chart with
coordinates $z_1,z_2$, subtracting $(z_1-z_2)^{-2}$ leaves a holomorphic remainder near the
diagonal. The coefficient values on the diagonal itself are unrestricted. -/
def IsFundamentalBidifferential {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (B : Bidifferential S) : Prop :=
  (∀ e₁ ∈ atlas ℂ S, ∀ e₂ ∈ atlas ℂ S,
    ∀ f₁ ∈ atlas ℂ S, ∀ f₂ ∈ atlas ℂ S,
    ∀ p ∈ e₁.source ∩ f₁.source, ∀ q ∈ e₂.source ∩ f₂.source, p ≠ q →
      B e₁ e₂ (e₁ p, e₂ q) = B f₁ f₂ (f₁ p, f₂ q) *
        deriv (fun z ↦ f₁ (e₁.symm z)) (e₁ p) *
        deriv (fun z ↦ f₂ (e₂.symm z)) (e₂ q)) ∧
  (∀ e₁ ∈ atlas ℂ S, ∀ e₂ ∈ atlas ℂ S,
    ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, p ≠ q →
      B e₁ e₂ (e₁ p, e₂ q) = B e₂ e₁ (e₂ q, e₁ p)) ∧
  (∀ e₁ ∈ atlas ℂ S, ∀ e₂ ∈ atlas ℂ S,
    ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, p ≠ q →
      AnalyticAt ℂ (B e₁ e₂) (e₁ p, e₂ q)) ∧
  (∀ e ∈ atlas ℂ S, ∀ a ∈ e.source, ∃ h : (ℂ × ℂ) → ℂ,
    AnalyticAt ℂ h (e a, e a) ∧
      ∀ᶠ z in 𝓝 (e a, e a), z.1 ≠ z.2 →
        B e e z = ((z.1 - z.2) ^ 2)⁻¹ + h z)

/-- **Local Galois involution preserving a map.** For a map $x$ to the projective line, a point $a$
and an open neighbourhood $U$ of $a$, a holomorphic map $\sigma:U\to U$ fixes $a$, satisfies
$\sigma^2=\mathrm{id}$ and $x\circ\sigma=x$ on $U$, and has nonidentity germ at $a$. Its values
outside $U$ are unrestricted. -/
def IsLocalGaloisInvolution {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (x : S → OnePoint ℂ) (a : S) (U : Set S) (σ : S → S) : Prop :=
  IsOpen U ∧ a ∈ U ∧ MapsTo σ U U ∧
    MDifferentiableOn (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) σ U ∧
    σ a = a ∧ (∀ z ∈ U, σ (σ z) = z ∧ x (σ z) = x z) ∧
    ¬ (σ =ᶠ[𝓝 a] id)

/-- **Regular Eynard–Orantin spectral curve.** This is an analytic version of the regular
spectral-curve data; unlike the compact algebraic curves in Eynard and Orantin (2007, §3), the
surface need not be compact or connected, and no period normalisation is specified. Construct the
predicate on quadruples
`(S, x, y, B)` with exactly the following characterization: `S` is a topological space with an
atlas of charts to `ℂ`, `x` and `y` are meromorphic maps to the projective line, the zero locus
of `dx` is finite with simple zeros, and `dy` is nonzero there. At each such point there is a
nonidentity local holomorphic involution fixing that point and preserving `x`, unique as a germ
among such involutions. The symmetric
bidifferential `B = ω₀,₂` is holomorphic off the diagonal and has expansion
`((z₁ - z₂)⁻² + O(1)) dz₁ dz₂`, with holomorphic remainder.

No compactness, connectedness, or nonemptiness is required. The characterization is stated
chart by chart over the whole atlas, so it also needs no Hausdorff or second-countability
assumption and no holomorphic compatibility of the charts; the Hausdorff, second-countable
complex Riemann surfaces of the cited setting are the special case. The finite values and
holomorphic representatives of `x` and `y` at ramification points make the differential
evaluations precise.
The genus prerequisite is imported, but its compactness and connectedness assumptions are not
imposed on this definition.

Sources: B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*,
Commun. Number Theory Phys. 1 (2007), §3, (3-1)–(3-2), §§3.1.2, 3.1.5 and 3.1.8 (compact algebraic
setting), https://doi.org/10.4310/CNTP.2007.v1.n2.a4; B. Eynard, *Counting Surfaces*, Progress in
Mathematical Physics 70 (2016), Chapter 5, §5.1, https://doi.org/10.1007/978-3-7643-8797-6. -/
public def regularSpectralCurve
    (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] :
    {regular : (S → OnePoint ℂ) → (S → OnePoint ℂ) → Bidifferential S → Prop //
      ∀ x y B, regular x y B ↔
        IsMeromorphicMap x ∧ IsMeromorphicMap y ∧
        (ramificationLocus x).Finite ∧
        (∀ a ∈ ramificationLocus x, ∀ e ∈ atlas ℂ S, a ∈ e.source →
          x a ≠ OnePoint.infty ∧ y a ≠ OnePoint.infty ∧
          AnalyticAt ℂ (coordinateFunction x e) (e a) ∧
          AnalyticAt ℂ (coordinateFunction y e) (e a) ∧
          meromorphicOrderAt (deriv (coordinateFunction x e)) (e a) = (1 : ℤ) ∧
          deriv (coordinateFunction y e) (e a) ≠ 0) ∧
        (∀ a ∈ ramificationLocus x, ∃ U σ,
          IsLocalGaloisInvolution x a U σ ∧
          (∀ V τ, IsLocalGaloisInvolution x a V τ → σ =ᶠ[𝓝 a] τ)) ∧
        IsFundamentalBidifferential B} :=
  ⟨fun x y B ↦
      IsMeromorphicMap x ∧ IsMeromorphicMap y ∧
        (ramificationLocus x).Finite ∧
        (∀ a ∈ ramificationLocus x, ∀ e ∈ atlas ℂ S, a ∈ e.source →
          x a ≠ OnePoint.infty ∧ y a ≠ OnePoint.infty ∧
          AnalyticAt ℂ (coordinateFunction x e) (e a) ∧
          AnalyticAt ℂ (coordinateFunction y e) (e a) ∧
          meromorphicOrderAt (deriv (coordinateFunction x e)) (e a) = (1 : ℤ) ∧
          deriv (coordinateFunction y e) (e a) ≠ 0) ∧
        (∀ a ∈ ramificationLocus x, ∃ U σ,
          IsLocalGaloisInvolution x a U σ ∧
          (∀ V τ, IsLocalGaloisInvolution x a V τ → σ =ᶠ[𝓝 a] τ)) ∧
        IsFundamentalBidifferential B,
    fun _ _ _ ↦ Iff.rfl⟩

end WantedExt.AlgebraicGeometry.EynardOrantinSpectralCurve
