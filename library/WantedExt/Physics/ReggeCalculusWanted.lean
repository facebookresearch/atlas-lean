/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Regge calculus and the Schläfli identity

The topological realization uses barycentric coordinates, independently of the edge lengths.
For the metric, each simplex has its own Euclidean coordinates. In particular, no simultaneous
isometric embedding of the whole complex in Euclidean space is required.
-/

@[expose] public section

noncomputable section

open scoped ContDiff ENNReal MeasureTheory Real

namespace WantedExt.Physics.Regge

variable {V : Type*} {n : ℕ}

/-- The Euclidean $(n-2)$-volume of the convex hull of the vertices labelled by `h` in
$\mathbb R^n$, using Hausdorff measure normalized to agree with Lebesgue measure in dimension
$n-2$. Used for codimension-two faces of nondegenerate simplices with $n \ge 3$. -/
def hingeVolume (p : V → EuclideanSpace ℝ (Fin n)) (h : Finset V) : ℝ :=
  μHE[n - 2].real (convexHull ℝ (p '' (h : Set V)))

open Classical in
/-- Interior dihedral angle of a simplex `σ` at a nonempty codimension-two face `h`.
From the centroid of `h`, project the vectors to the two remaining vertices onto the normal
space of `h` and take their unoriented angle in radians. Return zero if the complement does
not have two elements. For a triangle and a vertex this gives the angle at that vertex. -/
def dihedralAngle (p : V → EuclideanSpace ℝ (Fin n)) (σ h : Finset V) : ℝ :=
  if hp : (σ \ h).card = 2 then
    let pair := Finset.card_eq_two.mp hp
    let project := (vectorSpan ℝ (p '' (h : Set V)))ᗮ.starProjection
    let ray := fun i ↦ project (p i - h.centroid ℝ p)
    InnerProductGeometry.angle (ray pair.choose) (ray pair.choose_spec.choose)
  else 0

/-- Faces with exactly `k` vertices. In particular the edges have `k = 2`. -/
abbrev Face (K : AbstractSimplicialComplex V) (k : ℕ) := {s : Finset V // s ∈ K ∧ s.card = k}

/-- The geometric realization of `K`: nonnegative barycentric weights of sum one supported
on a face, with the subspace topology of the standard simplex on its vertex set. -/
def realization (K : AbstractSimplicialComplex V) : Set (Convexity.StdSimplex ℝ V) :=
  {x | x.weights.support ∈ K}

variable {K : AbstractSimplicialComplex V}

open Classical in
/-- The assigned length between two vertices, extended by zero on the diagonal and nonedges. -/
def edgeLength (ℓ : Face K 2 → ℝ) (i j : V) : ℝ :=
  if h : {i, j} ∈ K ∧ ({i, j} : Finset V).card = 2 then ℓ ⟨{i, j}, h⟩ else 0

/-- A labelled Euclidean realization of a face `σ`: its vertices are affinely independent
and all pairwise distances are prescribed by `ℓ`. Values off `σ` are immaterial. -/
def Realizes (ℓ : Face K 2 → ℝ) (σ : Finset V) (p : V → EuclideanSpace ℝ (Fin n)) : Prop :=
  AffineIndependent ℝ (fun i : σ ↦ p i) ∧
    ∀ i ∈ σ, ∀ j ∈ σ, dist (p i) (p j) = edgeLength ℓ i j

/-- Positive edge assignments for which each $n$-simplex has a nondegenerate Euclidean
realization in $\mathbb R^n$. -/
def admissible (n : ℕ) (K : AbstractSimplicialComplex V) : Set (Face K 2 → ℝ) :=
  {ℓ | (∀ e, 0 < ℓ e) ∧ ∀ σ : Face K (n + 1),
    ∃ p : V → EuclideanSpace ℝ (Fin n), Realizes ℓ σ.val p}

open Classical in
/-- Choose coordinates realizing the lengths on a face in $\mathbb R^n$; use zero coordinates
if there is no realization. Only lengths in the admissible open set enter the identities. -/
def coordinates (n : ℕ) (ℓ : Face K 2 → ℝ) (σ : Finset V) : V → EuclideanSpace ℝ (Fin n) :=
  if hp : ∃ p : V → EuclideanSpace ℝ (Fin n), Realizes ℓ σ p then hp.choose else 0

open Classical in
/-- Cayley–Menger determinant of a face, bordering the squared distance matrix by ones
and putting zero in the extra diagonal position. -/
def cayleyMenger (ℓ : Face K 2 → ℝ) (f : Finset V) : ℝ :=
  Matrix.det (Matrix.of fun i j : Option ↥f ↦ match i, j with
    | none, none => 0
    | none, some _ | some _, none => 1
    | some a, some b => (edgeLength ℓ a b) ^ 2)

/-- On a closed triangulated $n$-manifold with admissible lengths, the extended distance for
its piecewise Euclidean metric is the infimum over finite chains of straight segments. Each
segment is measured in an $n$-simplex containing both endpoints, evaluating their barycentric
coordinates there. The empty chain has length zero and the infimum is infinity if no chain
joins the points. -/
def reggeEDist (n : ℕ) (ℓ : Face K 2 → ℝ) (x y : realization K) : ℝ≥0∞ :=
  let point := fun (σ : Face K (n + 1)) (z : realization K) ↦
    z.val.weights.sum fun i r ↦ r • coordinates n ℓ σ.val i
  ⨅ (m : ℕ) (q : Fin (m + 1) → realization K) (_ : q 0 = x) (_ : q (Fin.last m) = y)
    (σ : Fin m → Face K (n + 1))
    (_ : ∀ i : Fin m, (q i.castSucc).val.weights.support ⊆ (σ i).val ∧
      (q i.succ).val.weights.support ⊆ (σ i).val),
    ∑ i : Fin m, edist (point (σ i) (q i.castSucc)) (point (σ i) (q i.succ))

/-- At every point of the relative interior of each hinge there is a chart onto an open
subset of $\mathbb R^n$ preserving the piecewise Euclidean distances. Relative interior means
that the support of the barycentric weights is exactly the hinge. -/
def LocallyEuclideanAtHinges (n : ℕ) (ℓ : Face K 2 → ℝ) : Prop :=
  ∀ (h : Face K (n - 1)) (x : realization K), x.val.weights.support = h.val →
    ∃ c : OpenPartialHomeomorph (realization K) (EuclideanSpace ℝ (Fin n)), x ∈ c.source ∧
      ∀ y ∈ c.source, ∀ z ∈ c.source, reggeEDist n ℓ y z = edist (c y) (c z)

open Classical in
/-- **Regge calculus and Schläfli's identity.** Let $n \ge 3$. For a smooth family of
nondegenerate Euclidean $n$-simplices on an open real parameter set, each interior dihedral
angle is differentiable and the sum of its derivatives weighted by the corresponding
codimension-two face volumes is zero.

Let a finite simplicial complex have compact realization locally homeomorphic to
$\mathbb R^n$ (no boundary). The positive lengths realizable by nondegenerate Euclidean
$n$-simplices form an open set. On it every nonempty face of such a simplex has Cayley–Menger
determinant of sign $(-1)^k$ for $k$ vertices. For each hinge $h$ of dimension $n-2$, let
$A_h$ be its Euclidean volume, $\theta_{h,\sigma}$ the interior angle in an incident
$n$-simplex $\sigma$, and $\varepsilon_h = 2\pi - \sum_{\sigma \supset h} \theta_{h,\sigma}$.
These functions and $S = \sum_h A_h \varepsilon_h$ are real analytic. The interior dihedral
angles lie in $(0,\pi)$; the deficits are not reduced modulo $2\pi$.

The differentials satisfy $\sum_h A_h\,d\varepsilon_h = 0$ and
$dS = \sum_h \varepsilon_h\,dA_h$. Stationarity is equivalent to the equations
$\sum_h (\partial A_h/\partial \ell_e)\varepsilon_h = 0$ for every edge $e$. Only hinges
containing $e$ contribute. In dimension four the derivative for such a triangle is
$\ell_e/2$ times the cotangent of its angle opposite $e$. Vanishing of all deficits is
equivalent to local Euclidean isometry along the relative interiors of all hinges and implies
the edge equations.

Source: the ATLAS roadmap, *Regge calculus and the Schläfli identity*, setting and parts 1–4.
Its credit is [R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*
(Jonathan Cape, London, 2004, §33.1) (not read; unverified)][penrose2004road]. -/
public theorem_wanted schlafli_and_regge (n : ℕ) (hn : 3 ≤ n) :
    (∀ (s : ℝ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (I : Set ℝ), IsOpen I →
      ContDiffOn ℝ ∞ (fun t ↦ (s t).points) I → ∀ t ∈ I,
      let H := Finset.univ.powersetCard (n - 1) (α := Fin (n + 1))
      let θ := fun h r ↦ dihedralAngle (s r).points Finset.univ h
      (∀ h ∈ H, DifferentiableAt ℝ (θ h) t) ∧
        ∑ h ∈ H, hingeVolume (s t).points h * deriv (θ h) t = 0) ∧
    ∀ {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V), IsCompact (realization K) →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (realization K)) →
      let L := admissible n K
      let A := fun (h : Face K (n - 1)) (ℓ : Face K 2 → ℝ) ↦
        hingeVolume (coordinates n ℓ h.val) h.val
      let θ := fun (h : Face K (n - 1)) (σ : Face K (n + 1)) (ℓ : Face K 2 → ℝ) ↦
        dihedralAngle (coordinates n ℓ σ.val) σ.val h.val
      let ε := fun h ℓ ↦ 2 * π - ∑ σ : Face K (n + 1) with h.val ⊆ σ.val, θ h σ ℓ
      let S := fun ℓ ↦ ∑ h, A h ℓ * ε h ℓ
      IsOpen L ∧ AnalyticOnNhd ℝ S L ∧
      (∀ h, AnalyticOnNhd ℝ (A h) L ∧ AnalyticOnNhd ℝ (ε h) L ∧
        ∀ σ : Face K (n + 1), h.val ⊆ σ.val → AnalyticOnNhd ℝ (θ h σ) L ∧
          ∀ ℓ ∈ L, θ h σ ℓ ∈ Set.Ioo 0 π) ∧
      ∀ ℓ ∈ L,
        let dA := fun h (e : Face K 2) ↦ fderiv ℝ (A h) ℓ (Pi.single e 1)
        let equations := ∀ e, ∑ h, dA h e * ε h ℓ = 0
        let flat := ∀ h, ε h ℓ = 0
        (∀ σ : Face K (n + 1), ∀ f ⊆ σ.val, f.Nonempty →
          0 < (-1 : ℝ) ^ f.card * cayleyMenger ℓ f) ∧
        (∑ h, A h ℓ • fderiv ℝ (ε h) ℓ) = 0 ∧
        fderiv ℝ S ℓ = ∑ h, ε h ℓ • fderiv ℝ (A h) ℓ ∧
        (fderiv ℝ S ℓ = 0 ↔ equations) ∧
        (∀ h e, ¬ e.val ⊆ h.val → dA h e = 0) ∧
        (n = 4 → ∀ h e, e.val ⊆ h.val → dA h e = ℓ e / 2 *
          Real.cot (dihedralAngle (coordinates n ℓ h.val) h.val (h.val \ e.val))) ∧
        (flat ↔ LocallyEuclideanAtHinges n ℓ) ∧ (flat → equations)

end WantedExt.Physics.Regge
