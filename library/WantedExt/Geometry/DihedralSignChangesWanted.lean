/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Geometry.Polytope.Faces

/-!
# Sign changes of dihedral angles at a vertex

For two combinatorially equivalent convex $3$-polytopes with the same face angles at a vertex,
either all dihedral angles along the edges at that vertex agree, or the signs of their
differences change at least four times around the vertex.
-/

@[expose] public section

namespace WantedExt.Geometry.DihedralSignChangesWanted

open MathlibExt.Geometry.Polytope
open scoped InnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

-- **Affine dimension of a face.** For a set $F \subseteq \mathbb{R}^3$, its affine dimension is
-- the vector dimension of the direction of its affine hull. Vertices have dimension $0$, edges
-- dimension $1$ and facets dimension $2$.
noncomputable def faceDim (F : Set E3) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ F).direction

-- **Outward unit normal of a facet.** For a facet $f$ of a polytope $P \subset \mathbb{R}^3$,
-- the outward unit normal is the unit vector $n$ orthogonal to the plane of $f$ with
-- $\langle n, x - y \rangle \le 0$ for all $x \in P$ and $y \in f$. If no such vector exists, the
-- value is $0$.
noncomputable def outwardNormal (s : Finset E3) (f : Set E3) : E3 :=
  haveI : Decidable (∃ n : E3, ‖n‖ = 1 ∧ (∀ w ∈ (affineSpan ℝ f).direction, ⟪n, w⟫_ℝ = 0) ∧
      ∀ x ∈ convexHull ℝ (s : Set E3), ∀ y ∈ f, ⟪n, x - y⟫_ℝ ≤ 0) :=
    Classical.propDecidable _
  if h : ∃ n : E3, ‖n‖ = 1 ∧ (∀ w ∈ (affineSpan ℝ f).direction, ⟪n, w⟫_ℝ = 0) ∧
      ∀ x ∈ convexHull ℝ (s : Set E3), ∀ y ∈ f, ⟪n, x - y⟫_ℝ ≤ 0
  then Classical.choose h else 0

-- **Interior dihedral angle along an edge.** For an edge $e$ of a polytope
-- $P \subset \mathbb{R}^3$ lying in exactly two facets, the interior dihedral angle is $\pi$ minus
-- the angle between the outward unit normals of those two facets. If $e$ does not lie in exactly
-- two faces of affine dimension $2$, the value is $0$.
noncomputable def dihedralAngle (s : Finset E3) (e : Set E3) : ℝ :=
  haveI : Decidable (∃ f₁ f₂ : Set E3, f₁ ≠ f₂ ∧ f₁ ∈ faces s ∧ f₂ ∈ faces s ∧
      faceDim f₁ = 2 ∧ faceDim f₂ = 2 ∧ e ⊆ f₁ ∧ e ⊆ f₂ ∧
      ∀ g ∈ faces s, faceDim g = 2 → e ⊆ g → g = f₁ ∨ g = f₂) :=
    Classical.propDecidable _
  if h : ∃ f₁ f₂ : Set E3, f₁ ≠ f₂ ∧ f₁ ∈ faces s ∧ f₂ ∈ faces s ∧
      faceDim f₁ = 2 ∧ faceDim f₂ = 2 ∧ e ⊆ f₁ ∧ e ⊆ f₂ ∧
      ∀ g ∈ faces s, faceDim g = 2 → e ⊆ g → g = f₁ ∨ g = f₂
  then Real.pi - InnerProductGeometry.angle
    (outwardNormal s (Classical.choose h))
    (outwardNormal s (Classical.choose (Classical.choose_spec h)))
  else 0

-- **Unit direction along an edge.** For an edge $e$ of a polytope $P \subset \mathbb{R}^3$
-- and a vertex $v$ of $e$, the unit direction is the normalized vector from $v$ toward the unique
-- further extreme point of $P$ on $e$. If $e$ has no unique further extreme point, the value is
-- $0$.
noncomputable def edgeDirection (s : Finset E3) (e : Set E3) (v : E3) : E3 :=
  haveI : Decidable (∃ w : E3, w ∈ (convexHull ℝ (s : Set E3)).extremePoints ℝ ∧ w ∈ e ∧ w ≠ v ∧
      ∀ u ∈ (convexHull ℝ (s : Set E3)).extremePoints ℝ, u ∈ e → u ≠ v → u = w) :=
    Classical.propDecidable _
  if h : ∃ w : E3, w ∈ (convexHull ℝ (s : Set E3)).extremePoints ℝ ∧ w ∈ e ∧ w ≠ v ∧
      ∀ u ∈ (convexHull ℝ (s : Set E3)).extremePoints ℝ, u ∈ e → u ≠ v → u = w
  then let w := Classical.choose h; ‖w - v‖⁻¹ • (w - v)
  else 0

-- **Face angle at a vertex.** For a facet $f$ of a polytope $P \subset \mathbb{R}^3$ and a point
-- $v$, the face angle is the angle at $v$ between the unit vectors pointing along the two edges
-- of $f$ through $v$ toward their other endpoints. If $f$ does not meet $v$ in exactly two edges
-- of the polytope, or an edge has no unique further extreme point, the value is $0$.
noncomputable def faceAngle (s : Finset E3) (f : Set E3) (v : E3) : ℝ :=
  haveI : Decidable (∃ e₁ e₂ : Set E3, e₁ ≠ e₂ ∧ e₁ ∈ faces s ∧ e₂ ∈ faces s ∧
      faceDim e₁ = 1 ∧ faceDim e₂ = 1 ∧ v ∈ e₁ ∧ v ∈ e₂ ∧ e₁ ⊆ f ∧ e₂ ⊆ f ∧
      ∀ g ∈ faces s, faceDim g = 1 → v ∈ g → g ⊆ f → g = e₁ ∨ g = e₂) :=
    Classical.propDecidable _
  if h : ∃ e₁ e₂ : Set E3, e₁ ≠ e₂ ∧ e₁ ∈ faces s ∧ e₂ ∈ faces s ∧
      faceDim e₁ = 1 ∧ faceDim e₂ = 1 ∧ v ∈ e₁ ∧ v ∈ e₂ ∧ e₁ ⊆ f ∧ e₂ ⊆ f ∧
      ∀ g ∈ faces s, faceDim g = 1 → v ∈ g → g ⊆ f → g = e₁ ∨ g = e₂
  then InnerProductGeometry.angle
    (edgeDirection s (Classical.choose h) v)
    (edgeDirection s (Classical.choose (Classical.choose_spec h)) v)
  else 0

-- **Dihedral comparison label.** For a face $e$ of $P$ and its correspondent under the face
-- bijection, the label is $+1$ if the interior dihedral angle along $e$ in $P$ is smaller than
-- along its correspondent in $P'$, $-1$ if it is larger, and $0$ if the two angles are equal.
-- The dihedral angle along an edge is $\pi$ minus the angle between the outward unit normals of
-- the two facets meeting there, or $0$ if the edge does not lie in exactly two facets.
noncomputable def dihedralLabel (s s' : Finset E3) (Φ : FaceLattice s ≃o FaceLattice s')
    (e : FaceLattice s) : ℤ :=
  let α := dihedralAngle s e.val
  let α' := dihedralAngle s' (Φ e).val
  if α < α' then 1 else if α' < α then -1 else 0

-- **Strict cyclic betweenness.** For indices $i, j, t$ of $k$ cyclically ordered positions
-- (the natural order on $\{0, \dots, k-1\}$ read cyclically), $t$ lies strictly between $i$ and
-- $j$ when going forward from $i$ to $j$ passes through $t$: if $i < j$ this means $i < t < j$,
-- and otherwise it means $t < j$ or $i < t$.
def cyclicBetween (k : ℕ) (i j t : Fin k) : Prop :=
  (i.val < j.val ∧ i.val < t.val ∧ t.val < j.val) ∨
  (j.val ≤ i.val ∧ (t.val < j.val ∨ i.val < t.val))

-- **Cyclic sign changes.** For a cyclic labelling of $k$ positions by integers, the number of
-- sign changes is the number of positions with a nonzero label whose next cyclically following
-- position with a nonzero label carries a different sign; positions labelled $0$ are ignored.
noncomputable def signChanges (k : ℕ) (lab : Fin k → ℤ) : ℕ :=
  (@Finset.filter (Fin k) (fun i =>
    lab i ≠ 0 ∧ ∃ j, lab j ≠ 0 ∧ lab i ≠ lab j ∧
      ∀ t, cyclicBetween k i j t → lab t = 0)
    (fun _i => Classical.propDecidable _) Finset.univ).card

/-- **Sign changes of dihedral angles at a vertex.** Let $P, P' \subset \mathbb{R}^3$ be convex
polytopes with nonempty interior, with an incidence-preserving bijection $\Phi$ between their
faces that preserves the dimension of each face, and a compatible bijection $\sigma$ between
their vertex sets. Let $v$ be a vertex of $P$ such that every face angle of $P$ at $v$ equals
the corresponding face angle of $P'$ at $\sigma(v)$. Label each edge $e$ of $P$ at $v$ with
$+1$ if its dihedral angle is smaller than that of the corresponding edge of $P'$, with $-1$
if it is larger, and with $0$ if they are equal. Going once around $v$ through the edges in
their cyclic order, ignoring those labelled $0$, let $m_v$ be the number of cyclically
consecutive pairs with different signs. Then either every edge at $v$ is labelled $0$, or
$m_v \ge 4$.

Faces are the exposed subsets of the convex hull, vertices its extreme points, and the cyclic
order is recorded as an enumeration in which cyclically consecutive edges share a facet at $v$.

Source: I. Pak, *Lectures on Discrete and Polyhedral Geometry*,
<https://www.math.ucla.edu/~pak/geompol8.pdf>, Lemma 26.4 (Sign changes lemma) and its proof,
stated within the proof of the Cauchy theorem; Theorem 26.8 and the remark after it observe
that the argument uses only the face angles. -/
theorem_wanted dihedral_sign_changes
    (s s' : Finset E3)
    (hP : (interior (convexHull ℝ (s : Set E3))).Nonempty)
    (hP' : (interior (convexHull ℝ (s' : Set E3))).Nonempty)
    (Φ : FaceLattice s ≃o FaceLattice s')
    (hdim : ∀ F : FaceLattice s, faceDim (Φ F).val = faceDim F.val)
    (σ : ↥((convexHull ℝ (s : Set E3)).extremePoints ℝ) ≃
      ↥((convexHull ℝ (s' : Set E3)).extremePoints ℝ))
    (hvert : ∀ v : ↥((convexHull ℝ (s : Set E3)).extremePoints ℝ),
      ({↑v} : Set E3) ∈ faces s)
    (hvert' : ∀ v' : ↥((convexHull ℝ (s' : Set E3)).extremePoints ℝ),
      ({↑v'} : Set E3) ∈ faces s')
    (hcompat : ∀ v : ↥((convexHull ℝ (s : Set E3)).extremePoints ℝ),
      (Φ ⟨{↑v}, hvert v⟩).val = {↑(σ v)})
    (v : E3) (hv : v ∈ (convexHull ℝ (s : Set E3)).extremePoints ℝ)
    (hface : ∀ f : FaceLattice s, faceDim f.val = 2 → v ∈ f.val →
      faceAngle s f.val v = faceAngle s' (Φ f).val ↑(σ ⟨v, hv⟩))
    (k : ℕ) (ord : Fin k ≃ {e : FaceLattice s // faceDim e.val = 1 ∧ v ∈ e.val})
    (hord : ∀ i j : Fin k, (j.val = i.val + 1 ∨ (i.val + 1 = k ∧ j.val = 0)) →
      ∃ f ∈ faces s, faceDim f = 2 ∧ v ∈ f ∧
        (ord i).val.val ⊆ f ∧ (ord j).val.val ⊆ f) :
    (∀ e : FaceLattice s, faceDim e.val = 1 → v ∈ e.val →
      dihedralLabel s s' Φ e = 0) ∨
      4 ≤ signChanges k (fun i => dihedralLabel s s' Φ (ord i).val)

end WantedExt.Geometry.DihedralSignChangesWanted

end
