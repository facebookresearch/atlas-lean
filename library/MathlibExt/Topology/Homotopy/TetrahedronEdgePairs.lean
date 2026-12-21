/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TetrahedronBandSurfaces
public import MathlibExt.Topology.Homotopy.TetrahedronRoundSurfaces

/-! # Four surface retracts of tetrahedral edge quotients -/
public noncomputable section

open Function Set Topology ContinuousMap
namespace TetrahedronPairs.Pattern
local notation "I" => unitInterval
local notation "Square" => unitInterval × unitInterval
local notation "Tetra" => Convexity.StdSimplex ℝ (Fin 4)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "RP2" => Projectivization ℝ (EuclideanSpace ℝ (Fin 3))
/-- **The standard model of each surface:** `Klein` for the Klein bottle, the product of two
copies of `AddCircle 1` for the torus, the unit sphere of `EuclideanSpace ℝ (Fin 3)` for the
sphere, and the projectivization of that space for the projective plane. -/
@[expose]
def Model : Pattern → Type
  | .klein => Klein
  | .torus => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
  | .sphere => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  | .plane => Projectivization ℝ (EuclideanSpace ℝ (Fin 3))

instance modelTopology (K : Pattern) : TopologicalSpace K.Model := by
  cases K
  · exact inferInstanceAs (TopologicalSpace Klein)
  · exact inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
  · exact inferInstanceAs (TopologicalSpace S2)
  · exact inferInstanceAs (TopologicalSpace RP2)

/-- **The homeomorphism from `K.Surface` to its model**, given by `kleinModel`, `torusModel`,
`sphereModel` or `planeModel`. -/
@[expose]
def modelHomeo (K : Pattern) : K.Surface ≃ₜ K.Model := by
  cases K
  · exact kleinModel
  · exact torusModel
  · exact sphereModel
  · exact planeModel

/-- **The model surface inside `K.Body`:** the inverse of `modelHomeo` followed by
`includeSurface`, so a point of the model goes to its point on the two retained faces. -/
def inclusion (K : Pattern) : C(K.Model, K.Body) :=
  K.includeSurface.comp ⟨K.modelHomeo.symm, K.modelHomeo.symm.continuous⟩

/-- **The projection from `K.Body` to the model surface:** `retract` followed by `modelHomeo`,
so the class of a point $x$ goes to the model point of the class of `flatten K x`. -/
def projection (K : Pattern) : C(K.Body, K.Model) :=
  (⟨K.modelHomeo, K.modelHomeo.continuous⟩ : C(K.Surface, K.Model)).comp K.retract

lemma out_apply (K : Pattern) (x : Tetra) :
    K.projection (K.bodyPt x) = K.modelHomeo (K.surfacePt (K.flatten x)) :=
  congrArg K.modelHomeo (K.retract_point x)

lemma in_apply (K : Pattern) (q : Square) :
    K.inclusion (K.modelHomeo (K.surfacePt q)) = K.bodyPt (K.facePoint q) := by
  change K.includeSurface (K.modelHomeo.symm (K.modelHomeo _)) = _
  rw [K.modelHomeo.symm_apply_apply, include_point]

lemma quotient_section (K : Pattern) : LeftInverse K.projection K.inclusion := by
  intro z
  change K.modelHomeo (K.retract (K.includeSurface (K.modelHomeo.symm z))) = z
  rw [K.retract_include, K.modelHomeo.apply_symm_apply]

private lemma same_range (K : Pattern) :
    range K.inclusion = range K.includeSurface := by
  ext p; constructor
  · rintro ⟨s, rfl⟩; exact ⟨K.modelHomeo.symm s, rfl⟩
  · rintro ⟨s, rfl⟩; refine ⟨K.modelHomeo s, ?_⟩
    change K.includeSurface (K.modelHomeo.symm (K.modelHomeo s)) = _
    rw [K.modelHomeo.symm_apply_apply]

/-- **The embedded surface is the image of two tetrahedron faces.**

For each of the four edge pairings, take the two closed faces opposite the first and third
vertices in the chosen cyclic square order. Their image in the edge-pair quotient is exactly
the image of the embedded surface.

Source: Derived here for the surface construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press
(2002), online edition, §2.1, Exercise 2, printed p. 131 (not read; unverified); the online
edition's date could not be verified. -/
lemma surface_image (K : Pattern) :
    range K.inclusion =
      K.bodyPt ''
        {x : Tetra |
          x.weights (K.cycleOrder 0) = 0 ∨ x.weights (K.cycleOrder 2) = 0} := by
  rw [same_range]; ext z; constructor
  · rintro ⟨y, rfl⟩; obtain ⟨q, rfl⟩ := K.surface_onto y
    exact ⟨K.facePoint q, (K.retained_faces _).mp ⟨q, rfl⟩, (K.include_point q).symm⟩
  · rintro ⟨x, h, rfl⟩; obtain ⟨q, rfl⟩ := (K.retained_faces x).mpr h
    exact ⟨K.surfacePt q, K.include_point q⟩

/-- **Four ordered edge pairings of a tetrahedron have strong surface retracts.**

On the ordered tetrahedron with vertices $0,1,2,3$, glue $01$ to $13$ and $02$ to $23$,
matching endpoints in increasing order. The quotient strongly deformation retracts onto an
embedded Klein bottle. Gluing $01$ to $23$ and $02$ to $13$ gives a torus retract; gluing
$02$ to $12$ and $03$ to $13$ gives a two-sphere retract; gluing $02$ to $13$ and $03$
to $12$ gives a real projective plane retract. In each case the specified maps compose to
the identity on the surface. The homotopy fixes its image and is given on tetrahedron
representatives by the barycentric slide.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press
(2002), online edition, §2.1, Exercise 2, printed p. 131 (not read; unverified); the online
edition's date could not be verified. The explicit slides and surface identifications are derived.
-/
lemma strong_retract (K : Pattern) :
    IsEmbedding K.inclusion ∧
      LeftInverse K.projection K.inclusion ∧
        ∃ H :
          (ContinuousMap.id K.Body).HomotopyRel (K.inclusion.comp K.projection)
            (range K.inclusion),
          ∀ (t : I) (x : Tetra), H (t, K.bodyPt x) = K.bodyPt (K.slide (t, x)) := by
  refine
    ⟨(K.quotient_section).isEmbedding K.projection.continuous K.inclusion.continuous,
      K.quotient_section, ?_⟩
  let H :
    (ContinuousMap.id K.Body).HomotopyRel (K.inclusion.comp K.projection)
      (range K.inclusion) :=
    { toContinuousMap := K.deformation.toContinuousMap,
      map_zero_left := K.deformation.map_zero_left,
      map_one_left := by
        intro z
        change
          K.deformation (1, z) =
            K.includeSurface (K.modelHomeo.symm (K.modelHomeo (K.retract z)))
        rw [K.modelHomeo.symm_apply_apply]; exact K.deformation.map_one_left z,
      prop' := by intro t z h; exact K.deformation.eq_fst t (K.same_range ▸ h) }
  exact ⟨H, K.deformation_point⟩

lemma klein_pairs :
    klein.leftPair false = (0, 1) ∧
      klein.rightPair false = (1, 3) ∧
        klein.leftPair true = (0, 2) ∧ klein.rightPair true = (2, 3) :=
  by decide

lemma torus_pairs :
    torus.leftPair false = (0, 1) ∧
      torus.rightPair false = (2, 3) ∧
        torus.leftPair true = (0, 2) ∧ torus.rightPair true = (1, 3) :=
  by decide

lemma sphere_pairs :
    sphere.leftPair false = (0, 2) ∧
      sphere.rightPair false = (1, 2) ∧
        sphere.leftPair true = (0, 3) ∧ sphere.rightPair true = (1, 3) :=
  by decide

lemma plane_pairs :
    plane.leftPair false = (0, 2) ∧
      plane.rightPair false = (1, 3) ∧
        plane.leftPair true = (0, 3) ∧ plane.rightPair true = (1, 2) :=
  by decide

end TetrahedronPairs.Pattern
