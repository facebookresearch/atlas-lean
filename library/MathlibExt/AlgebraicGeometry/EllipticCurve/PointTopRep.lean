/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Int
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointGaloisStabilizer
public import MathlibExt.RepresentationTheory.Continuous.OfDiscrete

/-! # Nonsingular points of a Weierstrass curve as a discrete topological Galois representation

For a Weierstrass curve `W'` over a field `K` and a field extension `L` of `K`, the nonsingular
points of `W'` with coordinates in `L` (the point at infinity and the nonsingular affine points,
`(W'⁄L).Point`) form an object `W'.pointsTopRep L` of `TopRep ℤ Gal(L/K)`: the carrier is the
group of these points with the discrete topology, and `Gal(L/K)` acts by applying automorphisms to
the coordinates. The `m`-torsion `Submodule.torsionBy ℤ (W'⁄L).Point m` gives the object
`W'.torsionTopRep L m`, with its inclusion `W'.torsionTopRepι L m`, and multiplication by an
integer `m` is the endomorphism `W'.pointsTopRepZSMul L m`. For an integral extension `L/K`, the
set of automorphisms fixing a point is open in the Krull topology, for points and for torsion
points. For `L = AlgebraicClosure K` the objects are `WeierstrassCurve.galoisPoints` and
`WeierstrassCurve.galoisTorsion`, in `TopRep ℤ (Field.absoluteGaloisGroup K)`.

All objects are built with `TopRep.ofDiscrete`; the discrete topology lives only inside them, and
the type of points gets no topology instance. They are reducible, so instance search finds the
discrete topology on their carriers.
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace WeierstrassCurve.Affine

section Galois

variable {K : Type u} [Field K] (W' : Affine K) (L : Type u) [Field L] [Algebra K L]
  [DecidableEq L]

/-- The nonsingular points of the Weierstrass curve `W'` over `K` with coordinates in a field
extension `L` of `K` (the point at infinity and the nonsingular affine points), as an object of
`TopRep ℤ Gal(L/K)`: its carrier is the group `(W'⁄L).Point` with the discrete topology, on which
`σ : Gal(L/K)` acts by applying `σ` to the coordinates. -/
-- An `abbrev`, so that instance search finds the discrete topology on the carrier and `simp`
-- uses `TopRep.ofDiscrete_ρ_apply` without further instances or lemmas.
noncomputable abbrev pointsTopRep : TopRep.{u} ℤ Gal(L/K) :=
  TopRep.ofDiscrete ℤ Gal(L/K) (W'⁄L).Point

/-- The `m`-torsion points `Submodule.torsionBy ℤ (W'⁄L).Point m` of the Weierstrass curve `W'`
with coordinates in `L`, as an object of `TopRep ℤ Gal(L/K)`: its carrier has the discrete
topology, and `σ : Gal(L/K)` acts by applying `σ` to the coordinates. -/
-- An `abbrev` for the same reason as `pointsTopRep`.
noncomputable abbrev torsionTopRep (m : ℕ) : TopRep.{u} ℤ Gal(L/K) :=
  TopRep.ofDiscrete ℤ Gal(L/K) (Submodule.torsionBy ℤ (W'⁄L).Point m)

/-- The inclusion of the `m`-torsion points of `W'` with coordinates in `L` into the group
`(W'⁄L).Point` of its nonsingular points with coordinates in `L`, as a morphism
`W'.torsionTopRep L m ⟶ W'.pointsTopRep L` in `TopRep ℤ Gal(L/K)`. -/
noncomputable def torsionTopRepι (m : ℕ) : W'.torsionTopRep L m ⟶ W'.pointsTopRep L :=
  TopRep.ofDiscreteHom (Submodule.torsionBy ℤ (W'⁄L).Point m).subtype fun _ _ => rfl

/-- Multiplication by an integer `m`, `P ↦ m • P`, on the nonsingular points of `W'` with
coordinates in `L`, as an endomorphism of `W'.pointsTopRep L` in `TopRep ℤ Gal(L/K)`. -/
noncomputable def pointsTopRepZSMul (m : ℤ) : W'.pointsTopRep L ⟶ W'.pointsTopRep L :=
  TopRep.ofDiscreteHom (m • LinearMap.id) fun σ P => (Point.algEquiv_smul_zsmul σ m P).symm

-- The inclusion sends a torsion point to itself.
@[simp]
theorem torsionTopRepι_apply (m : ℕ) (P : Submodule.torsionBy ℤ (W'⁄L).Point m) :
    (W'.torsionTopRepι L m).hom P = (P : (W'⁄L).Point) :=
  rfl

-- Multiplication by `m` sends `P` to `m • P`.
@[simp]
theorem pointsTopRepZSMul_apply (m : ℤ) (P : (W'⁄L).Point) :
    (W'.pointsTopRepZSMul L m).hom P = m • P :=
  rfl

variable [Algebra.IsIntegral K L]

-- For an integral extension, the automorphisms fixing a point form an open set.
theorem pointsTopRep_isOpen_setOf_ρ_eq (P : (W'⁄L).Point) :
    IsOpen {σ : Gal(L/K) | (W'.pointsTopRep L).ρ σ P = P} :=
  (TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff ℤ Gal(L/K) _ P).2 (Point.isOpen_stabilizer P)

-- For an integral extension, the automorphisms fixing a torsion point form an open set.
theorem torsionTopRep_isOpen_setOf_ρ_eq (m : ℕ) (P : Submodule.torsionBy ℤ (W'⁄L).Point m) :
    IsOpen {σ : Gal(L/K) | (W'.torsionTopRep L m).ρ σ P = P} :=
  (TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff ℤ Gal(L/K) _ P).2
    (Point.isOpen_stabilizer_torsionBy m P)

end Galois

end WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [DecidableEq (AlgebraicClosure K)]

/-- The nonsingular points of the Weierstrass curve `W` over `K` with coordinates in
`AlgebraicClosure K`, as an object of `TopRep ℤ (Field.absoluteGaloisGroup K)`: the object
`W.toAffine.pointsTopRep (AlgebraicClosure K)`, whose carrier has the discrete topology and on
which the absolute Galois group acts by applying automorphisms to the coordinates. -/
noncomputable abbrev galoisPoints : TopRep.{u} ℤ (Field.absoluteGaloisGroup K) :=
  W.toAffine.pointsTopRep (AlgebraicClosure K)

/-- The `m`-torsion points of the Weierstrass curve `W` over `K` with coordinates in
`AlgebraicClosure K`, as an object of `TopRep ℤ (Field.absoluteGaloisGroup K)`: the object
`W.toAffine.torsionTopRep (AlgebraicClosure K) m`, whose carrier has the discrete topology and on
which the absolute Galois group acts by applying automorphisms to the coordinates. -/
noncomputable abbrev galoisTorsion (m : ℕ) : TopRep.{u} ℤ (Field.absoluteGaloisGroup K) :=
  W.toAffine.torsionTopRep (AlgebraicClosure K) m

-- An element of the absolute Galois group acts on a point by its action on coordinates.
@[simp]
theorem galoisPoints_ρ_apply (σ : Field.absoluteGaloisGroup K)
    (P : (W.toAffine⁄(AlgebraicClosure K)).Point) : W.galoisPoints.ρ σ P = σ • P :=
  rfl

-- An element of the absolute Galois group acts on a torsion point by its action on coordinates.
@[simp]
theorem galoisTorsion_ρ_apply (m : ℕ) (σ : Field.absoluteGaloisGroup K)
    (P : Submodule.torsionBy ℤ (W.toAffine⁄(AlgebraicClosure K)).Point m) :
    (W.galoisTorsion m).ρ σ P = σ • P :=
  rfl

end WeierstrassCurve
