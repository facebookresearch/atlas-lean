/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTopRep
public import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupMap
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.TateShafarevichAlong

/-! # The Tate-Shafarevich group of a Weierstrass curve with local algebraic closures

Let `W` be a Weierstrass curve over a field `K` and let `f : V → Type u` be a family of field
extensions of `K`. Mathlib's `ContinuousCohomology.tateShafarevich f W.galoisPoints 1` consists of
the classes in `H¹(G_K, W(AlgebraicClosure K))` that vanish in
`H¹(G_{f v}, W(AlgebraicClosure K))` for every `v`, the coefficients staying the nonsingular points
(including the point at infinity) over `AlgebraicClosure K`, on which
`G_{f v} = Field.absoluteGaloisGroup (f v)` acts through
`Field.absoluteGaloisGroup.map (algebraMap K (f v))`. The group of this file asks instead for the
classes to vanish after extending coefficients to the local algebraic closures, in
`H¹(G_{f v}, W(AlgebraicClosure (f v)))`. For an elliptic curve over a number field `K`, taking
`f` to be the completions at all finite and infinite places gives the classical Tate-Shafarevich
group `Ш(K, W)`. When `K` and every `f v` are perfect, these algebraic closures are separable
closures, so the coefficient modules are the separable points. Over imperfect fields, such as a
global function field and its completions, the classical group is built with separable closures
instead, and the two constructions can differ.

For a field extension `L` of `K`, this file defines

* `WeierstrassCurve.galoisPointsOver W L`: the nonsingular points of `W` over `AlgebraicClosure L`
  as a discrete `Field.absoluteGaloisGroup L`-module, `G_L` acting through
  `Gal(AlgebraicClosure L/K)`;
* `WeierstrassCurve.galoisPointsLocalMap W L`: the `G_L`-equivariant map from the points over
  `AlgebraicClosure K` to the points over `AlgebraicClosure L` induced by the embedding
  `Field.absoluteGaloisGroup.algebraicClosureAlgHom K L` behind `Field.absoluteGaloisGroup.map`;
  it is injective (`WeierstrassCurve.Affine.Point.map_injective` at the embedding), and the map it
  induces on continuous cohomology is Mathlib's restriction followed by the change of coefficients
  (`ContinuousCohomology.map_comp`);
* `WeierstrassCurve.tateShafarevich W f`: the Tate-Shafarevich group with local coefficients
  `W(AlgebraicClosure (f v))`, the Tate-Shafarevich group along the maps induced by
  `WeierstrassCurve.galoisPointsLocalMap W (f v)`
  (`WeierstrassCurve.tateShafarevich_eq_tateShafarevichAlong`): the classes in
  `H¹(G_K, W(AlgebraicClosure K))` whose image under these maps vanishes for every `v`.

Mathlib's group is contained in `W.tateShafarevich f`
(`WeierstrassCurve.tateShafarevich_galoisPoints_le`), and the two are equal when every local map
`H¹(G_{f v}, W(AlgebraicClosure K)) → H¹(G_{f v}, W(AlgebraicClosure (f v)))` is injective
(`WeierstrassCurve.tateShafarevich_eq_of_injective`). For an abelian variety over the field of
fractions of an excellent henselian discrete valuation ring with finite residue field, the map from
its `H¹` to that of the completion is an isomorphism (Milne, Remark I.3.10 (a)). For a number field
`K` and a finite place `v` of `K`, with `f v = K_v` the completion and `W` an elliptic curve, the
remark applies to the henselization `K_v^h` of `K` at `v`, which is the algebraic closure of `K` in
`K_v` and has completion `K_v`. The local map is induced by the restriction to `G_{K_v}` along
`Field.absoluteGaloisGroup.map (algebraMap K K_v)`, which identifies `G_{K_v}` with
`Gal(AlgebraicClosure K/K_v^h)`, so it is the map `H¹(K_v^h, W) → H¹(K_v, W)` of the remark and the
injectivity hypothesis holds at `v`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006,
  <https://www.jmilne.org/math/Books/ADTnot.pdf>: Chapter I, Remark 3.10 (a), pp. 47–48.
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u v

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K)
  (L : Type u) [Field L] [Algebra K L] [DecidableEq (AlgebraicClosure L)]

/-- The nonsingular points (including the point at infinity) of the Weierstrass curve `W` over `K`
with coordinates in `AlgebraicClosure L`, for a field extension `L` of `K`, as an object of
`TopRep ℤ (Field.absoluteGaloisGroup L)`: the object
`W.toAffine.pointsTopRep (AlgebraicClosure L)` of `TopRep ℤ Gal(AlgebraicClosure L/K)`, with the
discrete topology, restricted along `AlgEquiv.restrictScalarsHom K`, so that
`σ : Field.absoluteGaloisGroup L` acts by applying `σ` to the coordinates. -/
noncomputable abbrev galoisPointsOver : TopRep.{u} ℤ (Field.absoluteGaloisGroup L) :=
  TopRep.res (H := Field.absoluteGaloisGroup L) (AlgEquiv.restrictScalarsHom K)
    (W.toAffine.pointsTopRep (AlgebraicClosure L))

-- An element of `Field.absoluteGaloisGroup L` acts on a point over `AlgebraicClosure L` as an
-- automorphism over `K`.
@[simp]
theorem galoisPointsOver_ρ_apply (σ : Field.absoluteGaloisGroup L)
    (P : (W.toAffine⁄(AlgebraicClosure L)).Point) :
    (W.galoisPointsOver L).ρ σ P =
      AlgEquiv.restrictScalars K (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) • P :=
  rfl

variable [DecidableEq (AlgebraicClosure K)]

/-- The comparison of the nonsingular points of the Weierstrass curve `W` over
`AlgebraicClosure K` with its nonsingular points over `AlgebraicClosure L`, for a field extension
`L` of `K`: the map `P ↦ Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) P`, as a
morphism in `TopRep ℤ (Field.absoluteGaloisGroup L)` from the restriction of `W.galoisPoints` along
`Field.absoluteGaloisGroup.map (algebraMap K L)` to `W.galoisPointsOver L`. -/
noncomputable def galoisPointsLocalMap :
    TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) W.galoisPoints ⟶
      W.galoisPointsOver L :=
  TopRep.ofHom
    ⟨⟨(Affine.Point.map (W' := W.toAffine)
        (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L)).toIntLinearMap,
      continuous_of_discreteTopology⟩, fun σ => by
      refine ContinuousLinearMap.ext fun P => ?_
      change Affine.Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L)
          (Affine.Point.map (AlgEquiv.toAlgHom
            (Field.absoluteGaloisGroup.map (algebraMap K L) σ)) P) =
        Affine.Point.map (AlgEquiv.toAlgHom (AlgEquiv.restrictScalars K
            (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)))
          (Affine.Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) P)
      have h : (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L).comp
          (AlgEquiv.toAlgHom (Field.absoluteGaloisGroup.map (algebraMap K L) σ)) =
          (AlgEquiv.toAlgHom (AlgEquiv.restrictScalars K
            (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))).comp
            (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) :=
        AlgHom.ext fun x =>
          Field.absoluteGaloisGroup.algebraicClosureMap_map_smul (algebraMap K L) σ x
      rw [Affine.Point.map_map, Affine.Point.map_map, h]⟩

-- The comparison applies `Field.absoluteGaloisGroup.algebraicClosureAlgHom K L` to the coordinates.
@[simp]
theorem galoisPointsLocalMap_apply (P : (W.toAffine⁄(AlgebraicClosure K)).Point) :
    (W.galoisPointsLocalMap L).hom P =
      Affine.Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) P :=
  rfl

variable {V : Type v} (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
  [∀ v, DecidableEq (AlgebraicClosure (f v))]

/-- The Tate-Shafarevich group of the Weierstrass curve `W` over `K` relative to a family
`f : V → Type u` of field extensions of `K`, with local coefficients in the nonsingular points over
the algebraic closures `AlgebraicClosure (f v)`: the classes in `H¹(G_K, W(AlgebraicClosure K))`,
for `G_K = Field.absoluteGaloisGroup K`, whose image in `H¹(G_{f v}, W(AlgebraicClosure (f v)))`
vanishes for every `v`, the map being induced by
`Field.absoluteGaloisGroup.map (algebraMap K (f v))` and by the comparison of points
`W.galoisPointsLocalMap (f v)`. It is the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevichAlong` along these maps. For an elliptic curve over a number
field `K`, taking `f` to be the completions at all finite and infinite places gives the classical
Tate-Shafarevich group `Ш(K, W)`. When `K` and every `f v` are perfect, the algebraic closures
are separable closures, so the coefficient modules are the separable points. -/
noncomputable def tateShafarevich : AddSubgroup (continuousCohomology 1 W.galoisPoints) :=
  ContinuousCohomology.tateShafarevichAlong
    (fun v => Field.absoluteGaloisGroup.map (algebraMap K (f v)))
    (fun v => W.galoisPointsLocalMap (f v)) 1

/-- The Tate-Shafarevich group `W.tateShafarevich f` of the Weierstrass curve `W` over `K`,
relative to a family `f` of field extensions of `K`, is the Tate-Shafarevich group of
`W.galoisPoints` along the maps `Field.absoluteGaloisGroup.map (algebraMap K (f i))` and the
comparisons of points `W.galoisPointsLocalMap (f i)`. -/
theorem tateShafarevich_eq_tateShafarevichAlong :
    W.tateShafarevich f = ContinuousCohomology.tateShafarevichAlong
      (fun i => Field.absoluteGaloisGroup.map (algebraMap K (f i)))
      (fun i => W.galoisPointsLocalMap (f i)) 1 :=
  rfl

-- Membership in `W.tateShafarevich f`, from membership in the Tate-Shafarevich group along the
-- comparison maps.
@[simp]
theorem mem_tateShafarevich (x : continuousCohomology 1 W.galoisPoints) :
    x ∈ W.tateShafarevich f ↔
      ∀ v, (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K (f v)))
        (W.galoisPointsLocalMap (f v)) 1).hom x = 0 :=
  ContinuousCohomology.mem_tateShafarevichAlong _ _ 1 x

/-- Let `W` be a Weierstrass curve over a field `K` and `L` a field extension of `K`, with decidable
equality on `AlgebraicClosure K` and `AlgebraicClosure L`. For every class
`x : H¹(G_K, W(AlgebraicClosure K))`, the image of `x` under the map to
`H¹(G_L, W(AlgebraicClosure L))` induced by `Field.absoluteGaloisGroup.map (algebraMap K L)` and
`W.galoisPointsLocalMap L` equals the image under the change of coefficients along
`W.galoisPointsLocalMap L` of the restriction of `x` to `H¹(G_L, W(AlgebraicClosure K))`. -/
private theorem map_galoisPointsLocalMap_apply (x : continuousCohomology 1 W.galoisPoints) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
      (W.galoisPointsLocalMap L) 1).hom x =
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup L))
        (X := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) W.galoisPoints)
        (Y := W.galoisPointsOver L) (W.galoisPointsLocalMap L) 1).hom
      ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
        (𝟙 _) 1).hom x) :=
  congrArg (fun φ => φ.hom x) (ContinuousCohomology.map_comp (X := W.galoisPoints)
    (Y := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) W.galoisPoints)
    (Z := W.galoisPointsOver L) (Field.absoluteGaloisGroup.map (algebraMap K L))
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup L)) (𝟙 _) (W.galoisPointsLocalMap L) 1)

/-- Mathlib's Tate-Shafarevich group `ContinuousCohomology.tateShafarevich f W.galoisPoints 1` of
the Weierstrass curve `W` over `K`, whose local groups keep the coefficients
`W(AlgebraicClosure K)`, is contained in the Tate-Shafarevich group `W.tateShafarevich f`, whose
local groups have coefficients `W(AlgebraicClosure (f v))`. -/
theorem tateShafarevich_galoisPoints_le :
    ContinuousCohomology.tateShafarevich f W.galoisPoints 1 ≤ W.tateShafarevich f := by
  intro x hx
  rw [ContinuousCohomology.mem_tateShafarevich] at hx
  rw [mem_tateShafarevich]
  intro v
  rw [map_galoisPointsLocalMap_apply W (f v), hx v, map_zero]

/-- Let `W` be a Weierstrass curve over `K` and `f` a family of field extensions of `K`. If for
every `v` the map `H¹(G_{f v}, W(AlgebraicClosure K)) → H¹(G_{f v}, W(AlgebraicClosure (f v)))`
induced by the comparison of points `W.galoisPointsLocalMap (f v)` is injective, then the
Tate-Shafarevich group `W.tateShafarevich f` with local coefficients `W(AlgebraicClosure (f v))`
equals Mathlib's `ContinuousCohomology.tateShafarevich f W.galoisPoints 1`.

For a number field `K` and a finite place `v` of `K`, with `f v = K_v` the completion and `W` an
elliptic curve, the injectivity at `v` comes from Milne, *Arithmetic Duality Theorems*, 2nd ed.,
Chapter I, Remark 3.10 (a), pp. 47–48: for an abelian variety `A` over the field of fractions of an
excellent henselian discrete valuation ring with finite residue field, the map from `H¹` of that
field with coefficients in `A` to `H¹` of its completion is an isomorphism. The remark applies to
the henselization `K_v^h` of `K` at `v`, which is the algebraic closure of `K` in `K_v` and has
completion `K_v`. The map in the hypothesis is induced by the restriction to `G_{K_v}` along
`Field.absoluteGaloisGroup.map (algebraMap K K_v)`, which identifies `G_{K_v}` with
`Gal(AlgebraicClosure K/K_v^h)`, so it is the map `H¹(K_v^h, W) → H¹(K_v, W)` of the remark. -/
theorem tateShafarevich_eq_of_injective
    (h : ∀ v, Function.Injective (ContinuousCohomology.map
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup (f v)))
      (X := TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
        Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) W.galoisPoints)
      (Y := W.galoisPointsOver (f v)) (W.galoisPointsLocalMap (f v)) 1).hom) :
    W.tateShafarevich f = ContinuousCohomology.tateShafarevich f W.galoisPoints 1 := by
  refine le_antisymm (fun x hx => ?_) (W.tateShafarevich_galoisPoints_le f)
  rw [mem_tateShafarevich] at hx
  rw [ContinuousCohomology.mem_tateShafarevich]
  intro v
  apply h v
  rw [map_zero, ← map_galoisPointsLocalMap_apply W (f v)]
  exact hx v

end WeierstrassCurve
