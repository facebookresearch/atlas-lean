/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
public import MathlibExt.Algebra.HopfAlgebra.FiniteDual.CartierDuality.Basic
public import MathlibExt.RingTheory.HopfAlgebra.ConvolutionOrder

/-!
# A finite commutative group scheme over a field is killed by its order

A finite locally free commutative affine group scheme `G` over a field `k` is the spectrum of its
coordinate Hopf algebra, which is finite-dimensional over `k`, commutative and cocommutative. Its
points with values in any scheme over `Spec k` are the algebra homomorphisms out of that Hopf
algebra, with the convolution product, and these are killed by its dimension
(`HopfAlgebra.convPow_finrank_eq_one_of_isCocomm`). So `G` is killed by its order, even when it is
nonreduced.

## Conventions

* The order of `G` is the `k`-rank of its coordinate Hopf algebra,
  `MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra`. That the algebra of
  global sections of `G` has the same dimension is not recorded here.
* A point of `G` with values in `T` is a morphism `T ⟶ G` of schemes over `Spec k`. Such morphisms
  form a group because `G` is a group object, and the statement is `x ^ n = 1` in that group.
* The field is used only to make the coordinate Hopf algebra free over `k`; over a general base the
  group scheme of the statement would have to be asked to be free rather than locally free.

## Main results

* `MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat.pow_order_eq_one`: every point of `G` with
  values in a scheme over `Spec k` is killed by the order of `G`.

## References

* J. Tate and F. Oort, *Group schemes of prime order*, Annales scientifiques de l'École Normale
  Supérieure (4) 3 (1970), 1–21, §1, pp. 2–3, and pp. 4–5 for Deligne's theorem.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace MathlibExt

section Affine

variable (R H : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]
  [Module.Finite R H] [Module.Free R H]

-- The identity point of the spectrum of `H` is killed by the rank of `H`: under `Spec`, it is the
-- identity algebra homomorphism of `H`, which the convolution bound kills.
private theorem id_pow_finrank_eq_one :
    (𝟙 ((Spec ↧H).asOver (Spec ↧R))) ^ Module.finrank R H = 1 := by
  have h := congrArg (Spec.mapMulEquiv (R := R) (S := H) (T := H))
    (HopfAlgebra.convPow_finrank_eq_one_of_isCocomm R H H (WithConv.toConv (AlgHom.id R H)))
  rw [map_pow, map_one, show (Spec.mapMulEquiv (R := R) (S := H) (T := H))
    (WithConv.toConv (AlgHom.id R H)) = 𝟙 _ from by simp [Spec.mapMulEquiv]] at h
  exact h

-- Every point of the spectrum of `H` is killed by the rank of `H`, by composing the identity
-- point with it.
private theorem pow_finrank_eq_one {T : Over (Spec ↧R)}
    (x : T ⟶ (Spec ↧H).asOver (Spec ↧R)) : x ^ Module.finrank R H = 1 := by
  have h := MonObj.comp_pow (𝟙 ((Spec ↧H).asOver (Spec ↧R))) (Module.finrank R H) x
  rw [id_pow_finrank_eq_one, Category.comp_id] at h
  rw [← h, MonObj.comp_one]

end Affine

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

variable (k : Type u) [Field k] (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of k))

-- The bundled form of the affine statement: every point of the spectrum of a finite locally free
-- bicommutative Hopf algebra over a field is killed by its rank.
private theorem pow_finrank_eq_one' (H : FiniteLocallyFreeBicommutativeHopfAlgCat k)
    {T : Over (Spec ↧(CommRingCat.of k))}
    (x : T ⟶ (Spec ↧(CommRingCat.of ↑H)).asOver (Spec ↧(CommRingCat.of k))) :
    x ^ Module.finrank k H = 1 :=
  pow_finrank_eq_one (R := k) (H := ↑H) x

-- The comparison of `G` with the spectrum of its coordinate Hopf algebra, as group objects in the
-- schemes over `Spec k`.
private noncomputable def specCoordinateHopfAlgebraIso :
    (hopfSpec (CommRingCat.of k)).obj (op (coordinateHopfAlgebra k G).obj) ≅ G.obj.obj :=
  ((commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso
      (CommRingCat.of k)).app (op (coordinateHopfAlgebra k G).obj)).symm ≪≫
    (affineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso
      (hopfSpecCoordinateHopfAlgebraIso k G)

/-- **A finite commutative group scheme over a field is killed by its order.** Let `k` be a field
and `G` a finite locally free commutative affine group scheme over `Spec k`, and let `n` be the
order of `G`, the `k`-rank of its coordinate Hopf algebra. Then for every scheme `T` over
`Spec k` and every point `x : T ⟶ G` over `Spec k`, one has `x ^ n = 1` in the group of such
points, where `1` is the point through the identity section. Equivalently, multiplication by `n`
on `G` is the trivial endomorphism. No reducedness is assumed.

The proof identifies `G` with the spectrum of its coordinate Hopf algebra, which is a
finite-dimensional commutative and cocommutative Hopf algebra over `k`, and applies the
convolution bound `HopfAlgebra.convPow_finrank_eq_one_of_isCocomm` to the identity point.

Source: J. Tate and F. Oort, *Group schemes of prime order*, Annales scientifiques de l'École
Normale Supérieure (4) 3 (1970), 1–21, §1, pp. 2–3, for the order and multiplication by an
integer, and pp. 4–5 for Deligne's theorem, specialized here to a field. -/
public theorem pow_order_eq_one {T : Over (Spec ↧(CommRingCat.of k))} (x : T ⟶ G.obj.obj.X) :
    x ^ Module.finrank k (coordinateHopfAlgebra k G) = 1 := by
  set e := specCoordinateHopfAlgebraIso k G with he
  have hback : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, e.inv_hom_id]
    exact Grp.id_hom_hom _
  have key : (x ≫ e.inv.hom.hom) ^ Module.finrank k (coordinateHopfAlgebra k G) = 1 :=
    pow_finrank_eq_one' k (coordinateHopfAlgebra k G) (x ≫ e.inv.hom.hom)
  have h2 := MonObj.pow_comp (x ≫ e.inv.hom.hom)
    (Module.finrank k (coordinateHopfAlgebra k G)) e.hom.hom.hom
  rw [key, MonObj.one_comp, Category.assoc, hback, Category.comp_id] at h2
  exact h2.symm

end FiniteLocallyFreeCommAffineGroupSchemeCat

end MathlibExt
