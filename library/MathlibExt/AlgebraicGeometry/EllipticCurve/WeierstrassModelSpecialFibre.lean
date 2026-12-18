/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModel
public import MathlibExt.AlgebraicGeometry.SpecialFibre
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The special fibre of a Weierstrass model

Let `R` be a discrete valuation ring with residue field `k` and fraction field `K`, `E` an
elliptic curve over `K`, and `M` an abstract integral Weierstrass model of `E` over `R`, with
total space `𝒲` and structure morphism `f : 𝒲 ⟶ Spec R`. The special fibre `𝒲_k` is the pullback
of `f` along `Spec k ⟶ Spec R`. This file records the facts about it used to show that morphisms
of Weierstrass models are finite:

* the projection `𝒲_k ⟶ 𝒲` is a closed immersion (by instance search, from
  `AlgebraicGeometry.isClosedImmersion_specMap_residue`);
* `𝒲_k` is irreducible (by geometric irreducibility over `k`) and noetherian;
* the image of `𝒲_k ⟶ 𝒲` is the set of points of `𝒲` not over the generic point of `Spec R`
  (`AlgebraicGeometry.range_pullback_fst_specMap_residue_eq_compl` applied to `f`).

Together with the field `topologicalKrullDim_specialFibre` of `M`, the special fibre is an
irreducible noetherian scheme of dimension `1`.

## Main results

* `WeierstrassCurve.WeierstrassModel.isClosedImmersion_specialFibre`: the projection from the
  special fibre is a closed immersion.
* `WeierstrassCurve.WeierstrassModel.irreducibleSpace_specialFibre`,
  `WeierstrassCurve.WeierstrassModel.isNoetherian_specialFibre`: the special fibre is irreducible
  and noetherian, registered as instances.
* `WeierstrassCurve.WeierstrassModel.mem_range_specialFibre_of_ne_genericPoint`: a point of `𝒲`
  not over the generic point of `Spec R` lies in the special fibre.
* `WeierstrassCurve.WeierstrassModel.f_specialFibre_ne_genericPoint`: a point of the special fibre
  does not lie over the generic point of `Spec R`.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace WeierstrassCurve.WeierstrassModel

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic]

/-- The projection from the special fibre of a Weierstrass model to its total space is a closed
immersion. -/
theorem isClosedImmersion_specialFibre (M : E.WeierstrassModel R) :
    IsClosedImmersion (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :=
  inferInstance

/-- The special fibre of a Weierstrass model is irreducible. -/
theorem irreducibleSpace_specialFibre (M : E.WeierstrassModel R) :
    IrreducibleSpace
      (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme.{u}) :=
  M.geometricallyIrreducible_specialFibre.geometrically_irreducibleSpace (𝟙 _) (𝟙 _) _
    IsPullback.of_id_fst

/-- The special fibre of a Weierstrass model is noetherian. -/
theorem isNoetherian_specialFibre (M : E.WeierstrassModel R) :
    IsNoetherian (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := {}

attribute [instance] irreducibleSpace_specialFibre isNoetherian_specialFibre

/-- A point of the total space of a Weierstrass model that does not lie over the generic point of
`Spec R` lies in the special fibre. -/
theorem mem_range_specialFibre_of_ne_genericPoint (M : E.WeierstrassModel R) {x : M.𝒲}
    (hx : M.f x ≠ genericPoint (Spec (CommRingCat.of R))) :
    x ∈ Set.range (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
  rw [range_pullback_fst_specMap_residue_eq_compl]
  exact hx

/-- A point of the special fibre of a Weierstrass model does not lie over the generic point of
`Spec R`. -/
theorem f_specialFibre_ne_genericPoint (M : E.WeierstrassModel R)
    (c : (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme.{u})) :
    M.f (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) c) ≠
      genericPoint (Spec (CommRingCat.of R)) :=
  (range_pullback_fst_specMap_residue_eq_compl M.f).subset ⟨c, rfl⟩

end WeierstrassCurve.WeierstrassModel
