/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Diagonal
public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Quotient

/-!
# The free quotient of a finite affine power times a torsor

Let `k` be a field and `U → B` the given `FreeQuotient` by the finite constant group `H`,
with `B` smooth and separated over `k`. For a smooth affine `k`-scheme `X` and an action of
`H` on `Fin n`, `affinePowerQuotient` constructs `(Xⁿ ×ₖ U)/H` over `B`.
The quotient is smooth and separated over `k`, and its pullback to `U` is `Xⁿ ×ₖ U`.

## References

* [V. Voevodsky, *Reduced power operations in motivic cohomology*
  (Construction 5.3 and §6)][Voevodsky2001ReducedPower] (not read; unverified).
-/

@[expose] public noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
  MotivicFinitePowerCycles MotivicPowerQuotientModels MotivicFinitePermutationModels
open scoped MonObj
open MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient

namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient

variable {k H : Type} [Field k] [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : SmoothProductSystem k) (U : FreeQuotient (k := k) (H := H)) {n : ℕ}
  (X : SmoothScheme k)

private theorem projProp (M : MorphismProperty Scheme.{0}) [M.IsStableUnderBaseChange]
    (h : M (powerObj P X n).scheme.hom) : M (totalU P U (n := n) X).left := by
  let e : (P.obj (powerObj P X n) U.total).scheme.left ≅
      pullback (powerObj P X n).scheme.hom U.total.scheme.hom := (P.geometry _ _).iso
  change M (e.hom ≫ pullback.snd (powerObj P X n).scheme.hom U.total.scheme.hom)
  rw [M.cancel_left_of_respectsIso]
  exact MorphismProperty.pullback_snd _ _ h

/-- The projection to the torsor inherits every base-change-stable property of the power. -/
theorem vProp (M : MorphismProperty Scheme.{0}) [M.IsStableUnderBaseChange]
    (h : M (powerObj P X n).scheme.hom) : M (v P U (n := n) X).left := by
  change M ((totalU P U (n := n) X).left ≫ U.totalIso.hom.left)
  rw [M.cancel_right_of_respectsIso]
  exact projProp P U X M h

/-- If `X` is affine, its finite power times the torsor projects affinely to the quotient base. -/
theorem affineComposite [IsAffine X.scheme.left] :
    IsAffineHom ((v P U (n := n) X).left ≫ U.torsor.projection.left) := by
  have powAff := powerAffine P X n
  have projAff : IsAffineHom (totalU P U (n := n) X).left := projProp P U X _
    (inferInstanceAs (IsAffineHom (powerObj P X n).scheme.hom))
  have projFin := (finiteEtale U).1
  change IsAffineHom
    (((totalU P U (n := n) X).left ≫ U.totalIso.hom.left) ≫ U.torsor.projection.left)
  rw [Category.assoc]
  exact inferInstanceAs (IsAffineHom ((totalU P U (n := n) X).left ≫ U.projection.left))

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient

namespace WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

/-- Construct the actual free quotient of the original finite affine power times U. -/
def affinePowerQuotient (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (X : SmoothScheme k) [IsAffine X.scheme.left] : PowerQuotient P U r X := by
  let D := source P U (n := n) X
  let G := constantScheme (k := k) (H := H)
  let a : ModObj G D := diagonalAction P U r X
  let v' := v P U (n := n) X
  have ha := affineComposite P U (n := n) X
  have existsQuotient := quotientOver U.torsor v' (equivariant P U r X)
  let Y := existsQuotient.choose
  let q := existsQuotient.choose_spec.choose
  let b := existsQuotient.choose_spec.choose_spec.choose
  have props := existsQuotient.choose_spec.choose_spec.choose_spec
  have K := props.1
  have E := props.2.1
  have hfl := props.2.2.1
  have hsur := props.2.2.2.1
  have hfp := props.2.2.2.2
  have cov : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
      U.torsor.projection.left :=
    ⟨⟨U.torsor.surjective, U.torsor.flat⟩, torsorProjection_quasiCompact U⟩
  have bs : Smooth b := MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) E.flip cov
    (vProp P U X _ (powerObj P X n).smooth)
  have bi : IsSeparated b := MorphismProperty.of_isPullback_of_descendsAlong (P := @IsSeparated)
    E.flip cov (vProp P U X _ (powerObj P X n).separated)
  let base := b ≫ U.base.scheme.hom
  have hs : Smooth base := inferInstanceAs (Smooth (b ≫ U.base.scheme.hom))
  have hi : IsSeparated base := inferInstanceAs (IsSeparated (b ≫ U.base.scheme.hom))
  have hn : AlgebraicGeometry.IsNoetherian Y := (AlgebraicGeometry.isNoetherian_iff _).2
    ⟨LocallyOfFiniteType.isLocallyNoetherian base,
      Function.Surjective.compactSpace q.continuous hsur.surj⟩
  let B : SmoothScheme k :=
    { scheme := Over.mk base
      smooth := hs
      separated := hi
      finiteType := inferInstanceAs (LocallyOfFiniteType base)
      quasiCompact := inferInstanceAs (QuasiCompact base)
      noetherian := hn }
  let qb : D ⟶ B.scheme := Over.homMk q (by
    change q ≫ b ≫ U.base.scheme.hom = D.hom
    rw [← Category.assoc, E.w, Category.assoc, Over.w, Over.w])
  have invEq : γ[G,D] ≫ qb = snd G D ≫ qb := Over.OverMorphism.ext K.w.symm
  have hrel : IsIso (GroupTorsorGeometry.relation G γ[G,D] qb invEq) := by
    have hr : GroupTorsorGeometry.relation G γ[G,D] qb invEq = K.isoPullback.hom := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans K.isoPullback_hom_fst.symm
      · exact (pullback.lift_snd ..).trans K.isoPullback_hom_snd.symm
    rw [hr]
    exact K.isoPullback.isIso_hom
  let torsor : GroupTorsorGeometry.Torsor G B.scheme :=
    { total := D, projection := qb, action := a, invariant := invEq, flat := hfl,
      presentation := hfp, surjective := hsur, relation_isIso := hrel }
  let Q : FreeQuotient (k := k) (H := H) :=
    { base := B, total := powerTotal P U (n := n) X, torsor := torsor, totalIso := Iso.refl _ }
  refine { quotient := Q, sourceIso := Iso.refl _, baseMap := Over.homMk b (by rfl),
           baseEquation := ?_, actionX := ?_, actionU := ?_ }
  · apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (𝟙 _ ≫ q) ≫ b =
      (totalU P U (n := n) X).left ≫ U.totalIso.hom.left ≫ U.torsor.projection.left
    simp only [Category.id_comp]
    exact E.w.trans (Category.assoc _ _ _)
  · intro T h z j
    let pr : D ⟶ X.scheme := sourceCoordinate P U (n := n) X j
    change (lift (componentPoint T h) ((z ≫ 𝟙 D) ≫ 𝟙 D) ≫ γ[G,D] ≫ 𝟙 D) ≫ 𝟙 D ≫ pr = _
    simp only [Category.comp_id, Category.id_comp]
    exact coordinateLaw P U r X T h z j
  · intro T h z
    let pr : D ⟶ U.total.scheme := totalU P U (n := n) X
    change (lift (componentPoint T h) ((z ≫ 𝟙 D) ≫ 𝟙 D) ≫ γ[G,D] ≫ 𝟙 D) ≫ 𝟙 D ≫ pr = _
    simp only [Category.comp_id, Category.id_comp]
    exact torsorLaw P U r X T h z

end WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted
