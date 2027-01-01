/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenRealizationFibration

/-!
# Localization for the S-construction of an abelian category

Let `F : C ⥤ D` be an exact functor between abelian categories which sends the objects of a property
`P` to objects of a property `Q` and satisfies `MathlibExt.ArtinRees.IsArtinReesLocalization P Q F`,
and suppose that `Q` holds for the zero object. Then the realization of the S-construction of the
objects of `P` killed by `F` is homotopy equivalent to the homotopy fibre, over the base point, of
the map induced by `F` between the realizations of the S-constructions of `P` and `Q`, compatibly up
to homotopy with the projection of the homotopy fibre.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open MathlibExt.ArtinRees
open scoped ZeroObject Simplicial
open SSet (RealizationEquiv IsRealizationFibration IsStrongRetract)

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ x, P x → Q (F.obj x)) (hQ : Q (0 : D)) (h : IsArtinReesLocalization P Q F)

/-- The map of S-constructions induced by `F` factors, up to a strong deformation retract, through a
realization fibration whose fibre over the zero flag agrees, after realization and up to homotopy,
with the S-construction of the killed objects. The fibre is not literally this S-construction: it
has an additional cofree factor. -/
private theorem exists_realizationFibration :
    ∃ (X : SSet.{max u v}) (a : diagonal P ⟶ X) (p : X ⟶ diagonal Q)
      (c : diagonal (killed P F) ⟶
        pullback p (SSet.yonedaEquiv.symm (nerveEquiv.symm (Core.mk (zeroFlag Q hQ 0))))),
      a ≫ p = mapDiagonal P Q F hF ∧ IsStrongRetract (SSet.toTop.map a) ∧ IsRealizationFibration p ∧
      RealizationEquiv c ∧
      (SSet.toTop.map (c ≫ pullback.fst _ _)).hom.Homotopic
        (SSet.toTop.map (mapDiagonal (killed P F) P (𝟭 C) (killed_le h.zero) ≫ a)).hom := by
  let E := chainLifts P Q F hF
  let M := diagonal P
  -- The total space.
  let a₀ : diagonal P ⟶ E := chainToLift h.iso F hF
  let a : diagonal P ⟶ E ⊗ SSet.cofree M := lift a₀ (SSet.toCofree M)
  let p₀ : E ⟶ diagonal Q := chainLiftsChain P Q F hF
  let π : E ⟶ flagObjects P := chainLiftsFlag P Q F hF
  have hπ : RealizationEquiv π := realizationEquiv_chainLiftsFlag P Q F hF
  have hfst : RealizationEquiv (fst E (SSet.cofree M)) := SSet.realizationEquiv_fst_cofree E M
  have ha₀ : RealizationEquiv a₀ := hπ.of_comp_right (realizationEquiv_rowMap h.iso)
  have ha : RealizationEquiv a := hfst.of_comp_right (by rw [lift_fst]; exact ha₀)
  have : Mono a := by
    have : Mono (a ≫ snd E (SSet.cofree M)) := by rw [lift_snd]; infer_instance
    exact mono_of_mono a (snd E (SSet.cofree M))
  -- The fibre over the zero flag.
  let S : (diagonal Q) _⦋0⦌ := nerveEquiv.symm (Core.mk (zeroFlag Q hQ 0))
  let incl := mapDiagonal (killed P F) P (𝟭 C) (killed_le h.zero)
  let z : diagonal (killed P F) ⟶ flagParts P F (Functor.obj S 0).of :=
    rowMap (killed_iso h.iso) ≫ vertexInc (Functor.obj S 0).of h.zero 0
  have hz : RealizationEquiv z :=
    (realizationEquiv_rowMap (killed_iso h.iso)).comp (realizationEquiv_vertexInc hF h _ 0)
  have sq := isPullback_partsToLifts (P := P) (F := F) hF S
  let c : diagonal (killed P F) ⟶
      pullback (fst E (SSet.cofree M) ≫ p₀) (SSet.yonedaEquiv.symm S) :=
    pullback.lift (lift (z ≫ partsToLifts hF S) (incl ≫ SSet.toCofree M))
      (z ≫ flagPartsProj P F (Functor.obj S 0).of) (by
        rw [lift_fst_assoc, Category.assoc z, Category.assoc z, sq.w])
  refine ⟨E ⊗ SSet.cofree M, a, fst E (SSet.cofree M) ≫ p₀, c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lift_fst_assoc]
    exact chainToLift_chain h.iso F hF
  · exact SSet.isStrongRetract_of_llp ha.llp
  · exact (isRealizationFibration_chainLiftsChain hF h).fst_comp M
  · refine (SSet.realizationEquiv_partsFst p₀ M _).of_comp_right ?_
    have e : c ≫ pullback.map (fst E (SSet.cofree M) ≫ p₀) (SSet.yonedaEquiv.symm S) p₀
        (SSet.yonedaEquiv.symm S) (fst _ _) (𝟙 _) (𝟙 _) (by simp) (by simp) =
          z ≫ sq.isoPullback.hom := by
      apply pullback.hom_ext <;> simp [c, p₀]
    rw [e]
    exact hz.comp (.of_isIso _)
  · refine (hfst.comp hπ).homotopic_of_comp_eq ?_
    have h1 : a ≫ fst _ _ = a₀ := lift_fst _ _
    rw [Category.assoc, pullback.lift_fst_assoc, lift_fst_assoc, Category.assoc,
      Category.assoc _ a, ← Category.assoc a, h1]
    rfl

/-- **Localization for the S-construction.** Let `F : C ⥤ D` be an exact functor between abelian
categories which sends the objects of `P` to objects of `Q` and satisfies
`IsArtinReesLocalization P Q F`, and suppose that `Q` holds for the zero object. Then the
realization of the S-construction of the objects of `P` killed by `F` is homotopy equivalent to the
homotopy fibre, over the base point, of the map induced by `F` from the realization for `P` to that
for `Q`, by a homotopy equivalence whose composite with the projection of the homotopy fibre is
homotopic to the map induced by the inclusion of the killed objects into `P`. -/
theorem exists_homotopyEquiv_pathFiber :
    ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (diagonal (killed P F)))
        (SSet.pathFiber (SSet.toTop.map (mapDiagonal P Q F hF)) (basePoint Q hQ)),
      ((SSet.pathFiberFst (SSet.toTop.map (mapDiagonal P Q F hF)) (basePoint Q hQ)).comp
        e.toFun).Homotopic
          (SSet.toTop.map (mapDiagonal (killed P F) P (𝟭 C) (killed_le h.zero))).hom := by
  obtain ⟨X, a, p, c, hap, ha, hp, ⟨ec, hec⟩, hc⟩ := exists_realizationFibration P Q F hF hQ h
  obtain ⟨ea, hea⟩ := SSet.exists_homotopyEquiv_of_isStrongRetract ha
  obtain ⟨eB, hB⟩ := SSet.fiberComparison p hp (nerveEquiv.symm (Core.mk (zeroFlag Q hQ 0)))
  obtain ⟨E, hE⟩ := SSet.exists_homotopyEquiv_homotopyFiber_comp (SSet.toTop.map a)
    (SSet.toTop.map p) (basePoint Q hQ) ha
  obtain ⟨e, he⟩ := SSet.exists_homotopyEquiv_of_comparison
    (SSet.toTop.map (mapDiagonal (killed P F) P (𝟭 C) (killed_le h.zero))).hom ea ec eB E
    (SSet.pathFiberFst (SSet.toTop.map a ≫ SSet.toTop.map p) (basePoint Q hQ))
    (SSet.pathFiberFst (SSet.toTop.map p) (basePoint Q hQ)) _
    (by ext x; exact (DFunLike.congr_fun hea _).trans (hE x).symm) hB
    (by rw [hec, hea]; rw [Functor.map_comp, Functor.map_comp] at hc; exact hc)
  rw [← hap, Functor.map_comp]
  exact ⟨e, he⟩

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
