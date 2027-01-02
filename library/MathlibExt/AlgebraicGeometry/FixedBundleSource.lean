/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VirtualLocalizationModels

/-!
# The fixed bundles of an equivariant obstruction theory

`actual_fixed_bundle_source` proves local freeness of the two weight-zero sums used
by `fixedModel`. Each rank is the sum of the ranks at the trivial characters.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AlgebraicBundleGeometry CurveVectorBundles CoherentCurveLinearSeries
open IntegralChowChernModels AlgebraicWeightBundleModels TorusFixedSchemeModels
open DerivedTwoTermObstructionModels FixedDerivedObstructionMaps
open EquivariantPerfectObstructionTheoryModels EquivariantVirtualClassModels

namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

variable {I : Type} [Fintype I]

-- Index the copies of the structure sheaf by a summand and a coordinate in that summand.
private noncomputable def sumTrivialBundle (X : Scheme.{0}) (d : I → ℕ) :
    (∐ fun i ↦ trivialBundle X (d i)) ≅ trivialBundle X (∑ i, d i) := by
  let f := fun _ : (Σ i, Fin (d i)) ↦ structureModule X
  let e : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  refine Iso.trans ?_ (Sigma.reindex e (fun _ ↦ structureModule X))
  change _ ≅ ∐ f
  unfold trivialBundle
  refine ⟨Sigma.desc (fun i ↦ Sigma.desc (fun j ↦ Sigma.ι f ⟨i, j⟩)),
    Sigma.desc (fun p ↦ Sigma.ι (fun _ : Fin (d p.1) ↦ structureModule X) p.2 ≫
      Sigma.ι (fun i ↦ trivialBundle X (d i)) p.1), ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro j
    simp [trivialBundle]
  · apply Sigma.hom_ext
    rintro ⟨i, j⟩
    simp only [colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app,
      Category.comp_id]
    erw [Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]

private theorem isBundle_biproduct {X : Scheme.{0}} (E : I → X.Modules) (d : I → ℕ)
    (h : ∀ i, IsBundle (E i) (d i)) : IsBundle (⨁ E) (∑ i, d i) := by
  classical
  intro x
  choose U hx e using fun i ↦ h i x
  let V := ⨅ i, U i
  refine ⟨V, ?_, ⟨?_⟩⟩
  · change x ∈ ((⨅ i, U i : X.Opens) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hx
  let G := Scheme.Modules.pullback V.ι
  refine G.mapIso (biproduct.isoCoproduct E) ≪≫ PreservesCoproduct.iso G E ≪≫
    Sigma.mapIso (fun i ↦ ?_) ≪≫ sumTrivialBundle V d
  -- Restrict each chosen trivialization to the same open, including for rank zero.
  let a := X.homOfLE (show V ≤ U i from iInf_le U i)
  let P := Scheme.Modules.pullback a
  refine (Scheme.Modules.pullbackCongr (X.homOfLE_ι (iInf_le U i)).symm).app (E i) ≪≫
    (Scheme.Modules.pullbackComp a (U i).ι).symm.app (E i) ≪≫ P.mapIso (e i).some ≪≫
    PreservesCoproduct.iso P (fun _ : Fin (d i) ↦ structureModule (U i)) ≪≫
    Sigma.mapIso (fun _ ↦ pullbackUnit _ _ a)

private theorem isBundle_fixed {X F : Over base} [ModObj Gm X] {i : F ⟶ X}
    {hi : FixedPoint Gm X i} {L : X.left.Modules} {A : LinearizedLineBundles.Linearization Gm X L}
    (D : WeightDecomposition A i hi) : IsBundle D.fixed (fixedRank i hi D) := by
  classical
  let _ := Fintype.ofFinite {j : Fin D.count // IsTrivialCharacter (D.character j)}
  unfold fixedRank
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ j, j ∈ Finset.univ.filter
    (fun k ↦ IsTrivialCharacter (D.character k)) ↔ IsTrivialCharacter (D.character j))]
  exact isBundle_biproduct _ _ (fun j ↦ D.locallyFree j.val)

/-- Fixed bundles and their differential are the computed weight-zero source sums. -/
public theorem actual_fixed_bundle_source (X : Over base) [ModObj Gm X]
    (E : EquivariantPOT X) (F : SchemeData) (i : F.scheme ⟶ X)
    (hi : FixedPoint Gm X i) (W : FixedTerms E.terms i hi) :
    FixedBundleData E.terms i hi W :=
  ⟨isBundle_fixed W.negative, isBundle_fixed W.degreeZero⟩

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
