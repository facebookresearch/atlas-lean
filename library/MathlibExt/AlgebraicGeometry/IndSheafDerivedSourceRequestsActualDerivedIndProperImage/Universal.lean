/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# A criterion for total right derivation

Suppose every unbounded cochain complex in an abelian category admits a monic
quasi-isomorphism into a specified class of complexes. For an additive functor to
an abelian category whose cochain action preserves quasi-isomorphisms in this class,
the universal transformation constructed by comparison descends through localization.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

private lemma descend {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (F R : C ⥤ E) (η : F ⟶ R) (hR : W.IsInvertedBy R)
    (uni : ∀ (G : D ⥤ E) (α : F ⟶ L ⋙ G), ∃! u : R ⟶ L ⋙ G, η ≫ u = α) :
    F.HasRightDerivedFunctor W := by
  let H := Localization.lift R hR L
  let e : L ⋙ H ≅ R := Localization.fac R hR L
  let μ : F ⟶ L ⋙ H := η ≫ e.inv
  let P := (Functor.whiskeringLeft C D E).obj L
  let hP : P.FullyFaithful := Localization.fullyFaithfulWhiskeringLeft L W E
  have homs (G : D ⥤ E) (α : F ⟶ L ⋙ G) : ∃! v : H ⟶ G, μ ≫ P.map v = α := by
    obtain ⟨u, hu, uniq⟩ := uni G α
    refine ⟨hP.preimage (e.hom ≫ u), ?_, ?_⟩
    · change μ ≫ P.map (hP.preimage (e.hom ≫ u)) = α
      rw [hP.map_preimage]
      simp [μ, hu]
    · intro v hv
      apply hP.map_injective
      rw [hP.map_preimage]
      have h := uniq (e.inv ≫ P.map v) (by simpa only [μ, Category.assoc] using hv)
      rw [← h, e.hom_inv_id_assoc]
  rw [Functor.hasRightDerivedFunctor_iff F L W]
  have : H.IsLeftKanExtension μ := by
    let inc (A : StructuredArrow F P) : Functor.LeftExtension.mk H μ ⟶ A :=
      StructuredArrow.homMk (f := Functor.LeftExtension.mk H μ) (f' := A)
        (homs A.right A.hom).choose (homs A.right A.hom).choose_spec.1
    refine ⟨⟨IsInitial.ofUniqueHom inc ?_⟩⟩
    intro A f
    apply StructuredArrow.hom_ext
    exact (homs A.right A.hom).choose_spec.2 f.right (StructuredArrow.w f)
  exact Functor.HasLeftKanExtension.mk H μ

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

attribute [local instance] HasDerivedCategory.standard

/-- Let `F` be additive between abelian categories. Suppose each unbounded cochain
complex admits a monic quasi-isomorphism into a complex satisfying `P` and the
cochain action of `F` preserves quasi-isomorphisms between complexes satisfying `P`.
Then that action followed by localization has a total right derived functor. -/
public theorem has_right_derived (F : C ⥤ D) [F.Additive]
    (P : CochainComplex C ℤ → Prop)
    (rep : ∀ X : CochainComplex C ℤ, ∃ I, P I ∧ ∃ i : X ⟶ I, Mono i ∧ QuasiIso i)
    (h : ∀ {X Y}, P X → P Y → ∀ f : X ⟶ Y, QuasiIso f →
      QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f)) :
    (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso C (.up ℤ)) := by
  let T := F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
  have invT {X Y} (hX : P X) (hY : P Y) (f : X ⟶ Y) (hf : QuasiIso f) :
      IsIso (T.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso D _).mpr (h hX hY f hf)
  have nullT {X Y} (f : X ⟶ Y) (H : Homotopy f 0) : T.map f = 0 :=
    (DerivedCategory.Q_map_eq_of_homotopy D (F.mapHomotopy H)).trans (T.map_zero _ _)
  obtain ⟨R, η, hR, uni⟩ := exists_comparison P rep T invT nullT
  refine descend DerivedCategory.Q _ T R η hR (fun G => uni _ ?_)
  intro X Y f hf
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso C f).mpr hf
  exact G.map_isIso _

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
