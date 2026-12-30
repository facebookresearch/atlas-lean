/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFReindexBases

/-!
# Reindexing laws on inverse-image lines

Use a frame on the last chart of a composable pair. Both paths evaluate to that frame,
including the change of label given by functoriality of the monoid sheaf.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V W R : T.Etale}
  {b : Label ((monoidPullback f).obj A) V} {c : Label ((monoidPullback f).obj A) W}
  {d : Label ((monoidPullback f).obj A) R}

open TestSection CoherentCurveLinearSeries LineBundleTaskContracts

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Given a basis for the restriction of `b` along
`i`, reindexing the vector of the lifted basis factored through `i.left` recovers the original
test vector. -/
theorem Basis.map_reindex (i : W ⟶ V) (b : Label ((monoidPullback f).obj A) V)
    {p : Y ⟶ W.left} (s : D.Basis f (((monoidPullback f).obj A).obj.map i.op b) p)
    {q : Y ⟶ V.left} (e : p ≫ i.left = q) :
    TestSection.map p (D.inverseReindex f i b).hom
      (factor i.left p e (s.up i rfl e).vec) = s.vec := by
  simpa only [eqToHom_refl, Category.comp_id] using s.reindex_apply i (b := b) rfl e

omit [HasInverseImage f] in
/-- For `p ≫ i = q`, evaluating the pullback of a section morphism at `p` gives the evaluation
of the original section at `q` factored through `i`. -/
theorem eval_pullbackSection {L : X.Modules} (φ : LineBundleTaskContracts.Section L)
    (i : T ⟶ X) (p : Y ⟶ T) {q : Y ⟶ X} (e : p ≫ i = q) :
    eval p le_rfl (value (pullbackSection i φ)) =
      factor i p e (eval q le_rfl (value φ)) := by
  have h := factor_res p e (eval i (U := ⊤) le_rfl (value φ))
  rw [res_eval] at h
  rw [value_pullbackSection]
  exact h.symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Reindexing an inverse-image line along a chart
arrow carries the pulled-back distinguished section to the distinguished section of the
restricted label. -/
theorem inverse_reindex_section (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (i : W ⟶ V) (b : Label ((monoidPullback f).obj A) V) :
    pullbackSection i.left (D.inverseSection f b) ≫ (D.inverseReindex f i b).hom =
      D.inverseSection f (((monoidPullback f).obj A).obj.map i.op b) := by
  apply value_injective
  rw [value_comp]
  apply TestSection.ext (D.isLine_inverseLine f _)
  intro Y p _ y
  obtain ⟨Z, a, ha, hy, x, hx⟩ :=
    D.local_presentation f (((monoidPullback f).obj A).obj.map i.op b) p y
  let s : D.Basis f (((monoidPullback f).obj A).obj.map i.op b) (a ≫ p) := ⟨x, hx⟩
  refine ⟨Z, a, ha, hy, ?_⟩
  rw [← map_eval, eval_pullbackSection _ i.left _ rfl, (s.up i (b := b) rfl rfl).eval_section,
    s.eval_section, factor_smul, TestSection.map_smul, s.map_reindex i b rfl, Basis.up_weight]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Reindexing an inverse-image line along the
identity chart map agrees with the identity pullback comparison after transporting the
restricted label back to itself. -/
theorem inverse_identity (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (V : T.Etale) (b : Label ((monoidPullback f).obj A) V) :
    (D.inverseReindex f (𝟙 V) b).hom ≫ eqToHom (congrArg (D.inverseLine f (V := V))
      (ConcreteCategory.congr_hom (((monoidPullback f).obj A).obj.map_id (op V)) b)) =
        (pullbackId V.left).hom.app (D.inverseLine f b) := by
  let h := ConcreteCategory.congr_hom (((monoidPullback f).obj A).obj.map_id (op V)) b
  refine (D.reindexMatch f (𝟙 V) (b := b) h).hom_ext ?_ (D.isLine_inverseLine f b)
  rintro Y p _ _ ⟨s, rfl, rfl⟩
  have he := s.reindex_apply (𝟙 V) (b := b) h (Category.comp_id p)
  rw [s.up_id] at he
  have hk : (s.up (𝟙 V) (b := b) h rfl).vec = s.vec := by
    exact congrArg Basis.vec s.up_id
  rw [hk]
  exact he.trans (factor_id p s.vec).symm

omit [HasInverseImage f] in
/-- If `(a ≫ j) ≫ i = q`, factoring a test section through `j ≫ i` and applying the inverse
pullback comparison agrees with factoring first through `i` and then through `j`. -/
theorem factor_comp {L : X.Modules} (i : T ⟶ X) (j : Y ⟶ T) (a : Z ⟶ Y)
    {q : Z ⟶ X} (e : (a ≫ j) ≫ i = q) (s : TestSection L q) :
    TestSection.map a ((pullbackComp j i).inv.app L)
        (factor (j ≫ i) a ((Category.assoc a j i).symm.trans e) s) =
      factor j a rfl (factor i (a ≫ j) e s) := by
  apply map_injective a ((pullbackComp j i).hom.app L)
  rw [← TestSection.map_comp, Iso.inv_hom_id_app, TestSection.map_id]
  exact (map_compare j rfl a ((Category.assoc a j i).symm.trans e) s).symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Reindexing an inverse-image line along a
composite of chart arrows agrees with the two successive reindexings via the pullback
composition comparison and the equality of the restricted labels. -/
theorem inverse_composition (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (i : W ⟶ V) (j : R ⟶ W) (b : Label ((monoidPullback f).obj A) V) :
    (D.inverseReindex f (j ≫ i) b).hom =
    (pullbackComp j.left i.left).inv.app (D.inverseLine f b) ≫
      (pullback j.left).map (D.inverseReindex f i b).hom ≫
      (D.inverseReindex f j (((monoidPullback f).obj A).obj.map i.op b)).hom ≫
      eqToHom (congrArg (D.inverseLine f (V := R))
        (mapComposition ((monoidPullback f).obj A) i j b).symm) := by
  let B := (monoidPullback f).obj A
  let c := B.obj.map i.op b
  let k := (mapComposition B i j b).symm
  refine (D.reindexMatch f (j ≫ i) (b := b) rfl).hom_ext ?_ (D.isLine_inverseLine f _)
  rintro Y p _ _ ⟨s, rfl, rfl⟩
  have h := Basis.up_comp (b := b) (c := c) s i j rfl k rfl (Category.assoc p j.left i.left)
  rw [s.map_reindex (j ≫ i) b rfl, TestSection.map_comp, TestSection.map_comp,
    ← h]
  let t := s.up j (b := c) k rfl
  let x := (t.up i (b := b) rfl (Category.assoc p j.left i.left)).vec
  have he : TestSection.map p ((pullbackComp j.left i.left).inv.app (D.inverseLine f b))
      (factor (j ≫ i).left p rfl x) =
      factor j.left p rfl (factor i.left (p ≫ j.left) (Category.assoc p j.left i.left) x) :=
    factor_comp i.left j.left p (Category.assoc p j.left i.left) x
  rw [he, map_factor]
  dsimp only [x]
  rw [Basis.map_reindex]
  exact (s.reindex_apply j (b := c) k rfl).symm

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
