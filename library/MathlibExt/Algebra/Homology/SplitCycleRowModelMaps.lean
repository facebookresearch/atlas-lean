/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Chain maps and zero-differential model readouts

A chain map is read through the source homology section and target projection. Projection,
section and reconstruction squares commute up to homotopy. The model readout is additive and
preserves composition; two chain maps have equal readouts exactly when they are homotopic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {K L M : HomologicalComplex C c} {eK eL eM : ι ≃ ι}
  (R : SplitCycleRows K eK) (S : SplitCycleRows L eL) (T : SplitCycleRows M eM)

/-- The model of a chain map is the source homology section, the map and the target homology
projection.

Source: derived here. -/
def modelMap (f : K ⟶ L) :
    ((zeroDifferentialFunctor c).obj R.H) ⟶ ((zeroDifferentialFunctor c).obj S.H) :=
  (R.homologySection ≫ f) ≫ S.homologyProjection

/-- The degree component of a model map is the section-inclusion, chain-map and retraction-quotient
composite.

Source: derived here. -/
lemma modelMap_f (f : K ⟶ L) (i : ι) :
    (R.modelMap S f).f i =
      (R.splitting₁ i).s ≫ R.z i ≫ f.f i ≫ (S.splitting₂ i).r ≫ S.p i := by
  change (((R.splitting₁ i).s ≫ R.z i) ≫ f.f i) ≫
    ((S.splitting₂ i).r ≫ S.p i) = _
  simp only [Category.assoc]

/-- Fixed composition with the homology section and projection defines the additive model-map
homomorphism.

Source: derived here. -/
def modelMapAddHom : (K ⟶ L) →+
    (((zeroDifferentialFunctor c).obj R.H) ⟶ ((zeroDifferentialFunctor c).obj S.H)) :=
  (Preadditive.rightComp (((zeroDifferentialFunctor c).obj R.H)) S.homologyProjection).comp
    (Preadditive.leftComp L R.homologySection)

/-- The additive model-map homomorphism evaluates to the model map.

Source: derived here. -/
lemma modelMapAddHom_apply (f : K ⟶ L) : R.modelMapAddHom S f = R.modelMap S f := rfl

/-- The zero chain map has zero model map.

Source: derived here. -/
lemma modelMap_zero : R.modelMap S 0 = 0 :=
  (R.modelMapAddHom S).map_zero

/-- The model map of a sum is the sum of the model maps.

Source: derived here. -/
lemma modelMap_add (f g : K ⟶ L) :
    R.modelMap S (f + g) = R.modelMap S f + R.modelMap S g :=
  (R.modelMapAddHom S).map_add f g

/-- The model map of a negative is the negative of the model map.

Source: derived here. -/
lemma modelMap_neg (f : K ⟶ L) : R.modelMap S (-f) = -R.modelMap S f :=
  (R.modelMapAddHom S).map_neg f

/-- The model map of a difference is the difference of the model maps.

Source: derived here. -/
lemma modelMap_sub (f g : K ⟶ L) :
    R.modelMap S (f - g) = R.modelMap S f - R.modelMap S g :=
  (R.modelMapAddHom S).map_sub f g

/-- The source homology projection, a model map and the target homology section realize a chain map.

Source: derived here. -/
def realizeModelMap
    (a : ((zeroDifferentialFunctor c).obj R.H) ⟶ ((zeroDifferentialFunctor c).obj S.H)) :
    K ⟶ L := (R.homologyProjection ≫ a) ≫ S.homologySection

/-- Fixed composition with the homology projection and section defines the additive realization
homomorphism.

Source: derived here. -/
def realizeModelMapAddHom :
    (((zeroDifferentialFunctor c).obj R.H) ⟶ ((zeroDifferentialFunctor c).obj S.H)) →+ (K ⟶ L) :=
  (Preadditive.rightComp K S.homologySection).comp
    (Preadditive.leftComp (((zeroDifferentialFunctor c).obj S.H)) R.homologyProjection)

/-- The additive realization homomorphism evaluates to the realization map.

Source: derived here. -/
lemma realizeModelMapAddHom_apply
    (a : ((zeroDifferentialFunctor c).obj R.H) ⟶ ((zeroDifferentialFunctor c).obj S.H)) :
    R.realizeModelMapAddHom S a = R.realizeModelMap S a := rfl

/-- The model readout of a realized model map is the same model map.

Source: derived here. -/
lemma modelMap_realizeModelMap
    (a : ((zeroDifferentialFunctor c).obj R.H) ⟶ ((zeroDifferentialFunctor c).obj S.H)) :
    R.modelMap S (R.realizeModelMap S a) = a := by
  change (R.homologySection ≫ ((R.homologyProjection ≫ a) ≫ S.homologySection)) ≫
    S.homologyProjection = a
  calc
    _ = (R.homologySection ≫ R.homologyProjection) ≫ a ≫
        (S.homologySection ≫ S.homologyProjection) := by simp only [Category.assoc]
    _ = a := by rw [R.homologySection_comp_projection,
      S.homologySection_comp_projection, Category.id_comp, Category.comp_id]

/-- Realization is injective on model maps.

Source: derived here. -/
lemma realizeModelMap_injective : Function.Injective (R.realizeModelMap S) := by
  intro a b h
  have hh := congrArg (R.modelMap S) h
  simpa only [modelMap_realizeModelMap] using hh

/-- Realizing the identity model map gives the homology projector.

Source: derived here. -/
lemma realizeModelMap_id :
    R.realizeModelMap R (𝟙 (((zeroDifferentialFunctor c).obj R.H))) =
      R.homologyProjection ≫ R.homologySection := by
  rw [realizeModelMap, Category.comp_id]

/-- Realization preserves composition of model maps.

Source: derived here. -/
lemma realizeModelMap_comp
    (a : ((zeroDifferentialFunctor c).obj R.H) ⟶ ((zeroDifferentialFunctor c).obj S.H))
    (b : ((zeroDifferentialFunctor c).obj S.H) ⟶ ((zeroDifferentialFunctor c).obj T.H)) :
    R.realizeModelMap T (a ≫ b) = R.realizeModelMap S a ≫ S.realizeModelMap T b := by
  change (R.homologyProjection ≫ (a ≫ b)) ≫ T.homologySection =
    ((R.homologyProjection ≫ a) ≫ S.homologySection) ≫
      ((S.homologyProjection ≫ b) ≫ T.homologySection)
  calc
    _ = R.homologyProjection ≫ a ≫ 𝟙 (((zeroDifferentialFunctor c).obj S.H)) ≫ b ≫
        T.homologySection := by simp only [Category.assoc, Category.id_comp]
    _ = R.homologyProjection ≫ a ≫ (S.homologySection ≫ S.homologyProjection) ≫ b ≫
        T.homologySection := by rw [S.homologySection_comp_projection]
    _ = _ := by simp only [Category.assoc]

private lemma zeroModelHomotopy_eq {A B : ι → C}
    {f g : ((zeroDifferentialFunctor c).obj A) ⟶ ((zeroDifferentialFunctor c).obj B)}
    (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  let gi : A i ⟶ B i := g.f i
  change (show A i ⟶ B i from f.f i) = gi
  have hi := h.comm i
  change (show A i ⟶ B i from f.f i) =
    (show A i ⟶ B i from
      (0 : A i ⟶ A (c.next i)) ≫ h.hom (c.next i) i) +
    (show A i ⟶ B i from
      h.hom i (c.prev i) ≫ (0 : B (c.prev i) ⟶ B i)) +
    gi at hi
  have hleft : (show A i ⟶ B i from
      (0 : A i ⟶ A (c.next i)) ≫ h.hom (c.next i) i) =
      (0 : A i ⟶ B i) := CategoryTheory.Limits.zero_comp (f := h.hom (c.next i) i)
  have hright : (show A i ⟶ B i from
      h.hom i (c.prev i) ≫ (0 : B (c.prev i) ⟶ B i)) =
      (0 : A i ⟶ B i) := CategoryTheory.Limits.comp_zero (f := h.hom i (c.prev i))
  exact hi.trans <| calc
    _ = ((0 : A i ⟶ B i) + 0) + gi :=
      congrArg (fun k : A i ⟶ B i => k + gi) (congrArg₂ (· + ·) hleft hright)
    _ = (0 : A i ⟶ B i) + gi := congrArg (fun k : A i ⟶ B i => k + gi) (zero_add 0)
    _ = gi := zero_add (gi)

/-- Composing a homotopy with the homology section and projection gives a homotopy of model maps.

Source: derived here. -/
def modelMapHomotopy {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (R.modelMap S f) (R.modelMap S g) :=
  (h.compLeft R.homologySection).compRight S.homologyProjection

/-- Homotopic chain maps have equal zero-differential model maps.

Source: derived here. -/
lemma modelMap_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) :
    R.modelMap S f = R.modelMap S g :=
  zeroModelHomotopy_eq (R.modelMapHomotopy S h)

/-- The identity chain map has identity model map.

Source: derived here. -/
lemma modelMap_id : R.modelMap R (𝟙 K) = 𝟙 (((zeroDifferentialFunctor c).obj R.H)) := by
  rw [modelMap, Category.comp_id, R.homologySection_comp_projection]

/-- The intermediate homology-projector homotopy relates the model of a composite to the composite
model maps.

Source: derived here. -/
def modelMapCompHomotopy (f : K ⟶ L) (g : L ⟶ M) :
    Homotopy (R.modelMap T (f ≫ g)) (R.modelMap S f ≫ S.modelMap T g) := by
  let h := (S.homotopyIdProjectionSection.compLeft (R.homologySection ≫ f)).compRight
    (g ≫ T.homologyProjection)
  exact (Homotopy.ofEq (by
    simp only [modelMap, Category.assoc, Category.comp_id, Category.id_comp])).trans
      (h.trans (Homotopy.ofEq (by simp only [modelMap, Category.assoc])))

/-- Model maps preserve composition.

Source: derived here. -/
lemma modelMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    R.modelMap T (f ≫ g) = R.modelMap S f ≫ S.modelMap T g :=
  zeroModelHomotopy_eq (R.modelMapCompHomotopy S T f g)

/-- The homology-projection square of a chain map commutes up to homotopy.

Source: derived here. -/
def projectionModelMapHomotopy (f : K ⟶ L) :
    Homotopy (f ≫ S.homologyProjection) (R.homologyProjection ≫ R.modelMap S f) := by
  let h := R.homotopyIdProjectionSection.compRight (f ≫ S.homologyProjection)
  exact (Homotopy.ofEq (by simp only [Category.id_comp])).trans
    (h.trans (Homotopy.ofEq (by simp only [modelMap, Category.assoc])))

/-- The homology-section square of a chain map commutes up to homotopy.

Source: derived here. -/
def sectionModelMapHomotopy (f : K ⟶ L) :
    Homotopy (R.modelMap S f ≫ S.homologySection) (R.homologySection ≫ f) := by
  let h := S.homotopyEquiv.homotopyHomInvId.compLeft (R.homologySection ≫ f)
  exact (Homotopy.ofEq (by simp only [modelMap, homotopyEquiv, Category.assoc])).trans
    (h.trans (Homotopy.ofEq (by simp only [Category.comp_id])))

/-- Realizing the model readout of a chain map is homotopic to that chain map.

Source: derived here. -/
def reconstructModelMapHomotopy (f : K ⟶ L) :
    Homotopy f (R.homologyProjection ≫ R.modelMap S f ≫ S.homologySection) := by
  let h₁ := R.homotopyIdProjectionSection.compRight f
  let h₂ := S.homotopyIdProjectionSection.compLeft
    ((R.homologyProjection ≫ R.homologySection) ≫ f)
  exact (Homotopy.ofEq (by simp only [Category.id_comp])).trans
    (h₁.trans ((Homotopy.ofEq (by simp only [Category.comp_id])).trans
      (h₂.trans (Homotopy.ofEq (by simp only [modelMap, Category.assoc])))))

/-- Equality of model maps gives a homotopy between the chain maps.

Source: derived here. -/
def homotopyOfModelMapEq {f g : K ⟶ L}
    (h : R.modelMap S f = R.modelMap S g) : Homotopy f g :=
  (R.reconstructModelMapHomotopy S f).trans
    ((Homotopy.ofEq (congrArg (fun a =>
      R.homologyProjection ≫ a ≫ S.homologySection) h)).trans
      (R.reconstructModelMapHomotopy S g).symm)

/-- Two chain maps have equal model maps exactly when they are homotopic.

Source: derived here. -/
lemma modelMap_eq_iff_nonempty_homotopy (f g : K ⟶ L) :
    R.modelMap S f = R.modelMap S g ↔ Nonempty (Homotopy f g) :=
  ⟨fun h => ⟨R.homotopyOfModelMapEq S h⟩,
    fun ⟨h⟩ => R.modelMap_eq_of_homotopy S h⟩

/-- A chain map has zero model map exactly when it is null-homotopic.

Source: derived here. -/
lemma modelMap_eq_zero_iff_nonempty_homotopy_zero (f : K ⟶ L) :
    R.modelMap S f = 0 ↔ Nonempty (Homotopy f 0) := by
  rw [← R.modelMap_zero S]
  exact R.modelMap_eq_iff_nonempty_homotopy S f 0

end HomologicalComplex.SplitCycleRows
