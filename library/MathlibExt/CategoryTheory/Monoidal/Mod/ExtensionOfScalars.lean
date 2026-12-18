/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.ColimitsFree
public import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Balanced extension of scalars for internal left modules

For a monoid map `p : A ⟶ B`, extension of scalars is the coequalizer of the
right `A` action on `B` and the left action on the input module. Both directions
of the Hom correspondence of `Mod.extendScalars p ⊣ Mod.comap p` are constructed
from this parallel pair.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe u v

open CategoryTheory Limits MonoidalCategory
open MathlibExt.SpectraSource
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mod.ExtensionOfScalars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A B : C} [MonObj A] [MonObj B]
variable (p : A ⟶ B) [IsMonHom p]

/-- The right `A`-action on `B` induced by `p`, given by `b • a = b * p(a)`. -/
def rightAction : B ⊗ A ⟶ B := (B ◁ p) ≫ μ[B]

/-- The right scalar action satisfies the monoid unit equation. -/
@[reassoc]
theorem rightAction_one : (B ◁ η[A]) ≫ rightAction p = (ρ_ B).hom := by
  unfold rightAction
  rw [← Category.assoc, ← whiskerLeft_comp, IsMonHom.one_hom, MonObj.mul_one]

/-- The right scalar action is associative, with the inverse tensor associator displayed. -/
@[reassoc]
theorem rightAction_assoc : (B ◁ μ[A]) ≫ rightAction p =
    (α_ B A A).inv ≫ (rightAction p ▷ A) ≫ rightAction p := by
  have hn : (B ◁ (p ⊗ₘ p)) ≫ (α_ B B B).inv =
      (α_ B A A).inv ≫ ((B ◁ p) ⊗ₘ p) := by
    simpa only [id_tensorHom] using associator_inv_naturality (𝟙 B) p p
  calc
    _ = (B ◁ (p ⊗ₘ p)) ≫ (B ◁ μ[B]) ≫ μ[B] := by
      unfold rightAction
      rw [← Category.assoc, ← whiskerLeft_comp, IsMonHom.mul_hom, whiskerLeft_comp]
      simp only [Category.assoc]
    _ = (B ◁ (p ⊗ₘ p)) ≫ (α_ B B B).inv ≫ (μ[B] ▷ B) ≫ μ[B] := by
      rw [MonObj.mul_assoc_flip]
    _ = (α_ B A A).inv ≫ ((B ◁ p) ⊗ₘ p) ≫ (μ[B] ▷ B) ≫ μ[B] := by
      rw [← Category.assoc, ← Category.assoc, hn]
      simp only [Category.assoc]
    _ = (α_ B A A).inv ≫ (rightAction p ▷ A) ≫ rightAction p := by
      simp only [rightAction, comp_whiskerRight, Category.assoc]
      rw [tensorHom_def, Category.assoc, whisker_exchange_assoc]

omit [IsMonHom p] [MonObj A] in
/-- Multiplication by the target monoid `B` commutes with its right scalar action through the
associator. This middle equation does not require `p` to preserve the monoid operations. -/
@[reassoc]
theorem rightAction_middle : (μ[B] ▷ A) ≫ rightAction p =
    (α_ B B A).hom ≫ (B ◁ rightAction p) ≫ μ[B] := by
  unfold rightAction
  rw [← whisker_exchange_assoc, MonObj.mul_assoc]
  rw [associator_naturality_right_assoc]
  simp only [whiskerLeft_comp, Category.assoc]

/-- The monoid `B`, with left multiplication by `B` and the right `A`-action induced by `p`. -/
def scalarBimodule : Bimod ({ X := B } : Mon C) ({ X := A } : Mon C) where
  X := B
  actLeft := μ[B]
  one_actLeft := MonObj.one_mul B
  left_assoc := MonObj.mul_assoc B
  actRight := rightAction p
  actRight_one := rightAction_one p
  right_assoc := rightAction_assoc p
  middle_assoc := rightAction_middle p

section Colimits

variable [HasColimitsOfSize.{0, 0} C]
variable [PreservesColimitsOfSize.{0, 0} (tensorLeft B)]

/-- If `C` has small colimits and `B ⊗ -` preserves them, the category of left `B`-modules
has coequalizers. -/
instance targetCoequalizers : HasCoequalizers (Mod C B) := by
  let _ : HasColimitsOfSize.{0, 0} (Mod C B) := Mod.hasColimits B
  infer_instance

end Colimits

section Coequalizers

variable [HasCoequalizers (Mod C B)]

/-- The free `B`-module map induced by the action `A ⊗ M.X ⟶ M.X`. -/
def leftMap (M : Mod C A) :
    (freeMod B).obj (A ⊗ M.X) ⟶ (freeMod B).obj M.X :=
  (freeMod B).map M.mod.smul

/-- The free `B`-module extension of `p ▷ M.X`, representing the right `A`-action on `B`. -/
def rightMap (M : Mod C A) :
    (freeMod B).obj (A ⊗ M.X) ⟶ (freeMod B).obj M.X :=
  freeModDesc B ((freeMod B).obj M.X) (p ▷ M.X)

omit [HasCoequalizers (Mod C B)] in
omit [IsMonHom p] in
/-- The underlying map of the first balancing arrow tensors the action on `M` with `B`. -/
theorem leftMap_hom (M : Mod C A) : (leftMap (B := B) M).hom = B ◁ M.mod.smul := by
  rfl

omit [HasCoequalizers (Mod C B)] in
omit [IsMonHom p] in
/-- The second balancing map is the right scalar action through the inverse associator. -/
theorem rightMap_hom (M : Mod C A) : (rightMap p M).hom =
    (α_ B A M.X).inv ≫ (rightAction p ▷ M.X) := by
  have h : (rightMap p M).hom =
      (B ◁ (p ▷ M.X)) ≫ ((freeMod B).obj M.X).mod.smul := by
    dsimp only [rightMap]
    exact freeModDesc_hom B ((freeMod B).obj M.X) (p ▷ M.X)
  rw [freeMod_smul] at h
  have hn : (B ◁ (p ▷ M.X)) ≫ (α_ B B M.X).inv =
      (α_ B A M.X).inv ≫ ((B ◁ p) ▷ M.X) :=
    associator_inv_naturality_middle B p M.X
  have he : (B ◁ (p ▷ M.X)) ≫ (α_ B B M.X).inv ≫ (μ[B] ▷ M.X) =
      (α_ B A M.X).inv ≫ (rightAction p ▷ M.X) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f : B ⊗ (A ⊗ M.X) ⟶ (B ⊗ B) ⊗ M.X =>
        f ≫ (μ[B] ▷ M.X)) hn).trans
          (by simp only [rightAction, comp_whiskerRight, Category.assoc]))
  exact h.trans he

/-- The extension of `M` along `p`, constructed as the coequalizer of the two free
`B`-module balancing maps. Only coequalizers in `Mod C B` are required. -/
def object (M : Mod C A) : Mod C B := coequalizer (rightMap p M) (leftMap (B := B) M)

/-- The coequalizer projection from the free `B`-module on `M.X` to its balanced quotient. -/
def π (M : Mod C A) : (freeMod B).obj M.X ⟶ object p M :=
  coequalizer.π (rightMap p M) (leftMap M)

omit [IsMonHom p] in
/-- The coequalizer projection identifies the two balancing arrows. -/
@[reassoc]
theorem balance (M : Mod C A) : leftMap M ≫ π p M = rightMap p M ≫ π p M :=
  (coequalizer.condition _ _).symm

/-- The unit generator `M.X ⟶ (object p M).X`, obtained by inserting the unit of `B`
and then projecting to the balanced quotient. -/
def generator (M : Mod C A) : M.X ⟶ (object p M).X :=
  freeModι B M.X ≫ (π p M).hom

omit [HasCoequalizers (Mod C B)] in
omit [IsMonHom p] in
/-- Restriction of a composite with the second balancing map reads `p ▷ M.X`. -/
theorem homEquiv_rightMap_comp {M : Mod C A} (N : Mod C B)
    (h : (freeMod B).obj M.X ⟶ N) :
    freeModHomEquiv B (A ⊗ M.X) N (rightMap p M ≫ h) =
      (p ▷ M.X) ≫ h.hom := by
  rw [freeModHomEquiv_apply, Mod.comp_hom']
  have hu : freeModι B (A ⊗ M.X) ≫ (rightMap p M).hom = p ▷ M.X :=
    freeModι_desc B ((freeMod B).obj M.X) (p ▷ M.X)
  exact (Category.assoc (freeModι B (A ⊗ M.X)) (rightMap p M).hom h.hom).symm.trans
    (congrArg (fun f : A ⊗ M.X ⟶ B ⊗ M.X => f ≫ h.hom) hu)

omit [HasCoequalizers (Mod C B)] in
/-- Restriction of a composite with the first balancing map precomposes by the action on `M`. -/
theorem homEquiv_leftMap_comp {M : Mod C A} (N : Mod C B)
    (h : (freeMod B).obj M.X ⟶ N) :
    freeModHomEquiv B (A ⊗ M.X) N (leftMap M ≫ h) =
      M.mod.smul ≫ freeModHomEquiv B M.X N h := by
  rw [freeModHomEquiv_apply, freeModHomEquiv_apply, Mod.comp_hom']
  have hu : freeModι B (A ⊗ M.X) ≫ (leftMap (B := B) M).hom =
      M.mod.smul ≫ freeModι B M.X := (freeModι_naturality B M.mod.smul).symm
  exact (Category.assoc (freeModι B (A ⊗ M.X)) (leftMap (B := B) M).hom h.hom).symm.trans
    ((congrArg (fun f : A ⊗ M.X ⟶ B ⊗ M.X => f ≫ h.hom) hu).trans
      (Category.assoc M.mod.smul (freeModι B M.X) h.hom))

/-- A `B`-module map out of the balanced quotient determines an `A`-module map into
the restriction of its target, by restriction to the free generators. -/
def toRestriction {M : Mod C A} {N : Mod C B} (h : object p M ⟶ N) :
    M ⟶ (Mod.comap p).obj N := by
  let k : (freeMod B).obj M.X ⟶ N := π p M ≫ h
  let f : M.X ⟶ N.X := freeModHomEquiv B M.X N k
  refine Mod.Hom.mk' f ?_
  change M.mod.smul ≫ f = (A ◁ f) ≫ (p ▷ N.X) ≫ N.mod.smul
  have hb : leftMap M ≫ k = rightMap p M ≫ k := by
    dsimp only [k]
    rw [← Category.assoc, balance, Category.assoc]
  have he := congrArg (freeModHomEquiv B (A ⊗ M.X) N) hb
  rw [homEquiv_leftMap_comp, homEquiv_rightMap_comp] at he
  have hk : k.hom = (B ◁ f) ≫ N.mod.smul := by
    simpa only [f, freeModHomEquiv_apply, freeModDesc_hom] using
      (congrArg Mod.Hom.hom (freeModDesc_ι B N k)).symm
  rw [hk, ← Category.assoc, ← whisker_exchange, Category.assoc] at he
  exact he

/-- An `A`-module map into the restriction of `N` extends to a free `B`-module map
and descends through the balancing coequalizer to `N`. -/
def fromRestriction {M : Mod C A} {N : Mod C B} (f : M ⟶ (Mod.comap p).obj N) :
    object p M ⟶ N := by
  let f₀ : M.X ⟶ N.X := f.hom
  let e : ((freeMod B).obj M.X ⟶ N) ≃ (M.X ⟶ N.X) :=
    freeModHomEquiv B M.X N
  let k : (freeMod B).obj M.X ⟶ N := e.symm f₀
  have hf : M.mod.smul ≫ f₀ = (A ◁ f₀) ≫ (p ▷ N.X) ≫ N.mod.smul :=
    f.isModHom.smul_hom
  refine coequalizer.desc k ?_
  apply (freeModHomEquiv B (A ⊗ M.X) N).injective
  have hl : freeModHomEquiv B (A ⊗ M.X) N (leftMap M ≫ k) =
      M.mod.smul ≫ f₀ := (homEquiv_leftMap_comp N k).trans
    (congrArg (fun g : M.X ⟶ N.X => M.mod.smul ≫ g) (e.apply_symm_apply f₀))
  have hk : k.hom = (B ◁ f₀) ≫ N.mod.smul := by
    dsimp only [k, e]
    rw [freeModHomEquiv_symm_apply, freeModDesc_hom]
  have ht : (p ▷ M.X) ≫ k.hom = (A ◁ f₀) ≫ (p ▷ N.X) ≫ N.mod.smul :=
    (congrArg (fun g : B ⊗ M.X ⟶ N.X => (p ▷ M.X) ≫ g) hk).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun g : A ⊗ M.X ⟶ B ⊗ N.X => g ≫ N.mod.smul)
          ((whisker_exchange p f₀).symm)).trans (Category.assoc _ _ _)))
  have hr : freeModHomEquiv B (A ⊗ M.X) N (rightMap p M ≫ k) =
      (A ◁ f₀) ≫ (p ▷ N.X) ≫ N.mod.smul := (homEquiv_rightMap_comp p N k).trans ht
  exact hr.trans (hf.symm.trans hl.symm)

/-- The balanced descent of a restricted map is its canonical free-module extension
after precomposition with the quotient projection. -/
@[reassoc]
theorem π_fromRestriction {M : Mod C A} {N : Mod C B}
    (f : M ⟶ (Mod.comap p).obj N) :
    π p M ≫ fromRestriction p f =
      (freeModHomEquiv B M.X N).symm f.hom :=
  by
    unfold π fromRestriction
    exact coequalizer.π_desc (f := rightMap p M) (g := leftMap (B := B) M) _ _

/-- For a monoid map `p : A ⟶ B`, `B`-module maps `object p M ⟶ N` correspond bijectively
to `A`-module maps `M ⟶ (Mod.comap p).obj N`, assuming coequalizers in `Mod C B`. -/
def homEquiv (M : Mod C A) (N : Mod C B) :
    (object p M ⟶ N) ≃ (M ⟶ (Mod.comap p).obj N) where
  toFun := toRestriction p
  invFun := fromRestriction p
  left_inv h := by
    apply coequalizer.hom_ext
    change π p M ≫ fromRestriction p (toRestriction p h) = π p M ≫ h
    calc
      _ = (freeModHomEquiv B M.X N).symm (toRestriction p h).hom :=
        π_fromRestriction p (toRestriction p h)
      _ = π p M ≫ h := (freeModHomEquiv B M.X N).symm_apply_apply _
  right_inv f := by
    apply Mod.hom_ext
    change freeModHomEquiv B M.X N
      (π p M ≫ fromRestriction p f) = f.hom
    exact (congrArg (freeModHomEquiv B M.X N)
      (π_fromRestriction p f)).trans
        ((freeModHomEquiv B M.X N).apply_symm_apply f.hom)

/-- The underlying map of the restriction correspondent is precomposition with the
unit generator of the balanced quotient. -/
theorem toRestriction_hom {M : Mod C A} {N : Mod C B} (h : object p M ⟶ N) :
    (toRestriction p h).hom = generator p M ≫ h.hom := by
  change freeModHomEquiv B M.X N (π p M ≫ h) = _
  rw [freeModHomEquiv_apply]
  exact (Category.assoc _ _ _).symm

/-- The balanced Hom correspondence commutes with postcomposition by a `B`-module map
and restriction of that map along `p`. -/
theorem homEquiv_naturality_right (M : Mod C A) (N N' : Mod C B)
    (g : N ⟶ N') (h : object p M ⟶ N) :
    homEquiv p M N' (h ≫ g) = homEquiv p M N h ≫ (Mod.comap p).map g := by
  apply Mod.hom_ext
  change (toRestriction p (h ≫ g)).hom = (toRestriction p h).hom ≫ g.hom
  rw [toRestriction_hom, toRestriction_hom]
  exact (Category.assoc _ _ _).symm

/-- Extension of scalars along a monoid map `p : A ⟶ B` is a functor from left `A`-modules
to left `B`-modules, constructed from free-module coequalizers in `Mod C B`. -/
def _root_.CategoryTheory.Mod.extendScalars : Mod C A ⥤ Mod C B :=
  Adjunction.leftAdjointOfEquiv (homEquiv p) (homEquiv_naturality_right p)

/-- If `Mod C B` has coequalizers, extension of scalars along `p` is left adjoint
to restriction of scalars `Mod.comap p`. -/
def _root_.CategoryTheory.Mod.extendRestrictScalarsAdj : Mod.extendScalars p ⊣ Mod.comap p :=
  Adjunction.adjunctionOfEquivLeft (homEquiv p) (homEquiv_naturality_right p)

/-- The Hom correspondence of the extension–restriction adjunction is the balanced
coequalizer correspondence constructed above. -/
theorem _root_.CategoryTheory.Mod.extendRestrictScalarsAdj_homEquiv (M : Mod C A) (N : Mod C B) :
    (Mod.extendRestrictScalarsAdj p).homEquiv M N = homEquiv p M N := by
  unfold Mod.extendRestrictScalarsAdj Adjunction.adjunctionOfEquivLeft
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) M) N

/-- The extension–restriction unit is the restriction correspondent of the identity
on the balanced quotient. -/
theorem unit_eq_toRestriction_id (M : Mod C A) :
    (Mod.extendRestrictScalarsAdj p).unit.app M = toRestriction p (𝟙 (object p M)) := by
  exact ((Mod.extendRestrictScalarsAdj p).homEquiv_id M).symm.trans
    (congrArg (fun e => e (𝟙 (object p M)))
      (Mod.extendRestrictScalarsAdj_homEquiv p M (object p M)))

/-- The extension–restriction counit is the balanced descent of the identity map
on the restricted module. -/
theorem counit_eq_fromRestriction_id (N : Mod C B) :
    (Mod.extendRestrictScalarsAdj p).counit.app N =
      fromRestriction p (𝟙 ((Mod.comap p).obj N)) := by
  exact ((Mod.extendRestrictScalarsAdj p).homEquiv_symm_id N).symm.trans
    (congrArg (fun e => e.symm (𝟙 ((Mod.comap p).obj N)))
      (Mod.extendRestrictScalarsAdj_homEquiv p ((Mod.comap p).obj N) N))

/-- The underlying extension–restriction unit is the unit generator of the balanced quotient. -/
theorem unit_hom (M : Mod C A) :
    ((Mod.extendRestrictScalarsAdj p).unit.app M).hom = generator p M := by
  have h := congrArg Mod.Hom.hom (unit_eq_toRestriction_id p M)
  exact h.trans ((toRestriction_hom p (𝟙 (object p M))).trans (Category.comp_id _))

/-- Precomposing the extension–restriction counit with the free-module quotient
gives the counit of the canonical free–forgetful adjunction. -/
@[reassoc]
theorem π_counit (N : Mod C B) :
    π p ((Mod.comap p).obj N) ≫ (Mod.extendRestrictScalarsAdj p).counit.app N =
      (freeModAdjunction B).counit.app N := by
  have h := congrArg (fun f => π p ((Mod.comap p).obj N) ≫ f) (counit_eq_fromRestriction_id p N)
  exact h.trans ((π_fromRestriction p (𝟙 ((Mod.comap p).obj N))).trans
    (by
      have hc : (freeModHomEquiv B N.X N).symm (𝟙 N.X) =
          (freeModAdjunction B).counit.app N :=
        (freeModHomEquiv_symm_apply B N.X N (𝟙 N.X)).trans
          (freeModAdjunction_counit_app B N).symm
      exact hc))

/-- Extension of a module map commutes with the unit generators of the balanced quotients. -/
@[reassoc]
theorem generator_naturality {M M' : Mod C A} (f : M ⟶ M') :
    generator p M ≫ ((Mod.extendScalars p).map f).hom = f.hom ≫ generator p M' := by
  have h := congrArg Mod.Hom.hom ((Mod.extendRestrictScalarsAdj p).unit.naturality f)
  change f.hom ≫ ((Mod.extendRestrictScalarsAdj p).unit.app M').hom =
    ((Mod.extendRestrictScalarsAdj p).unit.app M).hom ≫ ((Mod.extendScalars p).map f).hom at h
  exact ((congrArg (fun g => g ≫ ((Mod.extendScalars p).map f).hom) (unit_hom p M)).symm.trans
    (h.symm.trans (congrArg (fun g => f.hom ≫ g) (unit_hom p M'))))

/-- The map obtained by extension of scalars descends the canonical free-module map
between the two balancing quotients. -/
@[reassoc]
theorem π_extendScalars_map {M M' : Mod C A} (f : M ⟶ M') :
    π p M ≫ (Mod.extendScalars p).map f = (freeMod B).map f.hom ≫ π p M' := by
  apply freeMod_hom_ext
  change freeModι B M.X ≫ (π p M).hom ≫ ((Mod.extendScalars p).map f).hom =
    freeModι B M.X ≫ (B ◁ f.hom) ≫ (π p M').hom
  have h := congrArg (fun m : M.X ⟶ B ⊗ M'.X => m ≫ (π p M').hom)
    (freeModι_naturality B f.hom)
  have hg : freeModι B M.X ≫ (π p M).hom ≫ ((Mod.extendScalars p).map f).hom =
      f.hom ≫ freeModι B M'.X ≫ (π p M').hom := by
    have hg : (freeModι B M.X ≫ (π p M).hom) ≫ ((Mod.extendScalars p).map f).hom =
        f.hom ≫ freeModι B M'.X ≫ (π p M').hom := generator_naturality p f
    exact (Category.assoc (freeModι B M.X) (π p M).hom
      ((Mod.extendScalars p).map f).hom).symm.trans hg
  exact hg.trans ((Category.assoc _ _ _).symm.trans
    (h.trans (Category.assoc _ _ _)))

/-- The balanced Hom correspondence commutes with precomposition by an extended module
map and precomposition by the original `A`-module map. -/
theorem homEquiv_naturality_left {M M' : Mod C A} (f : M ⟶ M') (N : Mod C B)
    (h : object p M' ⟶ N) :
    homEquiv p M N ((Mod.extendScalars p).map f ≫ h) = f ≫ homEquiv p M' N h := by
  exact (congrArg (fun e => e ((Mod.extendScalars p).map f ≫ h))
    (Mod.extendRestrictScalarsAdj_homEquiv p M N)).symm.trans
    (((Mod.extendRestrictScalarsAdj p).homEquiv_naturality_left f h).trans
      (congrArg (fun e => f ≫ e h) (Mod.extendRestrictScalarsAdj_homEquiv p M' N)))

end Coequalizers

section RelativeCarrier

variable [HasCoequalizers C]

/-- The relative tensor product `B ⊗_A M.X` is the coequalizer in `C` of the right
`A`-action on `B` and the action on `M`, with the associator between their domains. -/
def relativeTensorCarrier (M : Mod C A) : C :=
  coequalizer ((scalarBimodule p).actRight ▷ M.X)
    ((α_ B A M.X).hom ≫ (B ◁ M.mod.smul))

/-- The projection `B ⊗ M.X ⟶ B ⊗_A M.X` to the relative tensor coequalizer. -/
def relativeTensorπ (M : Mod C A) : B ⊗ M.X ⟶ relativeTensorCarrier p M :=
  coequalizer.π ((scalarBimodule p).actRight ▷ M.X)
    ((α_ B A M.X).hom ≫ (B ◁ M.mod.smul))

end RelativeCarrier

section CarrierComparison

variable [HasColimitsOfSize.{0, 0} C]
  [PreservesColimitsOfSize.{0, 0} (tensorLeft B)]

omit [HasColimitsOfSize.{0, 0} C] [PreservesColimitsOfSize.{0, 0} (tensorLeft B)] in
/-- The inverse associator identifies the forgotten free-module balancing diagram
with the relative tensor balancing diagram. -/
def carrierDiagramIso (M : Mod C A) :
    parallelPair ((Mod.forget B).map (rightMap p M)) ((Mod.forget B).map (leftMap M)) ≅
      parallelPair ((scalarBimodule p).actRight ▷ M.X)
        ((α_ B A M.X).hom ≫ (B ◁ M.mod.smul)) :=
  parallelPairIso (rightMap p M).hom (leftMap (B := B) M).hom
    ((scalarBimodule p).actRight ▷ M.X)
    ((α_ B A M.X).hom ≫ (B ◁ M.mod.smul))
    (α_ B A M.X).symm (Iso.refl (B ⊗ M.X))
    (by
      change (rightMap p M).hom ≫ (𝟙 (B ⊗ M.X)) =
        (α_ B A M.X).inv ≫ (rightAction p ▷ M.X)
      exact (Category.comp_id _).trans (rightMap_hom p M))
    (by
      change (B ◁ M.mod.smul) ≫ (𝟙 (B ⊗ M.X)) =
        (α_ B A M.X).inv ≫ (α_ B A M.X).hom ≫ (B ◁ M.mod.smul)
      simp only [Category.comp_id, Iso.inv_hom_id_assoc])

/-- If `C` has small colimits and `B ⊗ -` preserves them, the underlying object of
`object p M` is isomorphic to the relative tensor product `relativeTensorCarrier p M`. -/
def carrierIso (M : Mod C A) : (object p M).X ≅ relativeTensorCarrier p M := by
  letI : CreatesColimitsOfSize.{0, 0} (Mod.forget (D := C) B) := Mod.forgetCreatesColimits B
  exact (PreservesCoequalizer.iso (Mod.forget B) (rightMap p M) (leftMap M)).symm ≪≫
    HasColimit.isoOfNatIso (carrierDiagramIso p M)

/-- The carrier comparison sends the forgotten free-module coequalizer projection
to the projection onto the relative tensor product. -/
@[reassoc]
theorem π_carrierIso (M : Mod C A) :
    (π p M).hom ≫ (carrierIso p M).hom = relativeTensorπ p M := by
  let _ : CreatesColimitsOfSize.{0, 0} (Mod.forget (D := C) B) := Mod.forgetCreatesColimits B
  change (Mod.forget B).map (coequalizer.π (rightMap p M) (leftMap M)) ≫
      (PreservesCoequalizer.iso (Mod.forget B) (rightMap p M) (leftMap M)).inv ≫
        (HasColimit.isoOfNatIso (carrierDiagramIso p M)).hom = _
  rw [map_π_preserves_coequalizer_inv_assoc, HasColimit.ι_isoOfNatIso_hom]
  exact Category.id_comp _

end CarrierComparison
end CategoryTheory.Mod.ExtensionOfScalars
