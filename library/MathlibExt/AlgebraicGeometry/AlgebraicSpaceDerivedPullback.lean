/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import MathlibExt.Algebra.Homology.DerivedCategory.RelativeKProjective
import MathlibExt.CategoryTheory.Sites.EquivalenceRelation

/-!
# Derived inverse image of modules along a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces and let `P` be an inverse image functor from
sheaves of modules on the small étale site of `Y` to sheaves of modules on the small étale site of
`X` (`ModulePullbackSource f`). The main result `native_algebraic_space_pullback_derivation` says
that `P` has a total left derived functor on unbounded complexes.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations PresheafOfModules

universe w v u

/-! ### Stalks of sheaves of modules at a point of a site -/

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : Point.{w} J)

section Skyscraper

/-- The presheaf of functions on the fibres of a point with values in an abelian group. -/
def functionPresheaf (A : AddCommGrpCat.{w}) : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (Φ.fiber.obj U.unop → A)
  map f := AddCommGrpCat.ofHom
    { toFun s := s ∘ Φ.fiber.map f.unop
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id U := by
    ext s x
    exact congr_arg s (ConcreteCategory.congr_hom (Φ.fiber.map_id U.unop) x)
  map_comp f g := by
    ext s x
    exact congr_arg s (ConcreteCategory.congr_hom (Φ.fiber.map_comp g.unop f.unop) x)

lemma isSheaf_functionPresheaf (A : AddCommGrpCat.{w}) :
    Presheaf.IsSheaf J (Φ.functionPresheaf A) := by
  let e (U : Cᵒᵖ) : (Φ.functionPresheaf A).obj U ≅ (Φ.skyscraperPresheaf A).obj U :=
    (limit.isoLimitCone
      (AddCommGrpCat.HasLimit.productLimitCone fun _ : Φ.fiber.obj U.unop ↦ A)).symm
  have he (U : Cᵒᵖ) (x : Φ.fiber.obj U.unop) : (e U).hom ≫ Pi.π (fun _ ↦ A) x =
      AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ ↦ A) x) :=
    limit.isoLimitCone_inv_π _ _
  have h {U V : Cᵒᵖ} (f : U ⟶ V) (x : Φ.fiber.obj V.unop) :
      (Φ.skyscraperPresheaf A).map f ≫ Pi.π (fun _ ↦ A) x = Pi.π _ (Φ.fiber.map f.unop x) :=
    (Pi.map'_comp_π _ _ _).trans (Category.comp_id _)
  refine (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents e fun {U V} f ↦ ?_)).2
    (Φ.isSheaf_skyscraperPresheaf A)
  refine Pi.hom_ext _ _ fun x ↦ ?_
  refine Eq.trans ?_ ((congr_arg ((e U).hom ≫ ·) (h f x)).trans (he U _)).symm
  exact congr_arg ((Φ.functionPresheaf A).map f ≫ ·) (he V x)

variable (R : Sheaf J RingCat.{w})

/-- The stalk of a sheaf of rings at a point of a site. -/
noncomputable abbrev ringStalk : RingCat.{w} := Φ.presheafFiber.obj R.obj

/-- The module structure on the functions on a fibre in which a section `r` of `R` acts on the value
at `x` through the germ of `r` at `x`. -/
@[instance_reducible]
noncomputable def functionModule (A : ModuleCat.{w} (Φ.ringStalk R))
    (U : Cᵒᵖ) : Module (R.obj.obj U) ((Φ.functionPresheaf (AddCommGrpCat.of A)).obj U) :=
  inferInstanceAs (Module _ (∀ x : Φ.fiber.obj U.unop,
    (ModuleCat.restrictScalars (Φ.toPresheafFiber U.unop x R.obj).hom).obj A))

/-- The skyscraper functor at a point `Φ` of a site with a sheaf of rings `R`, from modules over the
stalk of `R` to sheaves of `R`-modules. The sections over `U` of the skyscraper sheaf of `A` are the
functions from the fibre of `U` to `A` (`moduleSkyscraperSections`). A section `r` of `R` acts on
such a function by multiplying its value at `x` by the germ of `r` at `x`, and the restriction maps
are given by composition with the maps between fibres. -/
noncomputable def moduleSkyscraper :
    ModuleCat.{w} (Φ.ringStalk R) ⥤ SheafOfModules.{w} R where
  obj A := letI := Φ.functionModule R A
    ⟨ofPresheaf (Φ.functionPresheaf (AddCommGrpCat.of A)) fun U V f r s ↦ funext fun x ↦
      congr_arg (· • s (Φ.fiber.map f.unop x)) (Φ.toPresheafFiber_w_apply f.unop x R.obj r).symm,
      Φ.isSheaf_functionPresheaf _⟩
  map {A B} g := ⟨homMk
    { app U := AddCommGrpCat.ofHom
        { toFun s := g ∘ s
          map_zero' := funext fun _ ↦ map_zero g.hom
          map_add' _ _ := funext fun _ ↦ map_add g.hom _ _ } }
    fun _ _ _ ↦ funext fun _ ↦ map_smul g.hom _ _⟩

/-- The sections of the skyscraper sheaf of `A` over an object `U` of the site are the functions
from the fibre of `U` to `A`. -/
noncomputable def moduleSkyscraperSections (A : ModuleCat.{w} (Φ.ringStalk R)) (U : C) :
    ((Φ.moduleSkyscraper R).obj A).val.obj (op U) ≃+ (Φ.fiber.obj U → A) :=
  AddEquiv.refl _

variable {R}

lemma moduleSkyscraperSections_smul {A : ModuleCat.{w} (Φ.ringStalk R)} {U : C}
    (r : R.obj.obj (op U)) (s : ((Φ.moduleSkyscraper R).obj A).val.obj (op U)) (x : Φ.fiber.obj U) :
    Φ.moduleSkyscraperSections R A U (r • s) x =
      Φ.toPresheafFiber U x R.obj r • Φ.moduleSkyscraperSections R A U s x := by rfl

lemma moduleSkyscraperSections_map {A : ModuleCat.{w} (Φ.ringStalk R)} {U V : C}
    (f : V ⟶ U) (s : ((Φ.moduleSkyscraper R).obj A).val.obj (op U)) (x : Φ.fiber.obj V) :
    Φ.moduleSkyscraperSections R A V (((Φ.moduleSkyscraper R).obj A).val.map f.op s) x =
      Φ.moduleSkyscraperSections R A U s (Φ.fiber.map f x) := by rfl

lemma moduleSkyscraperSections_map_app {A B : ModuleCat.{w} (Φ.ringStalk R)}
    (g : A ⟶ B) {U : C} (s : ((Φ.moduleSkyscraper R).obj A).val.obj (op U)) (x : Φ.fiber.obj U) :
    Φ.moduleSkyscraperSections R B U (((Φ.moduleSkyscraper R).map g).val.app (op U) s) x =
      g (Φ.moduleSkyscraperSections R A U s x) := by rfl

end Skyscraper

section Stalk

variable [LocallySmall.{w} C] (R : Sheaf J RingCat.{w})

/-- The stalk functor at a point `Φ` of a site with a sheaf of rings `R`, from sheaves of
`R`-modules to modules over the stalk of `R`. The stalk of a sheaf of modules `M` is the filtered
colimit of the modules of sections `M(U)` over the objects `U` of the site with an element of the
fibre of `U`. -/
noncomputable def moduleStalk : SheafOfModules.{w} R ⥤ ModuleCat.{w} (Φ.ringStalk R) :=
  SheafOfModules.forget R ⋙ pushforward₀ (Functor.Elements.π Φ.fiber) R.obj ⋙
    colimitFunctor (Φ.isColimitPresheafFiberCocone R.obj)

variable {R} in
/-- The germ of a section over `U` of a sheaf of modules at an element of the fibre of `U`. -/
noncomputable def moduleGerm (M : SheafOfModules.{w} R) {U : C} (x : Φ.fiber.obj U) :
    M.val.obj (op U) →+ (Φ.moduleStalk R).obj M :=
  (Φ.toPresheafFiber U x M.val.presheaf).hom

variable {R} in
lemma moduleGerm_eq_zero_iff (M : SheafOfModules.{w} R) {U : C} (x : Φ.fiber.obj U)
    (m : M.val.obj (op U)) : Φ.moduleGerm M x m = 0 ↔
      ∃ (V : C) (f : V ⟶ U) (y : Φ.fiber.obj V), Φ.fiber.map f y = x ∧ M.val.map f.op m = 0 := by
  have h := Φ.toPresheafFiber_eq_iff' U x (P := M.val.presheaf) m 0
  have h₀ {V : C} (f : V ⟶ U) : M.val.presheaf.map f.op 0 = 0 :=
    map_zero (M.val.presheaf.map f.op).hom
  simp only [h₀] at h
  exact (Eq.congr_right (map_zero (Φ.moduleGerm M x)).symm).trans h

/-- The correspondence between morphisms from the restriction of a sheaf of modules `M` to the
category of elements of the fibre functor to a constant presheaf of modules and morphisms from `M`
to a skyscraper sheaf. -/
noncomputable def constFunctorHomEquiv (M : SheafOfModules.{w} R)
    (A : ModuleCat.{w} (Φ.ringStalk R)) :
    ((pushforward₀ (Functor.Elements.π Φ.fiber) R.obj).obj M.val ⟶
      (constFunctor (Φ.presheafFiberCocone R.obj)).obj A) ≃ (M ⟶ (Φ.moduleSkyscraper R).obj A) where
  toFun α := ⟨homMk
    { app U := AddCommGrpCat.ofHom
        { toFun m x := α.app (op (Φ.fiber.elementsMk U.unop x)) m
          map_zero' := funext fun x ↦ map_zero (α.app (op (Φ.fiber.elementsMk U.unop x))).hom
          map_add' m m' := funext fun x ↦
            map_add (α.app (op (Φ.fiber.elementsMk U.unop x))).hom m m' }
      naturality U V f := by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ funext fun x ↦ ?_)
        let g : Φ.fiber.elementsMk V.unop x ⟶ Φ.fiber.elementsMk U.unop (Φ.fiber.map f.unop x) :=
          ⟨f.unop, rfl⟩
        exact naturality_apply α g.op m }
    fun U r m ↦ funext fun x ↦ map_smul (α.app (op (Φ.fiber.elementsMk U.unop x))).hom r m⟩
  invFun β := homMk
    { app V := AddCommGrpCat.ofHom
        { toFun m := (β.val.app (op V.unop.1) m : Φ.fiber.obj V.unop.1 → A) V.unop.2
          map_zero' := congr_fun (map_zero (β.val.app (op V.unop.1)).hom) V.unop.2
          map_add' m m' := congr_fun (map_add (β.val.app (op V.unop.1)).hom m m') V.unop.2 }
      naturality U V f := by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
        exact (congr_fun (naturality_apply β.val f.unop.hom.op m) V.unop.2).trans
          (congr_arg (β.val.app (op U.unop.1) m : Φ.fiber.obj U.unop.1 → A) f.unop.map_val) }
    fun V r m ↦ congr_fun (map_smul (β.val.app (op V.unop.1)).hom r m) V.unop.2
  left_inv α := rfl
  right_inv β := rfl

/-- The stalk functor on sheaves of modules is left adjoint to the skyscraper functor. -/
noncomputable def moduleStalkAdjunction : Φ.moduleStalk R ⊣ Φ.moduleSkyscraper R :=
  let adj := colimitAdjunction (Φ.isColimitPresheafFiberCocone R.obj)
  Adjunction.mkOfHomEquiv
    { homEquiv M A := (adj.homEquiv _ _).trans (Φ.constFunctorHomEquiv R M A)
      homEquiv_naturality_left_symm f g := adj.homEquiv_naturality_left_symm
        ((pushforward₀ (Functor.Elements.π Φ.fiber) R.obj).map f.val)
        ((Φ.constFunctorHomEquiv R _ _).symm g)
      homEquiv_naturality_right f g :=
        congr_arg (Φ.constFunctorHomEquiv R _ _) (adj.homEquiv_naturality_right f g) }

variable {R} in
lemma moduleSkyscraperSections_unit_app (M : SheafOfModules.{w} R) {U : C} (m : M.val.obj (op U))
    (x : Φ.fiber.obj U) :
    Φ.moduleSkyscraperSections R _ U
      (((Φ.moduleStalkAdjunction R).unit.app M).val.app (op U) m) x = Φ.moduleGerm M x m := by
  rw [← Adjunction.homEquiv_id]
  simp only [moduleStalkAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

instance instIsLeftAdjointModuleStalk : (Φ.moduleStalk R).IsLeftAdjoint :=
  (Φ.moduleStalkAdjunction R).isLeftAdjoint

instance instIsRightAdjointModuleSkyscraper : (Φ.moduleSkyscraper R).IsRightAdjoint :=
  (Φ.moduleStalkAdjunction R).isRightAdjoint

instance instPreservesFiniteLimitsModuleStalk : PreservesFiniteLimits (Φ.moduleStalk R) := by
  have : PreservesFiniteLimits (Φ.moduleStalk R ⋙ forget₂ (ModuleCat.{w} _) AddCommGrpCat.{w}) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{w} R ⋙ Φ.sheafFiber))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ (ModuleCat.{w} _) AddCommGrpCat)

instance instAdditiveModuleStalk : (Φ.moduleStalk R).Additive :=
  Functor.additive_of_preserves_binary_products _

instance instAdditiveModuleSkyscraper : (Φ.moduleSkyscraper R).Additive :=
  Functor.additive_of_preserves_binary_products _

end Stalk

attribute [irreducible] moduleSkyscraper moduleSkyscraperSections

end CategoryTheory.GrothendieckTopology.Point

namespace MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

variable {X Y : SourceSpace.{u}}

/-! ### Fibre products over an algebraic space that are represented by schemes -/

section Pullback

instance instPreservesFiniteLimitsRepresented : PreservesFiniteLimits represented.{u} := by
  have : PreservesFiniteLimits (represented.{u} ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits
      (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u}))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

variable {F : FppfSheaf.{u}} {U V : Scheme.{u}} {a : represented.obj U ⟶ F}
  {b : represented.obj V ⟶ F}

lemma SchemeFibreModel.isPullback (P : SchemeFibreModel a b) :
    IsPullback (represented.map P.fst) (represented.map P.snd) a b := by
  have := P.comparison_iso
  exact IsPullback.of_iso_pullback ⟨P.commutes⟩ (asIso P.toSchemeFibreSquare.comparison)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

variable {P : Scheme.{u}} {p : P ⟶ U} {q : P ⟶ V}

/-- A scheme that represents the fibre product of `a` and `b`. -/
def SchemeFibreModel.ofIsPullback (h : IsPullback (represented.map p) (represented.map q) a b) :
    SchemeFibreModel a b where
  scheme := P
  fst := p
  snd := q
  commutes := h.w
  comparison_iso := by
    convert (inferInstance : IsIso h.isoPullback.hom)
    refine pullback.hom_ext ?_ ?_ <;> simp [SchemeFibreSquare.comparison]

lemma exists_lift (h : IsPullback (represented.map p) (represented.map q) a b) {Z : Scheme.{u}}
    (z₁ : Z ⟶ U) (z₂ : Z ⟶ V) (w : represented.map z₁ ≫ a = represented.map z₂ ≫ b) :
    ∃ l : Z ⟶ P, l ≫ p = z₁ ∧ l ≫ q = z₂ := by
  refine ⟨represented.preimage (h.lift _ _ w), represented.map_injective ?_,
    represented.map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage]
    exact h.lift_fst _ _ _
  · rw [Functor.map_comp, Functor.map_preimage]
    exact h.lift_snd _ _ _

lemma scheme_hom_ext (h : IsPullback (represented.map p) (represented.map q) a b)
    {Z : Scheme.{u}} {z z' : Z ⟶ P} (h₁ : z ≫ p = z' ≫ p) (h₂ : z ≫ q = z' ≫ q) : z = z' := by
  refine represented.map_injective (h.hom_ext ?_ ?_)
  · rw [← Functor.map_comp, ← Functor.map_comp, h₁]
  · rw [← Functor.map_comp, ← Functor.map_comp, h₂]

/-- A property of the second projection does not depend on the scheme that represents the fibre
product. -/
lemma property_snd_of_isPullback (W : MorphismProperty Scheme.{u}) [W.RespectsIso]
    (h : IsPullback (represented.map p) (represented.map q) a b)
    {P' : Scheme.{u}} {p' : P' ⟶ U} {q' : P' ⟶ V}
    (h' : IsPullback (represented.map p') (represented.map q') a b) (hq' : W q') : W q := by
  let e := represented.preimageIso (h.isoIsPullback _ _ h')
  have : e.hom ≫ q' = q := represented.map_injective (by
    rw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
    exact h.isoIsPullback_hom_snd _ _ h')
  rw [← this]
  exact (W.cancel_left_of_respectsIso _ _).2 hq'

end Pullback

/-! ### Étale charts -/

namespace EtaleChart

lemma hom_ext {V W : EtaleChart Y} {a b : V ⟶ W} (h : a.schemeMap = b.schemeMap) : a = b := by
  cases a
  cases b
  subst h
  rfl

/-- The chart given by a scheme that is étale over a chart. -/
noncomputable def ofEtale (V : EtaleChart Y) {W : Scheme.{u}} (e : W ⟶ V.scheme) [Etale e] :
    EtaleChart Y where
  scheme := W
  map := represented.map e ≫ V.map
  etale T b := by
    obtain ⟨P, hP⟩ := V.etale T b
    refine ⟨.ofIsPullback (p := pullback.fst e P.fst) (q := pullback.snd e P.fst ≫ P.snd) ?_, ?_⟩
    · rw [Functor.map_comp]
      exact ((IsPullback.of_hasPullback e P.fst).map represented).paste_vert P.isPullback
    · change Etale (pullback.snd e P.fst ≫ P.snd)
      infer_instance

/-- The morphism of charts given by a scheme that is étale over a chart. -/
noncomputable def ofEtaleHom (V : EtaleChart Y) {W : Scheme.{u}} (e : W ⟶ V.scheme) [Etale e] :
    V.ofEtale e ⟶ V where
  schemeMap := e
  commutes := rfl

lemma map_ofEtale (V : EtaleChart Y) {K W : Scheme.{u}} (e : W ⟶ V.scheme) [Etale e] (z : K ⟶ W)
    {z₀ : K ⟶ V.scheme} (h : z ≫ e = z₀) :
    represented.map z ≫ (V.ofEtale e).map = represented.map z₀ ≫ V.map := by
  rw [← h, Functor.map_comp, Category.assoc]
  rfl

lemma exists_isPullback (V : EtaleChart Y) {T : Scheme.{u}} (b : represented.obj T ⟶ Y.sheaf) :
    ∃ (Q : Scheme.{u}) (p : Q ⟶ V.scheme) (q : Q ⟶ T), Etale q ∧
      IsPullback (represented.map p) (represented.map q) V.map b := by
  obtain ⟨P, hP⟩ := V.etale T b
  exact ⟨P.scheme, P.fst, P.snd, hP, P.isPullback⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_isPullback_map (V W : EtaleChart Y) :
    ∃ (Q : Scheme.{u}) (p : Q ⟶ V.scheme) (q : Q ⟶ W.scheme), Etale p ∧ Etale q ∧
      IsPullback (represented.map p) (represented.map q) V.map W.map := by
  obtain ⟨Q, p, q, hq, h⟩ := V.exists_isPullback W.map
  obtain ⟨Q', p', q', hq', h'⟩ := W.exists_isPullback V.map
  exact ⟨Q, p, q, property_snd_of_isPullback @Etale h.flip h' hq', hq, h⟩

/-- Two morphisms to a chart that agree at a point and after composition with the map to the space
agree on an étale neighbourhood of this point. -/
lemma exists_etale_comp_eq (V : EtaleChart Y) {W K : Scheme.{u}} (a b : W ⟶ V.scheme)
    (hab : represented.map a ≫ V.map = represented.map b ≫ V.map) (z : K ⟶ W)
    (hz : z ≫ a = z ≫ b) :
    ∃ (W' : Scheme.{u}) (e : W' ⟶ W) (z' : K ⟶ W'), Etale e ∧ z' ≫ e = z ∧ e ≫ a = e ≫ b := by
  obtain ⟨Q, p, q, hp, hq, h⟩ := V.exists_isPullback_map V
  obtain ⟨d, hd, hd'⟩ := exists_lift h (𝟙 _) (𝟙 _) rfl
  obtain ⟨l, hl, hl'⟩ := exists_lift h a b hab
  have : Etale (d ≫ p) := by rw [hd]; infer_instance
  have : Etale d := Etale.of_comp d p
  refine ⟨pullback l d, pullback.fst l d, pullback.lift z (z ≫ a) (scheme_hom_ext h ?_ ?_),
    inferInstance, pullback.lift_fst _ _ _, ?_⟩
  · simp [hl, hd]
  · simp [hl', hd', hz]
  · rw [← hl, ← hl', pullback.condition_assoc, pullback.condition_assoc, hd, hd']

end EtaleChart

/-- A morphism of charts is étale. -/
lemma ChartHom.etale {V W : EtaleChart Y} (a : V ⟶ W) : Etale a.schemeMap := by
  obtain ⟨Q, p, q, hp, hq, h⟩ := V.exists_isPullback_map W
  obtain ⟨l, hl, hl'⟩ := exists_lift h (𝟙 _) a.schemeMap (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, a.commutes])
  have : Etale (l ≫ p) := by rw [hl]; infer_instance
  have : Etale l := Etale.of_comp l p
  rw [← hl']
  infer_instance

/-! ### Covering sieves of the small étale site -/

section Covering

/-- The fibre product of two morphisms of charts. -/
lemma EtaleChart.exists_isPullback_hom {U V W : EtaleChart X} (a : V ⟶ U) (b : W ⟶ U) :
    ∃ (Q : EtaleChart X) (p : Q ⟶ V) (q : Q ⟶ W), IsPullback p q a b ∧
      IsPullback p.schemeMap q.schemeMap a.schemeMap b.schemeMap := by
  have := a.etale
  have := b.etale
  have hq : represented.map (pullback.snd a.schemeMap b.schemeMap) ≫ W.map =
      represented.map (pullback.fst a.schemeMap b.schemeMap) ≫ V.map := by
    rw [← a.commutes, ← b.commutes, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, pullback.condition]
  have w (s : PullbackCone a b) : s.fst.schemeMap ≫ a.schemeMap = s.snd.schemeMap ≫ b.schemeMap :=
    congr_arg (·.schemeMap) s.condition
  refine ⟨V.ofEtale (pullback.fst a.schemeMap b.schemeMap), V.ofEtaleHom _,
    ⟨pullback.snd a.schemeMap b.schemeMap, hq⟩, ⟨⟨hom_ext pullback.condition⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ⟨pullback.lift _ _ (w s), ?_⟩)
      (fun s ↦ hom_ext (pullback.lift_fst _ _ (w s)))
      (fun s ↦ hom_ext (pullback.lift_snd _ _ (w s)))
      fun s m h₁ h₂ ↦ hom_ext (pullback.hom_ext ?_ ?_)⟩⟩, .of_hasPullback _ _⟩
  · exact (V.map_ofEtale _ _ (pullback.lift_fst _ _ (w s))).trans s.fst.commutes
  · exact (congr_arg (·.schemeMap) h₁).trans (pullback.lift_fst _ _ (w s)).symm
  · exact (congr_arg (·.schemeMap) h₂).trans (pullback.lift_snd _ _ (w s)).symm

instance instHasPullbacksEtaleChart : HasPullbacks (EtaleChart X) :=
  have {U V W : EtaleChart X} (a : V ⟶ U) (b : W ⟶ U) : HasPullback a b :=
    have ⟨_, _, _, h, _⟩ := EtaleChart.exists_isPullback_hom a b
    h.hasPullback
  hasPullbacks_of_hasLimit_cospan _

instance instPreservesPullbacksChartForget :
    PreservesLimitsOfShape WalkingCospan (chartForget X) where
  preservesLimit {K} := by
    obtain ⟨_, _, _, h, h'⟩ :=
      EtaleChart.exists_isPullback_hom (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr)
    have := (h.preservesLimit_cospan_iff (F := chartForget X)).2 h'
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- A sieve of a chart whose morphisms are jointly surjective is a covering sieve of the small
étale site. -/
lemma mem_smallEtaleTopology {U : EtaleChart X} (S : Sieve U)
    (hS : ∀ u : U.scheme, ∃ (V : EtaleChart X) (a : V ⟶ U), S a ∧ u ∈ Set.range a.schemeMap) :
    S ∈ smallEtaleTopology X U := by
  let K := Scheme.precoverage @Etale
  have hK : (chartForget X).IsContinuous (K.comap (chartForget X)).toGrothendieck
      K.toGrothendieck := Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _ le_rfl
  refine Functor.le_inducedTopology_iff.2 hK _ ?_
  choose V a ha hu using hS
  have h : Presieve.ofArrows V a ∈ K.comap (chartForget X) U := by
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    exact (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun u ↦ ⟨u, hu u⟩, fun u ↦ (a u).etale⟩
  refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck h)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨u⟩
  exact ha u

end Covering

/-! ### The base change of the atlas to a chart, and a small dense family of charts -/

section Atlas

/-- The relation of an étale presentation is the fibre product of the atlas with itself. -/
lemma isPullback_atlas (P : EtaleEquivalencePresentation.{u}) :
    IsPullback (represented.map P.source) (represented.map P.target) (atlas P) (atlas P) := by
  obtain ⟨⟨e⟩⟩ := P.isEquivalenceRelation
  have : JointlyMono₂ (represented.map P.source) (represented.map P.target) :=
    ⟨fun Z a b h₁ h₂ ↦ by
      have := P.relation_mono
      rw [← cancel_mono (represented.map (prod.lift P.source P.target)),
        ← cancel_mono (prodComparison represented P.U P.U)]
      apply prod.hom_ext
      · simpa only [Category.assoc, prodComparison_fst, ← represented.map_comp, prod.lift_fst]
      · simpa only [Category.assoc, prodComparison_snd, ← represented.map_comp, prod.lift_snd]⟩
  exact Sheaf.isKernelPair_coequalizer_π Scheme.fppfTopology _ _
    { __ := e.toReflexiveRelation.map represented
      __ := e.toSymmetricRelation.map represented
      __ := e.toTransitiveRelation.map represented }

set_option backward.isDefEq.respectTransparency.types false in
/-- A morphism of schemes is étale if its base changes to the members of an fppf cover are. -/
lemma etale_of_fppf_cover {Q V : Scheme.{u}} (p : Q ⟶ V)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) V)
    (h : ∀ i, Etale (pullback.snd p (𝒰.f i))) : Etale p := by
  let g : ∐ 𝒰.X ⟶ V := Sigma.desc 𝒰.f
  have : Flat g := IsZariskiLocalAtSource.sigmaDesc fun i ↦ (𝒰.map_prop i).1
  have : LocallyOfFinitePresentation g :=
    IsZariskiLocalAtSource.sigmaDesc fun i ↦ (𝒰.map_prop i).2
  have : Surjective g := ⟨fun v ↦ by
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq v
    exact ⟨Sigma.ι 𝒰.X i y, by simp [g, ← Scheme.Hom.comp_apply]⟩⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) (f := p) (g := g)
    ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ?_
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) (sigmaOpenCover _)]
  intro i
  have sq := (IsPullback.of_hasPullback (pullback.snd p g) (Sigma.ι 𝒰.X i)).flip.paste_vert
    (IsPullback.of_hasPullback p g).flip
  rw [show Sigma.ι 𝒰.X i ≫ g = 𝒰.f i from Sigma.ι_comp_desc _ _] at sq
  have := h i
  change Etale (pullback.snd (pullback.snd p g) (Sigma.ι 𝒰.X i))
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
/-- The base change of the atlas of an algebraic space to a chart is an étale cover of the
chart. -/
lemma EtaleChart.exists_atlas_cover (V : EtaleChart Y) :
    ∃ (Q : Scheme.{u}) (p : Q ⟶ V.scheme) (q : Q ⟶ Y.presentation.U),
      Etale p ∧ Surjective p ∧ Etale q ∧
      represented.map p ≫ V.map = represented.map q ≫ atlas Y.presentation := by
  obtain ⟨Q, p, q, hq, hQ⟩ := V.exists_isPullback (atlas Y.presentation)
  have : Sheaf.IsLocallySurjective (atlas Y.presentation) :=
    (Sheaf.isLocallySurjective_iff_epi _).2 inferInstance
  have : MorphismProperty.IsMultiplicative @LocallyOfFinitePresentation :=
    { id_mem _ := inferInstance }
  let J := Scheme.fppfTopology.{u}
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff
    (P := @Flat ⊓ @LocallyOfFinitePresentation)).1 (Presheaf.imageSieve_mem J
      (atlas Y.presentation).hom (U := op V.scheme) (J.uliftYonedaEquiv V.map))
  have key (i : 𝒰.I₀) : (@Etale ⊓ @Surjective) (pullback.snd p (𝒰.f i)) := by
    obtain ⟨⟨t⟩, ht⟩ := h𝒰 _ _ ⟨i⟩
    have ht' : represented.map t ≫ atlas Y.presentation = represented.map (𝒰.f i) ≫ V.map :=
      J.uliftYonedaEquiv.injective <| (J.uliftYonedaEquiv_comp _ _).trans <|
        (congr_arg ((atlas Y.presentation).hom.app _) (J.uliftYonedaEquiv_uliftYoneda_map t)).trans
          (ht.trans (J.uliftYonedaEquiv_naturality V.map (𝒰.f i)))
    have h₁ := ((IsPullback.of_hasPullback p (𝒰.f i)).map represented).paste_horiz hQ.flip
    have h₂ := ((IsPullback.of_hasPullback Y.presentation.target t).map represented).paste_horiz
      (isPullback_atlas Y.presentation)
    rw [← Functor.map_comp] at h₁ h₂
    rw [← ht'] at h₁
    refine property_snd_of_isPullback (@Etale ⊓ @Surjective) h₁ h₂ ⟨?_, ?_⟩
    · have := Y.presentation.target_etale
      change Etale _
      infer_instance
    · obtain ⟨r, -, hr⟩ := (Y.presentation.equivalence _).refl (𝟙 _)
      have : Surjective Y.presentation.target := ⟨fun x ↦ ⟨r x, by
        rw [← Scheme.Hom.comp_apply, hr]
        rfl⟩⟩
      change Surjective _
      infer_instance
  refine ⟨Q, p, q, etale_of_fppf_cover p 𝒰 fun i ↦ (key i).1, ⟨fun v ↦ ?_⟩, hq, hQ.w⟩
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq v
  obtain ⟨z, rfl⟩ := (key i).2.surj y
  exact ⟨pullback.fst p (𝒰.f i) z, by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]⟩

/-- The small étale site of an algebraic space has a small dense family of objects. -/
public lemma exists_small_dense (Y : SourceSpace.{u}) : ∃ (ι : Type u) (W : ι → EtaleChart Y),
    (Discrete.functor W).IsCoverDense (smallEtaleTopology Y) := by
  let A := Y.presentation.U.AffineEtale
  let m (s : SmallModel.{u} A) : Y.presentation.U.Etale :=
    (Scheme.AffineEtale.Spec _).obj ((equivSmallModel A).inverse.obj s)
  let g (s : SmallModel.{u} A) : represented.obj (m s).left ⟶ Y.sheaf :=
    represented.map (m s).hom ≫ atlas Y.presentation
  let W (s : {s // IsRepresentablyEtale (g s)}) : EtaleChart Y := ⟨(m s.1).left, g s.1, s.2⟩
  refine ⟨_, W, ⟨fun V ↦ mem_smallEtaleTopology _ fun v ↦ ?_⟩⟩
  obtain ⟨Q, p, q, hp, hp', hq, w⟩ := V.exists_atlas_cover
  obtain ⟨y, rfl⟩ := hp'.surj v
  obtain ⟨O, hO, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  let t : Spec Γ(Q, O) ⟶ Y.presentation.U := hO.fromSpec ≫ q
  obtain ⟨s, ⟨e⟩⟩ : ∃ s, Nonempty (m s ≅ Scheme.Etale.mk t) :=
    ⟨(equivSmallModel A).functor.obj (Scheme.AffineEtale.mk t), ⟨(Scheme.AffineEtale.Spec _).mapIso
      ((equivSmallModel A).unitIso.symm.app (Scheme.AffineEtale.mk t))⟩⟩
  let r : (m s).left ⟶ Spec Γ(Q, O) := e.hom.left
  have hr : r ≫ t = (m s).hom := MorphismProperty.Over.w e.hom
  have : IsIso r :=
    ⟨e.inv.left, congr_arg (fun f ↦ f.left) e.hom_inv_id, congr_arg (fun f ↦ f.left) e.inv_hom_id⟩
  let k : (m s).left ⟶ V.scheme := r ≫ hO.fromSpec ≫ p
  have hk : represented.map k ≫ V.map = g s := by
    dsimp only [k, g]
    rw [← hr, ← Category.assoc r, Functor.map_comp, Category.assoc, w, ← Category.assoc,
      ← Functor.map_comp, Category.assoc]
  have hg : IsRepresentablyEtale (g s) := by
    rw [← hk]
    exact (V.ofEtale k).etale
  let a : (Discrete.functor W).obj ⟨⟨s, hg⟩⟩ ⟶ V := ⟨k, hk⟩
  refine ⟨_, a, Presieve.in_coverByImage _ _, ?_⟩
  obtain ⟨z, hz⟩ : y ∈ Set.range hO.fromSpec := by rwa [hO.range_fromSpec]
  obtain ⟨z', rfl⟩ := r.surjective z
  exact ⟨z', by simp [a, k, ← hz]⟩

end Atlas

/-! ### Geometric points of the small étale site -/

section Point

/-- The functor that sends a chart of `X` to the set of lifts of a `K`-point `x` of `X` to this
chart. -/
def chartFibre {K : Scheme.{u}} (x : represented.obj K ⟶ X.sheaf) : EtaleChart X ⥤ Type u where
  obj U := {z : K ⟶ U.scheme // represented.map z ≫ U.map = x}
  map a := ↾fun z ↦ ⟨z.1 ≫ a.schemeMap, by
    rw [Functor.map_comp, Category.assoc, a.commutes, z.2]⟩
  map_id U := by
    ext z
    exact Category.comp_id _
  map_comp a b := by
    ext z
    exact (Category.assoc _ _ _).symm

lemma isCofiltered_elements_chartFibre {K : Scheme.{u}} {x : represented.obj K ⟶ X.sheaf}
    (hx : ∃ U : EtaleChart X, Nonempty ((chartFibre x).obj U)) :
    IsCofiltered (chartFibre x).Elements where
  nonempty := by
    obtain ⟨U, ⟨z⟩⟩ := hx
    exact ⟨Functor.elementsMk _ U z⟩
  cone_objs := by
    rintro @⟨V, z⟩ @⟨W, z'⟩
    obtain ⟨Q, p, q, hp, hq, h⟩ := V.exists_isPullback_map W
    obtain ⟨l, hl, hl'⟩ := exists_lift h z.1 z'.1 (z.2.trans z'.2.symm)
    exact ⟨Functor.elementsMk _ (V.ofEtale p) ⟨l, (V.map_ofEtale p l hl).trans z.2⟩,
      ⟨V.ofEtaleHom p, Subtype.ext hl⟩, ⟨⟨q, h.w.symm⟩, Subtype.ext hl'⟩, trivial⟩
  cone_maps := by
    rintro @⟨V, z⟩ @⟨W, z'⟩ a b
    obtain ⟨V', e, l, he, hl, h⟩ := W.exists_etale_comp_eq a.hom.schemeMap b.hom.schemeMap
      (a.hom.commutes.trans b.hom.commutes.symm) z.1
      (congr_arg Subtype.val (a.map_val.trans b.map_val.symm))
    exact ⟨Functor.elementsMk _ (V.ofEtale e) ⟨l, (V.map_ofEtale e l hl).trans z.2⟩,
      ⟨V.ofEtaleHom e, Subtype.ext hl⟩, Functor.Elements.Hom.ext (EtaleChart.hom_ext h)⟩

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x : represented.obj (Spec (.of Ω)) ⟶ X.sheaf}

lemma exists_chartFibre_map_eq {U : EtaleChart X} {R : Sieve U} (hR : R ∈ smallEtaleTopology X U)
    (z : (chartFibre x).obj U) :
    ∃ (V : EtaleChart X) (a : V ⟶ U) (_ : R a) (y : (chartFibre x).obj V),
      (chartFibre x).map a y = z := by
  have : (chartForget X).IsContinuous (smallEtaleTopology X) Scheme.etaleTopology :=
    inferInstanceAs ((chartForget X).IsContinuous ((chartForget X).inducedTopology _) _)
  obtain ⟨T, _, ⟨V, a, t, ha, rfl⟩, (y : Spec (.of Ω) ⟶ T), hy⟩ :=
    (Scheme.geometricFiber Ω).jointly_surjective _
      ((CoverPreserving.of_isContinuous (chartForget X) _ Scheme.etaleTopology).cover_preserve hR)
      z.1
  have h : (y ≫ t) ≫ a.schemeMap = z.1 := (Category.assoc _ _ _).trans hy
  refine ⟨V, a, ha, ⟨y ≫ t, ?_⟩, Subtype.ext h⟩
  rw [← a.commutes, ← Category.assoc, ← Functor.map_comp]
  exact (congr_arg (fun g ↦ represented.map g ≫ U.map) h).trans z.2

lemma initiallySmall_elements_chartFibre
    (hx : ∃ U : EtaleChart X, Nonempty ((chartFibre x).obj U)) :
    InitiallySmall.{u} (chartFibre x).Elements := by
  have := isCofiltered_elements_chartFibre hx
  obtain ⟨ι, W, hW⟩ := exists_small_dense X
  have key {U : EtaleChart X} (z : (chartFibre x).obj U) :
      ∃ (i : ι) (z' : (chartFibre x).obj (W i)) (a : W i ⟶ U), (chartFibre x).map a z' = z := by
    obtain ⟨V, c, ⟨s⟩, y, rfl⟩ := exists_chartFibre_map_eq (hW.is_cover U) z
    obtain ⟨i, a, b, rfl⟩ : ∃ (i : ι) (a : V ⟶ W i) (b : W i ⟶ U), a ≫ b = c :=
      ⟨s.obj.as, s.lift, s.map, s.fac⟩
    exact ⟨i, (chartFibre x).map a y, b, Subtype.ext (Category.assoc _ _ _)⟩
  let G (q : Σ i, (chartFibre x).obj (W i)) : (chartFibre x).Elements :=
    Functor.elementsMk _ (W q.1) q.2
  refine initiallySmall_of_essentiallySmall_weakly_initial_objectProperty
    (ObjectProperty.ofObj G) ?_
  rintro @⟨U, z⟩
  obtain ⟨i, z', a, ha⟩ := key z
  exact ⟨_, ObjectProperty.ofObj_apply G ⟨i, z'⟩, ⟨⟨a, ha⟩⟩⟩

/-- A geometric point of an algebraic space that lifts to a chart, as a point of the small étale
site. -/
noncomputable abbrev geometricPoint (x : represented.obj (Spec (.of Ω)) ⟶ X.sheaf)
    (hx : ∃ U : EtaleChart X, Nonempty ((chartFibre x).obj U)) : (smallEtaleTopology X).Point where
  fiber := chartFibre x
  isCofiltered := isCofiltered_elements_chartFibre hx
  initiallySmall := initiallySmall_elements_chartFibre hx
  jointly_surjective _ hR z := exists_chartFibre_map_eq hR z

end Point

/-! ### Lifts of a point to the chart squares of a morphism -/

section Lift

variable {f : X ⟶ Y} {K : Scheme.{u}} {x : represented.obj K ⟶ X.sheaf}

variable (f x) in
/-- A chart square of `f` over a chart `V` of `Y`, with a lift of a point `x` of `X` to its source
that maps to a given lift `y` of `f(x)` to `V`. -/
structure Lift (V : EtaleChart Y) (y : (chartFibre (x ≫ sheafMap f)).obj V) where
  source : EtaleChart X
  schemeMap : source.scheme ⟶ V.scheme
  commutes : source.map ≫ f = represented.map schemeMap ≫ V.map
  point : (chartFibre x).obj source
  map_point : point.1 ≫ schemeMap = y.1

namespace Lift

/-- The chart square of a lift. -/
def chart {V : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V} (L : Lift f x V y) :
    PullbackChart f where
  source := L.source
  target := V
  schemeMap := L.schemeMap
  commutes := L.commutes

variable (f) in
/-- The composition of a lift with a morphism of charts of `Y`. -/
def push {V V' : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V} (L : Lift f x V y)
    (a : V ⟶ V') : Lift f x V' ((chartFibre (x ≫ sheafMap f)).map a y) where
  source := L.source
  schemeMap := L.schemeMap ≫ a.schemeMap
  commutes := by rw [Functor.map_comp, Category.assoc, a.commutes, L.commutes]
  point := L.point
  map_point := by
    rw [← Category.assoc, L.map_point]
    rfl

lemma nonempty (hx : ∃ U : EtaleChart X, Nonempty ((chartFibre x).obj U)) (V : EtaleChart Y)
    (y : (chartFibre (x ≫ sheafMap f)).obj V) : Nonempty (Lift f x V y) := by
  obtain ⟨U, ⟨z⟩⟩ := hx
  obtain ⟨Q, p, q, hq, hQ⟩ := V.exists_isPullback (U.map ≫ f)
  obtain ⟨l, hl, hl'⟩ := exists_lift hQ y.1 z.1 (by
    rw [y.2, ← Category.assoc, z.2]
    rfl)
  exact ⟨⟨U.ofEtale q, p, (Category.assoc _ _ _).trans hQ.w.symm,
    ⟨l, (U.map_ofEtale q l hl').trans z.2⟩, hl⟩⟩

/-- A function on the lifts over a given point is constant if it is invariant under refinement. -/
lemma eq_of_refinement {β : Sort*} {V : EtaleChart Y}
    {y : (chartFibre (x ≫ sheafMap f)).obj V} (F : Lift f x V y → β)
    (hF : ∀ (L L' : Lift f x V y) (a : L.source ⟶ L'.source),
      a.schemeMap ≫ L'.schemeMap = L.schemeMap → (chartFibre x).map a L.point = L'.point →
        F L = F L') (L₁ L₂ : Lift f x V y) : F L₁ = F L₂ := by
  obtain ⟨Q, p, q, hp, hq, hQ⟩ := L₁.source.exists_isPullback_map L₂.source
  obtain ⟨l, hl, hl'⟩ :=
    exists_lift hQ L₁.point.1 L₂.point.1 (L₁.point.2.trans L₂.point.2.symm)
  obtain ⟨W, e, z, he, hz, hW⟩ :=
    V.exists_etale_comp_eq (p ≫ L₁.schemeMap) (q ≫ L₂.schemeMap) (by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← L₁.commutes,
        ← L₂.commutes, ← Category.assoc, ← Category.assoc, hQ.w]) l (by
      rw [← Category.assoc, ← Category.assoc, hl, hl', L₁.map_point, L₂.map_point])
  have hz₁ : z ≫ e ≫ p = L₁.point.1 := by rw [← Category.assoc, hz, hl]
  have hz₂ : z ≫ e ≫ q = L₂.point.1 := by rw [← Category.assoc, hz, hl']
  have hWQ : represented.map (e ≫ q) ≫ L₂.source.map =
      represented.map (e ≫ p) ≫ L₁.source.map := by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hQ.w]
  let U := L₁.source.ofEtale (e ≫ p)
  let L : Lift f x V y :=
    { source := U
      schemeMap := (e ≫ p) ≫ L₁.schemeMap
      commutes := by
        rw [Functor.map_comp, Category.assoc, ← L₁.commutes, ← Category.assoc]
        rfl
      point := ⟨z, (L₁.source.map_ofEtale _ z hz₁).trans L₁.point.2⟩
      map_point := (Category.assoc _ _ _).symm.trans
        ((congr_arg (· ≫ L₁.schemeMap) hz₁).trans L₁.map_point) }
  exact (hF L L₁ (L₁.source.ofEtaleHom _) rfl (Subtype.ext hz₁)).symm.trans
    (hF L L₂ (⟨e ≫ q, hWQ⟩ : U ⟶ L₂.source)
      ((Category.assoc _ _ _).trans (hW.symm.trans (Category.assoc _ _ _).symm)) (Subtype.ext hz₂))

end Lift

/-- The image of a lift of a point under a chart square. -/
def chartPoint (C : PullbackChart f) (z : (chartFibre x).obj C.source) :
    (chartFibre (x ≫ sheafMap f)).obj C.target :=
  ⟨z.1 ≫ C.schemeMap, by
    rw [Functor.map_comp, Category.assoc, ← C.commutes, ← Category.assoc, z.2]
    rfl⟩

/-- The lift given by a chart square and a lift of a point to its source. -/
def chartLift (C : PullbackChart f) (z : (chartFibre x).obj C.source) :
    Lift f x C.target (chartPoint C z) where
  source := C.source
  schemeMap := C.schemeMap
  commutes := C.commutes
  point := z
  map_point := rfl

lemma map_chartPoint {C C' : PullbackChart f} (h : PullbackChartHom C C')
    (z : (chartFibre x).obj C.source) :
    (chartFibre (x ≫ sheafMap f)).map h.target (chartPoint C z) =
      chartPoint C' ((chartFibre x).map h.source z) := by
  apply Subtype.ext
  change (z.1 ≫ C.schemeMap) ≫ h.target.schemeMap = (z.1 ≫ h.source.schemeMap) ≫ C'.schemeMap
  rw [Category.assoc, Category.assoc, h.commutes]

end Lift

/-! ### Compatible local maps as additive maps -/

section LocalMap

variable [SiteSource X] [SiteSource Y] {f : X ⟶ Y} {M : Modules Y} {N : Modules X}

namespace CompatibleLocalMaps

/-- The additive map of a compatible family at a chart square. -/
noncomputable def localMap (α : CompatibleLocalMaps f M N) (C : PullbackChart f) :
    M.val.obj (op C.target) →+ N.val.obj (op C.source) :=
  (α.map C).hom.toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
lemma localMap_smul (α : CompatibleLocalMaps f M N) (C : PullbackChart f)
    (r : (structureRing Y).obj.obj (op C.target)) (m : M.val.obj (op C.target)) :
    α.localMap C (r • m) =
      (show (structureRing X).obj.obj (op C.source) from C.ringMap r) • α.localMap C m :=
  (α.map C).hom.map_smul r m

lemma localMap_map (α : CompatibleLocalMaps f M N) {C C' : PullbackChart f}
    (h : PullbackChartHom C C') (m : M.val.obj (op C'.target)) :
    α.localMap C (M.val.map h.target.op m) = N.val.map h.source.op (α.localMap C' m) :=
  ConcreteCategory.congr_hom (α.naturality C C' h) m

set_option backward.isDefEq.respectTransparency false in
/-- The compatible family given by semilinear additive maps. -/
noncomputable def ofLocalMap
    (φ : ∀ C : PullbackChart f, M.val.obj (op C.target) →+ N.val.obj (op C.source))
    (hφ : ∀ (C : PullbackChart f) (r : (structureRing Y).obj.obj (op C.target))
      (m : M.val.obj (op C.target)), φ C (r • m) =
        (show (structureRing X).obj.obj (op C.source) from C.ringMap r) • φ C m)
    (hφ' : ∀ (C C' : PullbackChart f) (h : PullbackChartHom C C') (m : M.val.obj (op C'.target)),
      φ C (M.val.map h.target.op m) = N.val.map h.source.op (φ C' m)) :
    CompatibleLocalMaps f M N where
  map C := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars C.ringMap.hom).obj
      (N.val.obj (op C.source))) { φ C with map_smul' := hφ C }
  naturality C C' h := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ hφ' C C' h m)

set_option backward.isDefEq.respectTransparency false in
lemma ext_localMap {α β : CompatibleLocalMaps f M N}
    (h : ∀ C m, α.localMap C m = β.localMap C m) : α = β := by
  cases α with | _ a ha
  cases β with | _ b hb
  obtain rfl : a = b := by
    funext C
    ext m
    exact h C m
  rfl

end CompatibleLocalMaps

namespace ModulePullbackSource

variable (P : ModulePullbackSource f)

lemma localMap_homEquiv (a : P.functor.obj M ⟶ N) (C : PullbackChart f)
    (m : M.val.obj (op C.target)) :
    (P.homEquiv M N a).localMap C m = a.val.app _ ((P.unit M).localMap C m) :=
  ConcreteCategory.congr_hom (P.hom_formula M N a C) m

lemma localMap_unit {M' : Modules Y} (a : M ⟶ M') (C : PullbackChart f)
    (m : M.val.obj (op C.target)) :
    (P.unit M').localMap C (a.val.app _ m) =
      (P.functor.map a).val.app _ ((P.unit M).localMap C m) :=
  ConcreteCategory.congr_hom (P.unit_naturality M M' a C) m

end ModulePullbackSource

end LocalMap

/-! ### Compatible local maps to a skyscraper sheaf -/

section Skyscraper

variable [SiteSource X] {f : X ⟶ Y} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {x : represented.obj (Spec (.of Ω)) ⟶ X.sheaf}
  (hx : ∃ U : EtaleChart X, Nonempty ((chartFibre x).obj U))

/-- The stalk of the structure sheaf at a geometric point. -/
noncomputable abbrev stalkRing : RingCat.{u} :=
  (geometricPoint x hx).ringStalk (structureRing X)

/-- The germ at a geometric point of a function on a chart. -/
noncomputable abbrev ringGerm {U : EtaleChart X} (z : (chartFibre x).obj U) :
    (structurePresheaf X).obj (op U) ⟶ stalkRing hx :=
  (geometricPoint x hx).toPresheafFiber U z (structurePresheaf X)

/-- The skyscraper sheaf at a geometric point. -/
noncomputable abbrev sky (D : ModuleCat.{u} (stalkRing hx)) : Modules X :=
  ((geometricPoint x hx).moduleSkyscraper (structureRing X)).obj D

/-- The sections of a skyscraper sheaf over a chart are the functions on the lifts of the point. -/
noncomputable abbrev skySections (D : ModuleCat.{u} (stalkRing hx)) (U : EtaleChart X) :
    (sky hx D).val.obj (op U) ≃+ ((chartFibre x).obj U → D) :=
  (geometricPoint x hx).moduleSkyscraperSections (structureRing X) D U

/-- The map induced on global functions by a morphism of schemes. -/
noncomputable abbrev sectionMap {S T : Scheme.{u}} (g : S ⟶ T) :
    (forget₂ CommRingCat RingCat).obj (Scheme.Γ.obj (op T)) ⟶
      (forget₂ CommRingCat RingCat).obj (Scheme.Γ.obj (op S)) :=
  (forget₂ CommRingCat RingCat).map (Scheme.Γ.map g.op)

lemma sectionMap_comp {S T T' : Scheme.{u}} (g : S ⟶ T) (h : T ⟶ T') :
    sectionMap (g ≫ h) = sectionMap h ≫ sectionMap g := by
  dsimp only [sectionMap]
  rw [op_comp, Functor.map_comp, Functor.map_comp]

/-- The pullback of a function on a chart of `Y` along a lift, followed by the germ map. -/
noncomputable def Lift.ringGerm {V : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (L : Lift f x V y) : (structurePresheaf Y).obj (op V) ⟶ stalkRing hx :=
  L.chart.ringMap ≫ AlgebraicSpaceComplexSourceSites.ringGerm hx L.point

lemma Lift.ringGerm_eq {V : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (L₁ L₂ : Lift f x V y) : L₁.ringGerm hx = L₂.ringGerm hx := by
  refine Lift.eq_of_refinement _ (fun L L' a ha hz ↦ ?_) L₁ L₂
  dsimp only [Lift.ringGerm]
  rw [← hz]
  refine Eq.trans ?_ (congr_arg (L'.chart.ringMap ≫ ·)
    ((geometricPoint x hx).toPresheafFiber_w a L.point (structurePresheaf X)))
  refine Eq.trans (congr_arg (· ≫ _) ?_) (Category.assoc _ _ _)
  exact (congr_arg (sectionMap ·) ha.symm).trans (sectionMap_comp a.schemeMap L'.schemeMap)

lemma Lift.ringGerm_push {V V' : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (L : Lift f x V y) (a : V ⟶ V') :
    (L.push f a).ringGerm hx = (structurePresheaf Y).map a.op ≫ L.ringGerm hx :=
  (congr_arg (· ≫ AlgebraicSpaceComplexSourceSites.ringGerm hx L.point)
    (sectionMap_comp L.schemeMap a.schemeMap)).trans (Category.assoc _ _ _)

/-- A chosen lift. -/
noncomputable def someLift {V : EtaleChart Y} (y : (chartFibre (x ≫ sheafMap f)).obj V) :
    Lift f x V y :=
  Classical.choice (Lift.nonempty hx V y)

variable [SiteSource Y]
  (hy : ∃ V : EtaleChart Y, Nonempty ((chartFibre (x ≫ sheafMap f)).obj V))

variable (f) in
/-- The map induced by `f` on the stalks of the structure sheaves at a geometric point. -/
noncomputable def stalkRingMap : stalkRing hy ⟶ stalkRing hx :=
  (geometricPoint (x ≫ sheafMap f) hy).presheafFiberDesc
    (fun _ y ↦ (someLift hx y).ringGerm hx)
    (fun _ _ a _ ↦ (Lift.ringGerm_push hx _ a).symm.trans (Lift.ringGerm_eq hx _ _))

lemma ringGerm_stalkRingMap {V : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (L : Lift f x V y) : ringGerm hy y ≫ stalkRingMap f hx hy = L.ringGerm hx :=
  ((geometricPoint (x ≫ sheafMap f) hy).toPresheafFiber_presheafFiberDesc _ _ V y).trans
    (Lift.ringGerm_eq hx _ _)

/-- A module over the stalk of the structure sheaf of `X`, as a module over the stalk of the
structure sheaf of `Y`. -/
noncomputable abbrev restrictStalk (D : ModuleCat.{u} (stalkRing hx)) :
    ModuleCat.{u} (stalkRing hy) :=
  (ModuleCat.restrictScalars (stalkRingMap f hx hy).hom).obj D

variable {hx} {M : Modules Y} {D : ModuleCat.{u} (stalkRing hx)}

/-- The value of a compatible family of maps to a skyscraper sheaf at a lift. -/
noncomputable def Lift.eval {V : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (L : Lift f x V y) (α : CompatibleLocalMaps f M (sky hx D)) : M.val.obj (op V) →+ D :=
  (Pi.evalAddMonoidHom (fun _ ↦ D) L.point).comp
    ((skySections hx D L.source).toAddMonoidHom.comp (α.localMap L.chart))

lemma Lift.eval_push {V V' : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (α : CompatibleLocalMaps f M (sky hx D)) (L : Lift f x V y) (a : V ⟶ V')
    (m : M.val.obj (op V')) : (L.push f a).eval α m = L.eval α (M.val.map a.op m) := by
  have h := α.localMap_map (C := L.chart) (C' := (L.push f a).chart)
    ⟨𝟙 _, a, Category.id_comp _⟩ m
  have e : (chartFibre x).map (𝟙 L.source) L.point = L.point :=
    ConcreteCategory.congr_hom ((chartFibre x).map_id L.source) L.point
  refine Eq.trans ?_ (congr_arg (fun s ↦ skySections hx D L.source s L.point) h).symm
  refine Eq.trans ?_ ((geometricPoint x hx).moduleSkyscraperSections_map _ _ _).symm
  exact congr_arg (skySections hx D L.source (α.localMap (L.push f a).chart m)) e.symm

lemma Lift.eval_eq {V : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (α : CompatibleLocalMaps f M (sky hx D)) (L₁ L₂ : Lift f x V y) (m : M.val.obj (op V)) :
    L₁.eval α m = L₂.eval α m := by
  refine Lift.eq_of_refinement (fun L ↦ L.eval α m) (fun L L' a ha hz ↦ ?_) L₁ L₂
  have h := α.localMap_map (C := L.chart) (C' := L'.chart)
    ⟨a, 𝟙 V, ha.trans (Category.comp_id _).symm⟩ m
  have e : M.val.map (𝟙 V).op m = m := ConcreteCategory.congr_hom (M.val.presheaf.map_id (op V)) m
  refine (congr_arg (L.eval α) e).symm.trans ?_
  refine (congr_arg (fun s ↦ skySections hx D L.source s L.point) h).trans ?_
  refine ((geometricPoint x hx).moduleSkyscraperSections_map _ _ _).trans ?_
  exact congr_arg (skySections hx D L'.source (α.localMap L'.chart m)) hz

lemma Lift.eval_smul {V : EtaleChart Y} {y : (chartFibre (x ≫ sheafMap f)).obj V}
    (α : CompatibleLocalMaps f M (sky hx D)) (L : Lift f x V y)
    (r : (structureRing Y).obj.obj (op V)) (m : M.val.obj (op V)) :
    L.eval α (r • m) = L.ringGerm hx r • L.eval α m :=
  (congr_arg (fun s ↦ skySections hx D L.source s L.point) (α.localMap_smul L.chart r m)).trans
    ((geometricPoint x hx).moduleSkyscraperSections_smul _ _ _)

/-- The section of a skyscraper sheaf on `Y` given by a compatible family of maps to a skyscraper
sheaf on `X`. -/
noncomputable def toSkyApp (α : CompatibleLocalMaps f M (sky hx D)) (V : EtaleChart Y) :
    M.val.obj (op V) →+ (sky hy (restrictStalk hx hy D)).val.obj (op V) :=
  (skySections hy (restrictStalk hx hy D) V).symm.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun m y ↦ (someLift hx y).eval α m) fun _ _ ↦ funext fun _ ↦ map_add _ _ _)

lemma skySections_toSkyApp (α : CompatibleLocalMaps f M (sky hx D)) {V : EtaleChart Y}
    {y : (chartFibre (x ≫ sheafMap f)).obj V} (L : Lift f x V y) (m : M.val.obj (op V)) :
    skySections hy (restrictStalk hx hy D) V (toSkyApp hy α V m) y = L.eval α m :=
  (congr_fun ((skySections hy (restrictStalk hx hy D) V).apply_symm_apply _) y).trans
    (Lift.eval_eq α _ L m)

lemma toSkyApp_map (α : CompatibleLocalMaps f M (sky hx D)) {V V' : EtaleChart Y} (a : V ⟶ V')
    (m : M.val.obj (op V')) : toSkyApp hy α V (M.val.map a.op m) =
      (sky hy (restrictStalk hx hy D)).val.map a.op (toSkyApp hy α V' m) := by
  refine (skySections hy (restrictStalk hx hy D) V).injective (funext fun y ↦ ?_)
  refine (skySections_toSkyApp hy α (someLift hx y) _).trans ?_
  refine (Lift.eval_push α (someLift hx y) a m).symm.trans ?_
  exact (skySections_toSkyApp hy α _ m).symm.trans
    ((geometricPoint _ hy).moduleSkyscraperSections_map a _ y).symm

lemma toSkyApp_smul (α : CompatibleLocalMaps f M (sky hx D)) {V : EtaleChart Y}
    (r : (structureRing Y).obj.obj (op V)) (m : M.val.obj (op V)) :
    toSkyApp hy α V (r • m) = r • toSkyApp hy α V m := by
  refine (skySections hy (restrictStalk hx hy D) V).injective (funext fun y ↦ ?_)
  refine (skySections_toSkyApp hy α (someLift hx y) _).trans ?_
  refine (Lift.eval_smul α (someLift hx y) r m).trans ?_
  refine Eq.trans ?_ ((geometricPoint _ hy).moduleSkyscraperSections_smul
    (A := restrictStalk hx hy D) r (toSkyApp hy α V m) y).symm
  rw [← ringGerm_stalkRingMap hx hy]
  exact congr_arg (stalkRingMap f hx hy (ringGerm hy y r) • ·)
    (skySections_toSkyApp hy α (someLift hx y) m).symm

/-- The morphism to a skyscraper sheaf on `Y` given by a compatible family of maps to a skyscraper
sheaf on `X`. -/
noncomputable def toSky (α : CompatibleLocalMaps f M (sky hx D)) :
    M ⟶ sky hy (restrictStalk hx hy D) :=
  ⟨homMk
    { app V := AddCommGrpCat.ofHom (toSkyApp hy α V.unop)
      naturality _ _ a :=
        AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ toSkyApp_map hy α a.unop m) }
    fun _ r m ↦ toSkyApp_smul hy α r m⟩

lemma skySections_toSky (α : CompatibleLocalMaps f M (sky hx D)) {V : EtaleChart Y}
    {y : (chartFibre (x ≫ sheafMap f)).obj V} (L : Lift f x V y) (m : M.val.obj (op V)) :
    skySections hy _ V ((toSky hy α).val.app (op V) m) y = L.eval α m :=
  skySections_toSkyApp hy α L m

/-- The section of a skyscraper sheaf on `X` over the source of a chart square given by a morphism
to a skyscraper sheaf on `Y`. -/
noncomputable def ofSkyApp (β : M ⟶ sky hy (restrictStalk hx hy D)) (C : PullbackChart f) :
    M.val.obj (op C.target) →+ (sky hx D).val.obj (op C.source) :=
  (skySections hx D C.source).symm.toAddMonoidHom.comp (AddMonoidHom.mk'
    (fun m z ↦ skySections hy (restrictStalk hx hy D) C.target (β.val.app _ m) (chartPoint C z))
    fun m m' ↦ funext fun z ↦ by
      rw [map_add, map_add]
      rfl)

lemma skySections_ofSkyApp (β : M ⟶ sky hy (restrictStalk hx hy D)) (C : PullbackChart f)
    (m : M.val.obj (op C.target)) (z : (chartFibre x).obj C.source) :
    skySections hx D C.source (ofSkyApp hy β C m) z =
      skySections hy (restrictStalk hx hy D) C.target (β.val.app _ m) (chartPoint C z) :=
  congr_fun ((skySections hx D C.source).apply_symm_apply _) z

/-- The compatible family of maps to a skyscraper sheaf on `X` given by a morphism to a skyscraper
sheaf on `Y`. -/
noncomputable def ofSky (β : M ⟶ sky hy (restrictStalk hx hy D)) :
    CompatibleLocalMaps f M (sky hx D) :=
  .ofLocalMap (ofSkyApp hy β)
    (fun C r m ↦ (skySections hx D C.source).injective (funext fun z ↦ by
      refine (skySections_ofSkyApp hy β C _ z).trans ?_
      refine Eq.trans ?_ ((geometricPoint _ hx).moduleSkyscraperSections_smul (A := D) _
        (ofSkyApp hy β C m) z).symm
      refine (congr_arg (fun s ↦ skySections hy (restrictStalk hx hy D) C.target s (chartPoint C z))
        (map_smul (β.val.app (op C.target)).hom r m)).trans ?_
      refine ((geometricPoint _ hy).moduleSkyscraperSections_smul
        (A := restrictStalk hx hy D) r _ _).trans ?_
      refine Eq.trans ?_ (congr_arg (fun d : D ↦ ringGerm hx z (C.ringMap r) • d)
        (skySections_ofSkyApp hy β C m z)).symm
      exact congr_arg (fun g : (structurePresheaf Y).obj (op C.target) ⟶ stalkRing hx ↦
        (g r • (show D from skySections hy (restrictStalk hx hy D) C.target (β.val.app _ m)
          (chartPoint C z)) : D)) (ringGerm_stalkRingMap hx hy (chartLift C z))))
    (fun C C' h m ↦ (skySections hx D C.source).injective (funext fun z ↦ by
      refine (skySections_ofSkyApp hy β C _ z).trans ?_
      refine (congr_arg (fun s ↦ skySections hy (restrictStalk hx hy D) C.target s (chartPoint C z))
        (naturality_apply β.val h.target.op m)).trans ?_
      refine ((geometricPoint _ hy).moduleSkyscraperSections_map _ _ _).trans ?_
      refine Eq.trans ?_ ((geometricPoint _ hx).moduleSkyscraperSections_map _ _ _).symm
      refine Eq.trans ?_ (skySections_ofSkyApp hy β C' m _).symm
      exact congr_arg (skySections hy (restrictStalk hx hy D) C'.target (β.val.app _ m))
        (map_chartPoint h z)))

end Skyscraper

/-! ### Exactness of the inverse image on relatively K-projective complexes -/

section Exactness

variable [SiteSource X] [SiteSource Y] {f : X ⟶ Y}

/-- An extension property of morphisms from the inverse image to a skyscraper sheaf on `X`, from
the same extension property for skyscraper sheaves on `Y`. -/
lemma exists_map_comp_eq_of_sky {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {x : represented.obj (Spec (.of Ω)) ⟶ X.sheaf}
    (hx : ∃ U : EtaleChart X, Nonempty ((chartFibre x).obj U)) (P : ModulePullbackSource f)
    {M₀ M₁ M₂ : Modules Y} (d₀ : M₀ ⟶ M₁) (d₁ : M₁ ⟶ M₂)
    (H : ∀ (hy : ∃ V : EtaleChart Y, Nonempty ((chartFibre (x ≫ sheafMap f)).obj V))
      (D : ModuleCat.{u} (stalkRing hy)) (v : M₁ ⟶ sky hy D), d₀ ≫ v = 0 → ∃ w, d₁ ≫ w = v)
    {D : ModuleCat.{u} (stalkRing hx)} (t : P.functor.obj M₁ ⟶ sky hx D)
    (ht : P.functor.map d₀ ≫ t = 0) : ∃ w, P.functor.map d₁ ≫ w = t := by
  by_cases hy : ∃ V : EtaleChart Y, Nonempty ((chartFibre (x ≫ sheafMap f)).obj V)
  · let α := P.homEquiv _ _ t
    obtain ⟨w, hw⟩ := H hy _ (toSky hy α) (by
      apply SheafOfModules.hom_ext
      ext ⟨V⟩ m
      refine (skySections hy (restrictStalk hx hy D) V).injective (funext fun y ↦ ?_)
      refine (skySections_toSky hy α (someLift hx y) (d₀.val.app _ m)).trans ?_
      let C := (someLift hx y).chart
      refine (congr_arg (fun s ↦ skySections hx D C.source s (someLift hx y).point)
        ((P.localMap_homEquiv t C (d₀.val.app _ m)).trans
          ((congr_arg (t.val.app _) (P.localMap_unit d₀ C m)).trans
            (congr_arg (fun g ↦ g.val.app _ ((P.unit M₀).localMap C m)) ht)))).trans ?_
      exact (congr_fun (map_zero (skySections hx D C.source)) _).trans
        (congr_fun (map_zero (skySections hy (restrictStalk hx hy D) V)) y).symm)
    refine ⟨(P.homEquiv _ _).symm (ofSky hy w), (P.homEquiv _ _).injective ?_⟩
    refine CompatibleLocalMaps.ext_localMap fun C m ↦
      (skySections hx D C.source).injective (funext fun z ↦ ?_)
    let w' := (P.homEquiv _ _).symm (ofSky hy w)
    have h : (P.homEquiv _ _ (P.functor.map d₁ ≫ w')).localMap C m =
        (ofSky hy w).localMap C (d₁.val.app _ m) := by
      refine (P.localMap_homEquiv (P.functor.map d₁ ≫ w') C m).trans ?_
      refine (congr_arg (w'.val.app _) (P.localMap_unit d₁ C m)).symm.trans ?_
      refine (P.localMap_homEquiv w' C (d₁.val.app _ m)).symm.trans ?_
      exact congr_arg (fun β ↦ CompatibleLocalMaps.localMap β C (d₁.val.app _ m))
        ((P.homEquiv _ _).apply_symm_apply _)
    refine (congr_arg (fun s ↦ skySections hx D C.source s z) h).trans ?_
    refine (skySections_ofSkyApp hy w C _ z).trans ?_
    refine Eq.trans ?_ (skySections_toSky hy α (chartLift C z) m)
    exact congr_arg (fun g ↦ skySections hy (restrictStalk hx hy D) C.target
      (g.val.app (op C.target) m) (chartPoint C z)) hw
  · refine ⟨0, (P.homEquiv _ _).injective ?_⟩
    refine CompatibleLocalMaps.ext_localMap fun C m ↦
      (skySections hx D C.source).injective (funext fun z ↦ ?_)
    exact (hy ⟨C.target, ⟨chartPoint C z⟩⟩).elim

/-- A section of a sheaf of modules that vanishes locally is zero. -/
lemma eq_zero_of_locally_eq_zero (M : Modules X) {U : EtaleChart X} (s : M.val.obj (op U))
    (hs : ∀ u : U.scheme, ∃ (V : EtaleChart X) (a : V ⟶ U),
      M.val.map a.op s = 0 ∧ u ∈ Set.range a.schemeMap) : s = 0 := by
  let S := Sieve.generate fun V (a : V ⟶ U) ↦ M.val.map a.op s = 0
  refine M.isSheaf.isSeparated U S (mem_smallEtaleTopology S fun u ↦ ?_) _ _ ?_
  · obtain ⟨V, a, ha, hu⟩ := hs u
    exact ⟨V, a, Sieve.le_generate _ _ _ ha, hu⟩
  · rintro V _ ⟨W, b, a, ha, rfl⟩
    have h (t : M.val.obj (op U)) : M.val.presheaf.map (b ≫ a).op t =
        M.val.presheaf.map b.op (M.val.map a.op t) := by
      rw [op_comp, Functor.map_comp]
      rfl
    exact (h s).trans ((congr_arg (M.val.presheaf.map b.op) (Eq.trans ha
      (map_zero (M.val.map a.op).hom).symm)).trans (h 0).symm)

/-- A section of a sheaf of modules is zero if its germs at all geometric points are zero. -/
lemma eq_zero_of_germ_eq_zero (M : Modules X) {U : EtaleChart X} (s : M.val.obj (op U))
    (hs : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.scheme),
      (geometricPoint (represented.map z ≫ U.map) ⟨U, ⟨z, rfl⟩⟩).moduleGerm M
        (U := U) ⟨z, rfl⟩ s = 0) : s = 0 := by
  refine eq_zero_of_locally_eq_zero M s fun u ↦ ?_
  let Ω := AlgebraicClosure (U.scheme.residueField u)
  let z : Spec (.of Ω) ⟶ U.scheme :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.scheme.residueField u) Ω)) ≫
      U.scheme.fromSpecResidueField u
  obtain ⟨V, a, z', hz, ha⟩ :=
    (GrothendieckTopology.Point.moduleGerm_eq_zero_iff _ _ _ _).1 (hs Ω z)
  refine ⟨V, a, ha, z'.1 default, ?_⟩
  have h : z'.1 ≫ a.schemeMap = z := congr_arg Subtype.val hz
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _

/-- A criterion for the exactness of a short complex of sheaves of modules in terms of morphisms to
skyscraper sheaves. -/
lemma exact_of_sky (S : ShortComplex (Modules X))
    (H : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : represented.obj (Spec (.of Ω)) ⟶ X.sheaf)
      (hx : ∃ U : EtaleChart X, Nonempty ((chartFibre x).obj U)) (D : ModuleCat.{u} (stalkRing hx))
      (t : S.X₂ ⟶ sky hx D), S.f ≫ t = 0 → ∃ w, S.g ≫ w = t) : S.Exact := by
  rw [S.exact_iff_mono_fromOpcycles]
  have key {U : EtaleChart X} (s : S.opcycles.val.obj (op U))
      (hs : S.fromOpcycles.val.app _ s = 0) : s = 0 := by
    refine eq_zero_of_germ_eq_zero _ s fun Ω _ _ z ↦ ?_
    have hx : ∃ V : EtaleChart X, Nonempty ((chartFibre (represented.map z ≫ U.map)).obj V) :=
      ⟨U, ⟨z, rfl⟩⟩
    let Φ := geometricPoint _ hx
    let ν : S.opcycles ⟶ sky hx _ :=
      (Φ.moduleStalkAdjunction (structureRing X)).unit.app S.opcycles
    obtain ⟨w, hw⟩ := H Ω _ hx _ (S.pOpcycles ≫ ν) (by rw [S.f_pOpcycles_assoc, zero_comp])
    have hν : S.fromOpcycles ≫ w = ν := by
      rw [← cancel_epi S.pOpcycles, S.p_fromOpcycles_assoc, hw]
    have hνs : ν.val.app (op U) s = 0 :=
      (congr_arg (fun g ↦ g.val.app (op U) s) hν).symm.trans
        ((congr_arg (w.val.app (op U)) hs).trans (map_zero (w.val.app (op U)).hom))
    refine (Φ.moduleSkyscraperSections_unit_app S.opcycles s ⟨z, rfl⟩).symm.trans ?_
    exact (congr_arg (fun t ↦ skySections hx _ U t ⟨z, rfl⟩) hνs).trans
      (congr_fun (map_zero (skySections hx _ U)) _)
  refine Preadditive.mono_of_cancel_zero _ fun g hg ↦ SheafOfModules.hom_ext ?_
  ext ⟨U⟩ m
  exact key _ (congr_arg (fun h ↦ h.val.app (op U) m) hg)

/-- The skyscraper sheaves of the stalks of an acyclic complex of sheaves of modules form a complex
that is acyclic relative to the free sheaves of modules on the objects of the site. -/
lemma isHomAcyclic_skyscraper {C : Type*} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (Φ : J.Point) {ι : Type*} (W : ι → C)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (hK : K.Acyclic) :
    CochainComplex.IsHomAcyclic (fun i ↦ SheafOfModules.freeYoneda R (W i))
      (((Φ.moduleStalk R ⋙ Φ.moduleSkyscraper R).mapHomologicalComplex _).obj K) := by
  refine (CochainComplex.isHomAcyclic_iff _ _).2 fun i n z hz ↦ ?_
  let F := Φ.moduleStalk R
  let G := Φ.moduleSkyscraper R
  have hex : ((F.mapHomologicalComplex _).obj K).ExactAt (n + 1) := (hK (n + 1)).map F
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  -- the function on the fibre of `W i` given by a morphism to a skyscraper sheaf
  let φ (m : ℤ) (z : SheafOfModules.freeYoneda R (W i) ⟶ G.obj (F.obj (K.X m))) :=
    Φ.moduleSkyscraperSections R (F.obj (K.X m)) (W i) (SheafOfModules.freeYonedaEquiv R z)
  have hφ (a b : ℤ) (z : SheafOfModules.freeYoneda R (W i) ⟶ G.obj (F.obj (K.X a)))
      (x : Φ.fiber.obj (W i)) :
      φ b (z ≫ G.map (F.map (K.d a b))) x = F.map (K.d a b) (φ a z x) :=
    (congr_arg (fun s ↦ Φ.moduleSkyscraperSections R _ (W i) s x)
      (SheafOfModules.freeYonedaEquiv_comp z (G.map (F.map (K.d a b))))).trans
      (Φ.moduleSkyscraperSections_map_app (F.map (K.d a b)) _ x)
  have hφ₀ (x : Φ.fiber.obj (W i)) : φ (n + 1 + 1) 0 x = 0 :=
    congr_fun (map_zero (Φ.moduleSkyscraperSections R (F.obj (K.X (n + 1 + 1))) (W i))) x
  choose t ht using fun x ↦ hex (φ (n + 1) z x)
    ((hφ _ _ z x).symm.trans ((congr_arg (φ (n + 1 + 1) · x) hz).trans (hφ₀ x)))
  let y : SheafOfModules.freeYoneda R (W i) ⟶ G.obj (F.obj (K.X n)) :=
    (SheafOfModules.freeYonedaEquiv R).symm
      ((Φ.moduleSkyscraperSections R (F.obj (K.X n)) (W i)).symm t)
  have hy : φ n y = t := by simp [φ, y]
  refine ⟨y, (SheafOfModules.freeYonedaEquiv R).injective
    ((Φ.moduleSkyscraperSections R (F.obj (K.X (n + 1))) (W i)).injective (funext fun x ↦ ?_))⟩
  refine (hφ _ _ y x).trans ?_
  rw [hy]
  exact ht x

end Exactness

end MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

attribute [local instance] HasDerivedCategory.standard

/-- The prescribed source module inverse image has its native total left derivation. -/
public theorem native_algebraic_space_pullback_derivation (X Y : SourceSpace.{u})
    [SiteSource X] [SiteSource Y] (f : X ⟶ Y) (P : ModulePullbackSource f) :
    DerivedPullbackSource P := by
  obtain ⟨ι, W, hW⟩ := exists_small_dense Y
  have := SheafOfModules.isGrothendieckAbelian_of_isCoverDense (structureRing Y)
    (Discrete.functor W)
  refine ⟨CochainComplex.hasLeftDerivedFunctor_of_isRelativelyKProjective
    (SheafOfModules.isSeparating_freeYoneda (structureRing Y) (Discrete.functor W)) P.functor
    fun K hK hK' n ↦ ?_⟩
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  refine exact_of_sky _ fun Ω _ _ x hx D t ht ↦ exists_map_comp_eq_of_sky hx P
    (K.d (n - 1) n) (K.d n (n + 1)) (fun hy D' v hv ↦ ?_) t ht
  exact hK.exists_d_comp_eq ((geometricPoint _ hy).moduleStalkAdjunction (structureRing Y))
    (isHomAcyclic_skyscraper _ _ _ K hK') (by lia) rfl v hv
