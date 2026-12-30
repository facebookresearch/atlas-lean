/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Module stalks on schemes

The underlying abelian group of a module stalk is the ordinary stalk of the underlying
presheaf. To check linearity it is enough to work with a scalar and a section defined on
the same open neighborhood.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{0}} (x : X) (M : X.Modules)

/-- To prove linearity on a module stalk it suffices to test sections and scalars on a
common open neighborhood of the point. -/
lemma linear_on_germs {V : Type} [AddCommGroup V] [Module (X.presheaf.stalk x) V]
    (g : M.presheaf.stalk x →+ V)
    (hg : ∀ (U : X.Opens) (h : x ∈ U) (r : Γ(X, U)) (m : Γ(M, U)),
      g (M.presheaf.germ U x h (r • m)) = X.presheaf.germ U x h r • g (M.presheaf.germ U x h m))
    (r : X.presheaf.stalk x) (m : M.presheaf.stalk x) : g (r • m) = r • g m := by
  obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨W, hW, m, rfl⟩ := M.presheaf.exists_germ_eq m
  have h : x ∈ U ⊓ W := ⟨hU, hW⟩
  rw [← X.presheaf.germ_res_apply (Opens.infLELeft U W) x h,
    ← M.presheaf.germ_res_apply (Opens.infLERight U W) x h, ← germ_smul, hg]

variable {M} {N : X.Modules}

/-- The map induced on stalks by a morphism of module sheaves is linear over the local ring. -/
def mapStalk (f : M ⟶ N) :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x := by
  let g : M.presheaf.stalk x →+ N.presheaf.stalk x :=
    ((TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf).hom
  refine { toAddHom := g.toAddHom, map_smul' := ?_ }
  apply linear_on_germs x M g
  intro U h r m
  have eq (s : Γ(M, U)) : g (M.presheaf.germ U x h s) = N.presheaf.germ U x h (f.app U s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x h f.mapPresheaf s
  rw [eq, eq, Hom.app_smul]
  exact germ_smul N x U h r (f.app U m)

/-- The stalk of a sheaf of modules at `x`, as a module over the local ring at `x`. -/
def stalkFunctor : X.Modules ⥤ ModuleCat.{0} (X.presheaf.stalk x) where
  obj M := ModuleCat.of _ (M.presheaf.stalk x)
  map f := ModuleCat.ofHom (mapStalk x f)
  map_id M := by
    apply (forget₂ _ Ab).map_injective
    exact (toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab x).map_id M
  map_comp f g := by
    apply (forget₂ _ Ab).map_injective
    exact (toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab x).map_comp f g

/-- After forgetting scalars the module stalk is the stalk of the abelian presheaf. -/
theorem stalkFunctor_comp_forget₂ : stalkFunctor x ⋙ forget₂ _ Ab =
    toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab x := rfl

/-- The stalks at all points jointly detect isomorphisms of module sheaves. -/
theorem isIso_of_stalkFunctor_map (f : M ⟶ N) (h : ∀ x : X, IsIso ((stalkFunctor x).map f)) :
    IsIso f := by
  let g : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) ⟶ ⟨N.presheaf, N.isSheaf⟩ :=
    ⟨f.mapPresheaf⟩
  have (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map g.hom) :=
    (forget₂ _ Ab).map_isIso ((stalkFunctor x).map f)
  have := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso g
  have : IsIso ((toPresheaf X).map f) := (TopCat.Sheaf.forget Ab X).map_isIso g
  exact isIso_of_reflects_iso f (toPresheaf X)

variable (V : ModuleCat.{0} (X.presheaf.stalk x))

/-- Sections of the skyscraper with value `V`: one copy of `V` for each proof of membership
in the open set, with scalars acting through the germ. -/
def skyscraperSections (U : X.Opens) : ModuleCat.{0} Γ(X, U) :=
  ModuleCat.of Γ(X, U) (∀ h : PLift (x ∈ U),
    ↑((ModuleCat.restrictScalars (X.presheaf.germ U x h.down).hom).obj V))

/-- The skyscraper presheaf at `x` with restrictions given by precomposition. -/
def skyscraperPresheaf : X.PresheafOfModules where
  obj U := skyscraperSections x V U.unop
  map {U W} i := ModuleCat.homEquiv.symm {
    toFun := fun s h => s ⟨i.unop.le h.down⟩
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro r s
      funext h
      change X.presheaf.germ U.unop x (i.unop.le h.down) r • (s ⟨i.unop.le h.down⟩ : V) =
        X.presheaf.germ W.unop x h.down (X.presheaf.map i r) • (s ⟨i.unop.le h.down⟩ : V)
      rw [TopCat.Presheaf.germ_res_apply'] }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private lemma skyscraper_isSheaf :
    TopCat.Presheaf.IsSheaf (X := X) (skyscraperPresheaf x V).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U s hs
  let e (h : PLift (x ∈ iSup U)) := (Opens.mem_iSup.mp h.down).choose
  have he (h : PLift (x ∈ iSup U)) : x ∈ U (e h) := (Opens.mem_iSup.mp h.down).choose_spec
  refine ⟨fun h => s (e h) ⟨he h⟩, ?_, ?_⟩
  · intro i
    funext h
    let a : PLift (x ∈ iSup U) := ⟨(Opens.leSupr U i).le h.down⟩
    exact congrFun (hs (e a) i) ⟨⟨he a, h.down⟩⟩
  · intro t ht
    funext h
    exact congrFun (ht (e h)) ⟨he h⟩

/-- The skyscraper module at `x` with value `V`. -/
def skyscraper : X.Modules := ⟨skyscraperPresheaf x V, by exact skyscraper_isSheaf x V⟩

/-- The skyscraper functor from modules over the local ring at `x` to module sheaves. -/
def skyscraperFunctor : ModuleCat.{0} (X.presheaf.stalk x) ⥤ X.Modules where
  obj := skyscraper x
  map {V W} f := ⟨{
    app := fun U => ModuleCat.ofHom {
      toFun := fun s h => f (s h)
      map_add' := fun s t => funext fun h => map_add f.hom (s h) (t h)
      map_smul' := fun r s => funext fun h =>
        f.hom.map_smul (X.presheaf.germ U.unop x h.down r) (s h) }
    naturality := fun _ => by ext; rfl }⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

variable {V}

/-- A linear map on the stalk defines a morphism into the skyscraper by evaluation on germs. -/
def toSkyscraper (g : (stalkFunctor x).obj M ⟶ V) : M ⟶ skyscraper x V := ⟨{
  app := fun U => ModuleCat.homEquiv.symm {
    toFun := fun m h => g (M.presheaf.germ U.unop x h.down m)
    map_add' := by
      intro a b
      funext h
      exact (congrArg g (map_add (M.presheaf.germ U.unop x h.down).hom a b)).trans
        (map_add g.hom _ _)
    map_smul' := by
      intro r m
      funext h
      exact (congrArg g (germ_smul M x U.unop h.down r m)).trans
        (g.hom.map_smul (X.presheaf.germ U.unop x h.down r) _) }
  naturality := by
    intro U W i
    apply ModuleCat.hom_ext
    ext m
    funext h
    exact congrArg g (M.presheaf.germ_res_apply' i x h.down m) }⟩

/-- Evaluation of a map into the skyscraper at each neighborhood of `x`. -/
def skyscraperCocone (f : M ⟶ skyscraper x V) :
    Cocone ((OpenNhds.inclusion x).op ⋙ M.presheaf) where
  pt := AddCommGrpCat.of V
  ι := {
    app := fun U => AddCommGrpCat.ofHom {
      toFun := fun m => (f.app U.unop.1 m) ⟨U.unop.2⟩
      map_zero' := congrFun (map_zero (f.app U.unop.1).hom) ⟨U.unop.2⟩
      map_add' := fun m n => congrFun (map_add (f.app U.unop.1).hom m n) ⟨U.unop.2⟩ }
    naturality := by
      intro U W i
      ext m
      exact congrFun (PresheafOfModules.naturality_apply f.val
        ((OpenNhds.inclusion x).op.map i) m) ⟨W.unop.2⟩ }

/-- Evaluating a map into a skyscraper on germs gives a linear map on the stalk. -/
def fromSkyscraper (f : M ⟶ skyscraper x V) : (stalkFunctor x).obj M ⟶ V := by
  let g : M.presheaf.stalk x →+ V := (colimit.desc _ (skyscraperCocone x f)).hom
  refine ModuleCat.homEquiv.symm { toAddHom := g.toAddHom, map_smul' := ?_ }
  apply linear_on_germs x M g
  intro U h r m
  have eq (s : Γ(M, U)) : g (M.presheaf.germ U x h s) = (f.app U s) ⟨h⟩ :=
    ConcreteCategory.congr_hom (colimit.ι_desc (skyscraperCocone x f) (op ⟨U, h⟩)) s
  rw [eq, eq]
  exact congrFun (f.app_smul r m) ⟨h⟩

/-- The linear map induced by a morphism to the skyscraper evaluates a germ using any
representative defined on an open neighborhood. This is `colimit.ι_desc` evaluated on the
representative by `ConcreteCategory.congr_hom`. -/
theorem fromSkyscraper_germ (f : M ⟶ skyscraper x V) (U : X.Opens) (h : x ∈ U) (m : Γ(M, U)) :
    fromSkyscraper x f (M.presheaf.germ U x h m) = (f.app U m) ⟨h⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc (skyscraperCocone x f) (op ⟨U, h⟩)) m

/-- Stalks of module sheaves are left adjoint to skyscraper modules over the local ring. -/
def stalkSkyscraperAdjunction : stalkFunctor x ⊣ skyscraperFunctor x :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun M V => {
      toFun := toSkyscraper x
      invFun := fromSkyscraper x
      left_inv := by
        intro g
        ext m
        obtain ⟨U, h, s, rfl⟩ := M.presheaf.exists_germ_eq (x := x) m
        exact fromSkyscraper_germ x (toSkyscraper x g) U h s
      right_inv := by
        intro f
        ext U m
        funext h
        exact fromSkyscraper_germ x f U h.down m }
    homEquiv_naturality_left_symm := by
      intro M N V f g
      ext m
      obtain ⟨U, h, s, rfl⟩ := M.presheaf.exists_germ_eq (x := x) m
      change fromSkyscraper x (f ≫ g) _ = fromSkyscraper x g
        ((TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf (M.presheaf.germ U x h s))
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, fromSkyscraper_germ]
      exact (fromSkyscraper_germ x g U h (f.app U s)).symm
    homEquiv_naturality_right := by intros; rfl }

/-- Taking the stalk of a module sheaf at `x` is left adjoint to the skyscraper functor
from modules over the local ring at `x`. -/
instance instStalkFunctorIsLeftAdjoint : (stalkFunctor x).IsLeftAdjoint :=
  (stalkSkyscraperAdjunction x).isLeftAdjoint

/-- Taking stalks at `x` preserves sums of morphisms of module sheaves. -/
instance instStalkFunctorAdditive : (stalkFunctor x).Additive := by
  have : (skyscraperFunctor x).Additive := ⟨by intros; rfl⟩
  exact (stalkSkyscraperAdjunction x).left_adjoint_additive

/-- A monomorphism of module sheaves induces a monomorphism on the stalks at `x`. -/
instance instStalkFunctorPreservesMonomorphisms :
    (stalkFunctor x).PreservesMonomorphisms := by
  have : (stalkFunctor x ⋙ forget₂ _ Ab).PreservesMonomorphisms := by
    rw [stalkFunctor_comp_forget₂]
    let U : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf X.ringCatSheaf
    have : U.PreservesMonomorphisms := by
      have : (U ⋙ TopCat.Sheaf.forget Ab X).PreservesMonomorphisms :=
        inferInstanceAs (toPresheaf X).PreservesMonomorphisms
      exact Functor.preservesMonomorphisms_of_preserves_of_reflects U (TopCat.Sheaf.forget Ab X)
    exact inferInstanceAs
      (U ⋙ TopCat.Sheaf.forget Ab X ⋙ TopCat.Presheaf.stalkFunctor Ab x).PreservesMonomorphisms
  exact Functor.preservesMonomorphisms_of_preserves_of_reflects _ (forget₂ _ Ab)

/-- Taking stalks at `x` preserves the homology of short complexes of module sheaves. -/
instance instStalkFunctorPreservesHomology : (stalkFunctor x).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- The stalk at `x` of a finite limit of module sheaves is a limit of their stalks
as modules over the local ring at `x`. -/
instance instStalkFunctorPreservesFiniteLimits : PreservesFiniteLimits (stalkFunctor x) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- A morphism of cochain complexes of module sheaves is a quasi-isomorphism if it is one
at every stalk, with no boundedness condition. -/
theorem quasiIso_of_stalkFunctor_map {K L : CochainComplex X.Modules ℤ} (a : K ⟶ L)
    (h : ∀ x : X, QuasiIso (((stalkFunctor x).mapHomologicalComplex (.up ℤ)).map a)) :
    QuasiIso a := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_of_stalkFunctor_map
  intro x
  let φ := (HomologicalComplex.shortComplexFunctor X.Modules (.up ℤ) n).map a
  exact (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso (stalkFunctor x)) φ).mp
    ((quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (h x) n))

variable {Y : Scheme.{0}} (f : X ⟶ Y)

/-- The direct image of a skyscraper at `x` is the skyscraper at `f x` with scalars
restricted along the map of local rings. -/
def skyscraperPushforwardIso : skyscraperFunctor x ⋙ pushforward f ≅
    ModuleCat.restrictScalars (f.stalkMap x).hom ⋙ skyscraperFunctor (f x) :=
  NatIso.ofComponents (fun V => {
    hom := ⟨{
      app := fun U => ModuleCat.homEquiv.symm {
        toFun := fun s => s
        map_add' := fun _ _ => rfl
        map_smul' := by
          intro r s
          funext h
          exact congrArg (fun a : X.presheaf.stalk x => a • (show V from s h))
            (f.germ_stalkMap_apply U.unop x h.down r).symm }
      naturality := fun _ => by ext; rfl }⟩
    inv := ⟨{
      app := fun U => ModuleCat.homEquiv.symm {
        toFun := fun s => s
        map_add' := fun _ _ => rfl
        map_smul' := by
          intro r s
          funext h
          exact congrArg (fun a : X.presheaf.stalk x => a • (show V from s h))
            (f.germ_stalkMap_apply U.unop x h.down r) }
      naturality := fun _ => by ext; rfl }⟩
    hom_inv_id := by ext; rfl
    inv_hom_id := by ext; rfl }) (by intros; rfl)

/-- The stalk at `x` of the inverse image of a module sheaf is obtained by extending
scalars on the stalk at `f x` along the map of local rings. -/
def pullbackStalkIso : pullback f ⋙ stalkFunctor x ≅
    stalkFunctor (f x) ⋙ ModuleCat.extendScalars (f.stalkMap x).hom :=
  (pullbackPushforwardAdjunction f).leftAdjointCompIso (stalkSkyscraperAdjunction x)
    ((stalkSkyscraperAdjunction (f x)).comp (ModuleCat.extendRestrictScalarsAdj _))
    (skyscraperPushforwardIso x f)

end AlgebraicGeometry.Scheme.Modules
