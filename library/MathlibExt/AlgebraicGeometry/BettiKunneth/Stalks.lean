/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiFunctoriality
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Sheafify

/-!
# Stalks of rational sheaves under inverse and direct image

This file fixes short names for the stalk functor `st z`, the direct image `pf f` and the inverse
image `pb f` of sheaves of rational vector spaces, and proves what the Künneth isomorphism needs
about them. The stalk of `(pb f).obj F` at `z` is the stalk of `F` at `f z` (`stPull`). The unit of
the adjunction between the two images is an isomorphism on stalks along an inducing map
(`isIso_st_unit`), and a direct image has zero stalks outside a closed set containing the range
(`isZero_st_pf`). Equality, isomorphisms, epimorphisms and monomorphisms are detected on stalks.

The abelian and linear structures on rational sheaves get names here, active in the namespace
`BettiKunneth`. Instance search finds the same structures without them, but in an unfolded form that
makes the kernel slow on terms mentioning `Ext` groups.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.AlgebraicGeometry.BettiRealization MathlibExt.AlgebraicGeometry.BettiFunctoriality

/-- The abelian structure on rational sheaves. Instance search finds it in Mathlib as well; a named
constant keeps the terms mentioning `Ext` short, which matters for the kernel. -/
@[instance_reducible]
scoped instance (priority := high) abelian_rationalSheaf (Z : TopCat.{0}) :
    Abelian (RationalSheaf Z) := inferInstance

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

/-- The rational linear structure on rational sheaves, over the preadditive structure underlying the
abelian structure. -/
@[instance_reducible]
scoped instance (priority := high) linear_rationalSheaf (Z : TopCat.{0}) :
    Linear ℚ (RationalSheaf Z) :=
  rationalSheafLinear Z

/-- The `Ext` groups of rational sheaves are small. The instance is found by Mathlib too; naming it
keeps the terms mentioning `Ext` short. -/
scoped instance (priority := high) hasExt_rationalSheaf (Z : TopCat.{0}) :
    HasExt.{0} (RationalSheaf Z) := inferInstance

/-- The category of rational sheaves has enough injectives. Mathlib finds this instance too; naming
it keeps terms short. -/
scoped instance (priority := high) enoughInjectives_rationalSheaf (Z : TopCat.{0}) :
    EnoughInjectives (RationalSheaf Z) := inferInstance

/-- The stalk functor on rational sheaves. -/
def st {Z : TopCat.{0}} (z : Z) : RationalSheaf Z ⥤ ModuleCat.{0} ℚ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℚ) Z ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) z

/-- The direct image of rational sheaves. -/
def pf {Z W : TopCat.{0}} (f : Z ⟶ W) : RationalSheaf Z ⥤ RationalSheaf W :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f

/-- The inverse image of rational sheaves. -/
def pb {Z W : TopCat.{0}} (f : Z ⟶ W) : RationalSheaf W ⥤ RationalSheaf Z :=
  pullback ℚ f

/-- Inverse image is left adjoint to direct image. -/
def pbAdj {Z W : TopCat.{0}} (f : Z ⟶ W) : pb f ⊣ pf f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) f

section Exactness

variable {Z W : TopCat.{0}}

/-- The stalk functor preserves finite limits. -/
instance st_preservesFiniteLimits (z : Z) : PreservesFiniteLimits (st z) := by
  unfold st; infer_instance

/-- The stalk functor preserves finite colimits. -/
instance st_preservesFiniteColimits (z : Z) : PreservesFiniteColimits (st z) := by
  unfold st; infer_instance

/-- The stalk functor preserves small colimits. -/
theorem st_preservesColimitsOfShape (z : Z) (K : Type) [SmallCategory K] :
    PreservesColimitsOfShape K (st z) := by
  unfold st; infer_instance

/-- The stalk functor is additive. -/
instance st_additive (z : Z) : (st z).Additive := by
  unfold st; infer_instance

/-- The stalk functor is linear over `ℚ`. -/
instance st_linear (z : Z) : (st z).Linear ℚ := inferInstance

/-- Direct image preserves finite limits. -/
instance pf_preservesFiniteLimits (f : Z ⟶ W) : PreservesFiniteLimits (pf f) := by
  unfold pf; infer_instance

/-- Direct image is additive. -/
instance pf_additive (f : Z ⟶ W) : (pf f).Additive := by
  unfold pf; infer_instance

/-- Inverse image preserves finite limits. -/
instance pb_preservesFiniteLimits (f : Z ⟶ W) : PreservesFiniteLimits (pb f) := by
  unfold pb; infer_instance

/-- Inverse image preserves finite colimits. -/
instance pb_preservesFiniteColimits (f : Z ⟶ W) : PreservesFiniteColimits (pb f) := by
  unfold pb; infer_instance

/-- Inverse image is additive. -/
instance pb_additive (f : Z ⟶ W) : (pb f).Additive := by
  unfold pb; infer_instance

/-- Inverse image is linear over `ℚ`. -/
instance pb_linear (f : Z ⟶ W) : (pb f).Linear ℚ := inferInstance

end Exactness

section StalkInverseImage

attribute [local instance] Classical.propDecidable

/-- The skyscraper sheaf at a point, as a functor. -/
def sky {Z : TopCat.{0}} (z : Z) : ModuleCat.{0} ℚ ⥤ RationalSheaf Z :=
  skyscraperSheafFunctor z

/-- The stalk at a point is left adjoint to the skyscraper sheaf. -/
def stAdj {Z : TopCat.{0}} (z : Z) : st z ⊣ sky z := stalkSkyscraperSheafAdjunction z

variable {Z W : TopCat.{0}} (f : Z ⟶ W) (z : Z)

/-- The stalk of an inverse image at `z` is the stalk at `f z`. -/
def stPull : st (f z) ≅ pb f ⋙ st z :=
  (stAdj (f z)).leftAdjointUniq (((pbAdj f).comp (stAdj z)).ofNatIsoRight
    (Iso.refl _ : sky z ⋙ pf f ≅ sky (f z)))

/-- The comparison from the stalk of a direct image at `f z` to the stalk at `z`. -/
abbrev stPush (G : RationalSheaf Z) : (st (f z)).obj ((pf f).obj G) ⟶ (st z).obj G :=
  TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℚ) f G.obj z

/-- The comparison from the stalks of a direct image is natural in the sheaf. -/
theorem stPush_naturality {G G' : RationalSheaf Z} (g : G ⟶ G') :
    (st (f z)).map ((pf f).map g) ≫ stPush f z G' = stPush f z G ≫ (st z).map g := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  dsimp [stPush]
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  erw [TopCat.Presheaf.stalkPushforward_germ, TopCat.Presheaf.stalkPushforward_germ_assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_germ]
  rfl

private theorem stAdj_unit_app {Z : TopCat.{0}} (z : Z) (F : RationalSheaf Z) (U : (Opens Z)ᵒᵖ)
    (h : z ∈ U.unop) :
    ((stAdj z).unit.app F).hom.app U =
      TopCat.Presheaf.germ F.obj U.unop z h ≫ eqToHom (ite_eq_left h).symm := by
  refine (StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app z _ U).trans ?_
  exact (dite_eq_left h).trans (congrArg (_ ≫ ·) (Category.id_comp _))

private theorem sky_map_app {Z : TopCat.{0}} (z : Z) {A B : ModuleCat.{0} ℚ} (g : A ⟶ B)
    (U : (Opens Z)ᵒᵖ) (h : z ∈ U.unop) :
    ((sky z).map g).hom.app U = eqToHom (ite_eq_left h) ≫ g ≫ eqToHom (ite_eq_left h).symm := by
  exact (SkyscraperPresheafFunctor.map'_app z g U).trans (dite_eq_left h)

private theorem unit_stPush (G : RationalSheaf Z) :
    (stAdj (f z)).unit.app ((pf f).obj G) ≫ (sky (f z)).map (stPush f z G) =
      (pf f).map ((stAdj z).unit.app G) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  by_cases h : f z ∈ U.unop
  · have h' : z ∈ (Opens.map f).obj U.unop := h
    have e1 := stAdj_unit_app (f z) ((pf f).obj G) U h
    have e2 := sky_map_app (f z) (stPush f z G) U h
    have e3 := stAdj_unit_app z G ((Opens.map f).op.obj U) h'
    have e4 := TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} ℚ) f G.obj U.unop z h
    refine (congrArg₂ (· ≫ ·) e1 e2).trans (Eq.trans ?_ e3.symm)
    refine Eq.trans ?_ (congrArg (· ≫ _) e4)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)
  · refine IsTerminal.hom_ext (isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := f z) h) _ _

/-- The stalk comparison for the inverse image is the adjunction unit followed by the
comparison for the direct image. -/
theorem stPull_hom_app (F : RationalSheaf W) :
    (stPull f z).hom.app F = (st (f z)).map ((pbAdj f).unit.app F) ≫
      stPush f z ((pb f).obj F) := by
  apply ((stAdj (f z)).homEquiv _ _).injective
  refine (Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _).trans ?_
  rw [Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := (stAdj (f z)).unit.naturality ((pbAdj f).unit.app F)
  have h2 := unit_stPush f z ((pb f).obj F)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) h1)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h2.symm)
  exact Category.comp_id _

end StalkInverseImage

section Reflection

variable {Z : TopCat.{0}}

/-- A morphism of rational sheaves is determined by its stalks. -/
theorem hom_ext_st {F G : RationalSheaf Z} {a b : F ⟶ G}
    (h : ∀ z : Z, (st z).map a = (st z).map b) : a = b := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext s
  refine TopCat.Presheaf.section_ext G U.unop _ _ fun z hz => ?_
  have e := ConcreteCategory.congr_hom (h z) (TopCat.Presheaf.germ F.obj U.unop z hz s)
  have ea := TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop z hz a.hom s
  have eb := TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop z hz b.hom s
  exact ea.symm.trans (e.trans eb)

/-- A rational sheaf with zero stalks is zero. -/
theorem isZero_of_st {F : RationalSheaf Z} (h : ∀ z : Z, IsZero ((st z).obj F)) : IsZero F :=
  (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).mpr h

/-- A morphism of rational sheaves that is an isomorphism on all stalks is an isomorphism. -/
theorem isIso_of_st {F G : RationalSheaf Z} (a : F ⟶ G) (h : ∀ z : Z, IsIso ((st z).map a)) :
    IsIso a :=
  (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso a).mpr h

/-- A morphism of rational sheaves that is an epimorphism on all stalks is an epimorphism. -/
theorem epi_of_st {F G : RationalSheaf Z} (a : F ⟶ G) (h : ∀ z : Z, Epi ((st z).map a)) :
    Epi a := by
  apply Preadditive.epi_of_isZero_cokernel
  apply isZero_of_st
  intro z
  have := h z
  exact (isZero_cokernel_of_epi ((st z).map a)).of_iso (PreservesCokernel.iso (st z) a)

/-- A morphism of rational sheaves that is a monomorphism on all stalks is a monomorphism. -/
theorem mono_of_st {F G : RationalSheaf Z} (a : F ⟶ G) (h : ∀ z : Z, Mono ((st z).map a)) :
    Mono a := by
  apply Preadditive.mono_of_isZero_kernel
  apply isZero_of_st
  intro z
  have := h z
  exact (isZero_kernel_of_mono ((st z).map a)).of_iso (PreservesKernel.iso (st z) a)

end Reflection

section ClosedEmbedding

variable {Z W : TopCat.{0}} (f : Z ⟶ W)

/-- For an inducing map `f`, the unit from a sheaf to the direct image of its inverse image is an
isomorphism on the stalk at each point `f z`. -/
theorem isIso_st_unit (hf : Topology.IsInducing f) (F : RationalSheaf W) (z : Z) :
    IsIso ((st (f z)).map ((pbAdj f).unit.app F)) := by
  have : IsIso (stPush f z ((pb f).obj F)) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat.{0} ℚ) hf
      ((pb f).obj F).obj z
  exact IsIso.of_isIso_fac_right (stPull_hom_app f z F).symm

/-- A direct image has zero stalks outside a closed set containing the range. -/
theorem isZero_st_pf {S : Set W} (hS : IsClosed S) (hf : Set.range f ⊆ S) {w : W} (hw : w ∉ S)
    (G : RationalSheaf Z) : IsZero ((st w).obj ((pf f).obj G)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun t => ?_
  obtain ⟨U, hUV, hU, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq ((pf f).obj G).obj t
    (V := ⟨Sᶜ, hS.isOpen_compl⟩) hw
  have hbot : (Opens.map f).obj U = ⊥ := by
    ext z
    simp only [Opens.map_coe, Set.mem_preimage, SetLike.mem_coe, Opens.coe_bot,
      Set.mem_empty_iff_false, iff_false]
    exact fun hz => hUV hz (hf ⟨z, rfl⟩)
  have hz : IsZero (G.obj.obj (op ((Opens.map f).obj U))) :=
    (isZero_zero _).of_iso ((G.isTerminalOfEqEmpty hbot).uniqueUpToIso
      (isZero_zero (ModuleCat.{0} ℚ)).isTerminal)
  have hs : s = 0 := @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp hz) s 0
  rw [hs]
  exact map_zero _

end ClosedEmbedding

end MathlibExt.AlgebraicGeometry.BettiKunneth
