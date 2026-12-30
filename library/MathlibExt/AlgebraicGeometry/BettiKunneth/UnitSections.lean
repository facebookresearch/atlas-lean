/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.ClosedRestriction

/-!
# Global sections as morphisms from the constant sheaf

Every global section of a rational sheaf `G` is the image of the section `1` of the constant sheaf
under a morphism to `G` (`exists_hom_oneSec`). The value `val a z` of such a morphism `a` at a point
`z` is the germ at `z` of that section, and a morphism is determined by its values (`val_ext`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {Z W : TopCat.{0}}

/-- The constant sheaf / global sections adjunction. -/
private abbrev constAdj (Z : TopCat.{0}) :
    constantSheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ) ⊣
      (sheafSections (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ)).obj (op (⊤ : Opens Z)) :=
  constantSheafAdj (Opens.grothendieckTopology Z) (ModuleCat.{0} ℚ) (isTerminalTop (α := Opens Z))

/-- The section `1` of the constant sheaf. -/
def oneSec (Z : TopCat.{0}) : (rationalConstantSheaf Z).obj.obj (op (⊤ : Opens Z)) :=
  (toSheafify (Opens.grothendieckTopology Z)
    ((Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ))).app (op ⊤) (1 : ℚ)

private theorem constAdj_unit (Z : TopCat.{0}) :
    (constAdj Z).unit.app (ModuleCat.of ℚ ℚ) =
      (toSheafify (Opens.grothendieckTopology Z)
        ((Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ))).app (op ⊤) := by
  simp [constAdj, constantSheafAdj, Adjunction.comp]

private theorem constAdj_homEquiv_one {G : RationalSheaf Z} (a : rationalConstantSheaf Z ⟶ G) :
    ((constAdj Z).homEquiv (ModuleCat.of ℚ ℚ) G a).hom (1 : ℚ) =
      a.hom.app (op ⊤) (oneSec Z) := by
  have h : (constAdj Z).homEquiv (ModuleCat.of ℚ ℚ) G a =
      (constAdj Z).unit.app (ModuleCat.of ℚ ℚ) ≫ a.hom.app (op ⊤) := Adjunction.homEquiv_unit ..
  rw [h, constAdj_unit]
  rfl

/-- Two morphisms out of the constant sheaf agree when they agree on the section `1`. -/
private theorem hom_ext_oneSec {G : RationalSheaf Z} {a b : rationalConstantSheaf Z ⟶ G}
    (h : a.hom.app (op ⊤) (oneSec Z) = b.hom.app (op ⊤) (oneSec Z)) : a = b := by
  apply ((constAdj Z).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact (constAdj_homEquiv_one a).trans (h.trans (constAdj_homEquiv_one b).symm)

/-- Every global section is the image of the section `1` under a morphism. -/
theorem exists_hom_oneSec {G : RationalSheaf Z} (s : G.obj.obj (op (⊤ : Opens Z))) :
    ∃ a : rationalConstantSheaf Z ⟶ G, a.hom.app (op ⊤) (oneSec Z) = s := by
  let g : ModuleCat.of ℚ ℚ ⟶ G.obj.obj (op (⊤ : Opens Z)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ s)
  refine ⟨((constAdj Z).homEquiv _ _).symm g, (constAdj_homEquiv_one _).symm.trans ?_⟩
  have h := ((constAdj Z).homEquiv (ModuleCat.of ℚ ℚ) G).apply_symm_apply g
  refine (congrArg (fun k => k.hom (1 : ℚ)) h).trans ?_
  exact one_smul ℚ s

/-- The germ at `z` of the section `1` of the constant sheaf. -/
def one (z : Z) : (st z).obj (rationalConstantSheaf Z) :=
  TopCat.Presheaf.germ (rationalConstantSheaf Z).obj ⊤ z trivial (oneSec Z)

/-- The stalk of the constant sheaf is spanned by `1`. -/
theorem exists_eq_smul_one (z : Z) (t : (st z).obj (rationalConstantSheaf Z)) :
    ∃ c : ℚ, t = c • one z := by
  let P : TopCat.Presheaf (ModuleCat.{0} ℚ) Z :=
    (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ)
  let η := toSheafify (Opens.grothendieckTopology Z) P
  have hη : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) z).map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z (ModuleCat.{0} ℚ) P
  obtain ⟨p, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) z).map η)).2 t
  obtain ⟨V, hV, c, rfl⟩ := TopCat.Presheaf.exists_germ_eq P p
  refine ⟨(show ℚ from c), ?_⟩
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply V z hV η c
  refine h1.trans ?_
  have h2 : η.app (op V) c = (rationalConstantSheaf Z).obj.map (homOfLE le_top : V ⟶ ⊤).op
      ((show ℚ from c) • oneSec Z) := by
    have h3 := ConcreteCategory.congr_hom (η.naturality (homOfLE le_top : V ⟶ ⊤).op) c
    refine h3.trans ?_
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    refine congrArg (fun x => (rationalConstantSheaf Z).obj.map (homOfLE le_top : V ⟶ ⊤).op x) ?_
    have h4 : η.app (op ⊤) ((show ℚ from c) • (1 : ℚ)) = (show ℚ from c) • oneSec Z :=
      map_smul (η.app (op ⊤)).hom (show ℚ from c) (1 : ℚ)
    refine Eq.trans ?_ h4
    exact congrArg _ (mul_one (show ℚ from c)).symm
  rw [h2]
  refine (TopCat.Presheaf.germ_res_apply (rationalConstantSheaf Z).obj
    (homOfLE le_top : V ⟶ ⊤) z hV _).trans ?_
  exact map_smul (TopCat.Presheaf.germ (rationalConstantSheaf Z).obj ⊤ z trivial).hom _ _

/-- The value at `z` of a morphism out of the constant sheaf. -/
def val {G : RationalSheaf Z} (a : rationalConstantSheaf Z ⟶ G) (z : Z) : (st z).obj G :=
  (st z).map a (one z)

/-- The value at `z` of a morphism out of the constant sheaf is the germ at `z` of the image of the
section `1`. -/
theorem val_eq_germ {G : RationalSheaf Z} (a : rationalConstantSheaf Z ⟶ G) (z : Z) :
    val a z = TopCat.Presheaf.germ G.obj ⊤ z trivial (a.hom.app (op ⊤) (oneSec Z)) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _

/-- The value of a composite is the image of the value on the stalk. -/
theorem val_comp {G G' : RationalSheaf Z} (a : rationalConstantSheaf Z ⟶ G) (g : G ⟶ G') (z : Z) :
    val (a ≫ g) z = (st z).map g (val a z) := by
  exact ConcreteCategory.congr_hom ((st z).map_comp a g) (one z)

/-- The zero morphism has the value zero at every point. -/
theorem val_zero {G : RationalSheaf Z} (z : Z) : val (0 : rationalConstantSheaf Z ⟶ G) z = 0 := by
  have h : (st z).map (0 : rationalConstantSheaf Z ⟶ G) = 0 := (st z).map_zero _ _
  exact (ConcreteCategory.congr_hom h (one z)).trans rfl

/-- The value of a difference is the difference of the values. -/
theorem val_sub {G : RationalSheaf Z} (a b : rationalConstantSheaf Z ⟶ G) (z : Z) :
    val (a - b) z = val a z - val b z := by
  have h : (st z).map (a - b) = (st z).map a - (st z).map b := (st z).map_sub
  exact ConcreteCategory.congr_hom h (one z)

/-- Two morphisms out of the constant sheaf with the same value at every point are equal. -/
theorem val_ext {G : RationalSheaf Z} {a b : rationalConstantSheaf Z ⟶ G}
    (h : ∀ z, val a z = val b z) : a = b := by
  apply hom_ext_oneSec
  refine TopCat.Presheaf.section_ext G ⊤ _ _ fun z hz => ?_
  exact (val_eq_germ a z).symm.trans ((h z).trans (val_eq_germ b z))

end MathlibExt.AlgebraicGeometry.BettiKunneth
