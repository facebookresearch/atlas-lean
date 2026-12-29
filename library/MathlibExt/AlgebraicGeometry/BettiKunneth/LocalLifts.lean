/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.UnitSections

/-!
# Local lifts of sections on closed subsets

A section of a rational sheaf that vanishes at a point vanishes near it. Sections of the target of
an epimorphism lift on the small closed subsets around a point (`exists_lift_epi`), and so do the
sections of the restriction of a sheaf to a closed subset (`exists_lift_restr`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {Z W : TopCat.{0}}

/-- A section of a rational sheaf vanishing at a point vanishes near it. -/
theorem exists_open_val_eq_zero {G : RationalSheaf Z} (a : rationalConstantSheaf Z ⟶ G) (z : Z)
    (h : val a z = 0) : ∃ O : Opens Z, z ∈ O ∧ ∀ z' ∈ O, val a z' = 0 := by
  have h1 : TopCat.Presheaf.germ G.obj ⊤ z trivial (a.hom.app (op ⊤) (oneSec Z)) =
      TopCat.Presheaf.germ G.obj ⊤ z trivial 0 :=
    ((val_eq_germ a z).symm.trans h).trans (map_zero _).symm
  obtain ⟨O, hO, i, j, hij⟩ :=
    TopCat.Presheaf.germ_eq G.obj z (Opens.mem_top z) (Opens.mem_top z) _ _ h1
  refine ⟨O, hO, fun z' hz' => ?_⟩
  rw [val_eq_germ]
  refine (TopCat.Presheaf.germ_res_apply G.obj i z' hz' _).symm.trans ?_
  rw [hij]
  refine (congrArg _ (map_zero _)).trans (map_zero _)

/-- A section of `F` over an open set containing the closed set `S` gives a global section of the
restriction of `F` to `S`, whose value at each point of `S` is the image of the germ of the section.
-/
theorem exists_section_restr {F : RationalSheaf Z} (O : Opens Z) (s : F.obj.obj (op O))
    (S : Closeds Z) (hS : (S : Set Z) ⊆ O) :
    ∃ t : rationalConstantSheaf Z ⟶ (restr S).obj F, ∀ z (hz : z ∈ (S : Set Z)),
      val t z = (st z).map ((toRestr S).app F) (TopCat.Presheaf.germ F.obj O z (hS hz) s) := by
  let i : O ⟶ ⊤ := homOfLE le_top
  have hi : (Opens.map (incl (S : Set Z))).obj O = (Opens.map (incl (S : Set Z))).obj ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => hS x.2⟩
  have hiso : IsIso ((Opens.map (incl (S : Set Z))).map i) := by
    refine ⟨eqToHom hi.symm, ?_, ?_⟩ <;> exact Subsingleton.elim _ _
  have hiso2 : IsIso (((restr S).obj F).obj.map i.op) := by
    change IsIso ((((pb (incl (S : Set Z))).obj F).obj).map
      ((Opens.map (incl (S : Set Z))).map i).op)
    infer_instance
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso (((restr S).obj F).obj.map i.op)).2
    (((toRestr S).app F).hom.app (op O) s)
  obtain ⟨t, ht⟩ := exists_hom_oneSec u
  refine ⟨t, fun z hz => ?_⟩
  rw [val_eq_germ, ht]
  refine (TopCat.Presheaf.germ_res_apply ((restr S).obj F).obj i z (hS hz) u).symm.trans ?_
  rw [hu]
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply O z (hS hz) ((toRestr S).app F).hom s).symm

/-- A morphism to a sheaf with zero stalk at `z` has the value zero at `z`. -/
theorem val_eq_zero_of_isZero {G : RationalSheaf Z} (a : rationalConstantSheaf Z ⟶ G) {z : Z}
    (h : IsZero ((st z).obj G)) : val a z = 0 :=
  @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp h) _ _

/-- Let `π : I ⟶ G` be an epimorphism and `a` a global section of `G`. Every point has a
neighbourhood such that, for each closed subset `S` of it, the restriction of `a` to `S` lifts to a
section of the restriction of `I` to `S`. -/
theorem exists_lift_epi {I G : RationalSheaf Z} (π : I ⟶ G) [Epi π]
    (a : rationalConstantSheaf Z ⟶ G) (z : Z) :
    ∃ O : Opens Z, z ∈ O ∧ ∀ S : Closeds Z, (S : Set Z) ⊆ O →
      ∃ t : rationalConstantSheaf Z ⟶ (restr S).obj I,
        t ≫ (restr S).map π = a ≫ (toRestr S).app G := by
  have hs : Function.Surjective ((st z).map π) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨p, hp⟩ := hs (val a z)
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq I.obj p
  have h1 : TopCat.Presheaf.germ G.obj V z hV (π.hom.app (op V) s) =
      TopCat.Presheaf.germ G.obj ⊤ z trivial (a.hom.app (op ⊤) (oneSec Z)) :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V z hV π.hom s).symm.trans
      (hp.trans (val_eq_germ a z))
  obtain ⟨O, hO, i, j, hij⟩ := TopCat.Presheaf.germ_eq G.obj z hV (Opens.mem_top z) _ _ h1
  refine ⟨O, hO, fun S hS => ?_⟩
  obtain ⟨t, ht⟩ := exists_section_restr O (I.obj.map i.op s) S hS
  refine ⟨t, val_ext fun z' => ?_⟩
  by_cases hz' : z' ∈ (S : Set Z)
  · rw [val_comp, val_comp, ht z' hz']
    have hn := ConcreteCategory.congr_hom
      (congrArg (st z').map ((toRestr S).naturality π)) (TopCat.Presheaf.germ I.obj O z' (hS hz')
        (I.obj.map i.op s))
    rw [Functor.map_comp, Functor.map_comp] at hn
    refine hn.symm.trans ?_
    refine congrArg (fun x => (st z').map ((toRestr S).app G) x) ?_
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply O z' (hS hz') π.hom _).trans ?_
    have hnat : π.hom.app (op O) (I.obj.map i.op s) = G.obj.map i.op (π.hom.app (op V) s) :=
      ConcreteCategory.congr_hom (π.hom.naturality i.op) s
    rw [hnat, hij, val_eq_germ]
    exact TopCat.Presheaf.germ_res_apply G.obj j z' (hS hz') _
  · have hz := (isRestr_toRestr S G).zero z' hz'
    rw [val_eq_zero_of_isZero _ hz, val_eq_zero_of_isZero _ hz]

/-- Let `e` be a section of the restriction of `F` to a closed subset `S₀`. Every point has a
neighbourhood such that, for each closed subset `S` of it, some section of the restriction of `F` to
`S` has the same image as `e` in the restriction of `F` to `S` and then to `S₀`. -/
theorem exists_lift_restr {F : RationalSheaf Z} (S₀ : Closeds Z)
    (e : rationalConstantSheaf Z ⟶ (restr S₀).obj F) (z : Z) :
    ∃ O : Opens Z, z ∈ O ∧ ∀ S : Closeds Z, (S : Set Z) ⊆ O →
      ∃ t : rationalConstantSheaf Z ⟶ (restr S).obj F,
        t ≫ (toRestr S₀).app ((restr S).obj F) = e ≫ (restr S₀).map ((toRestr S).app F) := by
  by_cases hz : z ∈ (S₀ : Set Z)
  · have := (isRestr_toRestr S₀ F).iso z hz
    obtain ⟨p, hp⟩ := (ConcreteCategory.bijective_of_isIso ((st z).map ((toRestr S₀).app F))).2
      (val e z)
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.obj p
    have h1 : TopCat.Presheaf.germ ((restr S₀).obj F).obj V z hV
        (((toRestr S₀).app F).hom.app (op V) s) =
        TopCat.Presheaf.germ ((restr S₀).obj F).obj ⊤ z trivial (e.hom.app (op ⊤) (oneSec Z)) :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply V z hV ((toRestr S₀).app F).hom s).symm.trans
        (hp.trans (val_eq_germ e z))
    obtain ⟨O, hO, i, j, hij⟩ :=
      TopCat.Presheaf.germ_eq ((restr S₀).obj F).obj z hV (Opens.mem_top z) _ _ h1
    refine ⟨O, hO, fun S hS => ?_⟩
    obtain ⟨t, ht⟩ := exists_section_restr O (F.obj.map i.op s) S hS
    refine ⟨t, val_ext fun z' => ?_⟩
    by_cases hz' : z' ∈ (S : Set Z)
    · rw [val_comp, val_comp, ht z' hz']
      have hn := ConcreteCategory.congr_hom
        (congrArg (st z').map ((toRestr S₀).naturality ((toRestr S).app F)))
          (TopCat.Presheaf.germ F.obj O z' (hS hz') (F.obj.map i.op s))
      rw [Functor.map_comp, Functor.map_comp] at hn
      refine hn.trans ?_
      refine congrArg (fun x => (st z').map ((restr S₀).map ((toRestr S).app F)) x) ?_
      refine (TopCat.Presheaf.stalkFunctor_map_germ_apply O z' (hS hz')
        ((toRestr S₀).app F).hom _).trans ?_
      have hnat : ((toRestr S₀).app F).hom.app (op O) (F.obj.map i.op s) =
          ((restr S₀).obj F).obj.map i.op (((toRestr S₀).app F).hom.app (op V) s) :=
        ConcreteCategory.congr_hom (((toRestr S₀).app F).hom.naturality i.op) s
      rw [hnat, hij, val_eq_germ]
      exact TopCat.Presheaf.germ_res_apply ((restr S₀).obj F).obj j z' (hS hz') _
    · have h0 : IsZero ((st z').obj ((restr S₀).obj ((restr S).obj F))) := by
        by_cases h0 : z' ∈ (S₀ : Set Z)
        · have := (isRestr_toRestr S₀ ((restr S).obj F)).iso z' h0
          exact ((isRestr_toRestr S F).zero z' hz').of_iso
            (asIso ((st z').map ((toRestr S₀).app ((restr S).obj F)))).symm
        · exact (isRestr_toRestr S₀ _).zero z' h0
      rw [val_eq_zero_of_isZero _ h0, val_eq_zero_of_isZero _ h0]
  · refine ⟨S₀.compl, hz, fun S hS => ⟨0, val_ext fun z' => ?_⟩⟩
    have h0 : IsZero ((st z').obj ((restr S₀).obj ((restr S).obj F))) := by
      by_cases h0 : z' ∈ (S₀ : Set Z)
      · have := (isRestr_toRestr S₀ ((restr S).obj F)).iso z' h0
        exact ((isRestr_toRestr S F).zero z' fun h => hS h h0).of_iso
          (asIso ((st z').map ((toRestr S₀).app ((restr S).obj F)))).symm
      · exact (isRestr_toRestr S₀ _).zero z' h0
    rw [val_eq_zero_of_isZero _ h0, val_eq_zero_of_isZero _ h0]

end MathlibExt.AlgebraicGeometry.BettiKunneth
