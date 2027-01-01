/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.StalkAdjunctions
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Stalk criteria for sheaves of modules on schemes

Module stalks detect exactness, quasi-isomorphisms, and preservation
of countable coproducts. In particular, pushforward along a closed
immersion is exact. On the image it acts by restriction of scalars on
stalks, and off the image the stalks are zero.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Limits ZeroObject TopologicalSpace Opposite SheafOfModules

universe u

variable {X Y : Scheme.{u}} (x : X)

/-- The module stalk functor on a scheme. -/
abbrev stalk : X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  moduleStalk X.sheaf x

/-- Taking stalks at a point `x` of a scheme preserves addition of morphisms of module sheaves. -/
instance stalk_additive : (stalk x).Additive :=
  moduleStalk_additive X.sheaf x

/-- Taking stalks at a point `x` of a scheme preserves finite limits of module sheaves. -/
instance stalk_preservesFiniteLimits : PreservesFiniteLimits (stalk x) :=
  moduleStalk_preservesFiniteLimits X.sheaf x

/-- Taking the stalk of a module sheaf at a point `x` of a scheme is left adjoint to the
skyscraper functor from modules over the local ring at `x`. -/
instance stalk_isLeftAdjoint : (stalk x).IsLeftAdjoint :=
  moduleStalk_isLeftAdjoint X.sheaf x

/-- A morphism of scheme modules invertible on every stalk is invertible,
by `SheafOfModules.isIso_of_moduleStalk`. -/
theorem isIso_of_stalk {M N : X.Modules} (g : M ⟶ N)
    (h : ∀ x : X, IsIso ((stalk x).map g)) : IsIso g :=
  isIso_of_moduleStalk X.sheaf (M := M) (N := N) g h

/-- Joint detection of zero modules on schemes by all module stalks,
using `SheafOfModules.isIso_of_moduleStalk`. -/
theorem isZero_of_stalk (M : X.Modules) (h : ∀ x : X, IsZero ((stalk x).obj M)) :
    IsZero M := by
  let f : M ⟶ 0 := 0
  have : IsIso f := by
    refine isIso_of_moduleStalk X.sheaf (M := M) (N := 0) f ?_
    intro x
    exact isIso_of_source_target_iso_zero _ (h x).isoZero
      ((stalk x).map_isZero (isZero_zero _)).isoZero
  exact (isZero_zero _).of_iso (asIso f)

/-- A short complex of modules over a scheme is exact if it is exact on
each stalk, by `ShortComplex.mapHomologyIso`. -/
theorem exact_of_stalk (S : ShortComplex X.Modules) (h : ∀ x : X, (S.map (stalk x)).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply isZero_of_stalk
  intro x
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h x)).of_iso
    (S.mapHomologyIso (stalk x)).symm

/-- For complexes of sheaves of modules on a scheme, stalkwise
quasi-isomorphisms are quasi-isomorphisms, using
`ShortComplex.mapHomologyIso_hom_naturality`. -/
theorem quasiIso_of_stalk {ι : Type*} {c : ComplexShape ι}
    {P Q : HomologicalComplex X.Modules c} (g : P ⟶ Q)
    (h : ∀ x : X, QuasiIso (((stalk x).mapHomologicalComplex c).map g)) : QuasiIso g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  refine isIso_of_stalk _ ?_
  intro x
  let a := (HomologicalComplex.shortComplexFunctor _ c i).map g
  change IsIso ((stalk x).map (ShortComplex.homologyMap a))
  rw [← isIso_comp_left_iff ((P.sc i).mapHomologyIso (stalk x)).hom,
    ← ShortComplex.mapHomologyIso_hom_naturality a, isIso_comp_right_iff]
  exact (ShortComplex.quasiIso_iff _).mp ((h x).quasiIsoAt i).quasiIso

/-- A functor to modules on a scheme preserves countable coproducts
if every composite with a module stalk does. The source has countable
coproducts. Use `IsColimit.nonempty_isColimit_iff_isIso_desc` to reduce
to detecting isomorphisms on stalks. -/
theorem preservesCoproducts_of_stalk {C : Type*} [Category* C]
    [HasColimitsOfShape (Discrete ℕ) C] (F : C ⥤ X.Modules)
    (h : ∀ x : X, PreservesColimitsOfShape (Discrete ℕ) (F ⋙ stalk x)) :
    PreservesColimitsOfShape (Discrete ℕ) F where
  preservesColimit {K} := by
    constructor
    intro c hc
    let s := colimit.isColimit (K ⋙ F)
    rw [s.nonempty_isColimit_iff_isIso_desc]
    apply isIso_of_stalk
    intro x
    let t := isColimitOfPreserves (stalk x) s
    have e : (stalk x).map (s.desc (F.mapCocone c)) =
        t.desc ((F ⋙ stalk x).mapCocone c) := by
      refine t.uniq ((F ⋙ stalk x).mapCocone c) _ ?_
      intro j
      change (stalk x).map _ ≫ (stalk x).map _ = _
      rw [← Functor.map_comp, s.fac]
      rfl
    rw [e]
    exact t.nonempty_isColimit_iff_isIso_desc.mp ⟨isColimitOfPreserves (F ⋙ stalk x) hc⟩

variable (f : X ⟶ Y)

/-- Pullback on scheme modules is extension of scalars at each point,
by `SheafOfModules.pullStalk` and `Scheme.Hom.germ_stalkMap_apply`. -/
def pullbackStalk : pullback f ⋙ stalk x ≅
    stalk (f x) ⋙ ModuleCat.extendScalars (f.stalkMap x).hom :=
  pullStalk f.base X.sheaf Y.sheaf f.toRingCatSheafHom x (f.stalkMap x).hom
    (fun U => f.germ_stalkMap_apply U x)

/-- For a closed immersion, pushforward at an image point is restriction
of scalars, by `SheafOfModules.pushStalk`. -/
def pushforwardStalk [IsClosedImmersion f] : pushforward f ⋙ stalk (f x) ≅
    stalk x ⋙ ModuleCat.restrictScalars (f.stalkMap x).hom :=
  pushStalk f.base X.sheaf Y.sheaf f.toRingCatSheafHom x (f.stalkMap x).hom
    (fun U => f.germ_stalkMap_apply U x) f.isClosedEmbedding.isInducing

/-- For a closed immersion, stalks of a pushforward vanish outside the image.
Use `TopCat.Sheaf.isTerminalOfEqEmpty` on the inverse image of an open
neighborhood disjoint from the image. -/
theorem isZero_pushforward_stalk [IsClosedImmersion f] (M : X.Modules)
    (y : Y) (hy : y ∉ Set.range f) : IsZero ((stalk y).obj ((pushforward f).obj M)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro t
  let P := ((pushforward f).obj M).presheaf
  obtain ⟨U, hU, m, rfl⟩ := P.exists_germ_eq t
  let V : Y.Opens := U ⊓ ⟨_, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hv : y ∈ V := ⟨hU, hy⟩
  have he : f ⁻¹ᵁ V = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    exact (hz.2 ⟨z, rfl⟩).elim
  let A : TopCat.Sheaf Ab.{u} X := ⟨_, M.isSheaf⟩
  have h0 : 𝟙 (P.obj (op V)) = 0 := (A.isTerminalOfEqEmpty he).isZero.eq_of_src _ _
  let i : V ⟶ U := homOfLE inf_le_left
  have hm : P.map i.op m = 0 := ConcreteCategory.congr_hom h0 (P.map i.op m)
  exact (P.germ_res_apply i y hv m).symm.trans <| by rw [hm]; exact map_zero _

/-- Pushforward along a closed immersion of schemes preserves homology of short complexes of
module sheaves. -/
instance pushforward_preservesHomology [IsClosedImmersion f] :
    (pushforward f).PreservesHomology := by
  apply ((pushforward f).exact_tfae.out 2 3).mp
  intro S hS
  apply exact_of_stalk
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    exact ShortComplex.exact_of_iso (S.mapNatIso (pushforwardStalk x f).symm)
      ((hS.map (stalk x)).map (ModuleCat.restrictScalars (f.stalkMap x).hom))
  · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_pushforward_stalk f S.X₂ y hy)

end AlgebraicGeometry.Scheme.Modules
