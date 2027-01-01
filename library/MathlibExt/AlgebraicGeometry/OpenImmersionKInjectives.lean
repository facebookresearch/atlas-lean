/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SchemeModuleStalkPullback
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Algebra.Category.Grp.Limits

/-!
# K-injective complexes on open subschemes

Restriction has an exact left adjoint. On the open its unit gives the original module,
and outside the open the stalks of the left adjoint vanish.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite AlgebraicGeometry
open ZeroObject

namespace CategoryTheory.Adjunction

open HomologicalComplex

/-- An additive right adjoint of an additive functor preserving homology between abelian
categories sends K-injective cochain complexes to K-injective complexes. -/
public theorem isKInjective_map_of_preservesHomology {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive] [G.Additive]
    [F.PreservesHomology] (K : CochainComplex D ℤ) [K.IsKInjective] :
    CochainComplex.IsKInjective ((G.mapHomologicalComplex (.up ℤ)).obj K) := by
  constructor
  intro L b hL
  let c : (F.mapHomologicalComplex (.up ℤ)).obj L ⟶ K := {
    f := fun i => (adj.homEquiv _ _).symm (b.f i)
    comm' := fun i j _ => by
      change (adj.homEquiv _ _).symm (b.f i) ≫ K.d i j =
        F.map (L.d i j) ≫ (adj.homEquiv _ _).symm (b.f j)
      rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm]
      exact congrArg (adj.homEquiv _ _).symm (b.comm i j) }
  have h : ((F.mapHomologicalComplex (.up ℤ)).obj L).Acyclic := fun i =>
    (show (L.sc i).Exact from hL i).map F
  let H := CochainComplex.IsKInjective.homotopyZero c h
  let t (i j : ℤ) : F.obj (L.X i) ⟶ K.X j := H.hom i j
  let m (i j : ℤ) := adj.homEquiv (L.X i) (K.X j) (H.hom i j)
  refine ⟨⟨m, ?_, ?_⟩⟩
  · intro i j hij
    dsimp only [m]
    rw [H.zero i j hij, adj.homAddEquiv_zero]
  · intro i
    have p : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
    have s : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    rw [dNext_eq _ s, prevD_eq _ p, zero_f, add_zero]
    have he := H.comm i
    rw [dNext_eq _ s, prevD_eq _ p, zero_f, add_zero] at he
    change (adj.homEquiv _ _).symm (b.f i) =
      F.map (L.d i (i + 1)) ≫ t (i + 1) i + t i (i - 1) ≫ K.d (i - 1) i at he
    apply_fun adj.homEquiv (L.X i) (K.X i) at he
    simp only [Equiv.apply_symm_apply, adj.homAddEquiv_add, adj.homEquiv_naturality_left,
      adj.homEquiv_naturality_right] at he
    exact he

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]

private lemma restrict_isRightAdjoint : (restrictFunctor j).IsRightAdjoint := by
  have : PreservesLimits (restrictFunctor j ⋙ toPresheaf X) := by
    apply preservesLimits_of_evaluation
    intro V
    let ev := (CategoryTheory.evaluation Y.Opensᵒᵖ Ab).obj (op (j ''ᵁ V.unop))
    have : PreservesLimitsOfSize.{0, 0} ev := ⟨fun {_} _ => evaluation_preservesLimitsOfShape _⟩
    exact comp_preservesLimits (toPresheaf Y) ev
  have : ReflectsLimits (toPresheaf X) := reflectsLimits_of_reflectsIsomorphisms
  have := preservesLimits_of_reflects_of_preserves (restrictFunctor j) (toPresheaf X)
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating.{0}
    (isCoseparator_coseparator Y.Modules) (restrictFunctor j)

variable {j} {E : X.Modules ⥤ Y.Modules} (a : E ⊣ restrictFunctor j)

include a in
private lemma stalk_outside (M : X.Modules) (y : Y) (hy : y ∉ j.opensRange) :
    IsZero ((stalkFunctor y).obj (E.obj M)) := by
  rw [IsZero.iff_id_eq_zero]
  let b := a.comp (stalkSkyscraperAdjunction y)
  apply (b.homEquiv M ((stalkFunctor y).obj (E.obj M))).injective
  ext V s
  funext h
  exact (hy (j.image_le_opensRange V h.down)).elim

include a in
private lemma extension_preservesMonomorphisms : E.PreservesMonomorphisms := by
  let t : Adjunction.Triple E (restrictFunctor j) (pushforward j) := ⟨a, restrictAdjunction j⟩
  have h : IsIso a.unit := t.isIso_unit_iff_isIso_counit.mpr (by
    change IsIso (restrictAdjunction j).counit
    infer_instance)
  have hj := restrict_isRightAdjoint j
  constructor
  intro M N f hf
  have hm : Mono ((restrictFunctor j).map (E.map f)) := by
    change Mono ((E ⋙ restrictFunctor j).map f)
    rw [← mono_comp_iff_of_isIso (a.unit.app M), ← a.unit.naturality]
    infer_instance
  let K := kernel (E.map f)
  have hK : IsZero ((restrictFunctor j).obj K) :=
    ((Preadditive.mono_iff_isZero_kernel _).mp hm).of_iso (PreservesKernel.iso _ _)
  rw [Preadditive.mono_iff_isZero_kernel]
  let z : K ⟶ 0 := 0
  have : IsIso z := by
    apply isIso_of_stalkFunctor_map
    intro y
    by_cases hy : y ∈ j.opensRange
    · obtain ⟨x, rfl⟩ := hy
      have hr : IsIso ((restrictFunctor j).map z) :=
        isIso_of_source_target_iso_zero _ hK.isoZero
          ((restrictFunctor j).map_isZero (isZero_zero _)).isoZero
      have hs := (NatIso.isIso_map_iff (restrictStalkNatIso j x) z).mp
        ((toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab x).map_isIso ((restrictFunctor j).map z))
      exact @isIso_of_reflects_iso _ _ _ _ _ _ ((stalkFunctor (j x)).map z)
        (forget₂ _ Ab) hs inferInstance
    · have hz := stalk_outside a M y hy
      have hi := (stalkFunctor y).map_mono (kernel.ι (E.map f))
      have hk : IsZero ((stalkFunctor y).obj K) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_mono ((stalkFunctor y).map (kernel.ι (E.map f)))]
        exact hz.eq_of_tgt _ _
      exact isIso_of_source_target_iso_zero _ hk.isoZero
        ((stalkFunctor y).map_isZero (isZero_zero _)).isoZero
  exact (isZero_zero _).of_iso (asIso z)

variable (j) in
/-- Pullback along an open immersion of small schemes preserves unbounded K-injective
complexes of modules. -/
public theorem isKInjective_pullback_of_isOpenImmersion (K : CochainComplex Y.Modules ℤ)
    [K.IsKInjective] :
    CochainComplex.IsKInjective (((pullback j).mapHomologicalComplex (.up ℤ)).obj K) := by
  have := restrict_isRightAdjoint j
  let adj := Adjunction.ofIsRightAdjoint (restrictFunctor j)
  let F := (restrictFunctor j).leftAdjoint
  have : (restrictFunctor j).Additive := (restrictAdjunction j).left_adjoint_additive
  have : F.Additive := adj.left_adjoint_additive
  have : F.PreservesMonomorphisms := extension_preservesMonomorphisms adj
  have : F.PreservesHomology := preservesHomology_of_preservesMonos_and_cokernels F
  exact (CochainComplex.isKInjective_iff_of_iso
    ((NatIso.mapHomologicalComplex (restrictFunctorIsoPullback j) (.up ℤ)).app K)).mp
    (adj.isKInjective_map_of_preservesHomology K)

end AlgebraicGeometry.Scheme.Modules
