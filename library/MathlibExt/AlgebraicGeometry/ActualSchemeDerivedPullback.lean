/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LocallySemifreeResolution
public import MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks
public import MathlibExt.CategoryTheory.LeftDerivedByReplacement
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Total left derived pullback of scheme modules

At a stalk, pullback is extension of scalars. It preserves homotopy equivalences even
when the ring map is not flat. On stalkwise K-projective complexes this suffices for
preservation of quasi-isomorphisms. The locally semifree replacement therefore computes
the right Kan extension along the derived localization.
-/

public section

open CategoryTheory CategoryTheory.Functor HomologicalComplex AlgebraicGeometry

namespace CategoryTheory.Adjunction

/-- An additive left adjoint between abelian categories sends K-projective cochain complexes
to K-projective complexes if its right adjoint preserves homology. -/
theorem isKProjective_map_of_preservesHomology {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive] [G.Additive]
    [G.PreservesHomology] (K : CochainComplex C ℤ) [K.IsKProjective] :
    CochainComplex.IsKProjective ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  constructor
  intro L b hL
  let c : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj L := {
    f := fun i => adj.homEquiv _ _ (b.f i)
    comm' := fun i j _ => (adj.homEquiv_naturality_left_square (K.d i j) (b.f j)
      (b.f i) (L.d i j) (b.comm i j).symm).symm }
  have h : ((G.mapHomologicalComplex (.up ℤ)).obj L).Acyclic := fun i =>
    (show (L.sc i).Exact from hL i).map G
  let H := CochainComplex.IsKProjective.homotopyZero c h
  let m (i j : ℤ) := (adj.homEquiv (K.X i) (L.X j)).symm (H.hom i j)
  refine ⟨⟨m, ?_, ?_⟩⟩
  · intro i j hij
    dsimp only [m]
    rw [H.zero i j hij, adj.homAddEquiv_symm_zero]
  · intro i
    have p : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
    have s : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    rw [dNext_eq _ s, prevD_eq _ p, zero_f, add_zero]
    have he := H.comm i
    rw [dNext_eq _ s, prevD_eq _ p, zero_f, add_zero] at he
    apply (adj.homEquiv (K.X i) (L.X i)).injective
    change adj.homEquiv _ _ (b.f i) = adj.homEquiv _ _
      (F.map (K.d i (i + 1)) ≫ m (i + 1) i + m i (i - 1) ≫ L.d (i - 1) i)
    simp only [m, adj.homAddEquiv_add, adj.homEquiv_naturality_left,
      adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact he

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {K L : CochainComplex X.Modules ℤ}

/-- Extension of scalars along a homomorphism of commutative rings preserves addition of
module morphisms. -/
local instance extendScalarsAdditive {R S : Type} [CommRing R] [CommRing S] (r : R →+* S) :
    (ModuleCat.extendScalars.{0, 0, 0} r).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{0} r).left_adjoint_additive

/-- Arbitrary scheme pullback, applied term by term, preserves stalkwise K-projectivity. -/
theorem StalkwiseKProjective.pullback (hK : StalkwiseKProjective K) :
    StalkwiseKProjective (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj K) := by
  intro y
  have := hK (f y)
  let e := Functor.mapHomologicalComplexCompIso (pullbackStalkIso y f) (.up ℤ)
  let adj := ModuleCat.extendRestrictScalarsAdj.{0} (f.stalkMap y).hom
  exact (CochainComplex.isKProjective_iff_of_iso (e.app K)).mpr
    (adj.isKProjective_map_of_preservesHomology
      (((stalkFunctor (f y)).mapHomologicalComplex (.up ℤ)).obj K))

/-- Termwise pullback along any scheme morphism preserves quasi-isomorphisms between
stalkwise K-projective cochain complexes. -/
theorem quasiIso_pullback_of_stalkwiseKProjective (a : K ⟶ L) (hK : StalkwiseKProjective K)
    (hL : StalkwiseKProjective L) [QuasiIso a] :
    QuasiIso (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map a) := by
  apply quasiIso_of_stalkFunctor_map
  intro y
  have := hK (f y)
  have := hL (f y)
  let g := ((stalkFunctor (f y)).mapHomologicalComplex (.up ℤ)).map a
  have hg := (CochainComplex.IsKProjective.quasiIso_iff g).mp inferInstance
  let E := ModuleCat.extendScalars.{0} (f.stalkMap y).hom
  have he : QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map g) :=
    homotopyEquivalences_le_quasiIso _ _ _ (E.homotopyEquivalences_mapHomologicalComplex_map g hg)
  let e := Functor.mapHomologicalComplexCompIso (pullbackStalkIso y f) (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ ((E.mapHomologicalComplex (.up ℤ)).map g)
    (Arrow.isoOfNatIso e (Arrow.mk a))).mpr he

end AlgebraicGeometry.Scheme.Modules

namespace MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks

open _root_.AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- Locally semifree replacement followed by termwise pullback and the derived quotient
inverts all quasi-isomorphisms of module complexes. -/
theorem locallySemifree_pullback_inverts : (quasiIso X.Modules (.up ℤ)).IsInvertedBy
    (locallySemifree X ⋙ pullbackBefore f) := by
  intro K L a ha
  have : QuasiIso a := ha
  have := quasiIso_locallySemifreeπ X K
  have := quasiIso_locallySemifreeπ X L
  have : QuasiIso ((locallySemifree X).map a ≫ (locallySemifreeπ X).app L) := by
    rw [(locallySemifreeπ X).naturality]
    change QuasiIso ((locallySemifreeπ X).app K ≫ a)
    infer_instance
  have := quasiIso_of_comp_right ((locallySemifree X).map a) ((locallySemifreeπ X).app L)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (quasiIso_pullback_of_stalkwiseKProjective f _ (stalkwiseKProjective_locallySemifree K)
      (stalkwiseKProjective_locallySemifree L))

end MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks

namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

open _root_.AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks

attribute [local instance] HasDerivedCategory.standard

/-- Adapt the actual derived scheme-module pullback, with its native derived counit. -/
theorem actual_scheme_derived_pullback (X Y : Scheme.{0}) (f : Y ⟶ X) :
    DerivedPullbackSource f := by
  let T := locallySemifree X ⋙ pullbackBefore f
  let h := locallySemifree_pullback_inverts f
  let F := Localization.lift T h DerivedCategory.Q
  let d : DerivedCategory.Q ⋙ F ≅ T := Localization.fac T h DerivedCategory.Q
  have hd : F.IsLeftDerivedFunctor (d.hom ≫ whiskerRight (locallySemifreeπ X) (pullbackBefore f))
      (quasiIso X.Modules (.up ℤ)) := by
    refine isLeftDerivedFunctor_of_replacement _ _ d (fun K => quasiIso_locallySemifreeπ X K) ?_
    intro K
    have := quasiIso_locallySemifreeπ X ((locallySemifree X).obj K)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (quasiIso_pullback_of_stalkwiseKProjective f _
        (stalkwiseKProjective_locallySemifree ((locallySemifree X).obj K))
        (stalkwiseKProjective_locallySemifree K))
  exact ⟨HasLeftDerivedFunctor.mk' F (d.hom ≫ whiskerRight (locallySemifreeπ X) (pullbackBefore f))⟩

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
