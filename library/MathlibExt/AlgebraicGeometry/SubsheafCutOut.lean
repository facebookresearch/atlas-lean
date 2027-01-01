/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PushforwardQuasicoherent

/-!
# Subsheaves cut out by conditions on finitely many charts

Let `F` be a quasi-coherent sheaf on a locally Noetherian scheme and `U` an open subset, and let
finitely many maps from restrictions of `F` to affine charts to quasi-coherent sheaves vanishing
over `U` be given. Some quasi-coherent subsheaf of `F` has the same restriction to `U`, and all
these maps are zero on it.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

open MathlibExt.AlgebraicGeometry.CoherentClosure in
/-- The kernel of a map of quasi-coherent sheaves is quasi-coherent. -/
private theorem isQuasicoherent_kernel {F G : X.Modules} (m : F ⟶ G)
    [SheafOfModules.IsQuasicoherent.{u} F] [SheafOfModules.IsQuasicoherent.{u} G] :
    SheafOfModules.IsQuasicoherent.{u} (kernel m) :=
  (isQuasicoherent_iff _).mpr fun U hU => (tilde.functor _).essImage.prop_of_iso
    (PreservesKernel.iso (restrictFunctor hU.fromSpec) m).symm
    (qc_kernel ((isQuasicoherent_iff F).mp ‹_› U hU) ((isQuasicoherent_iff G).mp ‹_› U hU) _)

/-- The direct image of a quasi-coherent sheaf along an open immersion to a locally Noetherian
scheme is quasi-coherent. -/
private theorem isQuasicoherent_pushforward_chart [IsLocallyNoetherian X] {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsOpenImmersion f] (T : Y.Modules) [SheafOfModules.IsQuasicoherent.{u} T] :
    SheafOfModules.IsQuasicoherent.{u} ((pushforward f).obj T) := by
  let i := f.isoOpensRange
  let T' : (f.opensRange : Scheme.{u}).Modules := T.restrict i.inv
  have h1 : (pushforward f).obj T ≅ (pushforward f.opensRange.ι).obj T' := by
    refine (pushforwardCongr (f.isoOpensRange_hom_ι).symm).app T ≪≫
      ((pushforwardComp i.hom f.opensRange.ι).app T).symm ≪≫
        (pushforward f.opensRange.ι).mapIso ?_
    refine ((restrictFunctorId).app _).symm ≪≫
      (restrictFunctorCongr i.inv_hom_id.symm).app _ ≪≫ (restrictFunctorComp i.inv i.hom).app _ ≪≫
        (restrictFunctor i.inv).mapIso ((restrictFunctorAdjCounitIso i.hom).app T)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso h1.symm
    (isQuasicoherent_pushforward_ι f.opensRange T')

/-- A sheaf of modules on a scheme is zero if its only section over every open subset is zero. -/
lemma isZero_of_sections (F : X.Modules) (h : ∀ O : X.Opens, Subsingleton Γ(F, O)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext O s
  exact (h O).elim _ _

private lemma subsingleton_sections {F : X.Modules} (h : IsZero F) (O : X.Opens) :
    Subsingleton Γ(F, O) := by
  refine ⟨fun s t => ?_⟩
  have h0 : 𝟙 F = 0 := (IsZero.iff_id_eq_zero F).mp h
  have key (s : Γ(F, O)) : s = 0 := by
    have := congr(($h0).app O s)
    exact this
  rw [key s, key t]

/-- Let `F` be a sheaf of modules on a scheme whose restriction to the open subset `W` is zero. The
only section of `F` over an open subset of `W` is zero. -/
lemma subsingleton_sections_of_le {F : X.Modules} {W : X.Opens} (h : IsZero (F.restrict W.ι))
    (O : X.Opens) (hO : O ≤ W) : Subsingleton Γ(F, O) := by
  have h1 : W.ι ''ᵁ (W.ι ⁻¹ᵁ O) = O := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hO
  have h2 : Subsingleton Γ(F, W.ι ''ᵁ (W.ι ⁻¹ᵁ O)) := subsingleton_sections h (W.ι ⁻¹ᵁ O)
  rwa [h1] at h2

/-- **Cutting out a subsheaf by one chart.** Let `F` be a quasi-coherent sheaf on a locally
Noetherian scheme, `f` an open immersion from an affine scheme and `q` a map from the restriction of
`F` along `f` to a quasi-coherent sheaf vanishing over `f⁻¹(U)`. There is a quasi-coherent subsheaf
of `F` with the same restriction to `U` on which `q` vanishes. -/
private theorem exists_cutOut_one [IsLocallyNoetherian X] (F : X.Modules)
    [SheafOfModules.IsQuasicoherent.{u} F] {R : CommRingCat.{u}} (f : Spec R ⟶ X)
    [IsOpenImmersion f] (T : (Spec R).Modules) [SheafOfModules.IsQuasicoherent.{u} T]
    (q : F.restrict f ⟶ T) (U : X.Opens) (hT : IsZero (T.restrict (f ⁻¹ᵁ U).ι)) :
    ∃ (A : X.Modules) (j : A ⟶ F), SheafOfModules.IsQuasicoherent.{u} A ∧ Mono j ∧
      (restrictFunctor f).map j ≫ q = 0 ∧ IsIso ((restrictFunctor U.ι).map j) := by
  let adj := restrictAdjunction f
  let m : F ⟶ (pushforward f).obj T := adj.homEquiv _ _ q
  have hqc := isQuasicoherent_pushforward_chart f T
  refine ⟨kernel m, kernel.ι m, isQuasicoherent_kernel m, inferInstance, ?_, ?_⟩
  · apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left]
    change kernel.ι m ≫ m = _
    rw [kernel.condition, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  · have hz : IsZero ((restrictFunctor U.ι).obj ((pushforward f).obj T)) := by
      refine isZero_of_sections _ fun O => ?_
      refine subsingleton_sections_of_le hT (f ⁻¹ᵁ (U.ι ''ᵁ O)) (Scheme.Hom.preimage_mono f ?_)
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have h0 : (restrictFunctor U.ι).map m = 0 := hz.eq_of_tgt _ _
    rw [← kernelComparison_comp_ι m (restrictFunctor U.ι)]
    have : IsIso (kernel.ι ((restrictFunctor U.ι).map m)) := kernel.ι_of_zero h0
    infer_instance

/-- A condition on the sheaf `F` over an affine chart: an open immersion `f : Spec R ⟶ X`, a
quasi-coherent sheaf `T` on `Spec R` vanishing over `f⁻¹(U)`, and a map `q` to `T` from the
restriction of `F` along `f`. -/
structure ChartCondition (F : X.Modules) (U : X.Opens) where
  /-- The ring of the chart. -/
  R : CommRingCat.{u}
  /-- The chart. -/
  f : Spec R ⟶ X
  /-- The chart is an open immersion. -/
  isOpenImmersion : IsOpenImmersion f
  /-- The target sheaf on the chart. -/
  T : (Spec R).Modules
  /-- The target sheaf is quasi-coherent. -/
  isQuasicoherent : SheafOfModules.IsQuasicoherent.{u} T
  /-- The map whose kernel is imposed. -/
  q : F.restrict f ⟶ T
  /-- The target sheaf vanishes over the preimage of `U`. -/
  isZero : IsZero (T.restrict (f ⁻¹ᵁ U).ι)

attribute [instance] ChartCondition.isOpenImmersion ChartCondition.isQuasicoherent

/-- **Cutting out a subsheaf by finitely many charts.** Let `F` be a quasi-coherent sheaf on a
locally Noetherian scheme, `U` an open subset and `l` a finite list of conditions on `F` over affine
charts, each given by a map to a quasi-coherent sheaf vanishing over `U`. There is a quasi-coherent
subsheaf of `F` with the same restriction to `U` on which all the maps of the list vanish. -/
theorem exists_cutOut [IsLocallyNoetherian X] (F : X.Modules)
    [SheafOfModules.IsQuasicoherent.{u} F] (U : X.Opens) (l : List (ChartCondition F U)) :
    ∃ (A : X.Modules) (j : A ⟶ F), SheafOfModules.IsQuasicoherent.{u} A ∧ Mono j ∧
      IsIso ((restrictFunctor U.ι).map j) ∧ ∀ c ∈ l, (restrictFunctor c.f).map j ≫ c.q = 0 := by
  induction l with
  | nil => exact ⟨F, 𝟙 F, inferInstance, inferInstance, inferInstance, by simp⟩
  | cons c l ih =>
    obtain ⟨A, j, hA, hj, hjU, h⟩ := ih
    obtain ⟨A', j', hA', hj', h', hU'⟩ := exists_cutOut_one A c.f c.T
      ((restrictFunctor c.f).map j ≫ c.q) U c.isZero
    refine ⟨A', j' ≫ j, hA', mono_comp _ _, ?_, ?_⟩
    · rw [Functor.map_comp]; infer_instance
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rw [Functor.map_comp, Category.assoc]; exact h'
      · rw [Functor.map_comp, Category.assoc, h d hd, comp_zero]

end AlgebraicGeometry.Scheme.Modules
