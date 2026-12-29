/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/AlgebraicGeometry/Modules/Tilde.lean` (Mathlib):
Copyright (c) 2024 Weihong Xu. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Kevin Buzzard, Johan Commelin, Amelia Livingston, Sophie Morel, Jujian Zhang, Weihong Xu,
  Andrew Yang, Brian Nugent
The adapted portion is the isomorphism `e` in the proof of `isFGTilde_of_presentation`, which
follows the proof of `AlgebraicGeometry.isIso_fromTildeΓ_of_presentation`.
-/

module

public import MathlibExt.AlgebraicGeometry.FinitePresentationLocal
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Finitely presented sheaves on the affine charts of a locally Noetherian scheme

On a locally Noetherian scheme, the finitely presented sheaves of modules are those associated to
finitely generated modules on suitable affine charts around every point, and the sheaves which are
zero or finitely presented are stable under cokernels, binary direct sums and kernels of maps to
quasi-coherent sheaves.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-- The sheaf of modules `F` on `Spec R` is associated to a finitely generated `R`-module. -/
def IsFGTilde {R : CommRingCat.{u}} (F : (Spec R).Modules) : Prop :=
  ∃ M : ModuleCat.{u} R, Module.Finite R M ∧ Nonempty (F ≅ (tilde.functor R).obj M)

/-- A sheaf of modules on `Spec R` which is isomorphic to one associated to a finitely generated
`R`-module is associated to a finitely generated `R`-module. -/
lemma IsFGTilde.of_iso {R : CommRingCat.{u}} {F F' : (Spec R).Modules} (e : F ≅ F')
    (h : IsFGTilde F) : IsFGTilde F' := by
  obtain ⟨M, hM, ⟨i⟩⟩ := h
  exact ⟨M, hM, ⟨e.symm ≪≫ i⟩⟩

set_option backward.isDefEq.respectTransparency false in
private lemma isFGTilde_of_presentation {R : CommRingCat.{u}} (F : (Spec R).Modules)
    (σ : F.Presentation) (hσ : σ.IsFinite) : IsFGTilde F := by
  let g := (tilde.functor R).preimage <| (tildeFinsupp _).hom ≫ σ.relations.π ≫ kernel.ι _ ≫
    (tildeFinsupp _).inv
  let iso : cokernel ((tilde.functor R).map g) ≅ cokernel (σ.relations.π ≫ kernel.ι _) := by
    refine cokernel.mapIso _ _ (tildeFinsupp _) (tildeFinsupp _) ?_
    simp only [g, (tilde.functor R).map_preimage]
    simp
  have e : (tilde.functor R).obj (cokernel g) ≅ F :=
    PreservesCokernel.iso (tilde.functor R) g ≪≫ iso ≪≫
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) σ.isColimit
  refine ⟨cokernel g, ?_, ⟨e.symm⟩⟩
  have : Finite σ.generators.I := hσ.isFiniteType_generators.finite
  have : Module.Finite R (ModuleCat.of R (σ.generators.I →₀ R)) :=
    inferInstanceAs (Module.Finite R (σ.generators.I →₀ R))
  exact Module.Finite.of_surjective (cokernel.π g).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

private lemma isFGTilde_cokernel {R : CommRingCat.{u}} {F G : (Spec R).Modules}
    (m : F ⟶ G) (hF : IsFGTilde F) (hG : IsFGTilde G) : IsFGTilde (cokernel m) := by
  obtain ⟨M, hM, ⟨a⟩⟩ := hF
  obtain ⟨N, hN, ⟨b⟩⟩ := hG
  let g : M ⟶ N := (tilde.functor R).preimage (a.inv ≫ m ≫ b.hom)
  have hg : (tilde.functor R).map g = a.inv ≫ m ≫ b.hom := (tilde.functor R).map_preimage _
  refine ⟨cokernel g, Module.Finite.of_surjective (cokernel.π g).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance), ⟨?_⟩⟩
  exact cokernel.mapIso m ((tilde.functor R).map g) a b (by rw [hg]; simp) ≪≫
    (PreservesCokernel.iso (tilde.functor R) g).symm

private lemma isFGTilde_biprod {R : CommRingCat.{u}} {F G : (Spec R).Modules}
    (hF : IsFGTilde F) (hG : IsFGTilde G) : IsFGTilde (F ⊞ G) := by
  obtain ⟨M, hM, ⟨a⟩⟩ := hF
  obtain ⟨N, hN, ⟨b⟩⟩ := hG
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tilde.functor R)
  refine ⟨M ⊞ N, Module.Finite.equiv (ModuleCat.biprodIsoProd M N).symm.toLinearEquiv, ⟨?_⟩⟩
  exact biprod.mapIso a b ≪≫ ((tilde.functor R).mapBiprod M N).symm

variable {X Y : Scheme.{u}}

/-- The restriction of a finitely presented sheaf to a chart comes from a finite module as soon as
the chart lies in an open subset with a finite presentation. -/
private lemma isFGTilde_restrict (F : X.Modules) {W : X.Opens} (σ : (F.restrict W.ι).Presentation)
    (hσ : σ.IsFinite) {R : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f]
    (hf : f.opensRange ≤ W) : IsFGTilde (F.restrict f) := by
  let g : Spec R ⟶ W := IsOpenImmersion.lift W.ι f (by
    rw [Scheme.Opens.range_ι]; exact hf)
  have hg : g ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion g := by
    have : IsOpenImmersion (g ≫ W.ι) := by rw [hg]; infer_instance
    exact IsOpenImmersion.of_comp g W.ι
  exact (isFGTilde_of_presentation _ (presentationRestrict g σ) inferInstance).of_iso
    (((restrictFunctorComp g W.ι).app F).symm ≪≫ (restrictFunctorCongr hg).app F)

/-- **Charts of a finitely presented sheaf.** Every point has an open neighbourhood such that the
sheaf comes from a finite module on each chart inside it. -/
private theorem exists_nhd_isFGTilde (F : X.Modules) (h : SheafOfModules.IsFinitePresentation.{u} F)
    (x : X) : ∃ W : X.Opens, x ∈ W ∧ ∀ {R : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f],
      f.opensRange ≤ W → IsFGTilde (F.restrict f) := by
  obtain ⟨ι, U, σ, hU, -, hσ⟩ := exists_isOpenCover_isFinite_presentation F h
  obtain ⟨i, hi⟩ := hU.exists_mem x
  exact ⟨U i, hi, fun f _ hf => isFGTilde_restrict F (σ i) (hσ i) f hf⟩

set_option backward.isDefEq.respectTransparency false in
private lemma exists_presentation_of_iso {M N : X.Modules} (e : M ≅ N) (σ : M.Presentation)
    (hσ : σ.IsFinite) : ∃ τ : N.Presentation, τ.IsFinite :=
  ⟨SheafOfModules.Presentation.ofIsIso.{u, u, u} e.hom σ,
    { isFiniteType_generators := ⟨hσ.isFiniteType_generators.finite⟩
      isFiniteType_relations := ⟨hσ.isFiniteType_relations.finite⟩ }⟩

/-- **Recognizing finitely presented sheaves on charts.** A sheaf of modules `F` on a locally
Noetherian scheme `X` is finitely presented if every point of `X` lies in the image of an open
immersion `f : Spec R ⟶ X` such that the restriction of `F` along `f` is associated to a finitely
generated `R`-module. -/
theorem isFinitePresentation_of_charts [IsLocallyNoetherian X] (F : X.Modules)
    (h : ∀ x : X, ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ X) (_ : IsOpenImmersion f),
      x ∈ f.opensRange ∧ IsFGTilde (F.restrict f)) :
    SheafOfModules.IsFinitePresentation.{u} F := by
  choose R f hf hx hF using h
  have key (x : X) : ∃ σ : (F.restrict (f x).opensRange.ι).Presentation, σ.IsFinite := by
    obtain ⟨M, hM, ⟨e⟩⟩ := hF x
    have : IsNoetherianRing (R x) := by
      have : IsLocallyNoetherian (Spec (R x)) := isLocallyNoetherian_of_isOpenImmersion (f x)
      exact isLocallyNoetherian_Spec.mp this
    obtain ⟨σ, hσ⟩ := exists_isFinite_presentation_tilde M
    let g := (f x).isoOpensRange.inv
    have hg : g ≫ f x = (f x).opensRange.ι := (f x).isoOpensRange_inv_comp
    obtain ⟨τ, hτ⟩ := exists_presentation_of_iso e.symm σ hσ
    let θ : (F.restrict (f x)).restrict g ≅ F.restrict (f x).opensRange.ι :=
      ((restrictFunctorComp g (f x)).app F).symm ≪≫ (restrictFunctorCongr hg).app F
    exact exists_presentation_of_iso θ (presentationRestrict g τ) inferInstance
  choose σ hσ using key
  refine isFinitePresentation_of_isOpenCover F (fun x : X => (f x).opensRange) ?_ σ hσ
  rw [IsOpenCover, eq_top_iff]
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, hx x⟩

private lemma isFGTilde_of_isZero {R : CommRingCat.{u}} {F : (Spec R).Modules} (h : IsZero F) :
    IsFGTilde F :=
  ⟨ModuleCat.of R PUnit, inferInstanceAs (Module.Finite R PUnit),
    ⟨h.iso ((tilde.functor R).map_isZero (ModuleCat.isZero_of_subsingleton _))⟩⟩

/-- The sheaf of modules `F` is zero or finitely presented. -/
abbrev ZeroOrFP (F : X.Modules) : Prop := IsZero F ∨ SheafOfModules.IsFinitePresentation.{u} F

/-- Let `F` be a sheaf of modules on a scheme which is zero or finitely presented. Every point has
an open neighbourhood `W` such that the restriction of `F` along every open immersion
`f : Spec R ⟶ X` with image in `W` is associated to a finitely generated `R`-module. -/
theorem ZeroOrFP.exists_nhd {F : X.Modules} (h : ZeroOrFP F) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ {R : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f],
      f.opensRange ≤ W → IsFGTilde (F.restrict f) := by
  rcases h with h | h
  · exact ⟨⊤, trivial, fun f _ _ => isFGTilde_of_isZero ((restrictFunctor f).map_isZero h)⟩
  · exact exists_nhd_isFGTilde F h x

/-- Let `F` and `G` be sheaves of modules on a scheme, each of them zero or finitely presented.
Every point lies in the image of an open immersion from an affine scheme along which both `F` and
`G` restrict to sheaves associated to finitely generated modules. -/
theorem ZeroOrFP.exists_chart₂ {F G : X.Modules} (hF : ZeroOrFP F) (hG : ZeroOrFP G) (x : X) :
    ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ X) (_ : IsOpenImmersion f),
      x ∈ f.opensRange ∧ IsFGTilde (F.restrict f) ∧ IsFGTilde (G.restrict f) := by
  obtain ⟨W, hW, h⟩ := hF.exists_nhd x
  obtain ⟨W', hW', h'⟩ := hG.exists_nhd x
  obtain ⟨R, f, hf, hx, hle⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ W ⊓ W' from ⟨hW, hW'⟩)
  exact ⟨R, f, hf, hx, h f (hle.trans inf_le_left), h' f (hle.trans inf_le_right)⟩

/-- On a locally Noetherian scheme, the cokernel of a map between sheaves of modules which are zero
or finitely presented is zero or finitely presented. -/
theorem ZeroOrFP.cokernel [IsLocallyNoetherian X] {F G : X.Modules} (m : F ⟶ G)
    (hF : ZeroOrFP F) (hG : ZeroOrFP G) : ZeroOrFP (cokernel m) := by
  refine Or.inr (isFinitePresentation_of_charts _ fun x => ?_)
  obtain ⟨R, f, hf, hx, h, h'⟩ := hF.exists_chart₂ hG x
  exact ⟨R, f, hf, hx, (isFGTilde_cokernel ((restrictFunctor f).map m) h h').of_iso
    (PreservesCokernel.iso (restrictFunctor f) m).symm⟩

/-- The restriction of sheaves of modules along an open immersion is an additive functor. -/
instance additive_restrictFunctor (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctor f).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (restrictFunctor f)
  Functor.additive_of_preservesBinaryBiproducts _

/-- On a locally Noetherian scheme, the direct sum of two sheaves of modules which are zero or
finitely presented is zero or finitely presented. -/
theorem ZeroOrFP.biprod [IsLocallyNoetherian X] {F G : X.Modules}
    (hF : ZeroOrFP F) (hG : ZeroOrFP G) : ZeroOrFP (F ⊞ G) := by
  refine Or.inr (isFinitePresentation_of_charts _ fun x => ?_)
  obtain ⟨R, f, hf, hx, h, h'⟩ := hF.exists_chart₂ hG x
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (restrictFunctor f)
  exact ⟨R, f, hf, hx, (isFGTilde_biprod h h').of_iso
    ((restrictFunctor f).mapBiprod F G).symm⟩

private lemma isFGTilde_kernel {R : CommRingCat.{u}} [IsNoetherianRing R] {F G : (Spec R).Modules}
    (m : F ⟶ G) (hF : IsFGTilde F) [SheafOfModules.IsQuasicoherent.{u} G] :
    IsFGTilde (kernel m) := by
  obtain ⟨M, hM, ⟨a⟩⟩ := hF
  let N := (modulesSpecToSheaf.obj G).presheaf.obj (op ⊤)
  let b : G ≅ (tilde.functor R).obj N := (asIso G.fromTildeΓ).symm
  let g : M ⟶ N := (tilde.functor R).preimage (a.inv ≫ m ≫ b.hom)
  have hg : (tilde.functor R).map g = a.inv ≫ m ≫ b.hom := (tilde.functor R).map_preimage _
  have : _root_.IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  refine ⟨kernel g, Module.Finite.of_injective (kernel.ι g).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance), ⟨?_⟩⟩
  exact kernel.mapIso m ((tilde.functor R).map g) a b (by rw [hg]; simp) ≪≫
    (PreservesKernel.iso (tilde.functor R) g).symm

/-- Let `F` be a sheaf of modules on a locally Noetherian scheme which is zero or finitely
presented, and let `G` be a quasi-coherent sheaf. The kernel of every map `F ⟶ G` is zero or
finitely presented. -/
theorem ZeroOrFP.kernel [IsLocallyNoetherian X] {F G : X.Modules} (m : F ⟶ G)
    (hF : ZeroOrFP F) [SheafOfModules.IsQuasicoherent.{u} G] : ZeroOrFP (kernel m) := by
  refine Or.inr (isFinitePresentation_of_charts _ fun x => ?_)
  obtain ⟨W, hW, h⟩ := hF.exists_nhd x
  obtain ⟨R, f, hf, hx, hle⟩ := Scheme.exists_affine_mem_range_and_range_subset hW
  have : IsNoetherianRing R := by
    have : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion f
    exact isLocallyNoetherian_Spec.mp this
  exact ⟨R, f, hf, hx, (isFGTilde_kernel ((restrictFunctor f).map m) (h f hle)).of_iso
    (PreservesKernel.iso (restrictFunctor f) m).symm⟩

end AlgebraicGeometry.Scheme.Modules
