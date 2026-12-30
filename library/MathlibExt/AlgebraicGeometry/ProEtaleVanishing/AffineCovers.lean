/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.AffineObjects
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.CechDescent
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

/-!
# Affine covers in the pro-étale site

Every covering sieve of an affine object is refined by one affine object covering it, and cohomology
classes of positive degree die on such a cover.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {X : Scheme.{u}}

-- An open subscheme of an object of the pro-étale site, as an object.
noncomputable def restrictObj (W : X.ProEt) (O : ((toScheme X).obj W).Opens) : X.ProEt :=
  have : WeaklyEtale (O.ι ≫ (show (toScheme X).obj W ⟶ X from W.hom)) :=
    MorphismProperty.comp_mem _ _ _ inferInstance W.prop
  ProEt.mk (O.ι ≫ (show (toScheme X).obj W ⟶ X from W.hom))

-- The inclusion of an open subscheme of an object of the pro-étale site.
noncomputable def restrictι (W : X.ProEt) (O : ((toScheme X).obj W).Opens) :
    restrictObj W O ⟶ W :=
  MorphismProperty.Over.homMk O.ι rfl trivial

theorem toScheme_restrictι (W : X.ProEt) (O : ((toScheme X).obj W).Opens) :
    (toScheme X).map (restrictι W O) = O.ι := rfl

-- A covering morphism, as a condition on its singleton sieve.
abbrev IsCover {U V : X.ProEt} (f : U ⟶ V) : Prop :=
  Sieve.generate (Presieve.singleton f) ∈ ProEt.topology X V

-- A jointly surjective finite family of affine objects over an affine object is covering.
theorem ofArrows_mem_topology {ι : Type u} [Finite ι] {V : X.ProEt} (T : ι → X.ProEt)
    (f : ∀ i, T i ⟶ V) (hV : IsAffine V.left) (hT : ∀ i, IsAffine (T i).left)
    (h : ∀ v : V.left, ∃ (i : ι) (t : (T i).left), ((toScheme X).map (f i)) t = v) :
    Sieve.ofArrows T f ∈ ProEt.topology X V := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  change (Presieve.ofArrows T f).map (toScheme X) ∈ proetalePrecoverage _
  rw [Presieve.map_ofArrows]
  let E : PreZeroHypercover.{u} ((toScheme X).obj V) :=
    ⟨ι, fun i ↦ (toScheme X).obj (T i), fun i ↦ (toScheme X).map (f i)⟩
  have hE : E.presieve₀ ∈ Scheme.precoverage @WeaklyEtale ((toScheme X).obj V) := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨h, fun i ↦ weaklyEtale_left (f i)⟩
  let 𝒰 : ((toScheme X).obj V).Cover (Scheme.precoverage @WeaklyEtale) := ⟨E, hE⟩
  have hqc : ∀ i, QuasiCompact (𝒰.f i) := fun i ↦ by
    have h1 : IsAffine ((toScheme X).obj (T i)) := hT i
    have h2 : IsAffine ((toScheme X).obj V) := hV
    exact inferInstanceAs (QuasiCompact ((toScheme X).map (f i)))
  have hfin : Finite 𝒰.I₀ := inferInstanceAs (Finite ι)
  exact ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.2 (QuasiCompactCover.of_finite (𝒰 := 𝒰)), hE⟩

-- The affine open subschemes of an object cover it.
theorem affineOpens_mem_topology (V : X.ProEt) :
    Sieve.ofArrows (fun O : ((toScheme X).obj V).affineOpens ↦ restrictObj V O.1)
      (fun O ↦ restrictι V O.1) ∈ ProEt.topology X V := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  change (Presieve.ofArrows _ _).map (toScheme X) ∈ proetalePrecoverage _
  rw [Presieve.map_ofArrows]
  let E : PreZeroHypercover.{u} ((toScheme X).obj V) :=
    ⟨((toScheme X).obj V).affineOpens, fun O ↦ (O.1 : Scheme.{u}), fun O ↦ O.1.ι⟩
  have hE : E.presieve₀ ∈ Scheme.precoverage @WeaklyEtale ((toScheme X).obj V) := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun v ↦ ?_, fun O ↦ inferInstanceAs (WeaklyEtale O.1.ι)⟩
    obtain ⟨_, ⟨O, hO, rfl⟩, hv, -⟩ :=
      ((toScheme X).obj V).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v)
        isOpen_univ
    exact ⟨⟨O, hO⟩, ⟨v, hv⟩, rfl⟩
  let 𝒰 : ((toScheme X).obj V).Cover (Scheme.precoverage @WeaklyEtale) := ⟨E, hE⟩
  exact ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.2
    (QuasiCompactCover.of_isOpenMap (𝒰 := 𝒰) fun O ↦ O.1.ι.isOpenEmbedding.isOpenMap), hE⟩

-- A morphism of abelian sheaves is an epimorphism if sections over affine objects lift on affine
-- covers.
theorem epi_of_forall_affine {A B : Sheaf (ProEt.topology X) Ab.{u + 1}} (φ : A ⟶ B)
    (h : ∀ (V : X.ProEt) (_ : IsAffine V.left)
      (σ : (freeSheaf.{u + 1} (ProEt.topology X)).obj V ⟶ B), ∃ (W : X.ProEt) (t : W ⟶ V)
        (l : (freeSheaf.{u + 1} (ProEt.topology X)).obj W ⟶ A), IsCover t ∧
          (freeSheaf.{u + 1} (ProEt.topology X)).map t ≫ σ = l ≫ φ) : Epi φ := by
  refine Preadditive.epi_of_cancel_zero _ fun {K} g hg ↦ ?_
  have h1 : ∀ (V : X.ProEt) (_ : IsAffine V.left)
      (σ : (freeSheaf.{u + 1} (ProEt.topology X)).obj V ⟶ B), σ ≫ g = 0 := by
    intro V hV σ
    obtain ⟨W, t, l, ht, hl⟩ := h V hV σ
    have := epi_freeSheaf_map.{u + 1} _ t ht
    rw [← cancel_epi ((freeSheaf.{u + 1} (ProEt.topology X)).map t), ← Category.assoc, hl,
      Category.assoc, hg, comp_zero, comp_zero]
  apply Sheaf.hom_ext
  ext V s
  change g.hom.app V s = 0
  refine section_eq_zero.{u + 1} _ K _ (affineOpens_mem_topology V.unop) _ ?_
  rintro W _ ⟨T, a, b, ⟨O⟩, rfl⟩
  have h2 := h1 (restrictObj V.unop O.1) O.2
    ((freeSheafHomEquiv.{u + 1} _ _ B).symm (B.obj.map (restrictι V.unop O.1).op s))
  have h3 := congrArg (freeSheafHomEquiv.{u + 1} _ _ K) h2
  rw [freeSheafHomEquiv_apply_comp, Equiv.apply_symm_apply, freeSheafHomEquiv_zero] at h3
  have h4 : K.obj.map (restrictι V.unop O.1).op (g.hom.app V s) = 0 := by
    rw [← h3]
    exact (ConcreteCategory.congr_hom (g.hom.naturality (restrictι V.unop O.1).op) s).symm
  rw [op_comp, Functor.map_comp]
  refine (congrArg (K.obj.map a.op) h4).trans (map_zero _)

-- A surjective morphism of affine objects is covering.
theorem isCover_of_surjective {T V : X.ProEt} (f : T ⟶ V) (hV : IsAffine V.left)
    (hT : IsAffine T.left) (h : Function.Surjective ((toScheme X).map f)) : IsCover f := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  change (Presieve.singleton f).map (toScheme X) ∈ proetalePrecoverage _
  rw [Presieve.map_singleton]
  have : Surjective ((toScheme X).map f) := ⟨h⟩
  have : IsAffine ((toScheme X).obj T) := hT
  have : IsAffine ((toScheme X).obj V) := hV
  exact Hom.singleton_mem_propQCPrecoverage (weaklyEtale_left f)

-- A covering sieve of an affine object contains a finite jointly surjective family of affine
-- objects.
theorem exists_affine_family {V : X.ProEt} (hV : IsAffine V.left) (S : Sieve V)
    (hS : S ∈ ProEt.topology X V) :
    ∃ (n : ℕ) (T : Fin n → X.ProEt) (f : ∀ i, T i ⟶ V), (∀ i, IsAffine (T i).left) ∧
      (∀ i, S (f i)) ∧
        ∀ v : V.left, ∃ (i : Fin n) (t : (T i).left), ((toScheme X).map (f i)) t = v := by
  have hS' : ∃ R ∈ ProEt.precoverage X V, R ≤ S.arrows := by
    have h1 : PreservesLimitsOfShape WalkingCospan (toScheme X) := inferInstance
    exact (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
      (J := proetalePrecoverage.comap (toScheme X))).1 hS
  obtain ⟨R, hR, hRS⟩ := hS'
  obtain ⟨ι, W, g, rfl⟩ := R.exists_eq_ofArrows
  change (Presieve.ofArrows W g).map (toScheme X) ∈ proetalePrecoverage _ at hR
  rw [Presieve.map_ofArrows] at hR
  let E : PreZeroHypercover ((toScheme X).obj V) :=
    ⟨ι, fun i ↦ (toScheme X).obj (W i), fun i ↦ (toScheme X).map (g i)⟩
  have hE : QuasiCompactCover E := Scheme.presieve₀_mem_qcPrecoverage_iff.1 hR.1
  have hV' : IsAffine ((toScheme X).obj V) := hV
  obtain ⟨n, a, O, hO, hcov⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact E
    (U := ⊤) isCompact_univ
  refine ⟨n, fun i ↦ restrictObj (W (a i)) (O i), fun i ↦ restrictι (W (a i)) (O i) ≫ g (a i),
    fun i ↦ hO i, fun i ↦ ?_, fun v ↦ ?_⟩
  · exact S.downward_closed (hRS _ _ (Presieve.ofArrows.mk (a i))) _
  · have hv : v ∈ ⋃ i, E.f (a i) '' (O i : Set (E.X (a i))) := by
      rw [hcov]
      trivial
    obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.1 hv
    refine ⟨i, ⟨t, ht⟩, ?_⟩
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    rfl

section Coproduct

variable {ι : Type u} (T : ι → X.ProEt)

-- The disjoint union of finitely many objects of the pro-étale site.
noncomputable def sigmaObj : X.ProEt :=
  have : WeaklyEtale (Sigma.desc fun i ↦ (show (toScheme X).obj (T i) ⟶ X from (T i).hom)) :=
    IsZariskiLocalAtSource.sigmaDesc fun i ↦ (T i).prop
  ProEt.mk (Sigma.desc fun i ↦ (show (toScheme X).obj (T i) ⟶ X from (T i).hom))

-- The inclusion of a component in the disjoint union.
noncomputable def sigmaι (i : ι) : T i ⟶ sigmaObj T :=
  MorphismProperty.Over.homMk (Sigma.ι (fun i ↦ (toScheme X).obj (T i)) i)
    (Sigma.ι_comp_desc _ _) trivial

theorem toScheme_sigmaι (i : ι) :
    (toScheme X).map (sigmaι T i) = Sigma.ι (fun i ↦ (toScheme X).obj (T i)) i := rfl

-- The morphism from a disjoint union given by its components.
noncomputable def sigmaDesc {V : X.ProEt} (f : ∀ i, T i ⟶ V) : sigmaObj T ⟶ V :=
  MorphismProperty.Over.homMk (Sigma.desc fun i ↦ (toScheme X).map (f i)) (by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    refine (Sigma.ι_comp_desc_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Sigma.ι_comp_desc
      (fun i ↦ (show (toScheme X).obj (T i) ⟶ X from (T i).hom)) i).symm
    exact Over.w ((ProEt.forget X).map (f i))) trivial

@[reassoc]
theorem sigmaι_desc {V : X.ProEt} (f : ∀ i, T i ⟶ V) (i : ι) :
    sigmaι T i ≫ sigmaDesc T f = f i := by
  apply (toScheme X).map_injective
  rw [Functor.map_comp]
  exact Sigma.ι_comp_desc _ _

theorem isAffine_sigmaObj [Finite ι] (hT : ∀ i, IsAffine (T i).left) : IsAffine
    (sigmaObj T).left := by
  have : ∀ i, IsAffine ((toScheme X).obj (T i)) := hT
  exact inferInstanceAs (IsAffine (∐ fun i ↦ (toScheme X).obj (T i)))

theorem exists_sigmaι (v : (sigmaObj T).left) :
    ∃ (i : ι) (t : (T i).left), ((toScheme X).map (sigmaι T i)) t = v := by
  obtain ⟨⟨i⟩, t, ht⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective _ v
  exact ⟨i, t, ht⟩

theorem sigmaι_mem_topology [Finite ι] (hT : ∀ i, IsAffine (T i).left) :
    Sieve.ofArrows T (sigmaι T) ∈ ProEt.topology X (sigmaObj T) :=
  ofArrows_mem_topology T _ (isAffine_sigmaObj T hT) hT (exists_sigmaι T)

-- Sections of an abelian sheaf over a finite disjoint union of affine objects.
theorem bijective_sections_sigmaObj [Finite ι] (hT : ∀ i, IsAffine (T i).left)
    (G : Sheaf (ProEt.topology X) Ab.{u + 1}) :
    Function.Bijective fun (s : G.obj.obj (op (sigmaObj T))) (i : ι) ↦
      G.obj.map (sigmaι T i).op s := by
  have hG : Presieve.IsSheaf (ProEt.topology X) (G.obj ⋙ forget Ab.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj (forget Ab.{u + 1})).1 G.property)
  have h1 := (Presieve.isSheafFor_iff_generate _).2 (hG _ (sigmaι_mem_topology T hT))
  rw [Presieve.isSheafFor_arrows_iff] at h1
  have hcomp : ∀ x : ∀ i, G.obj.obj (op (T i)),
      Presieve.Arrows.Compatible (G.obj ⋙ forget Ab.{u + 1}) (sigmaι T) x := by
    intro x i j Z a b hab
    by_cases hij : i = j
    · subst hij
      have h2 : Mono (sigmaι T i) := by
        have h3 : Mono ((toScheme X).map (sigmaι T i)) :=
          inferInstanceAs (Mono (Sigma.ι (fun i ↦ (toScheme X).obj (T i)) i))
        exact (toScheme X).mono_of_mono_map h3
      rw [cancel_mono] at hab
      rw [hab]
    · have h2 : IsEmpty Z.left := isEmpty_of_commSq_sigmaι_of_ne
        (g := fun i ↦ (toScheme X).obj (T i)) (a := (toScheme X).map a) (b := (toScheme X).map b)
        ⟨by
          have h := congrArg (toScheme X).map hab
          rw [Functor.map_comp, Functor.map_comp] at h
          exact h⟩ hij
      have h3 : ∀ s : G.obj.obj (op Z), s = 0 := fun s ↦
        section_eq_zero.{u + 1} _ G ⊥ (ProEt.bot_mem_topology Z) s fun _ _ h ↦ h.elim
      exact (h3 _).trans (h3 _).symm
  refine ⟨fun s t hst ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨r, -, hr⟩ := h1 (fun i ↦ G.obj.map (sigmaι T i).op s) (hcomp _)
    rw [hr s fun i ↦ rfl, hr t fun i ↦ (congrFun hst i).symm]
  · obtain ⟨r, hr, -⟩ := h1 x (hcomp x)
    exact ⟨r, funext hr⟩

-- A cohomology class on a finite disjoint union of affine objects vanishes if it vanishes on every
-- component.
theorem eq_zero_of_res_sigmaι [Finite ι] (hT : ∀ i, IsAffine (T i).left)
    (F : Sheaf (ProEt.topology X) Ab.{u + 1}) {q : ℕ}
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology X)).obj (sigmaObj T)) F q)
    (hy : ∀ i, res.{u + 1} _ F (sigmaι T i) y = 0) : y = 0 := by
  exact eq_zero_of_bijective_sections.{u + 1} _ F (sigmaι T) (bijective_sections_sigmaObj T hT) y hy

-- **Refinement by one affine object.** If a class dies on every member of a covering sieve of an
-- affine object, it dies on one affine object covering it.
theorem exists_affine_cover {V : X.ProEt} (hV : IsAffine V.left) (S : Sieve V)
    (hS : S ∈ ProEt.topology X V) : ∃ (T : X.ProEt) (t : T ⟶ V), IsAffine T.left ∧
      IsCover t ∧ Function.Surjective ((toScheme X).map t) ∧
        ∃ (n : ℕ) (T' : ULift.{u} (Fin n) → X.ProEt), (∀ i, IsAffine (T' i).left) ∧
          ∃ e : T = sigmaObj T', ∀ i, S (sigmaι T' i ≫ eqToHom e.symm ≫ t) := by
  obtain ⟨n, T, f, hT, hf, hcov⟩ := exists_affine_family hV S hS
  let T' : ULift.{u} (Fin n) → X.ProEt := fun i ↦ T i.down
  have hT' : ∀ i, IsAffine (T' i).left := fun i ↦ hT i.down
  have hsurj : Function.Surjective ((toScheme X).map (sigmaDesc T' fun i ↦ f i.down)) := fun v ↦ by
    obtain ⟨i, t, ht⟩ := hcov v
    refine ⟨((toScheme X).map (sigmaι T' ⟨i⟩)) t, ?_⟩
    rw [← ht, ← Scheme.Hom.comp_apply, ← Functor.map_comp, sigmaι_desc]
  refine ⟨sigmaObj T', sigmaDesc T' fun i ↦ f i.down, isAffine_sigmaObj T' hT',
    isCover_of_surjective _ hV (isAffine_sigmaObj T' hT') hsurj, hsurj, n, T', hT', rfl, fun i ↦ ?_⟩
  rw [eqToHom_refl, Category.id_comp, sigmaι_desc]
  exact hf i.down

-- Refinement by one affine object, for cohomology classes.
theorem exists_affine_res_eq_zero {V : X.ProEt} (hV : IsAffine V.left)
    (F : Sheaf (ProEt.topology X) Ab.{u + 1}) {q : ℕ}
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology X)).obj V) F q) (S : Sieve V)
    (hS : S ∈ ProEt.topology X V)
    (hy : ∀ ⦃W : X.ProEt⦄ (f : W ⟶ V), S f → res.{u + 1} _ F f y = 0) :
    ∃ (T : X.ProEt) (t : T ⟶ V), IsAffine T.left ∧ IsCover t ∧
      Function.Surjective ((toScheme X).map t) ∧ res.{u + 1} _ F t y = 0 := by
  obtain ⟨T, t, hT, ht, ht', n, T', hT', rfl, h⟩ := exists_affine_cover hV S hS
  refine ⟨_, t, hT, ht, ht', eq_zero_of_res_sigmaι T' hT' F _ fun i ↦ ?_⟩
  rw [← res_comp]
  have h1 := h i
  rw [eqToHom_refl, Category.id_comp] at h1
  exact hy _ h1

-- **Effaceability.** A cohomology class of positive degree on an affine object of the pro-étale
-- site dies on an affine object covering it.
theorem exists_cover_res_eq_zero (n : ℕ) : ∀ (F : Sheaf (ProEt.topology X) Ab.{u + 1}) {V : X.ProEt}
    (_ : IsAffine V.left)
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology X)).obj V) F (n + 1)),
    ∃ (T : X.ProEt) (t : T ⟶ V), IsAffine T.left ∧ IsCover t ∧
      Function.Surjective ((toScheme X).map t) ∧ res.{u + 1} _ F t y = 0 := by
  induction n with
  | zero =>
    intro F V hV y
    let ip := Injective.ι F
    let S : ShortComplex (Sheaf (ProEt.topology X) Ab.{u + 1}) :=
      ShortComplex.mk ip (cokernel.π ip) (cokernel.condition ip)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ip)
        mono_f := inferInstanceAs (Mono ip)
        epi_g := inferInstanceAs (Epi (cokernel.π ip)) }
    obtain ⟨s, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS y
      (Ext.eq_zero_of_injective (I := Injective.under F) _) rfl
    obtain ⟨σ, rfl⟩ := (Ext.mk₀_bijective _ _).2 s
    -- the section of the quotient lifts on a covering sieve
    have hsurj : Presheaf.IsLocallySurjective (ProEt.topology X) S.g.hom :=
      (Sheaf.isLocallySurjective_iff_epi' _ S.g).2 hS.epi_g
    refine exists_affine_res_eq_zero hV F _
      (Presheaf.imageSieve S.g.hom (freeSheafHomEquiv.{u + 1} _ V S.X₃ σ))
      (Presheaf.imageSieve_mem _ _ _) fun W f hf ↦ ?_
    obtain ⟨t, ht⟩ := hf
    have h1 : (freeSheaf.{u + 1} (ProEt.topology X)).map f ≫ σ =
        (freeSheafHomEquiv.{u + 1} _ W S.X₂).symm t ≫ S.g := by
      apply (freeSheafHomEquiv.{u + 1} _ W S.X₃).injective
      rw [freeSheafHomEquiv_naturality, freeSheafHomEquiv_apply_comp, Equiv.apply_symm_apply]
      exact ht.symm
    rw [res, pull_apply, ← mk₀_comp_assoc, Ext.mk₀_comp_mk₀, h1, ← Ext.mk₀_comp_mk₀,
      mk₀_comp_assoc, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro F V hV y
    let ip := Injective.ι F
    let S : ShortComplex (Sheaf (ProEt.topology X) Ab.{u + 1}) :=
      ShortComplex.mk ip (cokernel.π ip) (cokernel.condition ip)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ip)
        mono_f := inferInstanceAs (Mono ip)
        epi_g := inferInstanceAs (Epi (cokernel.π ip)) }
    obtain ⟨s, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS y
      (Ext.eq_zero_of_injective (I := Injective.under F) _) rfl
    obtain ⟨T, t, hT, ht, ht', hts⟩ := ih S.X₃ hV s
    refine ⟨T, t, hT, ht, ht', ?_⟩
    rw [res, pull_apply, ← mk₀_comp_assoc]
    rw [res, pull_apply] at hts
    rw [hts, Ext.zero_comp]

end Coproduct

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
