/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.AffineCovers

/-!
# Mayer–Vietoris squares in the pro-étale site

An open immersion `a : A ⟶ D` and an étale `b : B ⟶ D` jointly covering `D`, such that the points
of `B ×_D B` off the diagonal lie over `A`, give a short exact sequence of free sheaves
`0 → ℤ[A ×_D B] → ℤ[A] ⊞ ℤ[B] → ℤ[D] → 0`.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {S : Scheme.{u}}

-- A jointly surjective family of morphisms with open image maps is covering.
theorem ofArrows_mem_topology_of_isOpenMap {ι : Type u} {Z : S.ProEt} (T : ι → S.ProEt)
    (f : ∀ i, T i ⟶ Z) (hf : ∀ i, IsOpenMap ((toScheme S).map (f i)))
    (h : ∀ z : (toScheme S).obj Z, ∃ (i : ι) (t : (toScheme S).obj (T i)),
      (toScheme S).map (f i) t = z) :
    Sieve.ofArrows T f ∈ ProEt.topology S Z := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  change (Presieve.ofArrows T f).map (toScheme S) ∈ proetalePrecoverage _
  rw [Presieve.map_ofArrows]
  let E : PreZeroHypercover.{u} ((toScheme S).obj Z) :=
    ⟨ι, fun i ↦ (toScheme S).obj (T i), fun i ↦ (toScheme S).map (f i)⟩
  have hE : E.presieve₀ ∈ Scheme.precoverage @WeaklyEtale ((toScheme S).obj Z) := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨h, fun i ↦ weaklyEtale_left (f i)⟩
  let 𝒰 : ((toScheme S).obj Z).Cover (Scheme.precoverage @WeaklyEtale) := ⟨E, hE⟩
  exact ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.2
    (QuasiCompactCover.of_isOpenMap (𝒰 := 𝒰) hf), hE⟩

-- A lift through an open immersion, in the pro-étale site.
noncomputable def liftOpen {A D V : S.ProEt} (a : A ⟶ D) (ha : IsOpenImmersion ((toScheme S).map a))
    (f : V ⟶ D) (hf : Set.range ((toScheme S).map f) ⊆ Set.range ((toScheme S).map a)) : V ⟶ A :=
  MorphismProperty.Over.homMk (@IsOpenImmersion.lift _ _ _ _ _ ha hf)
    (by
      have h1 : (toScheme S).map a ≫ D.hom = A.hom := Over.w ((ProEt.forget S).map a)
      have h2 : (toScheme S).map f ≫ D.hom = V.hom := Over.w ((ProEt.forget S).map f)
      exact (congrArg (@IsOpenImmersion.lift _ _ _ _ _ ha hf ≫ ·) h1).symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ D.hom) (@IsOpenImmersion.lift_fac _ _ _ _ _ ha hf)).trans h2))) trivial

theorem liftOpen_fac {A D V : S.ProEt} (a : A ⟶ D) (ha : IsOpenImmersion ((toScheme S).map a))
    (f : V ⟶ D) (hf : Set.range ((toScheme S).map f) ⊆ Set.range ((toScheme S).map a)) :
    liftOpen a ha f hf ≫ a = f := by
  apply (toScheme S).map_injective
  exact ((toScheme S).map_comp _ _).trans (@IsOpenImmersion.lift_fac _ _ _ _ _ ha hf)

theorem mono_of_isOpenImmersion {A D : S.ProEt} (a : A ⟶ D)
    (ha : IsOpenImmersion ((toScheme S).map a)) : Mono a :=
  (toScheme S).mono_of_mono_map inferInstance

theorem isOpenImmersion_map_diagonal {B D : S.ProEt} (b : B ⟶ D)
    (hb : Etale ((toScheme S).map b)) :
    IsOpenImmersion ((toScheme S).map (pullback.diagonal b)) := by
  let e := PreservesPullback.iso (toScheme S) b b
  have h : (toScheme S).map (pullback.diagonal b) ≫ e.hom = pullback.diagonal
    ((toScheme S).map b) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, PreservesPullback.iso_hom_fst, ← Functor.map_comp, pullback.diagonal_fst,
        pullback.diagonal_fst, CategoryTheory.Functor.map_id]
    · rw [Category.assoc, PreservesPullback.iso_hom_snd, ← Functor.map_comp, pullback.diagonal_snd,
        pullback.diagonal_snd, CategoryTheory.Functor.map_id]
  have h1 : IsOpenImmersion (pullback.diagonal ((toScheme S).map b)) :=
    FormallyUnramified.isOpenImmersion_diagonal _
  have h2 : (toScheme S).map (pullback.diagonal b) = pullback.diagonal
    ((toScheme S).map b) ≫ e.inv := by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h2]
  infer_instance

-- A square of the pro-étale site along which sheaves glue.
structure MVSquare (S : Scheme.{u}) where
  -- The covered object.
  D : S.ProEt
  -- The open part.
  A : S.ProEt
  -- The étale part.
  B : S.ProEt
  -- The open immersion.
  a : A ⟶ D
  -- The étale map.
  b : B ⟶ D
  isOpenImmersion_a : IsOpenImmersion ((toScheme S).map a)
  isOpenMap_b : IsOpenMap ((toScheme S).map b)
  covers : ∀ d : (toScheme S).obj D,
    (∃ x, (toScheme S).map a x = d) ∨ (∃ y, (toScheme S).map b y = d)
  offDiag : ∀ {Z : S.ProEt} (f₁ f₂ : Z ⟶ B), f₁ ≫ b = f₂ ≫ b → ∀ z : (toScheme S).obj Z,
    (toScheme S).map (f₁ ≫ b) z ∈ Set.range ((toScheme S).map a) ∨
      ∃ V : ((toScheme S).obj Z).Opens, z ∈ V ∧ restrictι Z V ≫ f₁ = restrictι Z V ≫ f₂

theorem injective_freeAbelianGroup_map {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · intro x y _
    have h0 : ∀ z : FreeAbelianGroup α, z = 0 := fun z ↦ by
      induction z using FreeAbelianGroup.induction_on with
      | zero => rfl
      | of a => exact hα.elim a
      | neg a ih => exact hα.elim a
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0 x, h0 y]
  · have hg := Function.leftInverse_invFun hf
    refine Function.LeftInverse.injective (g := FreeAbelianGroup.map (Function.invFun f)) fun x ↦ ?_
    rw [← FreeAbelianGroup.map_comp_apply, hg.comp_eq_id, FreeAbelianGroup.map_id_apply]

-- The free sheaf of a monomorphism is a monomorphism.
theorem mono_freeSheaf_map {Y Z : S.ProEt} (p : Y ⟶ Z) [Mono p] :
    Mono ((freeSheaf.{u + 1} (ProEt.topology S)).map p) := by
  have h1 : Mono (freePresheaf.{u + 1}.map p) := by
    have hV : ∀ V, Mono ((freePresheaf.{u + 1}.map p).app V) := fun V ↦ by
      rw [AddCommGrpCat.mono_iff_injective]
      refine injective_freeAbelianGroup_map fun φ ψ h ↦ ?_
      apply ULift.ext
      exact (cancel_mono p).1 (congrArg ULift.down h)
    exact NatTrans.mono_of_mono_app _
  exact (presheafToSheaf (ProEt.topology S) _).map_mono _

theorem map_map_apply (G : Sheaf (ProEt.topology S) Ab.{u + 1}) {Z Y W : S.ProEt} (f : Y ⟶ W)
    (g : Z ⟶ Y) (s : G.obj.obj (op W)) :
    G.obj.map g.op (G.obj.map f.op s) = G.obj.map (g ≫ f).op s := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

namespace MVSquare

variable (Q : MVSquare S) (G : Sheaf (ProEt.topology S) Ab.{u + 1})

-- The two members of the cover.
abbrev obj : ULift.{u} Bool → S.ProEt := fun i ↦ cond i.down Q.A Q.B

-- The two maps of the cover.
abbrev arrow : ∀ i, Q.obj i ⟶ Q.D := fun i ↦ match i with
  | ⟨true⟩ => Q.a
  | ⟨false⟩ => Q.b

theorem mem_topology : Sieve.ofArrows Q.obj Q.arrow ∈ ProEt.topology S Q.D := by
  have ha := Q.isOpenImmersion_a
  refine ofArrows_mem_topology_of_isOpenMap _ _ (fun i ↦ ?_) fun d ↦ ?_
  · match i with
    | ⟨true⟩ => exact ((toScheme S).map Q.a).isOpenEmbedding.isOpenMap
    | ⟨false⟩ => exact Q.isOpenMap_b
  · rcases Q.covers d with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨⟨true⟩, x, hx⟩
    · exact ⟨⟨false⟩, y, hy⟩

theorem isSheaf_forget :
    Presieve.IsSheaf (ProEt.topology S) (G.obj ⋙ forget Ab.{u + 1}) :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj (forget Ab.{u + 1})).1 G.property)

-- **Gluing along a Mayer–Vietoris square.**
theorem sheaf_condition (sA : G.obj.obj (op Q.A)) (sB : G.obj.obj (op Q.B))
    (h : G.obj.map (pullback.fst Q.a Q.b).op sA = G.obj.map (pullback.snd Q.a Q.b).op sB) :
    ∃! s : G.obj.obj (op Q.D), G.obj.map Q.a.op s = sA ∧ G.obj.map Q.b.op s = sB := by
  have ha := Q.isOpenImmersion_a
  have hmono : Mono Q.a := mono_of_isOpenImmersion Q.a ha
  have hAB : ∀ {Z : S.ProEt} (f₁ : Z ⟶ Q.A) (f₂ : Z ⟶ Q.B), f₁ ≫ Q.a = f₂ ≫ Q.b →
      G.obj.map f₁.op sA = G.obj.map f₂.op sB := by
    intro Z f₁ f₂ hf
    obtain ⟨l, hl₁, hl₂⟩ : ∃ l : Z ⟶ pullback Q.a Q.b, l ≫ pullback.fst _ _ = f₁ ∧
        l ≫ pullback.snd _ _ = f₂ :=
      ⟨pullback.lift f₁ f₂ hf, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    subst hl₁ hl₂
    rw [← map_map_apply, ← map_map_apply]
    exact congrArg (G.obj.map l.op) h
  have hBB : ∀ {Z : S.ProEt} (f₁ f₂ : Z ⟶ Q.B), f₁ ≫ Q.b = f₂ ≫ Q.b →
      G.obj.map f₁.op sB = G.obj.map f₂.op sB := by
    intro Z f₁ f₂ hf
    let O₀ : ((toScheme S).obj Z).Opens :=
      (toScheme S).map (f₁ ≫ Q.b) ⁻¹ᵁ ((toScheme S).map Q.a).opensRange
    let ι := Option {V : ((toScheme S).obj Z).Opens // restrictι Z V ≫ f₁ = restrictι Z V ≫ f₂}
    let O : ι → ((toScheme S).obj Z).Opens := fun i ↦ match i with
      | none => O₀
      | some V => V.1
    have hcov := ofArrows_mem_topology_of_isOpenMap (fun i ↦ restrictObj Z (O i))
      (fun i ↦ restrictι Z (O i)) (fun i ↦ (O i).ι.isOpenEmbedding.isOpenMap) fun z ↦ by
        rcases Q.offDiag f₁ f₂ hf z with hz | ⟨V, hzV, hV⟩
        · exact ⟨none, ⟨z, hz⟩, rfl⟩
        · exact ⟨some ⟨V, hV⟩, ⟨z, hzV⟩, rfl⟩
    rw [← sub_eq_zero]
    refine section_eq_zero.{u + 1} _ G _ hcov _ fun W r hr ↦ ?_
    obtain ⟨_, c, _, ⟨i⟩, rfl⟩ := hr
    rw [map_sub, sub_eq_zero, map_map_apply, map_map_apply, Category.assoc, Category.assoc,
      ← map_map_apply G (restrictι Z (O i) ≫ f₁), ← map_map_apply G (restrictι Z (O i) ≫ f₂)]
    congr 1
    match i with
    | some V => exact congrArg (fun t ↦ G.obj.map t.op sB) V.2
    | none =>
      have hr : Set.range ((toScheme S).map (restrictι Z O₀ ≫ f₁ ≫ Q.b)) ⊆
          Set.range ((toScheme S).map Q.a) := by
        rintro _ ⟨z, rfl⟩
        have h1 := z.2
        simp only [Functor.map_comp, Scheme.Hom.comp_apply]
        exact h1
      let l := liftOpen Q.a ha _ hr
      have hl := liftOpen_fac Q.a ha _ hr
      have h1 := hAB l (restrictι Z O₀ ≫ f₁) (by rw [hl, Category.assoc])
      have h2 := hAB l (restrictι Z O₀ ≫ f₂) (by rw [hl, hf]; rfl)
      exact h1.symm.trans h2
  -- the sheaf condition for the cover
  have h1 := (Presieve.isSheafFor_iff_generate _).2 (isSheaf_forget G _ Q.mem_topology)
  rw [Presieve.isSheafFor_arrows_iff] at h1
  let x : ∀ i, G.obj.obj (op (Q.obj i)) := fun i ↦ match i with
    | ⟨true⟩ => sA
    | ⟨false⟩ => sB
  obtain ⟨s, hs, hu⟩ := h1 x (by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ Z f₁ f₂ hf
    · exact hBB f₁ f₂ hf
    · exact (hAB f₂ f₁ hf.symm).symm
    · exact hAB f₁ f₂ hf
    · have : f₁ = f₂ := (cancel_mono Q.a).1 hf
      rw [this])
  refine ⟨s, ⟨hs ⟨true⟩, hs ⟨false⟩⟩, fun s' ⟨h1, h2⟩ ↦ hu s' ?_⟩
  rintro ⟨_ | _⟩
  · exact h2
  · exact h1

-- The free sheaf functor.
noncomputable abbrev L (S : Scheme.{u}) : S.ProEt ⥤ Sheaf (ProEt.topology S) Ab.{u + 1} :=
  freeSheaf.{u + 1} (ProEt.topology S)

-- The Mayer–Vietoris short complex of free sheaves.
noncomputable abbrev shortComplex : ShortComplex (Sheaf (ProEt.topology S) Ab.{u + 1}) :=
  ShortComplex.mk
    (biprod.lift ((L S).map (pullback.fst Q.a Q.b)) (-(L S).map (pullback.snd Q.a Q.b)))
    (biprod.desc ((L S).map Q.a) ((L S).map Q.b)) (by
      rw [biprod.lift_desc, Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp,
        pullback.condition, add_neg_cancel])

theorem exists_desc {G : Sheaf (ProEt.topology S) Ab.{u + 1}}
    (φ : (L S).obj Q.A ⊞ (L S).obj Q.B ⟶ G)
    (hφ : biprod.lift ((L S).map (pullback.fst Q.a Q.b)) (-(L S).map (pullback.snd Q.a Q.b)) ≫ φ =
      0) :
    ∃! m : (L S).obj Q.D ⟶ G, biprod.desc ((L S).map Q.a) ((L S).map Q.b) ≫ m = φ := by
  have hφ' : φ = biprod.desc (biprod.inl ≫ φ) (biprod.inr ≫ φ) := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc]
    · rw [biprod.inr_desc]
  have h1 : (L S).map (pullback.fst Q.a Q.b) ≫ (biprod.inl ≫ φ) =
      (L S).map (pullback.snd Q.a Q.b) ≫ (biprod.inr ≫ φ) := by
    have h2 := hφ
    rw [hφ', biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero] at h2
    exact h2
  have hcompat : G.obj.map (pullback.fst Q.a Q.b).op
      (freeSheafHomEquiv.{u + 1} (ProEt.topology S) Q.A G (biprod.inl ≫ φ)) =
      G.obj.map (pullback.snd Q.a Q.b).op
        (freeSheafHomEquiv.{u + 1} (ProEt.topology S) Q.B G (biprod.inr ≫ φ)) := by
    rw [← freeSheafHomEquiv_naturality, ← freeSheafHomEquiv_naturality]
    exact congrArg _ h1
  obtain ⟨t, ⟨htA, htB⟩, hu⟩ := Q.sheaf_condition G _ _ hcompat
  refine ⟨(freeSheafHomEquiv.{u + 1} (ProEt.topology S) Q.D G).symm t, ?_, fun m hm ↦ ?_⟩
  · refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc]
      apply (freeSheafHomEquiv.{u + 1} (ProEt.topology S) Q.A G).injective
      rw [freeSheafHomEquiv_naturality, Equiv.apply_symm_apply, htA]
    · rw [biprod.inr_desc_assoc]
      apply (freeSheafHomEquiv.{u + 1} (ProEt.topology S) Q.B G).injective
      rw [freeSheafHomEquiv_naturality, Equiv.apply_symm_apply, htB]
  · apply (freeSheafHomEquiv.{u + 1} (ProEt.topology S) Q.D G).injective
    rw [Equiv.apply_symm_apply]
    refine hu _ ⟨?_, ?_⟩
    · rw [← freeSheafHomEquiv_naturality, ← hm, biprod.inl_desc_assoc]
    · rw [← freeSheafHomEquiv_naturality, ← hm, biprod.inr_desc_assoc]

theorem shortExact : Q.shortComplex.ShortExact := by
  have ha := Q.isOpenImmersion_a
  have hmono : Mono Q.a := mono_of_isOpenImmersion Q.a ha
  have hsnd : Mono ((L S).map (pullback.snd Q.a Q.b)) := mono_freeSheaf_map _
  have hf : Mono Q.shortComplex.f := by
    have : Mono (Q.shortComplex.f ≫ biprod.snd) := by
      change Mono (biprod.lift _ _ ≫ biprod.snd)
      rw [biprod.lift_snd]
      have hneg : -(L S).map (pullback.snd Q.a Q.b) =
          (L S).map (pullback.snd Q.a Q.b) ≫ (-𝟙 _) := by simp
      have : IsIso (-𝟙 ((L S).obj Q.B)) := ⟨-𝟙 _, by simp, by simp⟩
      have : Mono (-𝟙 ((L S).obj Q.B)) := inferInstance
      rw [hneg]
      exact @mono_comp _ _ _ _ _ _ hsnd _ this
    exact mono_of_mono _ biprod.snd
  have key : Nonempty (IsColimit (CokernelCofork.ofπ Q.shortComplex.g Q.shortComplex.zero)) := by
    refine ⟨CokernelCofork.IsColimit.ofπ _ _ (fun {G} φ hφ ↦ (Q.exists_desc φ hφ).choose)
      (fun {G} φ hφ ↦ (Q.exists_desc φ hφ).choose_spec.1)
      (fun {G} φ hφ m hm ↦ (Q.exists_desc φ hφ).choose_spec.2 m hm)⟩
  obtain ⟨h1, h2⟩ := (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).2 key
  exact { exact := h1, mono_f := hf, epi_g := h2 }

section Cohomology

variable (F : Sheaf (ProEt.topology S) Ab.{u + 1})

theorem pull_add' {A B : Sheaf (ProEt.topology S) Ab.{u + 1}} (f₁ f₂ : A ⟶ B) {m : ℕ}
    (z : Ext.{u + 1} B F m) : pull (f₁ + f₂) z = pull f₁ z + pull f₂ z := by
  simp only [pull_apply, Ext.mk₀_add, Ext.add_comp]

-- **Mayer–Vietoris.** A class vanishing on both parts of the square is a connecting image.
theorem exists_connect_eq {m : ℕ} (x : Ext.{u + 1} ((L S).obj Q.D) F (m + 1))
    (hA : res.{u + 1} _ F Q.a x = 0) (hB : res.{u + 1} _ F Q.b x = 0) :
    ∃ y : Ext.{u + 1} ((L S).obj (pullback Q.a Q.b)) F m, connect Q.shortExact y = x := by
  refine exists_connect Q.shortExact x ?_
  have h1 : ∀ z : Ext.{u + 1} ((L S).obj Q.A ⊞ (L S).obj Q.B) F (m + 1),
      pull biprod.inl z = 0 → pull biprod.inr z = 0 → z = 0 := by
    intro z h₁ h₂
    have h3 : z = pull (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) z := by
      rw [biprod.total, pull_id]
    rw [h3, pull_add', pull_comp, pull_comp, h₁, h₂, map_zero, map_zero, add_zero]
  refine h1 _ ?_ ?_
  · rw [← pull_comp]
    change pull (biprod.inl ≫ biprod.desc ((L S).map Q.a) ((L S).map Q.b)) x = 0
    rw [biprod.inl_desc]
    exact hA
  · rw [← pull_comp]
    change pull (biprod.inr ≫ biprod.desc ((L S).map Q.a) ((L S).map Q.b)) x = 0
    rw [biprod.inr_desc]
    exact hB

end Cohomology

-- A morphism of Mayer–Vietoris squares.
structure Hom (Q' Q : MVSquare S) where
  -- On the covered objects.
  d : Q'.D ⟶ Q.D
  -- On the open parts.
  α : Q'.A ⟶ Q.A
  -- On the étale parts.
  β : Q'.B ⟶ Q.B
  wa : Q'.a ≫ d = α ≫ Q.a
  wb : Q'.b ≫ d = β ≫ Q.b

variable {Q} in
-- The morphism of short complexes induced by a morphism of squares.
noncomputable def Hom.shortComplexMap {Q' : MVSquare S} (φ : Hom Q' Q) :
    Q'.shortComplex ⟶ Q.shortComplex where
  τ₁ := (L S).map (pullback.map Q'.a Q'.b Q.a Q.b φ.α φ.β φ.d φ.wa φ.wb)
  τ₂ := biprod.map ((L S).map φ.α) ((L S).map φ.β)
  τ₃ := (L S).map φ.d
  comm₁₂ := by
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        ← Functor.map_comp, pullback.lift_fst]
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, ← Functor.map_comp, pullback.lift_snd]
  comm₂₃ := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, ← Functor.map_comp,
        φ.wa]
    · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, ← Functor.map_comp,
        φ.wb]

variable {Q} in
-- Naturality of the connecting map.
theorem res_connect {Q' : MVSquare S} (φ : Hom Q' Q) (F : Sheaf (ProEt.topology S) Ab.{u + 1})
    {m : ℕ} (y : Ext.{u + 1} ((L S).obj (pullback Q.a Q.b)) F m) :
    res.{u + 1} _ F φ.d (connect Q.shortExact y) =
      connect Q'.shortExact
        (res.{u + 1} _ F (pullback.map Q'.a Q'.b Q.a Q.b φ.α φ.β φ.d φ.wa φ.wb) y) :=
  pull_connect Q'.shortExact Q.shortExact φ.shortComplexMap y

end MVSquare


end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
