/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FourierMukai
public import MathlibExt.AlgebraicGeometry.Modules.Monoidal
public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionExt
public import MathlibExt.Algebra.Homology.BifunctorComparison
public import MathlibExt.Algebra.Homology.CellularFlat
public import MathlibExt.CategoryTheory.Functor.LeftDerivedResolution

/-!
# The sheafified tensor product as a bifunctor on module sheaves

The sheaf associated to the presheaf tensor product of two module sheaves is a bifunctor (`tB`),
naturally isomorphic to the tensor product of module sheaves (`tBIso`). The derived tensor product
with a complex that is cellular for the module sheaves representing sections is the sheafified total
tensor product (`isIso_counit_of_cell`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.TensorSheaf

open FourierMukai SectionExt BifunctorComparison

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable (X : Scheme.{u})

-- Presheaves of modules.
abbrev PM := X.PresheafOfModules

-- The forgetful functor.
abbrev U : X.Modules ⥤ PM X := SheafOfModules.forget X.ringCatSheaf

-- Sheafification.
abbrev A : PM X ⥤ X.Modules := Scheme.Modules.sheafify X

instance instAdditiveU : (U X).Additive :=
  inferInstanceAs (SheafOfModules.forget X.ringCatSheaf).Additive

-- Left adjoint functors between additive categories are additive.
lemma additive_of_isLeftAdjoint {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] (F : C ⥤ D) [F.IsLeftAdjoint] : F.Additive := by
  have : PreservesColimitsOfShape (Discrete WalkingPair) F := inferInstance
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

instance instIsLeftAdjointA : (A X).IsLeftAdjoint :=
  (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).isLeftAdjoint

instance instAdditiveA : (A X).Additive := additive_of_isLeftAdjoint _

instance instIsLeftAdjointTensorLeftPM (M : PM X) : (tensorLeft M).IsLeftAdjoint :=
  (ihom.adjunction M).isLeftAdjoint

instance instIsLeftAdjointTensorRightPM (M : PM X) : (tensorRight M).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight M)

instance instAdditiveTensorLeftPM (M : PM X) : (tensorLeft M).Additive :=
  additive_of_isLeftAdjoint _

instance instAdditiveTensorRightPM (M : PM X) : (tensorRight M).Additive :=
  additive_of_isLeftAdjoint _

instance instAdditiveCurriedTensorPM : (curriedTensor (PM X)).Additive := ⟨fun {M N f g} => by
  ext L : 2
  exact (tensorRight L).map_add⟩

instance instAdditiveCurriedTensorPMObj (M : PM X) : ((curriedTensor (PM X)).obj M).Additive :=
  inferInstanceAs (tensorLeft M).Additive

instance instIsLeftAdjointTensorLeft (M : X.Modules) : (tensorLeft M).IsLeftAdjoint :=
  (ihom.adjunction M).isLeftAdjoint

instance instIsLeftAdjointTensorRight (M : X.Modules) : (tensorRight M).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight M)

lemma whisker_aux₁ {C : Type*} [Category* C] [MonoidalCategory C] {P Q Q' M N N' : C}
    (a : P ⟶ M) (b : Q ⟶ N) (b' : Q' ⟶ N') (g' : Q ⟶ Q') (g : N ⟶ N') (h : g' ≫ b' = b ≫ g) :
    P ◁ g' ≫ (a ⊗ₘ b') = (a ⊗ₘ b) ≫ M ◁ g := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

lemma whisker_aux₂ {C : Type*} [Category* C] [MonoidalCategory C] {P P' Q M M' N : C}
    (a : P ⟶ M) (a' : P' ⟶ M') (b : Q ⟶ N) (f' : P ⟶ P') (f : M ⟶ M') (h : f' ≫ a' = a ≫ f) :
    f' ▷ Q ≫ (a' ⊗ₘ b) = (a ⊗ₘ b) ≫ f ▷ N := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

/-- **Sheafified tensor product of module sheaves.** For a scheme `X`, the bifunctor that sends two
module sheaves to the sheaf associated to the tensor product of their underlying presheaves of
modules. -/
abbrev tB : X.Modules ⥤ X.Modules ⥤ X.Modules :=
  comp₂ (U X) (U X) (curriedTensor (PM X)) (A X)

-- The counit isomorphism.
def cu : U X ⋙ A X ≅ 𝟭 X.Modules :=
  NatIso.ofComponents (fun M => SheafOfModules.sheafifyCounitIso X.sheaf.obj
    X.ringCatSheaf.property M) (fun {_ _} f =>
      (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).counit.naturality f)

/-- **The sheafified tensor product is the monoidal product.** For a scheme `X`, the bifunctor that
sends two module sheaves to the sheaf associated to the tensor product of their underlying
presheaves of modules is naturally isomorphic to the tensor product of the monoidal category of
module sheaves. -/
def tBIso : tB X ≅ curriedTensor X.Modules :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (F := (tB X).obj M)
      (G := (curriedTensor X.Modules).obj M) (fun N =>
    (Functor.Monoidal.μIso (A X) ((U X).obj M) ((U X).obj N)).symm ≪≫
      ((cu X).app M ⊗ᵢ (cu X).app N)) (fun {N N'} g => by
        have h1 := Functor.OplaxMonoidal.δ_natural_right (A X) ((U X).obj M) ((U X).map g)
        have h2 : (A X).map ((U X).map g) ≫ (cu X).hom.app N' = (cu X).hom.app N ≫ g :=
          (cu X).hom.naturality g
        change (A X).map ((U X).obj M ◁ (U X).map g) ≫ Functor.OplaxMonoidal.δ (A X) _ _ ≫
          ((cu X).hom.app M ⊗ₘ (cu X).hom.app N') =
          (Functor.OplaxMonoidal.δ (A X) _ _ ≫ ((cu X).hom.app M ⊗ₘ (cu X).hom.app N)) ≫ M ◁ g
        rw [← reassoc_of% h1, Category.assoc]
        exact congrArg _ (whisker_aux₁ _ _ _ _ _ h2))) (fun {M M'} f => by
        ext N : 2
        have h1 := Functor.OplaxMonoidal.δ_natural_left (A X) ((U X).map f) ((U X).obj N)
        have h2 : (A X).map ((U X).map f) ≫ (cu X).hom.app M' = (cu X).hom.app M ≫ f :=
          (cu X).hom.naturality f
        change (A X).map ((U X).map f ▷ (U X).obj N) ≫ Functor.OplaxMonoidal.δ (A X) _ _ ≫
          ((cu X).hom.app M' ⊗ₘ (cu X).hom.app N) =
          (Functor.OplaxMonoidal.δ (A X) _ _ ≫ ((cu X).hom.app M ⊗ₘ (cu X).hom.app N)) ≫ f ▷ N
        rw [← reassoc_of% h1, Category.assoc]
        exact congrArg _ (whisker_aux₂ _ _ _ _ _ h2))

-- Tensoring on the right.
def tBRight (B : X.Modules) : (tB X).flip.obj B ≅ tensorRight B :=
  NatIso.ofComponents (fun M => ((tBIso X).app M).app B) fun f =>
    congr($((tBIso X).hom.naturality f).app B)

-- Tensoring on the left.
def tBLeft (M : X.Modules) : (tB X).obj M ≅ tensorLeft M := (tBIso X).app M

instance instIsLeftAdjointTBFlipObj (B : X.Modules) : ((tB X).flip.obj B).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (tBRight X B).symm

instance instIsLeftAdjointTBObj (M : X.Modules) : ((tB X).obj M).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (tBLeft X M).symm

instance instIsLeftAdjointTBFlipFlipObj (M : X.Modules) :
    ((tB X).flip.flip.obj M).IsLeftAdjoint :=
  inferInstanceAs ((tB X).obj M).IsLeftAdjoint

instance instAdditiveTBObj (M : X.Modules) : ((tB X).obj M).Additive := additive_of_isLeftAdjoint _

instance instAdditiveTB : (tB X).Additive := ⟨fun {M N f g} => by
  have h := fun B : X.Modules => additive_of_isLeftAdjoint ((tB X).flip.obj B)
  ext B : 2
  exact ((tB X).flip.obj B).map_add⟩

instance preserves_tB_right (B : X.Modules) :
    PreservesColimitsOfSize.{u, u} ((tB X).flip.obj B) := inferInstance

instance preserves_tB_left (M : X.Modules) :
    PreservesColimitsOfSize.{u, u} ((tB X).flip.flip.obj M) := inferInstance

instance preserves_tB_left' (M : X.Modules) : PreservesFiniteColimits ((tB X).obj M) :=
  inferInstance

instance preserves_tB_right' (B : X.Modules) : PreservesFiniteColimits ((tB X).flip.obj B) :=
  inferInstance

variable {X}

-- The presheaf generating sections over an open.
abbrev Pf (V : X.Opens) : PM X := (PresheafOfModules.free _).obj (yoneda.obj V)

instance instPreservesFiniteLimitsA : PreservesFiniteLimits (A X) :=
  inferInstanceAs (PreservesFiniteLimits (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)))

instance instPreservesFiniteLimitsU : PreservesFiniteLimits (U X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.forget X.ringCatSheaf))

lemma injective_whisker {R : CommRingCat.{u}} (S : Type u) {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Injective f) :
    Function.Injective ((ModuleCat.of R (S →₀ R)) ◁ f : _ ⟶ _) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S →₀ R) f.hom hf

instance exact_Pf (V : X.Opens) : PreservesFiniteLimits (tensorLeft (Pf V)) := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS =>
    ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 inferInstance S hS).1, ?_⟩
  refine PresheafOfModules.mono_of_injective fun W => ?_
  have h1 : Mono S.f := hS.mono_f
  exact injective_whisker (R := X.sheaf.obj.obj W) (unop W ⟶ V) (S.f.app W)
    (PresheafOfModules.injective_of_mono S.f W)

-- Tensoring with the generators.
def ZfIso (V : X.Opens) : U X ⋙ tensorLeft (Pf V) ⋙ A X ≅ tensorLeft (Zf V) :=
  NatIso.ofComponents (fun N => (Functor.Monoidal.μIso (A X) (Pf V) ((U X).obj N)).symm ≪≫
    whiskerLeftIso (Zf V) ((cu X).app N)) fun {N N'} g => by
      have h1 := Functor.OplaxMonoidal.δ_natural_right (A X) (Pf V) ((U X).map g)
      have h2 : (A X).map ((U X).map g) ≫ (cu X).hom.app N' = (cu X).hom.app N ≫ g :=
        (cu X).hom.naturality g
      change (A X).map (Pf V ◁ (U X).map g) ≫ Functor.OplaxMonoidal.δ (A X) _ _ ≫
        ((A X).obj (Pf V)) ◁ (cu X).hom.app N' = (Functor.OplaxMonoidal.δ (A X) _ _ ≫
        ((A X).obj (Pf V)) ◁ (cu X).hom.app N) ≫ ((A X).obj (Pf V)) ◁ g
      rw [← reassoc_of% h1, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h2,
        MonoidalCategory.whiskerLeft_comp]

/-- **Module sheaves representing sections are flat.** For an open subset `V` of a scheme, tensoring
with the module sheaf `Zf V` representing sections over `V` preserves finite limits. -/
instance exact_Zf (V : X.Opens) : PreservesFiniteLimits (tensorLeft (Zf V)) := by
  have h1 : PreservesFiniteLimits (tensorLeft (Pf V) ⋙ A X) := comp_preservesFiniteLimits _ _
  have h2 : PreservesFiniteLimits (U X ⋙ tensorLeft (Pf V) ⋙ A X) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (ZfIso V)

instance exact_tB_Zf (V : X.Opens) : PreservesFiniteLimits ((tB X).obj (Zf V)) :=
  preservesFiniteLimits_of_natIso (tBLeft X (Zf V)).symm

instance exact_tB_Zf' (V : X.Opens) : PreservesFiniteLimits ((tB X).flip.obj (Zf V)) :=
  preservesFiniteLimits_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight (Zf V) ≪≫ (tBRight X (Zf V)).symm)

/-- **Epimorphisms of module sheaves from sections.** A morphism `q : M ⟶ N` of module sheaves on a
scheme is an epimorphism if, for every open subset `V`, every morphism `Zf V ⟶ N` factors through
`q`. -/
lemma epi_of_sections {M N : X.Modules} (q : M ⟶ N)
    (h : ∀ (V : X.Opens) (x : Zf V ⟶ N), ∃ y, y ≫ q = x) : Epi q := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun V t x hx => ?_
  obtain ⟨y, hy⟩ := h V ((secEquiv V N).symm t)
  refine ⟨V, le_rfl, hx, secEquiv V M y, ?_⟩
  have h1 : q.app V (secEquiv V M y) = t := by
    rw [← secEquiv_comp, hy, Equiv.apply_symm_apply]
  rw [h1]
  exact congr($(N.presheaf.map_id (op V)) t).symm

variable (X)

-- The complex of the tensor source.
def tS : (Cochains X × Cochains X) ⥤ Cochains X :=
  ((U X).mapHomologicalComplex (ComplexShape.up ℤ)).prod
      ((U X).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
    Functor.uncurry.obj ((curriedTensor (PM X)).map₂CochainComplex) ⋙
    (A X).mapHomologicalComplex (ComplexShape.up ℤ)

lemma mapBifunctorMap_split {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [Preadditive C₁] [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
    [∀ A, (F.obj A).PreservesZeroMorphisms]
    [∀ (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ),
      HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]
    {K K' : CochainComplex C₁ ℤ} {L L' : CochainComplex C₂ ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    HomologicalComplex.mapBifunctorMap f (𝟙 L) F (ComplexShape.up ℤ) ≫
      HomologicalComplex.mapBifunctorMap (𝟙 K') g F (ComplexShape.up ℤ) =
    HomologicalComplex.mapBifunctorMap f g F (ComplexShape.up ℤ) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  simp

-- Fixing the second variable of a curried functor.
def sectIso {C D C' D' E : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    [Category* E] (L₁ : C ⥤ D) (L₂ : C' ⥤ D') (G : D × D' ⥤ E) (B : C') :
    L₁ ⋙ (Functor.curry.obj G).flip.obj (L₂.obj B) ≅ Prod.sectL C B ⋙ L₁.prod L₂ ⋙ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg G.map (Prod.ext rfl (L₂.map_id B).symm)

-- The comparison of the two total tensor products.
def cmpS (K L : Cochains X) : BifunctorColimits.T (tB X) K L ≅ (tS X).obj (K, L) :=
  isoT (U X) (U X) (curriedTensor (PM X)) (A X) K L

lemma cmpS_naturality {K K' L L' : Cochains X} (f : K ⟶ K') (g : L ⟶ L') :
    BifunctorColimits.Tmap (tB X) f g ≫ (cmpS X K' L').hom =
      (cmpS X K L).hom ≫ (tS X).map ((f, g) : (K, L) ⟶ (K', L')) := by
  refine (isoT_naturality (U X) (U X) (curriedTensor (PM X)) (A X) f g).trans ?_
  refine congrArg ((cmpS X K L).hom ≫ ·) (congrArg ((A X).mapHomologicalComplex _).map ?_)
  exact (mapBifunctorMap_split (curriedTensor (PM X)) _ _).symm

-- The comparison of the two total tensor products with a fixed second factor.
def cmpSNat (L : Cochains X) : Prod.sectL (Cochains X) L ⋙ tS X ≅
    BifunctorColimits.T₁ (tB X) L :=
  NatIso.ofComponents (fun K => (cmpS X K L).symm) fun {K K'} f => by
    change (tS X).map ((f, 𝟙 L) : (K, L) ⟶ (K', L)) ≫ (cmpS X K' L).inv =
      (cmpS X K L).inv ≫ BifunctorColimits.Tmap (tB X) f (𝟙 L)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (cmpS_naturality X f (𝟙 L)).symm

lemma isIso_tensorSource_map {K K' L L' : Cochains X} (f : K ⟶ K') (g : L ⟶ L')
    (h : QuasiIso (BifunctorColimits.Tmap (tB X) f g)) :
    IsIso ((tensorSource X).map ((f, g) : (K, L) ⟶ (K', L'))) := by
  have h1 : QuasiIso ((cmpS X K L).hom ≫ (tS X).map ((f, g) : (K, L) ⟶ (K', L'))) := by
    rw [← cmpS_naturality]
    exact quasiIso_comp _ _
  have h2 : QuasiIso ((tS X).map ((f, g) : (K, L) ⟶ (K', L'))) :=
    quasiIso_of_comp_left (cmpS X K L).hom _
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map
    ((tS X).map ((f, g) : (K, L) ⟶ (K', L')))))

open CellularResolution CellularFlat

/-- **Derived tensor product with a cellular complex.** Assume that derived tensor products exist
(`HasDerivedTensors`). Let `K` be a cochain complex of module sheaves on a scheme that is cellular
for the module sheaves `Zf V` representing sections over the open subsets `V`
(`CellularResolution.Cell`). For every cochain complex `L` of module sheaves, the canonical map from
the derived tensor product of `K` and `L` to their sheafified total tensor product is an isomorphism
in the derived category. -/
theorem isIso_counit_of_cell [HasDerivedTensors.{u}] {K : Cochains X}
    (hK : Cell (fun V : X.Opens => Zf V) K) (L : Cochains X) :
    IsIso ((derivedTensorCounit X).app (K, L)) := by
  let G := fun V : X.Opens => Zf V
  have hG : ∀ {M N : X.Modules} (q : M ⟶ N), (∀ i (x : G i ⟶ N), ∃ y, y ≫ q = x) → Epi q :=
    fun q h => epi_of_sections q h
  have hleft : ∀ {K K' : Cochains X} (hK : Cell G K) (hK' : Cell G K') (f : K ⟶ K')
      (_ : QuasiIso f) (L : Cochains X), IsIso ((tensorSource X).map
        ((f, 𝟙 L) : (K, L) ⟶ (K', L))) := fun hK hK' f _ L =>
    isIso_tensorSource_map X f (𝟙 L)
      (quasiIso_of_cell_left (tB X) (G := G) (G' := G) hG hK hK' f L)
  have hρ : ∀ K : Cochains X, QuasiIso ((ρ G).app K) := quasiIso_ρ G hG
  have hres : ∀ {K K' : Cochains X} (f : K ⟶ K') (_ : QuasiIso f), QuasiIso ((res G).map f) :=
    fun {K K'} f _ => by
      have h1 : (res G).map f ≫ (ρ G).app K' = (ρ G).app K ≫ f := (ρ G).naturality f
      have h2 : QuasiIso ((res G).map f ≫ (ρ G).app K') := by
        rw [h1]
        infer_instance
      exact quasiIso_of_comp_right _ ((ρ G).app K')
  have h0 : IsIso ((tensorSource X).map
      ((NatTrans.prod (ρ G) (𝟙 (𝟭 (Cochains X)))).app (K, L))) :=
    hleft (cell_res G K) hK ((ρ G).app K) (hρ K) L
  refine LeftDerivedResolution.isIso_counit (W := (quasiIso X).prod (quasiIso X))
    (L := DerivedCategory.Q.prod DerivedCategory.Q) (F := tensorSource X)
    (derivedTensorUncurried X) (derivedTensorCounit X) ((res G).prod (𝟭 _))
    (NatTrans.prod (ρ G) (𝟙 (𝟭 (Cochains X)))) ?_ ?_ ?_ (K, L)
  · rintro ⟨K, L⟩
    exact ⟨hρ K, inferInstanceAs (QuasiIso (𝟙 L))⟩
  · rintro ⟨K, L⟩ ⟨K', L'⟩ ⟨f, g⟩ ⟨hf, hg⟩
    have hf' : QuasiIso f := hf
    have hg' : QuasiIso g := hg
    refine isIso_tensorSource_map X ((res G).map f) g ?_
    have hf₂ : QuasiIso ((res G).map f) := hres f hf'
    have h1 : QuasiIso (BifunctorColimits.Tmap (tB X) ((res G).map f) (𝟙 L)) :=
      quasiIso_of_cell_left (tB X) (G := G) (G' := G) hG (cell_res G K) (cell_res G K')
        ((res G).map f) L
    have h2 : QuasiIso (BifunctorColimits.Tmap (tB X) (𝟙 ((res G).obj K')) g) :=
      quasiIso_of_cell (tB X) (cell_res G K') g
    have h3 : BifunctorColimits.Tmap (tB X) ((res G).map f) (𝟙 L) ≫
        BifunctorColimits.Tmap (tB X) (𝟙 ((res G).obj K')) g =
        BifunctorColimits.Tmap (tB X) ((res G).map f) g :=
      mapBifunctorMap_split (tB X) _ _
    rw [← h3]
    exact quasiIso_comp _ _
  · rintro ⟨K, L⟩
    exact hleft (cell_res G _) (cell_res G K) _ (hρ _) L

end

end MathlibExt.AlgebraicGeometry.TensorSheaf
