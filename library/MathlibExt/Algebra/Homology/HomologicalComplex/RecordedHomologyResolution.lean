/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.Algebra.Group.Action.Units

/-!
# Original opposite row homology of a recorded resolution

An equality recording a projective resolution of a bicomplex homology
row gives actual comparison maps on the homology of its opposite rows.
The original opposite row maps are exact. A recorded augmentation gives
an original monomorphism and the initial exact sequence. Integer-unit
factors in the two adjacent maps preserve these exact sequences.

The comparisons use native homology-opposite isomorphisms and the given
equality of resolution complexes. No row-model isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u v u₁ u₂

namespace CategoryTheory.ShortComplex

/-- Independent integer-unit factors preserve the original exact sequence. -/
theorem exact_unit_smul {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex C) (hS : S.Exact) (u v : ℤˣ) :
    (ShortComplex.mk (u • S.f) (v • S.g) (by
      simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        S.zero, smul_zero])).Exact := by
  let a (W : C) (t : ℤˣ) : W ≅ W :=
    { hom := t • 𝟙 W
      inv := t⁻¹ • 𝟙 W
      hom_inv_id := by
        simp [Units.smul_def, smul_smul, ← Units.val_mul]
      inv_hom_id := by
        simp [Units.smul_def, smul_smul, ← Units.val_mul] }
  let T := ShortComplex.mk (u • S.f) (v • S.g) (by
    simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      S.zero, smul_zero])
  let h : S ≅ T := ShortComplex.isoMk (Iso.refl _) (a S.X₂ u) (a S.X₃ (u * v))
    (by simp [T, a, Units.smul_def])
    (by simp [T, a, Units.smul_def, smul_smul, Units.val_mul, mul_comm])
  exact ShortComplex.exact_of_iso h hS

end CategoryTheory.ShortComplex

namespace HomologicalComplex

private theorem eqToIso_hom_comp_transport
    {D : Type*} [Category* D] {X Y Z : D} (h : X = Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) (hg : h ▸ f = g) :
    (eqToIso h).hom ≫ g = f := by
  cases h
  simpa using hg.symm

private theorem unopHomologyMap_hom
    {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type u₁} {c : ComplexShape I} {K L : HomologicalComplex Cᵒᵖ c}
    (f : K ⟶ L) (i : I) :
    homologyMap ((unopFunctor C c).map f.op) i ≫ (K.homologyUnop i).hom =
      (L.homologyUnop i).hom ≫ (homologyMap f i).unop := by
  have h := homologyOp_hom_naturality ((unopFunctor C c).map f.op) i
  change homologyMap f i ≫ (L.unop.homologyOp i).hom =
    (K.unop.homologyOp i).hom ≫
      (homologyMap ((unopFunctor C c).map f.op) i).op at h
  have h' := congrArg (fun t => t.unop) h.symm
  exact h'

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I₁ : Type u₁} {I₂ : Type u₂} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (M : HomologicalComplex₂ Cᵒᵖ c₁ c₂) (p : I₁)
    (e : ComplexShape.Embedding (.down ℕ) c₂) [e.IsRelIff]

/-- The original opposite row homology maps have zero consecutive composite. -/
theorem recordedHomologyRowMap_comp_zero (N : ℕ) :
    homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f (N + 1)) (e.f N)).op) p ≫
      homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f ((N + 1) + 1)) (e.f (N + 1))).op) p = 0 := by
  rw [← homologyMap_comp]
  have h : (unopFunctor C c₁).map (M.flip.d (e.f (N + 1)) (e.f N)).op ≫
      (unopFunctor C c₁).map (M.flip.d (e.f (N + 2)) (e.f (N + 1))).op = 0 := by
    ext i
    change ((M.flip.d (e.f (N + 1)) (e.f N)).f i).unop ≫
      ((M.flip.d (e.f (N + 2)) (e.f (N + 1))).f i).unop = 0
    rw [← unop_comp]
    have hc := congrArg (fun t => t.f i)
      (M.flip.d_comp_d (e.f (N + 2)) (e.f (N + 1)) (e.f N))
    change (M.flip.d (e.f (N + 2)) (e.f (N + 1))).f i ≫
      (M.flip.d (e.f (N + 1)) (e.f N)).f i = 0 at hc
    rw [hc, unop_zero]
  rw [h, homologyMap_zero]

section Resolution

variable {Z : Cᵒᵖ} (R : ProjectiveResolution Z)
  (hR : R.complex = (e.restrictionFunctor Cᵒᵖ).obj
      (((homologyFunctor Cᵒᵖ c₁ p).mapHomologicalComplex c₂).obj M.flip))

/-- The recorded complex equality identifies original opposite row homology terms. -/
def recordedHomologyResolutionTermIso (N : ℕ) :
    ((M.flip.X (e.f N)).unop).homology p ≅ unop (R.complex.X N) :=
  (M.flip.X (e.f N)).homologyUnop p ≪≫
    ((eval Cᵒᵖ (.down ℕ) N).mapIso (eqToIso hR)).unop

/-- The term comparison retains the original row homology map. -/
theorem recordedHomologyResolutionTermIso_map (N : ℕ) :
    homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f (N + 1)) (e.f N)).op) p ≫
        (recordedHomologyResolutionTermIso M p e R hR (N + 1)).hom =
      (recordedHomologyResolutionTermIso M p e R hR N).hom ≫
        (R.complex.d (N + 1) N).unop := by
  have h := (eqToIso hR).hom.comm (N + 1) N
  change (eqToIso hR).hom.f (N + 1) ≫
      homologyMap (M.flip.d (e.f (N + 1)) (e.f N)) p =
    R.complex.d (N + 1) N ≫ (eqToIso hR).hom.f N at h
  have h' := congrArg (fun t => t.unop) h
  change (homologyMap (M.flip.d (e.f (N + 1)) (e.f N)) p).unop ≫
      ((eqToIso hR).hom.f (N + 1)).unop =
    ((eqToIso hR).hom.f N).unop ≫ (R.complex.d (N + 1) N).unop at h'
  let U := M.flip.X (e.f N)
  let V := M.flip.X (e.f (N + 1))
  let d : V ⟶ U := M.flip.d (e.f (N + 1)) (e.f N)
  let nativeMap : U.unop.homology p ⟶ V.unop.homology p :=
    homologyMap ((unopFunctor C c₁).map d.op) p
  let oppositeMap : unop (U.homology p) ⟶ unop (V.homology p) := (homologyMap d p).unop
  let sourceChart : U.unop.homology p ⟶ unop (U.homology p) := (U.homologyUnop p).hom
  let targetChart : V.unop.homology p ⟶ unop (V.homology p) := (V.homologyUnop p).hom
  let sourceTransport : unop (U.homology p) ⟶ unop (R.complex.X N) := ((eqToIso hR).hom.f N).unop
  let targetTransport : unop (V.homology p) ⟶ unop (R.complex.X (N + 1)) :=
    ((eqToIso hR).hom.f (N + 1)).unop
  let resolutionMap : unop (R.complex.X N) ⟶ unop (R.complex.X (N + 1)) := (R.complex.d (N + 1) N).unop
  have hNatural : nativeMap ≫ targetChart = sourceChart ≫ oppositeMap :=
    HomologicalComplex.unopHomologyMap_hom d p
  have hTransport : oppositeMap ≫ targetTransport = sourceTransport ≫ resolutionMap := h'
  change nativeMap ≫ targetChart ≫ targetTransport = (sourceChart ≫ sourceTransport) ≫ resolutionMap
  have hLeft : nativeMap ≫ targetChart ≫ targetTransport = sourceChart ≫ oppositeMap ≫ targetTransport :=
    Eq.trans (Category.assoc nativeMap targetChart targetTransport).symm
      (Eq.trans
        (congrArg (fun g : U.unop.homology p ⟶ unop (V.homology p) => g ≫ targetTransport) hNatural)
        (Category.assoc sourceChart oppositeMap targetTransport))
  have hRight : sourceChart ≫ oppositeMap ≫ targetTransport = (sourceChart ≫ sourceTransport) ≫ resolutionMap :=
    Eq.trans (congrArg (fun g : unop (U.homology p) ⟶ unop (R.complex.X (N + 1)) =>
      sourceChart ≫ g) hTransport)
      (Category.assoc sourceChart sourceTransport resolutionMap).symm
  exact Eq.trans hLeft hRight

include R hR in
/-- Exactness of the recorded resolution holds for the original opposite row maps. -/
theorem recordedHomologyResolution_exact (N : ℕ) :
    (ShortComplex.mk
      (homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f (N + 1)) (e.f N)).op) p)
      (homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f ((N + 1) + 1)) (e.f (N + 1))).op) p)
      (recordedHomologyRowMap_comp_zero M p e N)).Exact := by
  let S := (ShortComplex.mk (R.complex.d (N + 2) (N + 1))
    (R.complex.d (N + 1) N) (R.complex.d_comp_d (N + 2) (N + 1) N)).unop
  let T := ShortComplex.mk
    (homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f (N + 1)) (e.f N)).op) p)
    (homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f ((N + 1) + 1)) (e.f (N + 1))).op) p)
    (recordedHomologyRowMap_comp_zero M p e N)
  let h : T ≅ S := ShortComplex.isoMk
    (recordedHomologyResolutionTermIso M p e R hR N)
    (recordedHomologyResolutionTermIso M p e R hR (N + 1))
    (recordedHomologyResolutionTermIso M p e R hR (N + 2))
    (recordedHomologyResolutionTermIso_map M p e R hR N).symm
    (recordedHomologyResolutionTermIso_map M p e R hR (N + 1)).symm
  exact (ShortComplex.exact_iff_of_iso h).2 (R.exact_succ N).unop

end Resolution

section Augmentation

variable (A : HomologicalComplex Cᵒᵖ c₁) (R : ProjectiveResolution (A.homology p))
    (hR : R.complex = (e.restrictionFunctor Cᵒᵖ).obj
      (((homologyFunctor Cᵒᵖ c₁ p).mapHomologicalComplex c₂).obj M.flip))
    (π : (e.restrictionFunctor Cᵒᵖ).obj
        (((homologyFunctor Cᵒᵖ c₁ p).mapHomologicalComplex c₂).obj M.flip) ⟶
      (ChainComplex.single₀ Cᵒᵖ).obj (A.homology p))
    (hπ : (hR ▸ R.π) = π) (f : M.flip.X (e.f 0) ⟶ A)
    (hzero : π.f 0 = homologyMap f p)

include π hπ hzero in
/-- The original augmentation reader is the recorded resolution augmentation. -/
theorem recordedHomologyResolution_augmentation_reader :
    homologyMap ((unopFunctor C c₁).map f.op) p ≫ (recordedHomologyResolutionTermIso M p e R hR 0).hom =
      (A.homologyUnop p).hom ≫ (R.π.f 0).unop := by
  let B₀ := M.flip.X (e.f 0)
  let Target := (ChainComplex.single₀ Cᵒᵖ).obj (A.homology p)
  let baseMap : B₀.homology p ⟶ A.homology p := homologyMap f p
  let recordedMap : B₀.homology p ⟶ A.homology p := π.f 0
  let augmentation : R.complex.X 0 ⟶ A.homology p := R.π.f 0
  let transport : R.complex.X 0 ⟶ B₀.homology p := (eqToIso hR).hom.f 0
  have h := HomologicalComplex.eqToIso_hom_comp_transport hR R.π π hπ
  have hComponent : transport ≫ recordedMap = augmentation := by
    have h' := congrArg (fun t : R.complex ⟶ Target =>
      (show R.complex.X 0 ⟶ A.homology p from t.f 0)) h
    change transport ≫ recordedMap = augmentation at h'
    exact h'
  have hRecorded : recordedMap = baseMap := hzero
  have hAugmentation : transport ≫ baseMap = augmentation :=
    Eq.trans (congrArg (fun g : B₀.homology p ⟶ A.homology p => transport ≫ g) hRecorded).symm
      hComponent
  have hOpposite : baseMap.unop ≫ transport.unop = augmentation.unop :=
    Eq.trans (unop_comp (f := transport) (g := baseMap)).symm
      (congrArg (fun g : R.complex.X 0 ⟶ A.homology p => g.unop) hAugmentation)
  let nativeMap : A.unop.homology p ⟶ B₀.unop.homology p := homologyMap ((unopFunctor C c₁).map f.op) p
  let sourceChart : A.unop.homology p ⟶ unop (A.homology p) := (A.homologyUnop p).hom
  let targetChart : B₀.unop.homology p ⟶ unop (B₀.homology p) := (B₀.homologyUnop p).hom
  have hNatural : nativeMap ≫ targetChart = sourceChart ≫ baseMap.unop :=
    HomologicalComplex.unopHomologyMap_hom f p
  change nativeMap ≫ targetChart ≫ transport.unop = sourceChart ≫ augmentation.unop
  exact Eq.trans (Category.assoc nativeMap targetChart transport.unop).symm
    (Eq.trans (congrArg (fun g : A.unop.homology p ⟶ unop (B₀.homology p) => g ≫ transport.unop) hNatural)
      (Eq.trans (Category.assoc sourceChart baseMap.unop transport.unop)
        (congrArg (fun g : unop (A.homology p) ⟶ unop (R.complex.X 0) => sourceChart ≫ g) hOpposite)))

include R hR π hπ hzero in
/-- The initial original augmentation kills the first opposite row homology map. -/
theorem recordedHomologyResolution_augmentation_comp_zero :
    homologyMap ((unopFunctor C c₁).map f.op) p ≫
      homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f 1) (e.f 0)).op) p = 0 := by
  apply (cancel_mono (recordedHomologyResolutionTermIso M p e R hR 1).hom).1
  rw [zero_comp, Category.assoc, recordedHomologyResolutionTermIso_map,
    ← Category.assoc,
    recordedHomologyResolution_augmentation_reader M p e A R hR π hπ f hzero]
  let sourceChart : A.unop.homology p ⟶ unop (A.homology p) := (A.homologyUnop p).hom
  let augmentation : R.complex.X 0 ⟶ A.homology p := R.π.f 0
  let resolutionMap : R.complex.X 1 ⟶ R.complex.X 0 := R.complex.d 1 0
  have hNative : resolutionMap ≫ augmentation = 0 := R.complex_d_comp_π_f_zero
  have hOpposite : augmentation.unop ≫ resolutionMap.unop = 0 :=
    Eq.trans (unop_comp (f := resolutionMap) (g := augmentation)).symm
      (Eq.trans (congrArg (fun g : R.complex.X 1 ⟶ A.homology p => g.unop) hNative)
        (unop_zero (R.complex.X 1) (A.homology p)))
  change (sourceChart ≫ augmentation.unop) ≫ resolutionMap.unop = 0
  exact Eq.trans (Category.assoc sourceChart augmentation.unop resolutionMap.unop)
    (Eq.trans
      (congrArg (fun g : unop (A.homology p) ⟶ unop (R.complex.X 1) => sourceChart ≫ g) hOpposite)
      comp_zero)

include R hR π hπ hzero in
/-- The recorded augmentation is monic and exact with the actual first opposite row map. -/
theorem recordedHomologyResolution_augmentation_mono_exact :
    Mono (homologyMap ((unopFunctor C c₁).map f.op) p) ∧
      (ShortComplex.mk (homologyMap ((unopFunctor C c₁).map f.op) p)
        (homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f 1) (e.f 0)).op) p)
        (recordedHomologyResolution_augmentation_comp_zero M p e A R hR π hπ f hzero)).Exact := by
  let S : ShortComplex Cᵒᵖ := ShortComplex.mk (R.complex.d 1 0) (R.π.f 0) R.complex_d_comp_π_f_zero
  have hCokernel : IsColimit (CokernelCofork.ofπ S.g S.zero) := by
    change IsColimit R.cokernelCofork
    exact R.isColimitCokernelCofork
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S hCokernel
  let T := ShortComplex.mk (homologyMap ((unopFunctor C c₁).map f.op) p)
    (homologyMap ((unopFunctor C c₁).map (M.flip.d (e.f 1) (e.f 0)).op) p)
    (recordedHomologyResolution_augmentation_comp_zero M p e A R hR π hπ f hzero)
  let h : T ≅ S.unop := ShortComplex.isoMk (A.homologyUnop p)
    (recordedHomologyResolutionTermIso M p e R hR 0)
    (recordedHomologyResolutionTermIso M p e R hR 1)
    (recordedHomologyResolution_augmentation_reader M p e A R hR π hπ f hzero).symm
    (recordedHomologyResolutionTermIso_map M p e R hR 0).symm
  have hEpi : Epi S.g := epi_of_isColimit_cofork hCokernel
  have hMono : Mono S.unop.f := by
    change Mono S.g.unop
    exact @CategoryTheory.unop_mono_of_epi C _ _ _ S.g hEpi
  have ht := (ShortComplex.exact_and_mono_f_iff_of_iso h).2 ⟨hS.unop, hMono⟩
  exact ⟨ht.2, ht.1⟩

end Augmentation

end HomologicalComplex₂
