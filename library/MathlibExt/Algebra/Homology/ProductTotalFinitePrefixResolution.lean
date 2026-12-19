/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.FinitePrefixExactness
public import MathlibExt.Algebra.Homology.ProductTotalRecordedColumnHomology
public import MathlibExt.Algebra.Homology.ProductTotalFinitePrefixExactSequence
public import MathlibExt.Algebra.Homology.CountableProductBandPrefixInterval
public import MathlibExt.Algebra.Homology.ProductTotalInitialPrefixHomology

/-!
# Recorded resolution exactness for the original finite product prefixes

The maps in this file are the original native total coaugmentation,
finite-prefix projections, band interval cutoffs and last-row boundaries.
Recorded homology resolutions give the row exactness in the native
one-column reader. The finite categorical induction then applies to
these actual maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "pr" N => countableProductPrefixProjection K X χ b a hr N
local notation "ε" N => countableProductZeroBandPrefixIso K X χ b a hr N
local notation "j" N => productTotalFinitePrefixLastRow M hneg N
local notation "d" N n => productTotalFinitePrefixBoundary M hneg N n
local notation "ρ" N => countableProductBandIntervalMap K X χ b a hr
  0 (N + 2) (Nat.zero_le _) 0 (N + 1) (Nat.zero_le _) (le_refl 0)
    (Nat.le_succ (N + 1))
local notation "β" N n => homologyMap (j N) n ≫ d N n

variable (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A)
    (w : M.flip.d 1 0 ≫ α = 0)

/-- The original total coaugmentation followed by its actual finite-band projection. -/
def productTotalFinitePrefixCoaugmentation (N : ℕ) :
    A.unop ⟶ productTotalNativeBand M hneg 0 (N + 1) :=
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  (unopFunctor C (.down ℤ)).map (rowZeroTotalAugmentationToOriginal M A α w).op ≫
    pr (N + 1) ≫ (ε (N + 1)).inv

local notation "η" N => productTotalFinitePrefixCoaugmentation M hneg A α w N

/-- The actual original coaugmentation commutes with every successor band cutoff. -/
theorem productTotalFinitePrefixCoaugmentation_cutoff (N : ℕ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    η (N + 1) ≫ ρ N = η N := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  apply (cancel_mono (ε (N + 1)).hom).1
  simp only [productTotalFinitePrefixCoaugmentation, Category.assoc]
  rw [← countableProductZeroBandPrefixIso_intervalMap]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [countableProductPrefixProjection_restriction]

/-- The original finite-prefix coaugmentation lies in the kernel of its native boundary. -/
theorem productTotalFinitePrefixCoaugmentation_boundary (N : ℕ) (n : ℤ) :
    homologyMap (η N) n ≫ d N n = 0 := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  have h : homologyMap (η (N + 1)) n ≫ homologyMap (ρ N) n = homologyMap (η N) n := by
    rw [← homologyMap_comp, productTotalFinitePrefixCoaugmentation_cutoff]
  calc
    homologyMap (η N) n ≫ d N n =
        (homologyMap (η (N + 1)) n ≫ homologyMap (ρ N) n) ≫ d N n := by rw [h]
    _ = homologyMap (η (N + 1)) n ≫ (homologyMap (ρ N) n ≫ d N n) :=
      Category.assoc _ _ _
    _ = 0 := by rw [productTotalFinitePrefixSequence_comp_δ, comp_zero]

/-- The original last-row boundary composites form a differential in all total degrees. -/
theorem productTotalFinitePrefix_firstDifferential_comp_zero (N : ℕ) (n : ℤ) :
    β N n ≫ β (N + 1) (n + 1) = 0 := by
  let q : ℤ := n - (N : ℤ)
  let e₀ := productTotalOneBandOriginalHomologyIso M hneg N n q rfl
  let e₁ := productTotalOneBandOriginalHomologyIso M hneg (N + 1) (n + 1) q (by
    dsimp [q]
    omega)
  let e₂ := productTotalOneBandOriginalHomologyIso M hneg (N + 2) (n + 2) q (by
    dsimp [q]
    omega)
  have h₀ : β N n ≫ e₁.hom = e₀.hom ≫
      homologyMap (productTotalResolutionColumnMap M N) q := by
    simpa only [Category.assoc] using
      productTotalOneBandOriginalHomologyIso_lastRow_boundary M hneg N n q rfl
  have h₁ : β (N + 1) (n + 1) ≫ e₂.hom = e₁.hom ≫
      homologyMap (productTotalResolutionColumnMap M (N + 1)) q := by
    simpa only [Category.assoc, add_assoc] using
      productTotalOneBandOriginalHomologyIso_lastRow_boundary M hneg (N + 1) (n + 1) q (by
        dsimp [q]
        omega)
  apply (cancel_mono e₂.hom).1
  simp only [zero_comp]
  calc
    (β N n ≫ β (N + 1) (n + 1)) ≫ e₂.hom =
        β N n ≫ (β (N + 1) (n + 1) ≫ e₂.hom) := Category.assoc _ _ _
    _ = β N n ≫ (e₁.hom ≫
        homologyMap (productTotalResolutionColumnMap M (N + 1)) q) := by rw [h₁]
    _ = (β N n ≫ e₁.hom) ≫
        homologyMap (productTotalResolutionColumnMap M (N + 1)) q :=
      (Category.assoc _ _ _).symm
    _ = (e₀.hom ≫ homologyMap (productTotalResolutionColumnMap M N) q) ≫
        homologyMap (productTotalResolutionColumnMap M (N + 1)) q := by rw [h₀]
    _ = 0 := by rw [Category.assoc, productTotalResolutionColumnHomology_comp_zero, comp_zero]

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

/-- A recorded original homology resolution makes the native last-row boundary exact. -/
theorem productTotalFinitePrefix_firstDifferential_exact (N : ℕ) (n : ℤ) {Z : Cᵒᵖ}
    (R : ProjectiveResolution Z) (hR : R.complex = B (n - (N : ℤ))) :
    (ShortComplex.mk (β N n) (β (N + 1) (n + 1))
      (productTotalFinitePrefix_firstDifferential_comp_zero M hneg N n)).Exact := by
  let q : ℤ := n - (N : ℤ)
  let e₀ := productTotalOneBandOriginalHomologyIso M hneg N n q rfl
  let e₁ := productTotalOneBandOriginalHomologyIso M hneg (N + 1) (n + 1) q (by
    dsimp [q]
    omega)
  let e₂ := productTotalOneBandOriginalHomologyIso M hneg (N + 2) (n + 2) q (by
    dsimp [q]
    omega)
  have h₀ : β N n ≫ e₁.hom = e₀.hom ≫
      homologyMap (productTotalResolutionColumnMap M N) q := by
    simpa only [Category.assoc] using
      productTotalOneBandOriginalHomologyIso_lastRow_boundary M hneg N n q rfl
  have h₁ : β (N + 1) (n + 1) ≫ e₂.hom = e₁.hom ≫
      homologyMap (productTotalResolutionColumnMap M (N + 1)) q := by
    simpa only [Category.assoc, add_assoc] using
      productTotalOneBandOriginalHomologyIso_lastRow_boundary M hneg (N + 1) (n + 1) q (by
        dsimp [q]
        omega)
  let S := ShortComplex.mk (β N n) (β (N + 1) (n + 1))
    (productTotalFinitePrefix_firstDifferential_comp_zero M hneg N n)
  let T := ShortComplex.mk (homologyMap (productTotalResolutionColumnMap M N) q)
    (homologyMap (productTotalResolutionColumnMap M (N + 1)) q)
    (productTotalResolutionColumnHomology_comp_zero M q N)
  let e : S ≅ T := ShortComplex.isoMk e₀ e₁ e₂ h₀.symm h₁.symm
  exact (ShortComplex.exact_iff_of_iso e).2
    (productTotalResolutionColumnHomology_exact M q R hR N)

/-- The actual initial last-row map is the identity of the width-one band. -/
theorem productTotalFinitePrefix_firstLastRow_id : j 0 = 𝟙 _ := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  simpa only [productTotalFinitePrefixLastRow] using
    countableProductBandIntervalMap_id K X χ b a hr 0 1 (Nat.zero_le 1)

/-- The initial actual coaugmentation reads the original row-zero homology augmentation. -/
theorem productTotalFinitePrefix_firstCoaugmentation_reader (n : ℤ) :
    homologyMap (η 0) n ≫
        (productTotalOneBandOriginalHomologyIso M hneg 0 n n (sub_zero n)).hom =
      homologyMap ((unopFunctor C (.down ℤ)).map α.op) n := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  simpa only [productTotalFinitePrefixCoaugmentation, homologyMap_comp, Category.assoc] using
    productTotalPrefixOne_coaugmentation_homology_reader M hneg A α w n

/-- Literal original homology-resolution fields earn the actual initial prefix Mono and Exact. -/
theorem productTotalFinitePrefix_initial_mono_exact (n : ℤ)
    (R : ProjectiveResolution (A.homology n)) (hR : R.complex = B n)
    (π : B n ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology n))
    (hπ : hR ▸ R.π = π) (hzero : π.f 0 = homologyMap α n) :
    Mono (homologyMap (η 0) n) ∧
      (ShortComplex.mk (homologyMap (η 0) n) (d 0 n)
        (productTotalFinitePrefixCoaugmentation_boundary M hneg A α w 0 n)).Exact := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let e₀ := productTotalOneBandOriginalHomologyIso M hneg 0 n n (sub_zero n)
  let e₁ := productTotalOneBandOriginalHomologyIso M hneg 1 (n + 1) n (by omega)
  have h₀ : homologyMap (η 0) n ≫ e₀.hom =
      homologyMap ((unopFunctor C (.down ℤ)).map α.op) n :=
    productTotalFinitePrefix_firstCoaugmentation_reader M hneg A α w n
  have h₁ : d 0 n ≫ e₁.hom = e₀.hom ≫
      homologyMap (productTotalResolutionColumnMap M 0) n := by
    simpa only [productTotalFinitePrefix_firstLastRow_id, homologyMap_id, Category.id_comp] using
      productTotalOneBandOriginalHomologyIso_lastRow_boundary M hneg 0 n n (sub_zero n)
  let S := ShortComplex.mk (homologyMap (η 0) n) (d 0 n)
    (productTotalFinitePrefixCoaugmentation_boundary M hneg A α w 0 n)
  let T := ShortComplex.mk (homologyMap ((unopFunctor C (.down ℤ)).map α.op) n)
    (homologyMap (productTotalResolutionColumnMap M 0) n) (by
      simpa only [productTotalResolutionColumnMap_eq_unopFunctor_map] using
        recordedHomologyResolution_augmentation_comp_zero M n
          ComplexShape.embeddingDownNatToInt A R hR π hπ α hzero)
  let e : S ≅ T := ShortComplex.isoMk (Iso.refl _) e₀ e₁
    (by simpa only [Category.id_comp] using h₀.symm) h₁.symm
  have h := productTotalResolutionColumnHomology_initial_mono_exact M n A α R hR π hπ hzero
  have h' := (ShortComplex.exact_and_mono_f_iff_of_iso e).2 ⟨h.2, h.1⟩
  exact ⟨h'.2, h'.1⟩

/-- The literal recorded homology resolutions earn every original finite-prefix exact edge
and the actual zero-cokernel transition. No later Mono or zero-transition is an input. -/
theorem productTotalFinitePrefix_recordedResolution_exact
    (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
    (hR : ∀ q : ℤ, (R q).complex = B q)
    (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
    (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
    (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q) (N : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    Mono (homologyMap (η N) n) ∧
      Epi (homologyMap (j N) n ≫ cokernel.π (homologyMap (η N) n)) ∧
      (ShortComplex.mk (homologyMap (η N) n) (d N n)
        (productTotalFinitePrefixCoaugmentation_boundary M hneg A α w N n)).Exact ∧
      homologyMap (ρ N) n ≫ cokernel.π (homologyMap (η N) n) = 0 := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  exact CategoryTheory.ShortComplex.finitePrefix_exactness_of_row_resolution
    (fun n => A.unop.homology n)
    (fun N n => (productTotalNativeBand M hneg 0 (N + 1)).homology n)
    (fun N n => (productTotalOneBand M hneg N).homology n)
    (fun N n => homologyMap (η N) n) (fun N n => d N n)
    (fun N n => homologyMap (j N) n) (fun N n => homologyMap (ρ N) n)
    (fun N n => β N n)
    (fun n => (productTotalFinitePrefix_initial_mono_exact M hneg A α w n
      (R n) (hR n) (π n) (hπ n) (hzero n)).1)
    (fun N n => productTotalFinitePrefixCoaugmentation_boundary M hneg A α w N n)
    (fun n => (productTotalFinitePrefix_initial_mono_exact M hneg A α w n
      (R n) (hR n) (π n) (hπ n) (hzero n)).2)
    (fun n => by
      rw [productTotalFinitePrefix_firstLastRow_id, homologyMap_id]
      infer_instance)
    (fun N n => by
      rw [← homologyMap_comp, productTotalFinitePrefixCoaugmentation_cutoff])
    (fun N n => by
      rw [← homologyMap_comp, productTotalFinitePrefixSequence_comp_zero, homologyMap_zero])
    (fun N n => productTotalFinitePrefixSequence_comp_δ M hneg N n)
    (fun N n => productTotalFinitePrefixSequence_δ_comp M hneg N n)
    (fun N n => productTotalFinitePrefixSequence_homology_exact₂ M hneg N n)
    (fun _ _ => rfl)
    (fun N n => productTotalFinitePrefix_firstDifferential_comp_zero M hneg N n)
    (fun N n => productTotalFinitePrefix_firstDifferential_exact M hneg N n
      (R (n - (N : ℤ))) (hR (n - (N : ℤ)))) N n

/-- The same recorded resolutions earn the Mono and zero-cokernel equations on the
canonical native width `N+1` prefix tower, rather than only in a band chart. -/
theorem productTotalNativePrefix_recordedResolution_mono_and_zero
    (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
    (hR : ∀ q : ℤ, (R q).complex = B q)
    (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
    (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
    (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q) (N : ℕ) (n : ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    let u := (unopFunctor C (.down ℤ)).map (rowZeroTotalAugmentationToOriginal M A α w).op
    Mono (homologyMap (u ≫ pr (N + 1)) n) ∧
      homologyMap (countableProductPrefixRestriction K X χ b a hr
        (N + 1) (N + 2) (Nat.le_succ (N + 1))) n ≫
        cokernel.π (homologyMap (u ≫ pr (N + 1)) n) = 0 := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let u := (unopFunctor C (.down ℤ)).map (rowZeroTotalAugmentationToOriginal M A α w).op
  let aB := homologyMap (η N) n
  let aP := homologyMap (u ≫ pr (N + 1)) n
  let pB := homologyMap (ρ N) n
  let pP := homologyMap (countableProductPrefixRestriction K X χ b a hr
    (N + 1) (N + 2) (Nat.le_succ (N + 1))) n
  let e₀ := (homologyFunctor C (.up ℤ) n).mapIso (ε (N + 1))
  let e₁ := (homologyFunctor C (.up ℤ) n).mapIso (ε (N + 2))
  have hA : aB ≫ e₀.hom = aP := by
    change homologyMap (η N) n ≫ homologyMap (ε (N + 1)).hom n =
      homologyMap (u ≫ pr (N + 1)) n
    rw [← homologyMap_comp]
    simp only [productTotalFinitePrefixCoaugmentation, Category.assoc,
      Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  have hp : e₁.hom ≫ pP = pB ≫ e₀.hom := by
    change homologyMap (ε (N + 2)).hom n ≫
        homologyMap (countableProductPrefixRestriction K X χ b a hr
          (N + 1) (N + 2) (Nat.le_succ (N + 1))) n =
      homologyMap (ρ N) n ≫ homologyMap (ε (N + 1)).hom n
    simpa only [homologyMap_comp] using congrArg (fun f => homologyMap f n)
      (countableProductZeroBandPrefixIso_intervalMap K X χ b a hr
        (N + 1) (N + 2) (Nat.le_succ (N + 1)))
  let e := cokernel.mapIso aB aP (Iso.refl _) e₀ (by
    simpa only [Iso.refl_hom, Category.id_comp] using hA)
  have hC : cokernel.π aB ≫ e.hom = e₀.hom ≫ cokernel.π aP := by
    simp [e, cokernel.mapIso, cokernel.map]
  have hB := productTotalFinitePrefix_recordedResolution_exact M hneg A α w
    R hR π hπ hzero N n
  letI : Mono aB := hB.1
  refine ⟨?_, ?_⟩
  · change Mono aP
    rw [← hA]
    infer_instance
  · change pP ≫ cokernel.π aP = 0
    apply (cancel_epi e₁.hom).1
    simp only [comp_zero]
    calc
      e₁.hom ≫ (pP ≫ cokernel.π aP) =
          (e₁.hom ≫ pP) ≫ cokernel.π aP := (Category.assoc _ _ _).symm
      _ = (pB ≫ e₀.hom) ≫ cokernel.π aP := by rw [hp]
      _ = pB ≫ (e₀.hom ≫ cokernel.π aP) := Category.assoc _ _ _
      _ = pB ≫ (cokernel.π aB ≫ e.hom) := by rw [hC]
      _ = (pB ≫ cokernel.π aB) ≫ e.hom := (Category.assoc _ _ _).symm
      _ = 0 := by rw [hB.2.2.2, zero_comp]

end HomologicalComplex₂
