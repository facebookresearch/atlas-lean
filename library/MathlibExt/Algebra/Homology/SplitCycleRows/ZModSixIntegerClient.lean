/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.CoefficientCoherence
public import MathlibExt.Algebra.Homology.SplitCycleRows.MixedTransport
public import MathlibExt.Algebra.Homology.SplitCycleRows.Differential
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic

/-!
# An integer-indexed ZMod 6 splitting with noninvertible coefficients

Each term has boundary, homology and outgoing coordinates. The differential
sends the outgoing coordinate to the next incoming coordinate. Coefficients
two and three are individually nonzero and have zero composite. An actual
chain shear moves the chosen homology representatives and changes the
contraction on a homology unit, detecting its source inverse and sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HomologicalComplex.SplitCycleRows.ZModSixIntegerClient

open CategoryTheory CategoryTheory.Limits

/-- The coefficient ring of integers modulo six. -/
abbrev R := ZMod 6
/-- The category of modules over the coefficient ring. -/
abbrev C := ModuleCat R
/-- The rank-one boundary and homology coordinate module. -/
abbrev B : C := ModuleCat.of R R
private abbrev Z : C := ModuleCat.of R (R × R)
/-- The incoming-boundary, homology and outgoing coordinate module. -/
abbrev M : C := ModuleCat.of R (R × R × R)

private def first : M ⟶ B := ModuleCat.ofHom (LinearMap.fst R R (R × R))
private def second : M ⟶ B :=
  ModuleCat.ofHom ((LinearMap.fst R R R).comp (LinearMap.snd R R (R × R)))
private def third : M ⟶ B :=
  ModuleCat.ofHom ((LinearMap.snd R R R).comp (LinearMap.snd R R (R × R)))
private def b : B ⟶ Z := ModuleCat.ofHom (LinearMap.prod (LinearMap.id : R →ₗ[R] R) 0)
private def p : Z ⟶ B := ModuleCat.ofHom (LinearMap.snd R R R)
private def z : Z ⟶ M :=
  ModuleCat.ofHom ((LinearMap.fst R R R).prod ((LinearMap.snd R R R).prod 0))
private def d : M ⟶ B := third
private def r₁ : Z ⟶ B := ModuleCat.ofHom (LinearMap.fst R R R)
private def s₁ : B ⟶ Z := ModuleCat.ofHom ((0 : R →ₗ[R] R).prod LinearMap.id)
private def r₂ : M ⟶ Z := ModuleCat.ofHom (first.hom.prod second.hom)
private def s₂ : B ⟶ M :=
  ModuleCat.ofHom ((0 : R →ₗ[R] R).prod ((0 : R →ₗ[R] R).prod LinearMap.id))

@[reassoc (attr := simp)]
private lemma bp : b ≫ p = 0 := by
  ext x
  simp [b, p]

@[reassoc (attr := simp)]
private lemma zd : z ≫ d = 0 := by
  ext x
  simp [z, d, third]

private def differential : M ⟶ M := d ≫ b ≫ z

private lemma differential_square : differential ≫ differential = 0 := by
  simp only [differential, Category.assoc, zd_assoc, comp_zero]

/-- The integer-indexed complex with the specified constant differential. -/
abbrev K : ChainComplex C ℤ :=
  ChainComplex.of (fun _ => M) (fun _ => differential) (fun _ => differential_square)

/-- The predecessor bijection on integer degrees. -/
def nextEquiv : ℤ ≃ ℤ := Equiv.addRight (-1)

private def split₁ : (ShortComplex.mk b p bp).Splitting where
  r := r₁
  s := s₁
  f_r := by ext x; simp [b, r₁]
  s_g := by ext x; simp [p, s₁]
  id := by ext x <;> simp [r₁, b, p, s₁]

private def split₂ : (ShortComplex.mk z d zd).Splitting where
  r := r₂
  s := s₂
  f_r := by ext x <;> simp [z, r₂, first, second]
  s_g := by ext x; simp [d, third, s₂]
  id := by ext x <;> simp [r₂, z, d, s₂, first, second, third]

/-- The specified cycle splittings and differential at every integer degree. -/
def rows : SplitCycleRows K nextEquiv where
  B _ := B
  Z _ := Z
  H _ := B
  b _ := b
  p _ := p
  z _ := z
  d _ := d
  bp _ := bp
  zd _ := zd
  splitting₁ _ := split₁
  splitting₂ _ := split₂
  differential_eq i := by
    have h : nextEquiv i + 1 = i := by
      change i + (-1) + 1 = i
      omega
    simpa only [h] using
      ChainComplex.of_d (fun _ : ℤ => M) (fun _ => differential) (nextEquiv i)
  rel_iff i j := by
    change j + 1 = i ↔ i + (-1) = j
    omega

/-- The unit in the incoming-boundary coordinate. -/
def boundaryUnit : M := (1, 0, 0)
/-- The unit in the homology coordinate. -/
def homologyUnit : M := (0, 1, 0)
/-- The unit in the outgoing coordinate. -/
def outgoingUnit : M := (0, 0, 1)

/-- The incoming projector reads the original boundary coordinate at every integer degree. -/
theorem boundaryProjector_apply (i : ℤ) (x : R × R × R) :
    (rows.boundaryProjector i).hom x = (x.1, 0, 0) := by
  simp [boundaryProjector, rows, split₁, split₂, r₁, r₂, b, z, first, second]

/-- The chosen homology projector reads the middle coordinate at every integer degree. -/
theorem homologyProjector_apply (i : ℤ) (x : R × R × R) :
    (rows.homologyProjector i).hom x = (0, x.2.1, 0) := by
  simp [homologyProjector, rows, split₁, split₂, r₂, p, s₁, z, first, second]

/-- The outgoing projector reads the last coordinate at every integer degree. -/
theorem outgoingProjector_apply (i : ℤ) (x : R × R × R) :
    (rows.outgoingProjector i).hom x = (0, 0, x.2.2) := by
  simp [outgoingProjector, rows, split₂, d, s₂, third]

/-- The actual adjacent contraction moves the incoming coordinate to the outgoing coordinate. -/
theorem contraction_apply (i : ℤ) (x : R × R × R) :
    (rows.contractibleEndomorphismHomotopy.hom (nextEquiv i) i).hom x = (0, 0, x.1) := by
  change (rows.homotopyIdProjectionSection.hom (nextEquiv i) i).hom x = _
  rw [rows.homotopyIdProjectionSection_hom_successor]
  simp [rows, split₁, split₂, r₁, r₂, s₂, first, second]

/-- The original nonzero outgoing unit has the incoming unit as its adjacent differential. -/
theorem differential_outgoingUnit (i : ℤ) :
    (K.d i (nextEquiv i)).hom outgoingUnit = boundaryUnit := by
  rw [rows.differential_eq]
  simp [rows, d, third, b, z, outgoingUnit, boundaryUnit]

/-- The actual contraction lifts the incoming boundary unit to the outgoing unit. -/
theorem contraction_boundaryUnit (i : ℤ) :
    (rows.contractibleEndomorphismHomotopy.hom (nextEquiv i) i).hom boundaryUnit =
      outgoingUnit := by
  rw [contraction_apply]
  rfl

/-- The chosen homology projector kills both actual boundary units. -/
theorem homologyProjector_boundary_units (i : ℤ) :
    (rows.homologyProjector i).hom boundaryUnit = 0 ∧
      (rows.homologyProjector i).hom outgoingUnit = 0 := by
  rw [homologyProjector_apply, homologyProjector_apply]
  exact ⟨rfl, rfl⟩

private def coefficient (n : ℕ) : (𝟭 C : C ⥤ C) ⟶ 𝟭 C where
  app X := n • 𝟙 X
  naturality _ _ f := by
    simp only [Functor.id_map, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.comp_id, Category.id_comp]

/-- Coefficient multiplication by two. -/
abbrev two := coefficient 2
/-- Coefficient multiplication by three. -/
abbrev three := coefficient 3

/-- Coefficient two is visible on the genuine homology-coordinate unit. -/
theorem coefficientTwo_homologyUnit (i : ℤ) :
    (two.app (K.X i)).hom homologyUnit = (0, (2 : R), 0) := by
  change (2 : ℕ) • homologyUnit = (0, (2 : R), 0)
  decide

/-- Coefficient three is also visible on the same unit. -/
theorem coefficientThree_homologyUnit (i : ℤ) :
    (three.app (K.X i)).hom homologyUnit = (0, (3 : R), 0) := by
  change (3 : ℕ) • homologyUnit = (0, (3 : R), 0)
  decide

/-- The actual coefficient-two transformation is nonzero. -/
theorem coefficientTwo_ne_zero : two ≠ 0 := by
  intro hzero
  have h := coefficientTwo_homologyUnit 0
  rw [hzero, NatTrans.zero_app, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact (by decide : (0 : R × R × R) ≠ (0, (2 : R), 0)) h

/-- The coefficient-three transformation is nonzero although its composite with two vanishes. -/
theorem coefficientThree_ne_zero : three ≠ 0 := by
  intro hzero
  have h := coefficientThree_homologyUnit 0
  rw [hzero, NatTrans.zero_app, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact (by decide : (0 : R × R × R) ≠ (0, (3 : R), 0)) h

/-- The two nonzero coefficient transformations have zero native composite over ZMod 6. -/
theorem coefficientTwo_three_zero : two ≫ three = 0 := by
  ext X x
  change (3 : ℕ) • ((2 : ℕ) • x) = 0
  rw [smul_smul]
  have h : (6 : R) = 0 := by decide
  rw [← Nat.cast_smul_eq_nsmul R, h, zero_smul]

/-- Coefficient two is not an isomorphism: it kills the nonzero scalar three. -/
theorem coefficientTwo_not_isIso : ¬ IsIso two := by
  intro h
  letI := h
  haveI : IsIso (two.app B) := inferInstance
  have hinj : Function.Injective (two.app B).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hc : (two.app B).hom (3 : R) = (two.app B).hom 0 := by
    change (2 : ℕ) • (3 : R) = (2 : ℕ) • (0 : R)
    decide
  exact (by decide : (3 : R) ≠ 0) (hinj hc)

/-- The homology class corresponding to one in the computed homology chart. -/
def homologyClass (i : ℤ) : K.homology i :=
  (rows.mapHomologyIso (𝟭 C) i).inv.hom (1 : R)

private lemma homologyClass_read (i : ℤ) :
    (rows.mapHomologyIso (𝟭 C) i).hom.hom (homologyClass i) = (1 : R) := by
  simpa only [homologyClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using
    ConcreteCategory.congr_hom (rows.mapHomologyIso (𝟭 C) i).inv_hom_id (1 : R)

/-- The actual homology object is nonzero in every positive or negative integer degree. -/
theorem homologyClass_ne_zero (i : ℤ) : homologyClass i ≠ 0 := by
  intro hzero
  have h := homologyClass_read i
  rw [hzero, map_zero] at h
  exact (by decide : (0 : R) ≠ 1) h

/-- The actual native homology map of coefficient two has the positive scalar-two reader. -/
theorem coefficientTwo_homology_read (i : ℤ) :
    (rows.mapHomologyIso (𝟭 C) i).hom.hom
      ((homologyMap ((two.mapHomologicalComplex (.down ℤ)).app K) i).hom
        (homologyClass i)) = (2 : R) := by
  have h := ConcreteCategory.congr_hom
    (rows.coefficient_mapHomologyIso_naturality two i) (homologyClass i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [homologyClass_read] at h
  exact h.trans (by change (2 : ℕ) • (1 : R) = (2 : R); decide)

/-- The incoming generator in the actual kernel of the homology projection. -/
def kernelGenerator (i : ℤ) : B ⟶ kernel (rows.homologyProjection.f i) :=
  biprod.inl ≫ (rows.projectionKernelIso i).hom

/-- The actual kernel map of coefficient two reads the same scalar on an incoming generator. -/
theorem coefficientTwo_kernel_read (i : ℤ) :
    (kernelGenerator i ≫ (rows.coefficientMorphism two).projectionKernelMap i ≫
      (rows.projectionKernelIso i).inv ≫ biprod.fst).hom (1 : R) = (2 : R) := by
  have h := congrArg
    (fun f => biprod.inl ≫ f ≫ (rows.projectionKernelIso i).inv ≫ biprod.fst)
    ((rows.coefficientMorphism two).projectionKernelIso_naturality i)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Morphism.complementMap,
    coefficientMorphism, biprod.inl_map_assoc, biprod.inl_fst, Category.comp_id] at h
  change (kernelGenerator i ≫ _ ≫ _ ≫ biprod.fst) = two.app B at h
  have hx := ConcreteCategory.congr_hom h (1 : R)
  exact hx.trans (by change (2 : ℕ) • (1 : R) = (2 : R); decide)

/-- The incoming generator in the actual cokernel of the homology section. -/
def cokernelGenerator (i : ℤ) : B ⟶ cokernel (rows.homologySection.f i) :=
  biprod.inl ≫ (rows.sectionCokernelIso i).hom

/-- The actual cokernel map of coefficient two has the same positive generator reader. -/
theorem coefficientTwo_cokernel_read (i : ℤ) :
    (cokernelGenerator i ≫ (rows.coefficientMorphism two).sectionCokernelMap i ≫
      (rows.sectionCokernelIso i).inv ≫ biprod.fst).hom (1 : R) = (2 : R) := by
  have h := congrArg
    (fun f => biprod.inl ≫ f ≫ (rows.sectionCokernelIso i).inv ≫ biprod.fst)
    ((rows.coefficientMorphism two).sectionCokernelIso_naturality i)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Morphism.complementMap,
    coefficientMorphism, biprod.inl_map_assoc, biprod.inl_fst, Category.comp_id] at h
  change (cokernelGenerator i ≫ _ ≫ _ ≫ biprod.fst) = two.app B at h
  have hx := ConcreteCategory.congr_hom h (1 : R)
  exact hx.trans (by change (2 : ℕ) • (1 : R) = (2 : R); decide)

private def shear : M ⟶ M :=
  ModuleCat.ofHom ((first.hom + second.hom).prod (second.hom.prod third.hom))
private def unshear : M ⟶ M :=
  ModuleCat.ofHom ((first.hom - second.hom).prod (second.hom.prod third.hom))

private lemma shear_unshear : shear ≫ unshear = 𝟙 M := by
  ext x <;> simp [shear, unshear, first, second, third]

private lemma unshear_shear : unshear ≫ shear = 𝟙 M := by
  ext x <;> simp [shear, unshear, first, second, third]

private lemma shear_differential : shear ≫ differential = differential ≫ shear := by
  ext x <;> simp [shear, differential, d, b, z, first, second, third]

private lemma unshear_differential : unshear ≫ differential = differential ≫ unshear := by
  ext x <;> simp [unshear, differential, d, b, z, first, second, third]

private def shearChain : K ⟶ K :=
  ChainComplex.ofHom (fun _ => shear) (fun i => by
    change shear ≫ ChainComplex.of.d (fun _ => M) (fun _ => differential) (i + 1) i =
      ChainComplex.of.d (fun _ => M) (fun _ => differential) (i + 1) i ≫ shear
    rw [ChainComplex.of_d]
    exact shear_differential)

private def unshearChain : K ⟶ K :=
  ChainComplex.ofHom (fun _ => unshear) (fun i => by
    change unshear ≫ ChainComplex.of.d (fun _ => M) (fun _ => differential) (i + 1) i =
      ChainComplex.of.d (fun _ => M) (fun _ => differential) (i + 1) i ≫ unshear
    rw [ChainComplex.of_d]
    exact unshear_differential)

/-- The chain isomorphism implementing the coordinate shear. -/
def shearIso : K ≅ K where
  hom := shearChain
  inv := unshearChain
  hom_inv_id := by ext i; exact shear_unshear
  inv_hom_id := by ext i; exact unshear_shear

/-- The actual shear transports the homology unit to a representative with
boundary coordinate one. -/
theorem transported_homologyUnit (i : ℤ) :
    ((rows.transport shearIso).homologyProjector i).hom homologyUnit = (1, 1, 0) := by
  rw [rows.transport_homologyProjector]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [homologyProjector_apply]
  simp [shearIso, shearChain, unshearChain, shear, unshear,
    first, second, third, homologyUnit]

/-- The transported contraction on the homology unit is negative and nonzero. -/
theorem transported_contraction_homologyUnit (i : ℤ) :
    ((rows.transport shearIso).contractibleEndomorphismHomotopy.hom (nextEquiv i) i).hom
      homologyUnit = (0, 0, (-1 : R)) := by
  rw [rows.transport_contraction]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [contraction_apply]
  simp [shearIso, shearChain, unshearChain, shear, unshear,
    first, second, third, homologyUnit]

/-- Coefficient two detects the source-inverse contribution of the transported contraction. -/
theorem coefficientTwo_transported_contraction (i : ℤ) :
    (two.app (K.X i)).hom
      (((rows.transport shearIso).contractibleEndomorphismHomotopy.hom (nextEquiv i) i).hom
        homologyUnit) = (0, 0, (-2 : R)) := by
  rw [transported_contraction_homologyUnit]
  change (2 : ℕ) • ((0, 0, (-1 : R)) : R × R × R) = (0, 0, (-2 : R))
  decide

/-- The transported correction and its coefficient-two image both differ from zero. -/
theorem transported_correction_nonzero (i : ℤ) :
    ((rows.transport shearIso).contractibleEndomorphismHomotopy.hom (nextEquiv i) i).hom
      homologyUnit ≠ 0 ∧
    (two.app (K.X i)).hom
      (((rows.transport shearIso).contractibleEndomorphismHomotopy.hom (nextEquiv i) i).hom
        homologyUnit) ≠ 0 := by
  rw [transported_contraction_homologyUnit, coefficientTwo_transported_contraction]
  exact ⟨by decide, by decide⟩

end HomologicalComplex.SplitCycleRows.ZModSixIntegerClient
