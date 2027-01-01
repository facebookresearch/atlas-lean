/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Monoidal.Comon.Equivalence
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel

/-!
# Reduced primitives with a nonzero torsion differential

The actual chain module has ZMod6 in degrees1 and0 and differential multiplication by2.
Its zero noncounital coproduct reconstructs a genuinely coaugmented chain comonoid
unit ⊞ M. The second native inclusion is primitive; the input primitive is constructed
with kernel.lift and native cycle projection before any reduced-primitive comparison.

The degree-one cycle3 is nonzero in H1. The degree-zero class1 is detected by independently
constructed reduction modulo2. The raw boundary2 is nonzero and is zero in H0.
Coefficient maps2 and3 preserve the unit and commute with the actual primitive/reduced maps.
No flatness, freeness, comparison isomorphism or desired homology result is an input.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct ComonObj ZeroObject

namespace MathlibExtTest.ReducedPrimitiveDifferential

private abbrev MC := ModuleCat.{0} ℤ
private abbrev CC := ChainComplex MC ℕ
private abbrev N := ZMod 6
private abbrev W : MC := ModuleCat.of ℤ N
private abbrev c := ComplexShape.down ℕ

private theorem tensorLeftAdditive (L : CC) : (tensorLeft L).Additive := by
  constructor
  intro X Y f g
  apply HomologicalComplex.hom_ext
  intro n
  change (HomologicalComplex.tensorHom (𝟙 L) (f + g)).f n =
    (HomologicalComplex.tensorHom (𝟙 L) f).f n + (HomologicalComplex.tensorHom (𝟙 L) g).f n
  apply HomologicalComplex.mapBifunctor.hom_ext (c := c)
  intro i j h
  simp only [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.add_f_apply, Functor.map_add, Preadditive.add_comp]

private theorem tensorRightAdditive (L : CC) : (tensorRight L).Additive := by
  constructor
  intro X Y f g
  apply HomologicalComplex.hom_ext
  intro n
  change (HomologicalComplex.tensorHom (f + g) (𝟙 L)).f n =
    (HomologicalComplex.tensorHom f (𝟙 L)).f n + (HomologicalComplex.tensorHom g (𝟙 L)).f n
  apply HomologicalComplex.mapBifunctor.hom_ext (c := c)
  intro i j h
  simp only [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.add_f_apply, Functor.map_add, NatTrans.app_add, Preadditive.add_comp]

private instance : MonoidalPreadditive CC where
  whiskerLeft_zero := by
    intro X Y Z
    let _ : (tensorLeft X).Additive := tensorLeftAdditive X
    exact (tensorLeft X).map_zero Y Z
  zero_whiskerRight := by
    intro X Y Z
    let _ : (tensorRight X).Additive := tensorRightAdditive X
    exact (tensorRight X).map_zero Y Z
  whiskerLeft_add := by
    intro X Y Z f g
    let _ : (tensorLeft X).Additive := tensorLeftAdditive X
    exact (tensorLeft X).map_add
  add_whiskerRight := by
    intro X Y Z f g
    let _ : (tensorRight X).Additive := tensorRightAdditive X
    exact (tensorRight X).map_add

private def terms (n : ℕ) : MC := if n < 2 then W else 0

private def differential : (n : ℕ) → terms (n + 1) ⟶ terms n
  | 0 => ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : N →ₗ[ℤ] N))
  | _ + 1 => 0

private lemma differential_square (n : ℕ) :
    differential (n + 1) ≫ differential n = 0 := by
  change (0 : terms ((n + 1) + 1) ⟶ terms (n + 1)) ≫ differential n = 0
  exact zero_comp

private abbrev K := ChainComplex.of terms differential differential_square

private lemma d₁₀ : K.d 1 0 = ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : N →ₗ[ℤ] N)) := by
  exact ChainComplex.of_d terms differential 0

private lemma d₂₁ : K.d 2 1 = 0 := by
  change K.d (1 + 1) 1 = 0
  exact ChainComplex.of_d terms differential 1

private lemma d_one : (K.d 1 0).hom (1 : N) = (2 : N) := by
  rw [d₁₀]
  change (2 : ℤ) • (1 : N) = (2 : N)
  norm_num

private lemma d_three : (K.d 1 0).hom (3 : N) = 0 := by
  rw [d₁₀]
  change (2 : ℤ) • (3 : N) = 0
  decide

private abbrev B : ComonObj.Noncounital CC :=
  ⟨{ V := K, str := 0 }, by
    change (0 : K ⟶ K ⊗ K) ≫ _ = (0 : K ⟶ K ⊗ K) ≫ _ ≫ _
    simp only [zero_comp]⟩

private abbrev A := ComonObj.Reconstruction.carrier B
private abbrev U : CC := 𝟙_ CC
private instance : ComonObj A := ComonObj.Reconstruction.comonObj B
attribute [local instance] ComonObj.instTensorUnit
private abbrev η : U ⟶ A := ComonObj.Reconstruction.coaug B
private abbrev «ε» : A ⟶ U := ComonObj.Reconstruction.counit B
private abbrev ι : K ⟶ A := ComonObj.Reconstruction.inclusion B
private abbrev π : A ⟶ K := ComonObj.Reconstruction.projection B
private instance : IsComonHom η := ComonObj.Reconstruction.coaugIsComonHom B

private lemma right_insertion :
    ι ≫ (ρ_ A).inv ≫ (𝟙 A ⊗ₘ η) = (ρ_ K).inv ≫ (ι ⊗ₘ η) := by
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom]
  simp only [Category.comp_id, Category.id_comp]

private lemma left_insertion :
    ι ≫ (λ_ A).inv ≫ (η ⊗ₘ 𝟙 A) = (λ_ K).inv ≫ (η ⊗ₘ ι) := by
  rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom]
  simp only [Category.comp_id, Category.id_comp]

private lemma raw_primitive : ι ≫ ComonObj.primitiveEquation A η = 0 := by
  have hι : ι ≫ Δ[A] = ComonObj.Reconstruction.summandComul B :=
    ComonObj.Reconstruction.inclusion_comul B
  have hzero : ComonObj.Noncounital.comul B ≫ (ι ⊗ₘ ι) = 0 := by
    change (0 : K ⟶ K ⊗ K) ≫ (ι ⊗ₘ ι) = 0
    exact zero_comp
  simp only [ComonObj.primitiveEquation, Preadditive.comp_sub, Preadditive.comp_add]
  rw [hι, right_insertion, left_insertion, ComonObj.Reconstruction.summandComul,
    hzero, add_zero]
  abel

private abbrev equation := ComonObj.primitiveEquation A η
private abbrev P := kernel equation
private abbrev pι : P ⟶ A := kernel.ι equation
private def primitiveLift : K ⟶ P := kernel.lift equation ι raw_primitive
private abbrev primitiveProjection : P ⟶ K := pι ≫ π

private lemma primitiveLift_inclusion : primitiveLift ≫ pι = ι :=
  kernel.lift_ι equation ι raw_primitive

private lemma lift_projection : primitiveLift ≫ primitiveProjection = 𝟙 K := by
  rw [primitiveProjection, ← Category.assoc, primitiveLift_inclusion,
    ComonObj.Reconstruction.inclusion_projection]

private def coefficient (n : ℤ) : K ⟶ K where
  f i := ModuleCat.ofHom (n • (LinearMap.id : K.X i →ₗ[ℤ] K.X i))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (K.d i j).hom (n • x) = n • (K.d i j).hom x
    apply map_zsmul

private def coefficientNoncounital (n : ℤ) : B ⟶ B :=
  ObjectProperty.homMk
    { f := coefficient n
      h := by
        let f : K ⊗ K ⟶ K ⊗ K := (ComonObj.tensorSquare CC).map (coefficient n)
        change (0 : K ⟶ K ⊗ K) ≫ f = coefficient n ≫ (0 : K ⟶ K ⊗ K)
        exact (zero_comp : (0 : K ⟶ K ⊗ K) ≫ f = 0).trans comp_zero.symm }

private abbrev reconstructedMap (n : ℤ) : A ⟶ A :=
  ComonObj.Reconstruction.map (coefficientNoncounital n)
private instance (n : ℤ) : IsComonHom (reconstructedMap n) :=
  ComonObj.Reconstruction.map_isComonHom (coefficientNoncounital n)
private abbrev primitiveMap (n : ℤ) : P ⟶ P :=
  ComonObj.primitivesMap η η (reconstructedMap n)
    (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))

private lemma primitive_map_lift (n : ℤ) :
    primitiveLift ≫ primitiveMap n = coefficient n ≫ primitiveLift := by
  have hm : primitiveMap n ≫ pι = pι ≫ reconstructedMap n :=
    ComonObj.primitivesMap_ι η η (reconstructedMap n)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))
  have hi : ι ≫ reconstructedMap n = coefficient n ≫ ι :=
    ComonObj.Reconstruction.inclusion_map (coefficientNoncounital n)
  apply (cancel_mono pι).mp
  simp only [Category.assoc]
  rw [hm, ← Category.assoc primitiveLift pι, primitiveLift_inclusion, hi]

private lemma coefficient_zero (n : ℤ) (x : N) : ((coefficient n).f 0).hom x = n • x := by
  change (n • (LinearMap.id : N →ₗ[ℤ] N)) x = n • x
  simp only [LinearMap.smul_apply, LinearMap.id_apply]

private lemma coefficient_one (n : ℤ) (x : N) : ((coefficient n).f 1).hom x = n • x := by
  change (n • (LinearMap.id : N →ₗ[ℤ] N)) x = n • x
  simp only [LinearMap.smul_apply, LinearMap.id_apply]

private lemma degree_zero_closed (L : CC) (x : L.X 0) : ((L.sc 0).g).hom x = 0 := by
  change (L.d 0 (c.next 0)).hom x = 0
  have hd : L.d 0 (c.next 0) = 0 := L.shape _ _ (by
    intro h
    change c.next 0 + 1 = 0 at h
    exact Nat.succ_ne_zero _ h)
  rw [hd, ModuleCat.hom_zero, LinearMap.zero_apply]

private def cycle₀ (L : CC) (x : L.X 0) : L.cycles 0 :=
  (L.sc 0).cyclesMk x (degree_zero_closed L x)
private def class₀ (L : CC) (x : L.X 0) : L.homology 0 :=
  (L.homologyπ 0).hom (cycle₀ L x)

private lemma class₀_inclusion (L : CC) (x : L.X 0) :
    (L.homologyι 0).hom (class₀ L x) = (L.pOpcycles 0).hom x := by
  have h := ConcreteCategory.congr_hom (L.homology_π_ι 0) (cycle₀ L x)
  change (L.homologyι 0).hom (class₀ L x) =
    (L.pOpcycles 0).hom ((L.iCycles 0).hom (cycle₀ L x)) at h
  have hi : (L.iCycles 0).hom (cycle₀ L x) = x :=
    ShortComplex.i_cyclesMk (L.sc 0) x (degree_zero_closed L x)
  rw [hi] at h
  exact h

private lemma class₀_map {L D : CC} (f : L ⟶ D) (x : L.X 0) :
    (HomologicalComplex.homologyMap f 0).hom (class₀ L x) = class₀ D ((f.f 0).hom x) := by
  apply (ModuleCat.mono_iff_injective (D.homologyι 0)).mp inferInstance
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality f 0)
    (class₀ L x)
  have hp := ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap f 0) x
  change (HomologicalComplex.opcyclesMap f 0).hom ((L.pOpcycles 0).hom x) =
    (D.pOpcycles 0).hom ((f.f 0).hom x) at hp
  change (D.homologyι 0).hom ((HomologicalComplex.homologyMap f 0).hom (class₀ L x)) =
    (HomologicalComplex.opcyclesMap f 0).hom ((L.homologyι 0).hom (class₀ L x)) at h
  rw [class₀_inclusion, hp] at h
  exact h.trans (class₀_inclusion D ((f.f 0).hom x)).symm

private lemma boundary_class₀ (L : CC) (x : L.X 1) :
    class₀ L ((L.d 1 0).hom x) = 0 := by
  apply (ModuleCat.mono_iff_injective (L.homologyι 0)).mp inferInstance
  rw [class₀_inclusion, map_zero]
  exact ConcreteCategory.congr_hom (L.d_pOpcycles 1 0) x

private abbrev residueTwo : N →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
private abbrev q : K.X 0 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom residueTwo.toAddMonoidHom.toIntLinearMap

private lemma q_differential : K.d 1 0 ≫ q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change N at x
  rw [d₁₀]
  change residueTwo ((2 : ℤ) • x) = 0
  rw [map_zsmul, zsmul_eq_mul]
  change (2 : ZMod 2) * residueTwo x = 0
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

private abbrev quotientDetector : K.opcycles 0 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  K.descOpcycles q 1 (c.prev_eq' (ComplexShape.down_mk 1 0 rfl)) q_differential
private abbrev h₀Detector : K.homology 0 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  K.homologyι 0 ≫ quotientDetector

private lemma h₀_value (x : N) : h₀Detector.hom (class₀ K x) = residueTwo x := by
  let x₀ : K.X 0 := x
  have h := ConcreteCategory.congr_hom (K.p_descOpcycles q 1
    (c.prev_eq' (ComplexShape.down_mk 1 0 rfl)) q_differential) x₀
  change quotientDetector.hom ((K.pOpcycles 0).hom x₀) = residueTwo x at h
  exact (congrArg quotientDetector.hom (class₀_inclusion K x₀)).trans h

private lemma three_closed : ((K.sc 1).g).hom (3 : N) = 0 := by
  change (K.d 1 (c.next 1)).hom (3 : N) = 0
  rw [c.next_eq' (ComplexShape.down_mk 1 0 rfl)]
  exact d_three

private def cycle₁ : K.cycles 1 := (K.sc 1).cyclesMk (3 : N) three_closed
private def class₁ : K.homology 1 := (K.homologyπ 1).hom cycle₁
private abbrev eπ₁ := K.isoHomologyπ 2 1
  (c.prev_eq' (ComplexShape.down_mk 2 1 rfl)) d₂₁
private abbrev h₁Detector : K.homology 1 ⟶ W := eπ₁.inv ≫ K.iCycles 1

private lemma h₁_value : h₁Detector.hom class₁ = (3 : N) := by
  have h := ConcreteCategory.congr_hom eπ₁.hom_inv_id cycle₁
  change eπ₁.inv.hom class₁ = cycle₁ at h
  exact (congrArg (K.iCycles 1).hom h).trans (ShortComplex.i_cyclesMk (K.sc 1) _ _)

private lemma class₀_zero (L : CC) : class₀ L 0 = 0 := by
  apply (ModuleCat.mono_iff_injective (L.homologyι 0)).mp inferInstance
  simp only [class₀_inclusion, map_zero]

private lemma class₀_add (L : CC) (x y : L.X 0) :
    class₀ L (x + y) = class₀ L x + class₀ L y := by
  apply (ModuleCat.mono_iff_injective (L.homologyι 0)).mp inferInstance
  simp only [class₀_inclusion, map_add]

private def primitivePoint₀ (x : N) : P.X 0 := (primitiveLift.f 0).hom x
private def primitivePoint₁ : P.X 1 := (primitiveLift.f 1).hom (3 : N)

private lemma primitive_point₁_closed : ((P.sc 1).g).hom primitivePoint₁ = 0 := by
  have h := ConcreteCategory.congr_hom (primitiveLift.comm 1 0) (3 : N)
  change (P.d 1 0).hom primitivePoint₁ =
    (primitiveLift.f 0).hom ((K.d 1 0).hom (3 : N)) at h
  rw [d_three, map_zero] at h
  change (P.d 1 (c.next 1)).hom primitivePoint₁ = 0
  rw [c.next_eq' (ComplexShape.down_mk 1 0 rfl)]
  exact h

private def primitiveCycle₁ : P.cycles 1 :=
  (P.sc 1).cyclesMk primitivePoint₁ primitive_point₁_closed
private def primitiveClass₁ : P.homology 1 := (P.homologyπ 1).hom primitiveCycle₁
private def primitiveClass₀ : P.homology 0 := class₀ P (primitivePoint₀ 1)

private lemma projection_point₀ (x : N) :
    (primitiveProjection.f 0).hom (primitivePoint₀ x) = x := by
  have h := congrArg (fun f : K ⟶ K => f.f 0) lift_projection
  exact ConcreteCategory.congr_hom h x

private lemma projection_point₁ :
    (primitiveProjection.f 1).hom primitivePoint₁ = (3 : N) := by
  have h := congrArg (fun f : K ⟶ K => f.f 1) lift_projection
  exact ConcreteCategory.congr_hom h (3 : N)

private lemma read₁_map (L : CC) (f : L ⟶ K) :
    L.homologyπ 1 ≫ HomologicalComplex.homologyMap f 1 ≫ h₁Detector =
      L.iCycles 1 ≫ f.f 1 := by
  have hp : K.homologyπ 1 ≫ h₁Detector = K.iCycles 1 := by
    have hπ : K.homologyπ 1 ≫ eπ₁.inv = 𝟙 (K.cycles 1) := eπ₁.hom_inv_id
    change K.homologyπ 1 ≫ (eπ₁.inv ≫ K.iCycles 1) = _
    rw [← Category.assoc, hπ, Category.id_comp]
  rw [HomologicalComplex.homologyπ_naturality_assoc, hp]
  exact HomologicalComplex.cyclesMap_i f 1

private lemma primitive_h₁_value :
    h₁Detector.hom ((HomologicalComplex.homologyMap primitiveProjection 1).hom
      primitiveClass₁) = (3 : N) := by
  have h := ConcreteCategory.congr_hom (read₁_map P primitiveProjection) primitiveCycle₁
  have hi : (P.iCycles 1).hom primitiveCycle₁ = primitivePoint₁ :=
    ShortComplex.i_cyclesMk (P.sc 1) _ _
  change h₁Detector.hom ((HomologicalComplex.homologyMap primitiveProjection 1).hom
    primitiveClass₁) = (primitiveProjection.f 1).hom ((P.iCycles 1).hom primitiveCycle₁) at h
  rw [hi, projection_point₁] at h
  exact h

private lemma primitive_h₀_value :
    h₀Detector.hom ((HomologicalComplex.homologyMap primitiveProjection 0).hom
      primitiveClass₀) = (1 : ZMod 2) := by
  rw [primitiveClass₀, class₀_map, projection_point₀, h₀_value]
  exact map_one residueTwo

private lemma primitive_boundary_zero : class₀ P (primitivePoint₀ 2) = 0 := by
  have h := ConcreteCategory.congr_hom (primitiveLift.comm 1 0) (1 : N)
  change (P.d 1 0).hom ((primitiveLift.f 1).hom (1 : N)) =
    primitivePoint₀ ((K.d 1 0).hom (1 : N)) at h
  rw [d_one] at h
  exact (congrArg (class₀ P) h).symm.trans
    (boundary_class₀ P ((primitiveLift.f 1).hom (1 : N)))

private lemma primitive_class_three : class₀ P (primitivePoint₀ 3) = primitiveClass₀ := by
  have h : primitivePoint₀ 3 = primitivePoint₀ 1 + primitivePoint₀ 2 := by
    change (primitiveLift.f 0).hom (3 : N) =
      (primitiveLift.f 0).hom (1 : N) + (primitiveLift.f 0).hom (2 : N)
    have hx : (3 : N) = (1 : N) + 2 := by norm_num
    exact (congrArg (primitiveLift.f 0).hom hx).trans
      ((primitiveLift.f 0).hom.map_add (1 : N) (2 : N))
  rw [h, class₀_add, primitive_boundary_zero, add_zero]
  rfl

private lemma map_point (n : ℤ) (i : ℕ) (x : K.X i) :
    ((primitiveMap n).f i).hom ((primitiveLift.f i).hom x) =
      (primitiveLift.f i).hom (((coefficient n).f i).hom x) := by
  have h := congrArg (fun f : K ⟶ P => f.f i) (primitive_map_lift n)
  exact ConcreteCategory.congr_hom h x

private lemma homology_map_zero (L : CC) (f : L ⟶ L) (i : ℕ) (z : L.cycles i)
    (hz : (f.f i).hom ((L.iCycles i).hom z) = 0) :
    (HomologicalComplex.homologyMap f i).hom ((L.homologyπ i).hom z) = 0 := by
  have hcy : (HomologicalComplex.cyclesMap f i).hom z = 0 := by
    apply (ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f i) z
    change (L.iCycles i).hom ((HomologicalComplex.cyclesMap f i).hom z) =
      (f.f i).hom ((L.iCycles i).hom z) at h
    exact h.trans (hz.trans (L.iCycles i).hom.map_zero.symm)
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f i) z
  change (HomologicalComplex.homologyMap f i).hom ((L.homologyπ i).hom z) =
    (L.homologyπ i).hom ((HomologicalComplex.cyclesMap f i).hom z) at h
  simpa only [hcy, map_zero] using h

private lemma map_primitivePoint₀ (n : ℤ) (x : N) :
    ((primitiveMap n).f 0).hom (primitivePoint₀ x) = primitivePoint₀ (n • x) := by
  let x₀ : K.X 0 := x
  have hx : ((coefficient n).f 0).hom x₀ = (n • x : N) := coefficient_zero n x
  exact (map_point n 0 x₀).trans (congrArg (primitiveLift.f 0).hom hx)

private lemma primitive_two_h₁ :
    (HomologicalComplex.homologyMap (primitiveMap 2) 1).hom primitiveClass₁ = 0 := by
  apply homology_map_zero P (primitiveMap 2) 1 primitiveCycle₁
  have hi : (P.iCycles 1).hom primitiveCycle₁ = primitivePoint₁ :=
    ShortComplex.i_cyclesMk (P.sc 1) _ _
  rw [hi]
  let x : K.X 1 := (3 : N)
  change ((primitiveMap 2).f 1).hom ((primitiveLift.f 1).hom x) = 0
  have hz : (2 : ℤ) • (3 : N) = 0 := by decide
  have hx : ((coefficient 2).f 1).hom x = 0 := (coefficient_one 2 (3 : N)).trans hz
  exact (map_point 2 1 x).trans
    ((congrArg (primitiveLift.f 1).hom hx).trans (primitiveLift.f 1).hom.map_zero)

private lemma primitive_two_h₀ :
    (HomologicalComplex.homologyMap (primitiveMap 2) 0).hom primitiveClass₀ = 0 := by
  rw [primitiveClass₀, class₀_map]
  have hz : (2 : ℤ) • (1 : N) = 2 := by norm_num
  rw [map_primitivePoint₀, hz]
  exact primitive_boundary_zero

private lemma primitive_three_h₀ :
    (HomologicalComplex.homologyMap (primitiveMap 3) 0).hom primitiveClass₀ =
      primitiveClass₀ := by
  rw [primitiveClass₀, class₀_map]
  have hz : (3 : ℤ) • (1 : N) = 3 := by norm_num
  rw [map_primitivePoint₀, hz]
  exact primitive_class_three

private abbrev reducedEquation := ComonObj.Reduction.comul A η
private abbrev RP := kernel reducedEquation
private abbrev primitiveComparison : P ≅ RP := ComonObj.Reduction.primitiveIso A η
private abbrev reducedCarrier : ComonObj.Reduction.reduced A ≅ K :=
  ComonObj.Reconstruction.reducedCarrierIso B
private abbrev reducedProjection : RP ⟶ K := kernel.ι reducedEquation ≫ reducedCarrier.hom

private lemma comparison_projection :
    primitiveComparison.hom ≫ reducedProjection = primitiveProjection := by
  have hc : pι ≫ ε[A] = 0 := ComonObj.Reduction.primitiveKernel_counit A η
  have hi : pι ≫ ComonObj.Reduction.projection A η ≫ ComonObj.Reduction.inclusion A = pι := by
    rw [ComonObj.Reduction.projection_inclusion, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hc, zero_comp, sub_zero]
  calc
    _ = ComonObj.Reduction.primitiveToReduced A η ≫ kernel.ι reducedEquation ≫
        reducedCarrier.hom := rfl
    _ = (pι ≫ ComonObj.Reduction.projection A η) ≫ reducedCarrier.hom := by
      rw [← Category.assoc, ComonObj.Reduction.primitiveToReduced_ι]
    _ = pι ≫ ComonObj.Reduction.projection A η ≫ ComonObj.Reduction.inclusion A ≫ π := by
      rw [ComonObj.Reconstruction.reducedCarrierIso_hom]
      simp only [Category.assoc]
    _ = pι ≫ π := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ π) hi

private def comparedClass₁ : RP.homology 1 :=
  (HomologicalComplex.homologyMap primitiveComparison.hom 1).hom primitiveClass₁
private def comparedClass₀ : RP.homology 0 :=
  (HomologicalComplex.homologyMap primitiveComparison.hom 0).hom primitiveClass₀

private lemma compared_h₁_value :
    h₁Detector.hom ((HomologicalComplex.homologyMap reducedProjection 1).hom comparedClass₁) =
      (3 : N) := by
  have h := congrArg (fun f : P ⟶ K => HomologicalComplex.homologyMap f 1) comparison_projection
  rw [HomologicalComplex.homologyMap_comp] at h
  have hv := ConcreteCategory.congr_hom h primitiveClass₁
  exact (congrArg h₁Detector.hom hv).trans primitive_h₁_value

private lemma compared_h₀_value :
    h₀Detector.hom ((HomologicalComplex.homologyMap reducedProjection 0).hom comparedClass₀) =
      (1 : ZMod 2) := by
  have h := congrArg (fun f : P ⟶ K => HomologicalComplex.homologyMap f 0) comparison_projection
  rw [HomologicalComplex.homologyMap_comp] at h
  have hv := ConcreteCategory.congr_hom h primitiveClass₀
  exact (congrArg h₀Detector.hom hv).trans primitive_h₀_value

private abbrev reducedMap (n : ℤ) : RP ⟶ RP :=
  ComonObj.Reduction.reducedPrimitivesMap A η η (reconstructedMap n)
    (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))

private lemma comparison_map (n : ℤ) (i : ℕ) :
    HomologicalComplex.homologyMap (primitiveMap n) i ≫
        HomologicalComplex.homologyMap primitiveComparison.hom i =
      HomologicalComplex.homologyMap primitiveComparison.hom i ≫
        HomologicalComplex.homologyMap (reducedMap n) i := by
  have h : primitiveMap n ≫ primitiveComparison.hom =
      primitiveComparison.hom ≫ reducedMap n :=
    ComonObj.Reduction.primitiveIso_naturality A η η (reconstructedMap n)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))
  calc
    _ = HomologicalComplex.homologyMap (primitiveMap n ≫ primitiveComparison.hom) i :=
      (HomologicalComplex.homologyMap_comp (φ := primitiveMap n)
        (ψ := primitiveComparison.hom) (i := i)).symm
    _ = HomologicalComplex.homologyMap (primitiveComparison.hom ≫ reducedMap n) i :=
      congrArg (fun f : P ⟶ RP => HomologicalComplex.homologyMap f i) h
    _ = _ := HomologicalComplex.homologyMap_comp (φ := primitiveComparison.hom)
      (ψ := reducedMap n) (i := i)

private def unitPoint : A.X 0 := (η.f 0).hom (1 : ℤ)
private lemma unit_value : («ε».f 0).hom unitPoint = (1 : ℤ) := by
  have h := congrArg (fun f : U ⟶ U => f.f 0) (ComonObj.Reconstruction.coaug_counit B)
  exact ConcreteCategory.congr_hom h (1 : ℤ)

private lemma unit_d_zero : U.d 1 0 = 0 := by
  change ((HomologicalComplex.single MC c 0).obj (𝟙_ MC)).d 1 0 = 0
  exact HomologicalComplex.single_obj_d c 0 (𝟙_ MC) 1 0

private abbrev unitπ := U.isoHomologyπ 1 0
  (c.prev_eq' (ComplexShape.down_mk 1 0 rfl)) unit_d_zero
private abbrev unitDetector : U.homology 0 ⟶ ModuleCat.of ℤ ℤ :=
  unitπ.inv ≫ U.iCycles 0

private lemma unit_h₀_value :
    unitDetector.hom ((HomologicalComplex.homologyMap «ε» 0).hom (class₀ A unitPoint)) = 1 := by
  rw [class₀_map, unit_value]
  have h := ConcreteCategory.congr_hom unitπ.hom_inv_id (cycle₀ U (1 : ℤ))
  change unitπ.inv.hom (class₀ U (1 : ℤ)) = cycle₀ U (1 : ℤ) at h
  exact (congrArg (U.iCycles 0).hom h).trans
    (ShortComplex.i_cyclesMk (U.sc 0) _ _)

private lemma unit_map_value (n : ℤ) :
    («ε».f 0).hom (((reconstructedMap n).f 0).hom unitPoint) = (1 : ℤ) := by
  have h := congrArg (fun f : U ⟶ A => f.f 0)
    (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change ((reconstructedMap n).f 0).hom unitPoint = unitPoint at hv
  exact (congrArg («ε».f 0).hom hv).trans unit_value

example : (K.d 1 0).hom (1 : N) = (2 : N) ∧ (2 : N) ≠ 0 := ⟨d_one, by decide⟩

example : class₁ ≠ 0 := by
  intro h
  have hv := h₁_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : N) ≠ (3 : N)) hv

example : h₀Detector.hom (class₀ K (1 : N)) = (1 : ZMod 2) := by
  rw [h₀_value]
  exact map_one residueTwo

example : class₀ K (2 : N) = 0 := by
  let x : K.X 1 := (1 : N)
  let y : K.X 0 := (2 : N)
  have h : (K.d 1 0).hom x = y := d_one
  change class₀ K y = 0
  exact (congrArg (class₀ K) h).symm.trans (boundary_class₀ K x)

example : primitivePoint₀ 2 ≠ 0 ∧ class₀ P (primitivePoint₀ 2) = 0 := by
  refine ⟨?_, primitive_boundary_zero⟩
  intro h
  have hv := projection_point₀ (2 : N)
  rw [h, map_zero] at hv
  exact (by decide : (0 : N) ≠ (2 : N)) hv

example : h₁Detector.hom
    ((HomologicalComplex.homologyMap reducedProjection 1).hom comparedClass₁) = (3 : N) :=
  compared_h₁_value

example : h₀Detector.hom
    ((HomologicalComplex.homologyMap reducedProjection 0).hom comparedClass₀) = (1 : ZMod 2) :=
  compared_h₀_value

example : comparedClass₀ ≠ 0 := by
  intro h
  have hv := compared_h₀_value
  rw [h, map_zero, map_zero] at hv
  exact zero_ne_one hv

example : (HomologicalComplex.homologyMap (primitiveMap 2) 1).hom primitiveClass₁ = 0 :=
  primitive_two_h₁

example : (HomologicalComplex.homologyMap (primitiveMap 2) 0).hom primitiveClass₀ = 0 :=
  primitive_two_h₀

example : (HomologicalComplex.homologyMap (primitiveMap 3) 0).hom primitiveClass₀ =
    primitiveClass₀ :=
  primitive_three_h₀

example : (HomologicalComplex.homologyMap (reducedMap 2) 1).hom comparedClass₁ = 0 := by
  have h := ConcreteCategory.congr_hom (comparison_map 2 1) primitiveClass₁
  change (HomologicalComplex.homologyMap primitiveComparison.hom 1).hom
      ((HomologicalComplex.homologyMap (primitiveMap 2) 1).hom primitiveClass₁) =
    (HomologicalComplex.homologyMap (reducedMap 2) 1).hom comparedClass₁ at h
  simpa only [primitive_two_h₁, map_zero] using h.symm

example : (HomologicalComplex.homologyMap (reducedMap 3) 0).hom comparedClass₀ =
    comparedClass₀ := by
  have h := ConcreteCategory.congr_hom (comparison_map 3 0) primitiveClass₀
  change (HomologicalComplex.homologyMap primitiveComparison.hom 0).hom
      ((HomologicalComplex.homologyMap (primitiveMap 3) 0).hom primitiveClass₀) =
    (HomologicalComplex.homologyMap (reducedMap 3) 0).hom comparedClass₀ at h
  have h₀ : (HomologicalComplex.homologyMap primitiveComparison.hom 0).hom
      ((HomologicalComplex.homologyMap (primitiveMap 3) 0).hom primitiveClass₀) =
        comparedClass₀ :=
    congrArg (HomologicalComplex.homologyMap primitiveComparison.hom 0).hom primitive_three_h₀
  exact h.symm.trans h₀

example : unitDetector.hom
    ((HomologicalComplex.homologyMap «ε» 0).hom (class₀ A unitPoint)) = (1 : ℤ) := unit_h₀_value

example : («ε».f 0).hom (((reconstructedMap 2).f 0).hom unitPoint) = (1 : ℤ) := unit_map_value 2

example : («ε».f 0).hom (((reconstructedMap 3).f 0).hom unitPoint) = (1 : ℤ) := unit_map_value 3

end MathlibExtTest.ReducedPrimitiveDifferential
