/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.PowerQuotientTower
public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosElementCoordinates
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Nonconstant integral torsion tower and the original Roos reader

The original tower is Z/2^(n+1), with native reduction transitions. Its full
product unit is nonzero, and the negative-index integer series is an explicit
primitive for the original identity-minus-shift map. The original unit class
in the Roos cokernel is consequently zero. Scalar two is noninvertible on the
original first module and nonidentity on the original full product, although
its Roos cokernel map is an Iso. The first module is not flat over Z, and the
first reduction has no integral linear section.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.PowerQuotient

namespace MathlibExtTest.SequentialRoosPowerTwo

abbrev A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ := tower 2
local notation "P" => sequentialProduct A
local notation "π" m => Pi.π (fun k : ℕ => A.obj (op k)) m

/-- This class is in the actual chosen categorical product, before taking any quotient. -/
def unit : P :=
  (ModuleCat.piIsoPi (fun m : ℕ => A.obj (op m))).inv.hom (fun m => (1 : ZMod (2 ^ (m + 1))))

/-- The actual full-product primitive uses the same original integer class at every level. -/
def primitive : P :=
  (ModuleCat.piIsoPi (fun m : ℕ => A.obj (op m))).inv.hom
    (fun m => (-(m : ℤ) : ZMod (2 ^ (m + 1))))

theorem unit_coordinate (m : ℕ) : (π m).hom unit = (1 : ZMod (2 ^ (m + 1))) :=
  moduleRoos_product_inverse_coordinate A (fun m => (1 : ZMod (2 ^ (m + 1)))) m

theorem primitive_coordinate (m : ℕ) :
    (π m).hom primitive = (-(m : ℤ) : ZMod (2 ^ (m + 1))) :=
  moduleRoos_product_inverse_coordinate A
    (fun k => (-(k : ℤ) : ZMod (2 ^ (k + 1)))) m

/-- The original transition, not a supplied decoder, reads the next negative integer class. -/
theorem primitive_transition (m : ℕ) :
    (A.map (homOfLE (Nat.le_succ m)).op).hom ((π (m + 1)).hom primitive) =
      (-((m + 1 : ℕ) : ℤ) : ZMod (2 ^ (m + 1))) := by
  rw [primitive_coordinate]
  change (reduction 2 m (m + 1) (Nat.le_succ m)).hom
      (-((m + 1 : ℕ) : ℤ) : ZMod (2 ^ (m + 2))) = _
  simpa only [Int.cast_neg] using
    reduction_intCast 2 m (m + 1) (Nat.le_succ m) (-((m + 1 : ℕ) : ℤ))

/-- Native original difference coordinates determine the positive unit reader. -/
theorem difference_primitive : (sequentialDifference A).hom primitive = unit := by
  apply moduleRoos_eq_of_coordinates A
  intro m
  rw [moduleRoos_difference_coordinate, primitive_coordinate, primitive_transition,
    unit_coordinate]
  have h : -(m : ℤ) - (-((m + 1 : ℕ) : ℤ)) = 1 := by omega
  simpa only [Int.cast_sub, Int.cast_neg, Int.cast_one] using
    congrArg (fun z : ℤ => (z : ZMod (2 ^ (m + 1)))) h

/-- The original full-product unit is nonzero at its actual first coordinate. -/
theorem unit_nonzero : unit ≠ 0 := by
  intro h
  have h₀ := congrArg (fun x : P => (π 0).hom x) h
  simp only [unit_coordinate, map_zero] at h₀ <;> norm_num at h₀

/-- The same categorical difference is nonzero, as witnessed before quotienting. -/
theorem difference_nonzero : sequentialDifference A ≠ 0 := by
  intro h
  apply unit_nonzero
  have h₀ := congrArg (fun f : P ⟶ P => f.hom primitive) h
  simpa only [difference_primitive, ModuleCat.hom_zero, LinearMap.zero_apply] using h₀

/-- The original unit maps to zero through the original cokernel projection. -/
theorem unit_original_limOneπ_zero : (sequentialLimOneπ A).hom unit = 0 := by
  have h := congrArg
    (fun f : P ⟶ sequentialLimOne A => f.hom primitive)
    (sequentialDifference_comp_limOneπ A)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply, difference_primitive] using h

/-- The original scalar-two product action is defined before the Roos quotient. -/
def twiceUnit : P := (sequentialProductMap (scalar 2 2)).hom unit

theorem twiceUnit_coordinate (m : ℕ) :
    (π m).hom twiceUnit = (2 : ℤ) • (1 : ZMod (2 ^ (m + 1))) := by
  change (π m).hom ((sequentialProductMap (scalar 2 2)).hom unit) = _
  rw [moduleRoos_productMap_coordinate, unit_coordinate, scalar_apply]

theorem twiceUnit_zero_coordinate : (π 0).hom twiceUnit = (0 : ZMod 2) := by
  rw [twiceUnit_coordinate] <;> decide

theorem twiceUnit_one_coordinate : (π 1).hom twiceUnit = (2 : ZMod 4) := by
  rw [twiceUnit_coordinate] <;> decide

/-- Its actual second coordinate proves that scalar two does not kill the full product unit. -/
theorem twiceUnit_nonzero : twiceUnit ≠ 0 := by
  intro h
  have h₁ := congrArg (fun x : P => (π 1).hom x) h
  rw [twiceUnit_coordinate, map_zero] at h₁
  change (2 : ℤ) • (1 : ZMod 4) = 0 at h₁
  exact (by decide : (2 : ℤ) • (1 : ZMod 4) ≠ 0) h₁

/-- The original scalar-two full-product map is nonzero. -/
theorem scalar_two_product_nonzero : sequentialProductMap (scalar 2 2) ≠ 0 := by
  intro h
  apply twiceUnit_nonzero
  have h₀ := congrArg (fun f : P ⟶ P => f.hom unit) h
  simpa only [twiceUnit, ModuleCat.hom_zero, LinearMap.zero_apply] using h₀

/-- It also differs from the original identity, as read at the original first coordinate. -/
theorem scalar_two_product_ne_id : sequentialProductMap (scalar 2 2) ≠ 𝟙 P := by
  intro h
  have h₀ := congrArg (fun f : P ⟶ P => (π 0).hom (f.hom unit)) h
  change (π 0).hom twiceUnit = (π 0).hom unit at h₀
  simp only [twiceUnit_zero_coordinate, unit_coordinate] at h₀ <;> norm_num at h₀

/-- The scalar coefficient itself is not the identity natural transformation. -/
theorem scalar_two_ne_id : scalar 2 2 ≠ 𝟙 A := by
  intro h
  have h₀ := congrArg (fun f : A ⟶ A => (f.app (op 0)).hom (1 : ZMod 2)) h
  change (2 : ℤ) • (1 : ZMod 2) = (1 : ZMod 2) at h₀
  exact (by decide : (2 : ℤ) • (1 : ZMod 2) ≠ (1 : ZMod 2)) h₀

/-- Scalar two fails injectivity on the actual original first module. -/
theorem scalar_two_first_not_isIso : ¬ IsIso ((scalar 2 2).app (op 0)) := by
  intro h
  letI originalInstance := h
  have hi := (ModuleCat.mono_iff_injective ((scalar 2 2).app (op 0))).mp inferInstance
  have h₀ : ((scalar 2 2).app (op 0)).hom (1 : ZMod 2) =
      ((scalar 2 2).app (op 0)).hom (0 : ZMod 2) := by
    change (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2)
    decide
  have h₁ : (1 : ZMod 2) = 0 := hi h₀
  norm_num at h₁

/-- Its original Roos cokernel map is nevertheless invertible, by actual transition epis. -/
theorem scalar_two_limOne_isIso : IsIso (sequentialLimOneMap (scalar 2 2)) :=
  scalar_limOneMap_isIso 2 2

/-- The actual existing cokernel is zero; no canonical right-derived identification is used. -/
theorem original_limOne_isZero : IsZero (sequentialLimOne A) := tower_limOne_isZero 2

/-- The first genuine reduction is epi. -/
theorem first_reduction_epi : Epi (reduction 2 0 1 (Nat.zero_le 1)) := inferInstance

/-- That actual reduction has no integral linear section. -/
theorem first_reduction_no_linear_section :
    ¬ ∃ s : moduleObj 2 0 ⟶ moduleObj 2 1,
      s ≫ reduction 2 0 1 (Nat.zero_le 1) = 𝟙 (moduleObj 2 0) := by
  rintro ⟨s, hs⟩
  let x : ZMod 4 := s.hom (1 : ZMod 2)
  have hx : (2 : ℤ) • x = 0 := by
    change (2 : ℤ) • s.hom (1 : ZMod 2) = 0
    have hz : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    simpa only [s.hom.map_smul, map_zero] using congrArg s.hom hz
  have hr : (reduction 2 0 1 (Nat.zero_le 1)).hom x = (1 : ZMod 2) := by
    have h := congrArg (fun f : moduleObj 2 0 ⟶ moduleObj 2 0 => f.hom (1 : ZMod 2)) hs
    simpa only [x, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h
  have impossible : ∀ y : ZMod 4, (2 : ℤ) • y = 0 →
      (reduction 2 0 1 (Nat.zero_le 1)).hom y ≠ (1 : ZMod 2) := by
    intro y hy
    fin_cases y
    · simpa only [map_zero] using (by decide : (0 : ZMod 2) ≠ 1)
    · exact False.elim ((by decide : (2 : ℤ) • (1 : ZMod 4) ≠ 0) hy)
    · rw [show (reduction 2 0 1 (Nat.zero_le 1)).hom (2 : ZMod 4) = (2 : ZMod 2) from
        reduction_intCast 2 0 1 (Nat.zero_le 1) (2 : ℤ)]
      exact (by decide : (2 : ZMod 2) ≠ 1)
    · exact False.elim ((by decide : (2 : ℤ) • (3 : ZMod 4) ≠ 0) hy)
  exact impossible x hx hr

/-- The original finite module is nonflat as an integral module. -/
theorem first_module_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI originalInstance := h
  have h₂ : IsRegular (2 : ℤ) :=
    { left := by
        intro a b hab
        change (2 : ℤ) * a = 2 * b at hab
        omega
      right := by
        intro a b hab
        change a * (2 : ℤ) = b * 2 at hab
        omega }
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 2) h₂
  change Function.Injective (fun x : ZMod 2 => (2 : ℤ) • x) at hi
  have h₁ : (1 : ZMod 2) = 0 := hi
    (by decide : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2))
  norm_num at h₁

end MathlibExtTest.SequentialRoosPowerTwo

namespace MathlibExtTest.SequentialRoosPowerTwo.BadHead

/-!
The same nonconstant module family may have a genuinely nonepic first transition.
Native ofOpSequence assembles that original tower. The eventual-epi theorem still
applies, and a second explicit whole-product series verifies its unit reader.
-/

def step : ∀ n : ℕ, moduleObj 2 (n + 1) ⟶ moduleObj 2 n
  | 0 => 0
  | n + 1 => reduction 2 (n + 1) (n + 2) (Nat.le_succ (n + 1))

def badHead : ℕᵒᵖ ⥤ ModuleCat ℤ := Functor.ofOpSequence step

abbrev B : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ := badHead
local notation "P" => sequentialProduct B
local notation "π" m => Pi.π (fun k : ℕ => B.obj (op k)) m

theorem badHead_map_succ (n : ℕ) :
    B.map (homOfLE (Nat.le_succ n)).op = step n := by
  simpa only [B, badHead] using Functor.ofOpSequence_map_homOfLE_succ step n

/-- The actual initial transition is zero onto a nonzero original module. -/
theorem first_transition_not_epi : ¬ Epi (B.map (homOfLE (Nat.le_succ 0)).op) := by
  intro h
  rw [badHead_map_succ] at h
  have hs := (ModuleCat.epi_iff_surjective _).mp h
  obtain ⟨x, hx⟩ := hs (1 : ZMod 2)
  change (0 : ZMod 2) = 1 at hx
  norm_num at hx

/-- Every original transition after that head is genuinely epic. -/
theorem later_transition_epi (n : ℕ) (hn : 1 ≤ n) :
    Epi (B.map (homOfLE (Nat.le_succ n)).op) := by
  cases n with
  | zero => omega
  | succ k =>
      rw [badHead_map_succ]
      change Epi (reduction 2 (k + 1) (k + 2) (Nat.le_succ (k + 1)))
      infer_instance

/-- The original difference is epi despite the bad original first transition. -/
theorem original_difference_epi : Epi (sequentialDifference B) :=
  moduleRoos_difference_epi_eventually B 1 later_transition_epi

/-- The actual original Roos cokernel vanishes from the earned eventual-epi condition. -/
theorem original_limOne_isZero : IsZero (sequentialLimOne B) :=
  moduleRoos_limOne_isZero_eventually B 1 later_transition_epi

def unit : P :=
  (ModuleCat.piIsoPi (fun n : ℕ => B.obj (op n))).inv.hom
    (fun m => (1 : ZMod (2 ^ (m + 1))))

def series : ∀ n : ℕ, B.obj (op n)
  | 0 => (1 : ZMod 2)
  | n + 1 => (-(n : ℤ) : ZMod (2 ^ (n + 2)))

def primitive : P := (ModuleCat.piIsoPi (fun n : ℕ => B.obj (op n))).inv.hom series

theorem unit_coordinate (n : ℕ) : (π n).hom unit = (1 : ZMod (2 ^ (n + 1))) :=
  moduleRoos_product_inverse_coordinate B (fun m => (1 : ZMod (2 ^ (m + 1)))) n

theorem primitive_coordinate (n : ℕ) : (π n).hom primitive = series n :=
  moduleRoos_product_inverse_coordinate B series n

/-- Its actual original difference still has the positive unit reader at EVERY degree. -/
theorem difference_primitive : (sequentialDifference B).hom primitive = unit := by
  apply moduleRoos_eq_of_coordinates B
  intro n
  rw [moduleRoos_difference_coordinate, primitive_coordinate, primitive_coordinate,
    unit_coordinate, badHead_map_succ]
  cases n with
  | zero => norm_num [series, step]
  | succ k =>
      change (-(k : ℤ) : ZMod (2 ^ (k + 2))) -
          (reduction 2 (k + 1) (k + 2) (Nat.le_succ (k + 1))).hom
            (-((k + 1 : ℕ) : ℤ) : ZMod (2 ^ (k + 3))) = 1
      rw [reduction_intCast]
      have h : -(k : ℤ) - (-((k + 1 : ℕ) : ℤ)) = 1 := by omega
      simpa only [Int.cast_sub, Int.cast_neg, Int.cast_one] using
        congrArg (fun z : ℤ => (z : ZMod (2 ^ (k + 2)))) h

/-- The bad-head original product unit is still nonzero before quotienting. -/
theorem unit_nonzero : unit ≠ 0 := by
  intro h
  have h₀ := congrArg (fun x : P => (π 0).hom x) h
  simp only [unit_coordinate, map_zero] at h₀ <;> norm_num at h₀

/-- The explicit primitive uses the same original cokernel projection. -/
theorem unit_original_limOneπ_zero : (sequentialLimOneπ B).hom unit = 0 := by
  have h := congrArg (fun f : P ⟶ sequentialLimOne B => f.hom primitive)
    (sequentialDifference_comp_limOneπ B)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply, difference_primitive] using h

/-- Scalar two is an actual coefficient transformation; its cokernel Iso uses cutoff one. -/
theorem scalar_two_limOne_isIso :
    IsIso (sequentialLimOneMap ((2 : ℤ) • 𝟙 B)) :=
  moduleRoos_map_isIso ((2 : ℤ) • 𝟙 B) 1 1 later_transition_epi later_transition_epi

end MathlibExtTest.SequentialRoosPowerTwo.BadHead

namespace MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients

/-!
The nonflat coefficient ring ZMod2 gives a genuine right-exact native scalar
extension. Its actual cokernel comparison is invertible for the original power
tower and for its bad-head variant, without a product-preservation premise.
The tagged pure tensor of the original full-product unit retains the original
quotient and coefficient-comparison reader.
-/

open scoped TensorProduct ChangeOfRings

def scalarRingHom : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

def H : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2) := ModuleCat.extendScalars scalarRingHom

local instance tensor_additive : H.Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.ExtendScalars.hom_ext (f := scalarRingHom)
    intro m
    change ((ModuleCat.extendScalars scalarRingHom).map (f + g)).hom
        ((1 : ZMod 2) ⊗ₜ[ℤ, scalarRingHom] m) =
      ((ModuleCat.extendScalars scalarRingHom).map f).hom
        ((1 : ZMod 2) ⊗ₜ[ℤ, scalarRingHom] m) +
      ((ModuleCat.extendScalars scalarRingHom).map g).hom
        ((1 : ZMod 2) ⊗ₜ[ℤ, scalarRingHom] m)
    simp only [ModuleCat.ExtendScalars.map_tmul, ModuleCat.hom_add,
      LinearMap.add_apply, TensorProduct.tmul_add] <;> rfl

local instance tensor_preservesColimits : PreservesColimits H :=
  (ModuleCat.extendRestrictScalarsAdj scalarRingHom).leftAdjoint_preservesColimits

abbrev A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ := tower 2
local notation "P" => sequentialProduct A

/-- This actual scalar-extension comparison uses right exactness and original transition epis. -/
theorem power_comparison_isIso : IsIso (SequentialRoos.cokernelComparison H A) :=
  moduleRoos_cokernelComparison_isIso H A 0 (fun m _ => tower_transition_epi 2 m)

/-- The same native coefficient functor also handles the genuine bad original first transition. -/
theorem badHead_comparison_isIso :
    IsIso (SequentialRoos.cokernelComparison H BadHead.badHead) :=
  moduleRoos_cokernelComparison_isIso H BadHead.badHead 1 BadHead.later_transition_epi

/-- The coefficient unit is formed in the image of the original chosen product. -/
def tensorUnit : H.obj P :=
  (1 : ZMod 2) ⊗ₜ[ℤ, scalarRingHom] MathlibExtTest.SequentialRoosPowerTwo.unit

/-- Native scalar extension preserves the actual zero original quotient reader. -/
theorem tensorUnit_original_π_zero : (H.map (sequentialLimOneπ A)).hom tensorUnit = 0 := by
  change (ModuleCat.extendScalars scalarRingHom).map (sequentialLimOneπ A)
    ((1 : ZMod 2) ⊗ₜ[ℤ, scalarRingHom] MathlibExtTest.SequentialRoosPowerTwo.unit) = 0
  rw [ModuleCat.ExtendScalars.map_tmul,
    MathlibExtTest.SequentialRoosPowerTwo.unit_original_limOneπ_zero, TensorProduct.tmul_zero] <;>
    rfl

/-- The actual product comparison sends that tensor into the chosen mapped tower product. -/
def mappedProductUnit : sequentialProduct (C := ModuleCat.{0} (ZMod 2)) (A ⋙ H) :=
  (SequentialRoos.productComparison H A).hom tensorUnit

/-- Its original mapped product coordinates are the native tensor classes 1⊗1. -/
theorem mappedProductUnit_coordinate (m : ℕ) :
    (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m).hom mappedProductUnit =
      (1 : ZMod 2) ⊗ₜ[ℤ, scalarRingHom] (1 : ZMod (2 ^ (m + 1))) := by
  have h := congrArg
    (fun f : H.obj P ⟶ (A ⋙ H).obj (op m) => f.hom tensorUnit)
    (SequentialRoos.productComparison_π H A m)
  change (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m).hom mappedProductUnit = _
  rw [show (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m).hom mappedProductUnit =
    (H.map (Pi.π (fun m : ℕ => A.obj (op m)) m)).hom tensorUnit from h]
  change (ModuleCat.extendScalars scalarRingHom).map
      (Pi.π (fun m : ℕ => A.obj (op m)) m)
      ((1 : ZMod 2) ⊗ₜ[ℤ, scalarRingHom] MathlibExtTest.SequentialRoosPowerTwo.unit) = _
  rw [ModuleCat.ExtendScalars.map_tmul, MathlibExtTest.SequentialRoosPowerTwo.unit_coordinate]

/-- The actual canonical comparison square proves the original mapped quotient class is zero. -/
theorem mappedProductUnit_original_π_zero :
    (sequentialLimOneπ (A ⋙ H)).hom mappedProductUnit = 0 := by
  have h := congrArg
    (fun f : H.obj P ⟶ sequentialLimOne (A ⋙ H) => f.hom tensorUnit)
    (SequentialRoos.cokernelComparison_π H A)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, mappedProductUnit,
    tensorUnit_original_π_zero, map_zero] using h.symm

end MathlibExtTest.SequentialRoosPowerTwo.TensorCoefficients
