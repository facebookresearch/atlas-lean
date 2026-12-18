/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFiniteBiproducts
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitDifference
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# A mod-four and integral finite sum separates Roos and limit coefficient maps

The constant mod-four sequence has a nonzero square-zero scalar-two
coefficient. Its original Roos cokernel is zero, so the induced cokernel map
is an isomorphism, while the actual chosen-limit coefficient is neither mono
nor epi. The original mod-four coefficient is an actual arrow retract of its
finite sum with the identity coefficient on a constant integral sequence.
The sum retains the same distinction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.RoosFiniteSumModFour

abbrev C := ModuleCat.{0} ℤ

abbrev modFour : C := ModuleCat.of ℤ (ZMod 4)

abbrev integral : C := ModuleCat.of ℤ ℤ

abbrev modFourTower : ℕᵒᵖ ⥤ C := (Functor.const ℕᵒᵖ).obj modFour

abbrev integralTower : ℕᵒᵖ ⥤ C := (Functor.const ℕᵒᵖ).obj integral

/-- The same original scalar-two module map acts at every depth. -/
def coefficient : modFourTower ⟶ modFourTower :=
  (Functor.const ℕᵒᵖ).map ((2 : ℕ) • (𝟙 modFour))

/-- Its square is zero on the original four-torsion module, before any quotient. -/
theorem coefficient_square_zero : coefficient ≫ coefficient = 0 := by
  have htwo : ((2 : ℕ) : ZMod 4) * ((2 : ℕ) : ZMod 4) = 0 := by decide
  have hs (y : ZMod 4) : (2 : ℕ) • ((2 : ℕ) • y) = 0 := by
    rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, htwo, zero_mul]
  ext n x
  change (2 : ℕ) • ((2 : ℕ) • (x : ZMod 4)) = 0
  exact hs x

/-- The original unit reaches two, which is nonzero modulo four. -/
theorem coefficient_component_nonzero : coefficient.app (op 0) ≠ 0 := by
  intro h
  have hx := congrArg (fun t : modFour ⟶ modFour => t.hom (1 : ZMod 4)) h
  change (2 : ℕ) • (1 : ZMod 4) = 0 at hx
  have hunit : (2 : ℕ) • (1 : ZMod 4) = (2 : ZMod 4) := by
    rw [nsmul_eq_mul, mul_one]
    decide
  exact (by decide : (2 : ZMod 4) ≠ 0) (hunit.symm.trans hx)

/-- The actual whole-sequence coefficient is nonzero. -/
theorem coefficient_nonzero : coefficient ≠ 0 := by
  intro h
  exact coefficient_component_nonzero (congrArg (fun t => t.app (op 0)) h)

/-- Nonzero square-zero multiplication cannot be a monomorphism. -/
theorem coefficient_not_mono : ¬ Mono coefficient := by
  intro h
  letI := h
  have hz : (0 : modFourTower ⟶ modFourTower) ≫ coefficient = coefficient ≫ coefficient := by
    rw [zero_comp, coefficient_square_zero]
  exact coefficient_nonzero ((cancel_mono coefficient).1 hz).symm

/-- Nonzero square-zero multiplication cannot be an epimorphism. -/
theorem coefficient_not_epi : ¬ Epi coefficient := by
  intro h
  letI := h
  have hz : coefficient ≫ (0 : modFourTower ⟶ modFourTower) = coefficient ≫ coefficient := by
    rw [comp_zero, coefficient_square_zero]
  exact coefficient_nonzero ((cancel_epi coefficient).1 hz).symm

/-- Identity successor transitions give the existing original difference section. -/
theorem modFour_limOne_zero : IsZero (sequentialLimOne modFourTower) :=
  isZero_sequentialLimOne_of_sections modFourTower (fun _ => 𝟙 modFour)
    (fun n => by
      change (𝟙 modFour) ≫ (𝟙 modFour) = 𝟙 modFour
      exact Category.id_comp _)

/-- The same existing construction applies to the original integral constant sequence. -/
theorem integral_limOne_zero : IsZero (sequentialLimOne integralTower) :=
  isZero_sequentialLimOne_of_sections integralTower (fun _ => 𝟙 integral)
    (fun n => by
      change (𝟙 integral) ≫ (𝟙 integral) = 𝟙 integral
      exact Category.id_comp _)

/-- The original cokernel map is invertible although its coefficient is not epi. -/
theorem coefficient_limOne_isIso : IsIso (sequentialLimOneMap coefficient) :=
  modFour_limOne_zero.isIso modFour_limOne_zero _

/-- The compatible constant cone maps the original mod-four object into the chosen limit. -/
def originalConstantLift : modFour ⟶ limit modFourTower :=
  limit.lift modFourTower (Cone.mk modFour (𝟙 modFourTower))

@[reassoc]
theorem originalConstantLift_π (n : ℕ) :
    originalConstantLift ≫ limit.π modFourTower (op n) = 𝟙 modFour :=
  limit.lift_π _ _

/-- The actual chosen-limit map remains nonzero, as read by the original unit cone. -/
theorem coefficient_limit_nonzero : limMap coefficient ≠ 0 := by
  intro h
  have hx := congrArg (fun t : limit modFourTower ⟶ limit modFourTower =>
    originalConstantLift ≫ t ≫ limit.π modFourTower (op 0)) h
  have hc : coefficient.app (op 0) = 0 := by
    simpa only [Category.assoc, limMap_π, originalConstantLift_π_assoc,
      Category.id_comp, comp_zero, zero_comp] using hx
  exact coefficient_component_nonzero hc

/-- Chosen limits preserve this original square-zero equation through their native map. -/
theorem coefficient_limit_square_zero : limMap coefficient ≫ limMap coefficient = 0 := by
  have hz : limMap (0 : modFourTower ⟶ modFourTower) = 0 := by
    apply limit.hom_ext
    intro j
    simp only [limMap_π, NatTrans.app_zero, comp_zero, zero_comp]
  calc
    _ = limMap (coefficient ≫ coefficient) := by
      simp only [limMap_eq, Functor.map_comp]
    _ = limMap (0 : modFourTower ⟶ modFourTower) := by rw [coefficient_square_zero]
    _ = 0 := hz

/-- Zero Roos cokernel does not make this original chosen-limit coefficient epi. -/
theorem coefficient_limit_not_epi : ¬ Epi (limMap coefficient) := by
  intro h
  letI := h
  have hz : limMap coefficient ≫ (0 : limit modFourTower ⟶ limit modFourTower) =
      limMap coefficient ≫ limMap coefficient := by
    rw [comp_zero, coefficient_limit_square_zero]
  exact coefficient_limit_nonzero ((cancel_epi (limMap coefficient)).1 hz).symm

/-- The same actual chosen-limit coefficient is not mono. -/
theorem coefficient_limit_not_mono : ¬ Mono (limMap coefficient) := by
  intro h
  letI := h
  have hz : (0 : limit modFourTower ⟶ limit modFourTower) ≫ limMap coefficient =
      limMap coefficient ≫ limMap coefficient := by
    rw [zero_comp, coefficient_limit_square_zero]
  exact coefficient_limit_nonzero ((cancel_mono (limMap coefficient)).1 hz).symm

local instance : HasFiniteBiproducts (ℕᵒᵖ ⥤ C) :=
  Abelian.hasFiniteBiproducts

/-- The two original coefficient sequences form one finite family. -/
def family : Bool → ℕᵒᵖ ⥤ C
  | false => modFourTower
  | true => integralTower

/-- The integral summand retains its identity coefficient. -/
def summandCoefficient : ∀ b, family b ⟶ family b
  | false => coefficient
  | true => 𝟙 integralTower

/-- The actual native finite-sum coefficient, with both original summands present. -/
def sumCoefficient : biproduct family ⟶ biproduct family :=
  biproduct.map summandCoefficient

/-- Original mod-four inclusion and projection give the actual coefficient-arrow retract. -/
def coefficientRetract : RetractArrow coefficient sumCoefficient where
  i := Arrow.homMk (biproduct.ι family false) (biproduct.ι family false)
    (biproduct.ι_map summandCoefficient false)
  r := Arrow.homMk (biproduct.π family false) (biproduct.π family false)
    (biproduct.map_π summandCoefficient false).symm
  retract := by
    apply Arrow.hom_ext <;> exact biproduct.ι_π_self family false

/-- The native finite-biproduct comparison transfers the earned vanishing of both summands. -/
theorem sum_limOne_zero : IsZero (sequentialLimOne (biproduct family)) := by
  apply (sequentialLimOne_biproduct_isZero_iff family).2
  intro b
  cases b
  · exact modFour_limOne_zero
  · exact integral_limOne_zero

/-- The actual summed coefficient is an Iso on Roos cokernels. -/
theorem sum_coefficient_limOne_isIso : IsIso (sequentialLimOneMap sumCoefficient) :=
  sum_limOne_zero.isIso sum_limOne_zero _

/-- Native retract stability detects the original missing epimorphy on the sum of limits. -/
theorem sum_coefficient_limit_not_epi : ¬ Epi (limMap sumCoefficient) := by
  intro h
  letI := h
  exact coefficient_limit_not_epi (limMap_epi_of_retract coefficientRetract)

end MathlibExtTest.RoosFiniteSumModFour
