/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessFamilies
public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessCoefficients
public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessRetractions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Integral strictness obstructions and a nonflat tensor control

Multiplication by two on the integers preserves `4ℤ`, but its quotient
map modulo four has a nonzero kernel represented by two. The same
element is a nonzero strictness obstruction. Replacing the source
filtration by `2ℤ` makes the map strict and kills this obstruction.

Separately, tensoring the original injective integer map with `ℤ/6`
kills the nonzero tensor `3 ⊗ 1`. Thus original injectivity and tensor
injectivity are distinct properties. The coefficient module is used as
an integer module, not as a flat module over itself.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace FilteredStrictnessIntegral

/-- The original integer map is multiplication by two. -/
def timesTwo : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- The four-step filtration is the image of multiplication by four. -/
def timesFour : ℤ →ₗ[ℤ] ℤ := (4 : ℤ) • LinearMap.id

/-- The coefficient-three map will act on the nonzero obstruction. -/
def timesThree : ℤ →ₗ[ℤ] ℤ := (3 : ℤ) • LinearMap.id

/-- Multiplication by two evaluates to its integer scalar formula. -/
lemma timesTwo_apply (x : ℤ) : timesTwo x = 2 * x := by
  change (2 : ℤ) • x = 2 * x
  exact smul_eq_mul _ _

/-- Multiplication by four evaluates to its integer scalar formula. -/
lemma timesFour_apply (x : ℤ) : timesFour x = 4 * x := by
  change (4 : ℤ) • x = 4 * x
  exact smul_eq_mul _ _

/-- Multiplication by three evaluates to its integer scalar formula. -/
lemma timesThree_apply (x : ℤ) : timesThree x = 3 * x := by
  change (3 : ℤ) • x = 3 * x
  exact smul_eq_mul _ _

/-- The source and target filtration used first is `4ℤ`. -/
abbrev four : Submodule ℤ ℤ := timesFour.range

/-- The repaired source filtration is `2ℤ`. -/
abbrev two : Submodule ℤ ℤ := timesTwo.range

/-- The original map is injective on the full integer module. -/
lemma timesTwo_injective : Function.Injective timesTwo := by
  intro x y h
  rw [timesTwo_apply, timesTwo_apply] at h
  omega

/-- Multiplication by two preserves `4ℤ` in the target. -/
lemma compatible_four : four ≤ four.comap timesTwo := by
  intro x hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨2 * a, ?_⟩
  rw [timesFour_apply, timesTwo_apply]
  rw [timesFour_apply] at ha
  omega

/-- The repaired `2ℤ` source filtration maps into target `4ℤ`. -/
lemma compatible_two_four : two ≤ four.comap timesTwo := by
  intro x hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  rw [timesFour_apply, timesTwo_apply]
  rw [timesTwo_apply] at ha
  omega

/-- The original source filtration refines into the repaired one. -/
lemma four_le_two : four ≤ two := by
  intro x hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨2 * a, ?_⟩
  rw [timesFour_apply] at ha
  rw [timesTwo_apply]
  omega

/-- Two lies in the target preimage because its image is four. -/
def preimageTwo : four.comap timesTwo :=
  ⟨2, ⟨1, by rw [timesFour_apply, timesTwo_apply]; decide⟩⟩

/-- The strictness obstruction retains the represented integer two. -/
def obstructionTwo : timesTwo.StrictnessObstruction four four :=
  Submodule.Quotient.mk preimageTwo

/-- Two is not in the original `4ℤ` source filtration. -/
lemma two_not_mem_four : (2 : ℤ) ∉ four := by
  rintro ⟨a, ha⟩
  rw [timesFour_apply] at ha
  omega

/-- The represented obstruction is nonzero; injectivity removes the
kernel summand, and two is not a multiple of four. -/
lemma obstructionTwo_ne_zero : obstructionTwo ≠ 0 := by
  intro hz
  have hm :=
    (timesTwo.strictnessObstruction_mk_eq_zero four four preimageTwo).mp hz
  rw [LinearMap.ker_eq_bot.mpr timesTwo_injective, sup_bot_eq] at hm
  exact two_not_mem_four hm

/-- A compatible original injection can fail strictness at a level. -/
lemma timesTwo_not_strict_four : ¬ timesTwo.IsStrictAt four four := by
  intro hs
  exact obstructionTwo_ne_zero
    ((timesTwo.isStrictAt_iff_obstruction_vanishes four four compatible_four).mp
      hs preimageTwo)

/-- The same represented integer is a quotient-map kernel element. -/
def quotientKernelTwo : (four.mapQ four timesTwo compatible_four).ker :=
  timesTwo.preimageToQuotientKernel four four compatible_four preimageTwo

/-- The canonical obstruction projection reads this kernel element
as the nonzero obstruction class. -/
lemma quotientKernelTwo_projects :
    timesTwo.quotientKernelToObstruction four four compatible_four quotientKernelTwo =
      obstructionTwo :=
  timesTwo.quotientKernelToObstruction_preimage four four compatible_four preimageTwo

/-- The quotient-map kernel element is nonzero because its canonical
obstruction projection is nonzero. -/
lemma quotientKernelTwo_ne_zero : quotientKernelTwo ≠ 0 := by
  intro hz
  have h := congrArg
    (timesTwo.quotientKernelToObstruction four four compatible_four) hz
  rw [quotientKernelTwo_projects, LinearMap.map_zero] at h
  exact obstructionTwo_ne_zero h

/-- The original injection gives a constructed isomorphism from this
nonzero quotient-map kernel to its nonzero strictness obstruction. -/
def badKernelObstructionEquiv :
    (four.mapQ four timesTwo compatible_four).ker ≃ₗ[ℤ]
      timesTwo.StrictnessObstruction four four :=
  timesTwo.quotientKernelObstructionEquivOfInjective four four compatible_four
    timesTwo_injective

/-- The constructed isomorphism retains the nonzero represented two. -/
lemma badKernelObstructionEquiv_two :
    badKernelObstructionEquiv quotientKernelTwo = obstructionTwo :=
  quotientKernelTwo_projects

/-- The original monomorphism induces a noninjective quotient map
before the filtration is repaired. -/
lemma badQuotient_not_injective :
    ¬ Function.Injective (four.mapQ four timesTwo compatible_four) := by
  intro hi
  have he : four.mapQ four timesTwo compatible_four (quotientKernelTwo : ℤ ⧸ four) =
      four.mapQ four timesTwo compatible_four 0 := by
    rw [quotientKernelTwo.property, map_zero]
  have hz : quotientKernelTwo = 0 := Subtype.ext (hi he)
  exact quotientKernelTwo_ne_zero hz

/-- The preimage of `4ℤ` under multiplication by two is exactly `2ℤ`. -/
lemma preimage_four_eq_two : four.comap timesTwo = two := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [timesFour_apply, timesTwo_apply] at ha
    rw [timesTwo_apply]
    omega
  · intro hx
    exact compatible_two_four hx

/-- Repairing the source filtration to `2ℤ` makes the same integer map
strict, without changing that map or the target filtration. -/
lemma timesTwo_strict_two_four : timesTwo.IsStrictAt two four :=
  (timesTwo.isStrictAt_iff_preimage_eq_of_injective two four
    compatible_two_four timesTwo_injective).mpr preimage_four_eq_two

/-- Repairing the filtration also repairs injectivity of the quotient
map, with the same original multiplication-by-two morphism. -/
lemma repairedQuotient_injective :
    Function.Injective (two.mapQ four timesTwo compatible_two_four) := by
  apply timesTwo.quotientMap_injective_of_strict two four compatible_two_four
    timesTwo_strict_two_four
  rw [LinearMap.ker_eq_bot.mpr timesTwo_injective]
  exact bot_le

/-- The repair is a refinement square with identity linear maps. -/
def repairSquare : LinearMap.StrictnessSquare timesTwo four four timesTwo two four :=
  timesTwo.refinementSquare four_le_two (le_refl four)

/-- The refinement kills the nonzero original strictness obstruction. -/
lemma repairSquare_kills_obstructionTwo : repairSquare.obstructionMap obstructionTwo = 0 := by
  rw [LinearMap.StrictnessSquare.obstructionMap_mk]
  apply (timesTwo.strictnessObstruction_mk_eq_zero two four _).mpr
  apply (le_sup_left : two ≤ two ⊔ timesTwo.ker)
  exact ⟨1, by rw [timesTwo_apply]; decide⟩

/-- The repair does not induce an injective obstruction map, even
though both underlying square maps are identities. -/
lemma repairSquare_obstruction_not_injective :
    ¬ Function.Injective repairSquare.obstructionMap := by
  intro hi
  have he : repairSquare.obstructionMap obstructionTwo = repairSquare.obstructionMap 0 := by
    rw [repairSquare_kills_obstructionTwo, LinearMap.map_zero]
  exact obstructionTwo_ne_zero (hi he)

/-- Coefficient multiplication by two preserves the original filtered
map and defines a commuting endomorphism square. -/
def coefficientTwoSquare :
    LinearMap.StrictnessSquare timesTwo four four timesTwo four four where
  source := timesTwo
  target := timesTwo
  comm := rfl
  map_source := compatible_four
  map_target := compatible_four

/-- Coefficient multiplication by two kills the nonzero obstruction. -/
lemma coefficientTwo_kills_obstructionTwo :
    coefficientTwoSquare.obstructionMap obstructionTwo = 0 := by
  rw [LinearMap.StrictnessSquare.obstructionMap_mk]
  apply (timesTwo.strictnessObstruction_mk_eq_zero four four _).mpr
  apply (le_sup_left : four ≤ four ⊔ timesTwo.ker)
  refine ⟨1, ?_⟩
  change timesFour 1 = timesTwo 2
  rw [timesFour_apply, timesTwo_apply]
  decide

/-- Multiplication by three also preserves the four-step filtration. -/
lemma compatible_three_four : four ≤ four.comap timesThree := by
  intro x hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨3 * a, ?_⟩
  rw [timesFour_apply, timesThree_apply]
  rw [timesFour_apply] at ha
  omega

/-- The coefficient-three square commutes with the original map,
since the two integer multiplication operators commute. -/
def coefficientThreeSquare :
    LinearMap.StrictnessSquare timesTwo four four timesTwo four four where
  source := timesThree
  target := timesThree
  comm := by
    apply LinearMap.ext
    intro x
    change timesTwo (timesThree x) = timesThree (timesTwo x)
    rw [timesTwo_apply, timesTwo_apply, timesThree_apply, timesThree_apply]
    omega
  map_source := compatible_three_four
  map_target := compatible_three_four

/-- Coefficient three fixes the same nonzero obstruction that
coefficient two kills. This distinguishes the two induced actions. -/
lemma coefficientThree_fixes_obstructionTwo :
    coefficientThreeSquare.obstructionMap obstructionTwo = obstructionTwo := by
  rw [LinearMap.StrictnessSquare.obstructionMap_mk]
  apply (Submodule.Quotient.eq _).mpr
  change timesThree 2 - 2 ∈ four ⊔ timesTwo.ker
  apply (le_sup_left : four ≤ four ⊔ timesTwo.ker)
  refine ⟨1, ?_⟩
  rw [timesFour_apply, timesThree_apply]
  decide

/-- The induced coefficient-two and coefficient-three obstruction
maps are distinct, witnessed by the nonzero represented two. -/
lemma coefficient_obstruction_maps_distinct :
    coefficientTwoSquare.obstructionMap ≠ coefficientThreeSquare.obstructionMap := by
  intro he
  have hx := congrArg (fun a => a obstructionTwo) he
  rw [coefficientTwo_kills_obstructionTwo, coefficientThree_fixes_obstructionTwo] at hx
  exact obstructionTwo_ne_zero hx.symm

/-- The nonflat coefficient is `ℤ/6`, used as an integer module. -/
abbrev coefficientModule : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 6)

/-- The original source and target for the tensor control are `ℤ`. -/
abbrev integerModule : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- Tensoring by the coefficient module is the left tensor functor. -/
def tensorCoefficient : ModuleCat ℤ ⥤ ModuleCat ℤ :=
  MonoidalCategory.tensorLeft coefficientModule

/-- The image of the integer map is the tensor product map. -/
def mappedTimesTwo : (ZMod 6 ⊗[ℤ] ℤ) →ₗ[ℤ] (ZMod 6 ⊗[ℤ] ℤ) :=
  TensorProduct.map LinearMap.id timesTwo

/-- The categorical tensor functor has that same underlying linear map. -/
lemma tensorCoefficient_map_timesTwo :
    (tensorCoefficient.map (ModuleCat.ofHom timesTwo)).hom = mappedTimesTwo := rfl

/-- Three tensored with one is the retained coefficient primitive. -/
def tensorPrimitive : ZMod 6 ⊗[ℤ] ℤ := (3 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)

/-- The primitive is nonzero: the tensor right-unit isomorphism
reads it as the nonzero residue class three. -/
lemma tensorPrimitive_ne_zero : tensorPrimitive ≠ 0 := by
  intro hz
  have h := congrArg (TensorProduct.rid ℤ (ZMod 6)) hz
  have hn : (3 : ZMod 6) ≠ 0 := by decide
  apply hn
  simpa only [tensorPrimitive, TensorProduct.rid_tmul, one_smul, map_zero] using h

/-- Tensoring the original multiplication-by-two map kills the nonzero
primitive, since integer scalar two kills three in `ℤ/6`. -/
lemma mappedTimesTwo_kills_tensorPrimitive : mappedTimesTwo tensorPrimitive = 0 := by
  rw [mappedTimesTwo, tensorPrimitive, TensorProduct.map_tmul,
    LinearMap.id_apply, timesTwo_apply, mul_one]
  have ht : (2 : ℤ) • (1 : ℤ) = 2 := by decide
  rw [← ht, ← TensorProduct.smul_tmul (2 : ℤ) (3 : ZMod 6) (1 : ℤ)]
  have hz : (2 : ℤ) • (3 : ZMod 6) = 0 := by decide
  rw [hz, TensorProduct.zero_tmul]

/-- The tensor image is not injective, witnessed by the retained primitive. -/
lemma mappedTimesTwo_not_injective : ¬ Function.Injective mappedTimesTwo := by
  intro hi
  have he : mappedTimesTwo tensorPrimitive = mappedTimesTwo 0 := by
    rw [mappedTimesTwo_kills_tensorPrimitive, LinearMap.map_zero]
  exact tensorPrimitive_ne_zero (hi he)

/-- The original integer morphism is monic. -/
lemma original_timesTwo_mono : Mono (ModuleCat.ofHom timesTwo) :=
  (ModuleCat.mono_iff_injective _).mpr timesTwo_injective

/-- Its categorical tensor image is not monic. This is a concrete
failure of tensor exactness, with no flatness assumption. -/
lemma tensorCoefficient_timesTwo_not_mono :
    ¬ Mono (tensorCoefficient.map (ModuleCat.ofHom timesTwo)) := by
  intro hm
  apply mappedTimesTwo_not_injective
  exact (ModuleCat.mono_iff_injective _).mp hm

end FilteredStrictnessIntegral
