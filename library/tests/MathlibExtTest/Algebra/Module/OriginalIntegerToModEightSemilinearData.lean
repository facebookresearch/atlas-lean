/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalConnecting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Original noninjective integer-to-mod-eight semilinear data

Let σ:ℤ→ℤ/8 be the actual integer cast. The original coefficient pair
ℤ --8→ ℤ → ℤ/8 is exact with a surjective last map. Its target pair over
S=ℤ/8 is S --0→ S --id→ S, also exact and last-surjective. Original
source multiplication by8 on ℤ maps to multiplication by0 on S.

Native σ-semilinear cast maps and the residue identity satisfy all three
input squares. The integer source is injective while its tensor with
ℤ/8 is zero. An actual original last tensor-kernel unit is nonzero.
The ring map is noninjective and sends a regular integer scalar to zero;
no target regularity, exact base change or expected kernel comparison
is assumed.

Source: native integer casts, original integer divisibility, actual
semilinear maps and native tensor scalar values.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.OriginalIntegerToModEightSemilinearData

open MathlibExt.TensorImageSemilinearOriginalSquares

/-- The actual ring map σ is integer cast into ℤ/8. Its values and
source/target ring units are the original native ones.

Source: native Int.castRingHom. -/
def integerToEight : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)

/-- Integer cast is the native σ-semilinear map ℤ→ℤ/8. Its multiplicative
scalar equation is the ring-homomorphism equation, with no scalar
restriction instance or ring-map-surjectivity premise introduced.

Source: actual native ring cast and original scalar multiplication. -/
def integerCastSemilinear : ℤ →ₛₗ[integerToEight] ZMod 8 where
  toFun := integerToEight
  map_add' a b := integerToEight.map_add a b
  map_smul' a b := by
    simpa only [zsmul_eq_mul, smul_eq_mul] using integerToEight.map_mul a b

/-- The residue identity is σ-semilinear from the original ℤ-module
ℤ/8 to its native S-module. It retains each original residue value.

Source: native integer scalar multiplication and actual residue multiplication. -/
def residueEightSemilinearIdentity : ZMod 8 →ₛₗ[integerToEight] ZMod 8 where
  toFun := id
  map_add' _ _ := rfl
  map_smul' a c := by
    change a • c = integerToEight a * c
    rw [zsmul_eq_mul]

/-- The original integer source and first coefficient map are actual
linear multiplication by8.

Source: native integer scalar multiplication on the identity linear map. -/
def originalIntegerEight : ℤ →ₗ[ℤ] ℤ := (8 : ℤ) • LinearMap.id

/-- The actual last coefficient map is integer cast into ℤ/8, regarded
as an ℤ-linear map with its native integer module instance.

Source: native Int.castAddHom and toIntLinearMap. -/
def originalIntegerResidueEight : ℤ →ₗ[ℤ] ZMod 8 :=
  (Int.castAddHom (ZMod 8)).toIntLinearMap

/-- The target first coefficient and source map are the actual zero
linear map on S, agreeing with the cast of integer multiplication by8.

Source: the original residue-ring scalar value σ(8)=0. -/
def targetEightZero : ZMod 8 →ₗ[ZMod 8] ZMod 8 := 0

/-- The target last coefficient map is the actual identity on S.

Source: native identity linear map over ℤ/8. -/
def targetEightIdentity : ZMod 8 →ₗ[ZMod 8] ZMod 8 := LinearMap.id

/-- The original integer map retains its literal value 8z.

Source: native scalar linear-map value and integer scalar multiplication. -/
theorem originalIntegerEight_apply (z : ℤ) : originalIntegerEight z = 8 * z := by
  simp only [originalIntegerEight, LinearMap.smul_apply, LinearMap.id_apply, zsmul_eq_mul]

/-- The original integer coefficient pair is exact: cast(z)=0 exactly
when z is an actual multiple of8. No projective or comparison witness
is used.

Source: native integer-cast zero/divisibility and the original multiplication value. -/
theorem originalIntegerEightResidue_exact :
    Function.Exact originalIntegerEight originalIntegerResidueEight := by
  intro z
  constructor
  · intro hz
    have hd : (8 : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 8).mp hz
    obtain ⟨w, hw⟩ := hd
    exact ⟨w, (originalIntegerEight_apply w).trans hw.symm⟩
  · rintro ⟨w, hw⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd z 8).mpr
    exact ⟨w, hw.symm.trans (originalIntegerEight_apply w)⟩

/-- The actual integer last coefficient map is surjective.

Source: native ZMod.intCast_surjective on the original residues. -/
theorem originalIntegerResidueEight_surjective :
    Function.Surjective originalIntegerResidueEight := by
  exact ZMod.intCast_surjective (n := 8)

/-- The actual target zero-identity coefficient pair is exact.

Source: native zero/identity values on the original residue ring. -/
theorem targetEightZeroIdentity_exact : Function.Exact targetEightZero targetEightIdentity := by
  intro z
  constructor
  · intro hz
    exact ⟨0, hz.symm⟩
  · rintro ⟨w, hw⟩
    exact hw.symm

/-- The target last coefficient map is surjective by its actual identity value.

Source: native identity on the original residue ring. -/
theorem targetEightIdentity_surjective : Function.Surjective targetEightIdentity := by
  intro z
  exact ⟨z, rfl⟩

/-- The original cast maps satisfy the first coefficient and source
square: cast∘8=0∘cast. This earns the raw semilinear transport input
without assuming scalar regularity survives the ring map.

Source: the actual multiplication value, ring cast and σ(8)=0. -/
theorem integerCastEight_zero_square :
    integerCastSemilinear.comp originalIntegerEight = targetEightZero.comp integerCastSemilinear := by
  apply LinearMap.ext
  intro z
  change integerToEight (originalIntegerEight z) = 0
  rw [originalIntegerEight_apply, integerToEight.map_mul]
  norm_num [integerToEight]

/-- The actual residue identity and integer casts satisfy the second
coefficient square, retaining the original last coefficient values.

Source: native residue identity and original integer cast. -/
theorem integerResidueEight_identity_square :
    residueEightSemilinearIdentity.comp originalIntegerResidueEight =
      targetEightIdentity.comp integerCastSemilinear := by
  apply LinearMap.ext
  intro z
  rfl

/-- The original integer source multiplication by8 is injective, with
no target-ring regularity hypothesis.

Source: the original multiplication value and nonzero integer cancellation. -/
theorem originalIntegerEight_injective : Function.Injective originalIntegerEight := by
  intro x y h
  apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
  simpa only [originalIntegerEight_apply] using h

/-- Every original residue c∈ℤ/8 is killed by the integer scalar8.

Source: native integer scalar multiplication in the original residue ring. -/
theorem residueEight_scalar_eight_zero (c : ZMod 8) : (8 : ℤ) • c = 0 := by
  rw [zsmul_eq_mul]
  norm_num

/-- Tensoring the injective original integer source with ℤ/8 gives the
zero map. This is an actual nonflat control rather than an assumed
failure of exactness or a desired tensor kernel.

Source: native tensor scalar-map law and original residue annihilation. -/
theorem originalIntegerEight_tensor_zero : originalIntegerEight.rTensor (ZMod 8) = 0 := by
  rw [originalIntegerEight, LinearMap.rTensor_smul, LinearMap.rTensor_id]
  apply LinearMap.ext
  intro z
  change (8 : ℤ) • z = 0
  induction z using TensorProduct.induction_on with
  | zero => exact smul_zero 8
  | tmul m c =>
      rw [← TensorProduct.tmul_smul, residueEight_scalar_eight_zero, TensorProduct.tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- The original unit pure tensor is an actual last tensor-kernel class.

Source: the proved zero original source tensor map and its native unit tensor. -/
def originalIntegerEightLastKernelUnit : (originalIntegerEight.rTensor (ZMod 8)).ker :=
  ⟨(1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8), by
    simpa only [originalIntegerEight_tensor_zero, LinearMap.zero_apply]⟩

/-- The original last tensor-kernel unit is nonzero, detected by the
native left unit tensor equivalence. No faithful tensor-reader premise
or kernel-comparison isomorphism is supplied.

Source: actual original tensor values and native TensorProduct.lid. -/
theorem originalIntegerEightLastKernelUnit_nonzero : originalIntegerEightLastKernelUnit ≠ 0 := by
  intro h
  have hv := congrArg (fun x : (originalIntegerEight.rTensor (ZMod 8)).ker =>
    TensorProduct.lid ℤ (ZMod 8) x.val) h
  have he : (1 : ZMod 8) = 0 := by
    simpa [originalIntegerEightLastKernelUnit] using hv
  norm_num at he

/-- The actual ring map σ is noninjective: the nonzero integer8 maps to0.

Source: the literal native integer cast and original integer nonvanishing. -/
theorem integerToEight_not_injective : ¬ Function.Injective integerToEight := by
  intro h
  have he : (8 : ℤ) = 0 := h (by norm_num [integerToEight])
  norm_num at he

/-- The cast of the regular integer source is a noninjective target
zero map. The actual distinct target values1 and0 give the obstruction,
so source scalar regularity is not transported by an unstated premise.

Source: the original target zero map and native residue nonvanishing. -/
theorem targetEightZero_not_injective : ¬ Function.Injective targetEightZero := by
  intro h
  have he : (1 : ZMod 8) = 0 := h (by rfl)
  norm_num at he

/-- Tensoring the injective original integer source with the actual
last coefficient module is noninjective. The original nonzero kernel
unit is the explicit witness; no flatness outcome is assumed.

Source: original kernel-unit nonvanishing and native kernel membership. -/
theorem originalIntegerEight_tensor_not_injective :
    ¬ Function.Injective (originalIntegerEight.rTensor (ZMod 8)) := by
  intro h
  have hv : originalIntegerEightLastKernelUnit.val = 0 := h (by
    rw [map_zero]
    exact originalIntegerEightLastKernelUnit.property)
  exact originalIntegerEightLastKernelUnit_nonzero (Subtype.ext hv)

end MathlibExtTest.OriginalIntegerToModEightSemilinearData
