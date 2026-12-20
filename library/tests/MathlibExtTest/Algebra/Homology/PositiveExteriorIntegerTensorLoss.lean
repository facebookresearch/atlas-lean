/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExtTest.Algebra.Homology.PositiveExteriorCubicClasses
public import MathlibExtTest.Algebra.Homology.ExteriorDiskPairAdditiveControls
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Nonflat loss in cubic exterior homology

The detected cubic integer class gives an injective doubled-class map from the integers
into the actual first-homology module. Tensoring this map with `ZMod 2` gives zero, while a
tensor of its target class is nonzero by the cubic homology readout.

\(r\mapsto2r\,g_{21}\text{ is monic},\qquad
  (\mathbb Z/2\otimes-)(2g_{21})=0,\qquad1\otimes g_{21}\ne0\).

Source: derived here.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.PositiveExteriorIntegerTensorLoss

open CategoryTheory Limits MonoidalCategory HomologicalComplex exteriorPower
open MathlibExtTest.PositiveExteriorCubicClasses
open scoped TensorProduct

/-- The coefficient object is the actual cubic integer homology module.

\(H=H_1(E_3(K(\mathbb Z^2,\mathbb Z^2)))\).

Source: derived here. -/
abbrev H : ModuleCat.{0} ℤ := (positiveExteriorDiskPair ℤ 3 (P ℤ) (P ℤ)).homology 1

/-- The doubled-class linear map sends an integer to twice its multiple of the detected class.

\(e(r)=2r\,g_{21}\).

Source: derived here. -/
def doubleClassLinear : ℤ →ₗ[ℤ] H :=
  (LinearMap.toSpanSingleton ℤ H (class21 ℤ)).comp
    ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- The doubled-class map is a morphism between integer modules.

\(e:\mathbb Z\to H\).

Source: derived here. -/
def doubleClassMap : ModuleCat.of ℤ ℤ ⟶ H := ModuleCat.ofHom doubleClassLinear

/-- The cubic homology readout reads the doubled class as twice the input integer.

\(\epsilon_{H,21}(e(r))=2r\).

Source: derived here. -/
theorem doubleClass_readout (r : ℤ) : homologyRead21 ℤ (doubleClassMap r) = 2 * r := by
  change homologyRead21 ℤ ((2 * r) • class21 ℤ) = 2 * r
  rw [map_smul, homologyRead21_class, smul_eq_mul, mul_one]

/-- The doubled-class map is monic over the integers.

\(e\text{ is monic}\).

Source: derived here. -/
theorem doubleClass_mono : Mono doubleClassMap := by
  apply (ModuleCat.mono_iff_injective doubleClassMap).mpr
  intro r s h
  have hr := congrArg (homologyRead21 ℤ) h
  rw [doubleClass_readout, doubleClass_readout] at hr
  omega

/-- The coefficient functor tensors on the left with the two-element residue module.

\(F_2(X)=\mathbb Z/2\otimes_{\mathbb Z}X\).

Source: derived here. -/
abbrev F2 : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 2))

/-- The tensor of the actual cubic class is detected by the mapped homology readout and unitor.

\(1\otimes g_{21}\ne0\).

Source: derived here. -/
theorem tensor_class_ne_zero : ((1 : ZMod 2) ⊗ₜ[ℤ] class21 ℤ) ≠ 0 := by
  intro h
  let read := (TensorProduct.rid ℤ (ZMod 2)).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) (homologyRead21 ℤ))
  have hr := congrArg read h
  norm_num [read, LinearMap.comp_apply, TensorProduct.map_tmul,
    homologyRead21_class, TensorProduct.rid_tmul] at hr

/-- The coefficient image of the doubled-class map is zero.

\(F_2(e)=0\).

Source: derived here. -/
theorem tensor_doubleClass_zero : F2.map doubleClassMap = 0 := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul a r =>
    change (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) doubleClassLinear)
      (a ⊗ₜ[ℤ] r) = 0
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change a ⊗ₜ[ℤ] ((2 * r) • class21 ℤ) = 0
    rw [TensorProduct.tmul_smul, show (2 : ℤ) * r = r * 2 by omega, mul_smul]
    rw [MathlibExtTest.ExteriorDiskPairAdditiveControls.tensorTwo_exponent H,
      smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, zero_add]

/-- The source coefficient object of the doubled-class map is nonzero.

\(1\otimes1\ne0\in F_2(\mathbb Z)\).

Source: derived here. -/
theorem tensor_integer_unit_ne_zero : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 :=
  MathlibExtTest.ExteriorDiskPairAdditiveControls.tensorTwo_unit_ne_zero

/-- Tensoring with two-element coefficients loses monicity of the proved integer embedding.

\(F_2(e)\text{ is not monic}\).

Source: derived here. -/
theorem tensor_doubleClass_not_mono : ¬Mono (F2.map doubleClassMap) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (F2.map doubleClassMap)).mp h
  apply tensor_integer_unit_ne_zero
  apply hi
  rw [tensor_doubleClass_zero]
  rfl

end MathlibExtTest.PositiveExteriorIntegerTensorLoss
