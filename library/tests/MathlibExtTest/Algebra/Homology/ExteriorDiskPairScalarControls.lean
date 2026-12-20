/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairScalar
public import MathlibExt.Algebra.Homology.DegreewiseWedgeKernelHomotopy
public import Mathlib.Data.ZMod.Basic

/-!
# Integral and finite-characteristic disk-pair controls

The integral disk pair is contractible while its degreewise exterior
square has a mixed homology class read as one. Its original zero
endomorphism is a quasi-isomorphism and its exterior image is not.
The class remains nonzero in characteristics two and three. In
characteristic three, two is a unit and the degreewise wedge-kernel
sequence splits, while the exterior disk pair still has nonzero homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ExteriorDiskPairScalarControls

open CategoryTheory Limits HomologicalComplex exteriorPower
open scoped TensorProduct

local notation "Z" => ModuleCat.of ℤ ℤ
local notation "KZ" => ChainComplex.diskPair ℤ Z Z
local notation "EZ" => exteriorDiskPair ℤ Z Z

private theorem integer_unit_tensor_ne_zero : (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := by
  intro h
  have hr := congrArg (TensorProduct.lid ℤ ℤ) h
  exact one_ne_zero (by simpa using hr)

/-- The original integral three-term complex has an explicit chain contraction.

\(\mathrm{id}_{K_{\mathbf Z}}\simeq0\).

Source: derived here. -/
theorem integer_disk_contraction : Nonempty (Homotopy (𝟙 KZ) 0) :=
  ⟨ChainComplex.diskPairContraction ℤ Z Z⟩

/-- The integral mixed exterior homology class is detected by the integer one.

\(P(g_{\mathbf Z})=1\).

Source: derived here. -/
theorem integer_class_readout :
    (exteriorDiskPairScalarHomologyIso ℤ).hom (exteriorDiskPairScalarClass ℤ) = 1 :=
  exteriorDiskPairScalarClass_readout ℤ

/-- The integral degree-one exterior homology class is nonzero.

\(g_{\mathbf Z}\ne0\).

Source: derived here. -/
theorem integer_class_ne_zero : exteriorDiskPairScalarClass ℤ ≠ 0 :=
  exteriorDiskPairScalarClass_ne_zero ℤ

/-- Degreewise exterior square does not transport the integral disk contraction.

\(\neg(\mathrm{id}_{E_{\mathbf Z}}\simeq0)\).

Source: derived here. -/
theorem integer_exterior_not_contractible : ¬Nonempty (Homotopy (𝟙 EZ) 0) :=
  exteriorDiskPairScalar_not_contractible ℤ

/-- The original integral zero endomorphism is a quasi-isomorphism and its exterior image is not.

\(0:K_{\mathbf Z}\to K_{\mathbf Z}\text{ is a quasi-isomorphism},\quad0:E_{\mathbf Z}\to
E_{\mathbf Z}\text{ is not}\).

Source: derived here. -/
theorem integer_zero_quasiIso_and_image_failure :
    QuasiIso (0 : KZ ⟶ KZ) ∧ ¬QuasiIso (0 : EZ ⟶ EZ) :=
  ⟨ChainComplex.diskPair_zero_quasiIso ℤ Z Z,
    exteriorDiskPair_zero_not_quasiIso ℤ Z Z _ integer_unit_tensor_ne_zero⟩

/-- The characteristic-two mixed class is nonzero and read as one.

\(g_{\mathbf F_2}\ne0,\quad P(g_{\mathbf F_2})=1\).

Source: derived here. -/
theorem characteristic_two_nonzero_class :
    exteriorDiskPairScalarClass (ZMod 2) ≠ 0 ∧
      (exteriorDiskPairScalarHomologyIso (ZMod 2)).hom
        (exteriorDiskPairScalarClass (ZMod 2)) = 1 :=
  ⟨exteriorDiskPairScalarClass_ne_zero (ZMod 2),
    exteriorDiskPairScalarClass_readout (ZMod 2)⟩

/-- Characteristic-two exterior homology obstructs a contraction as well.

\(\neg(\mathrm{id}_{E_{\mathbf F_2}}\simeq0)\).

Source: derived here. -/
theorem characteristic_two_not_contractible :
    ¬Nonempty (Homotopy (𝟙 (exteriorDiskPair (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)))) 0) :=
  exteriorDiskPairScalar_not_contractible (ZMod 2)

/-- Two is its own inverse in the characteristic-three coefficient ring.

\(u=2\in\mathbf F_3^\times,\quad u^{-1}=2\).

Source: derived here. -/
def characteristicThreeTwoUnit : (ZMod 3)ˣ where
  val := 2
  inv := 2
  val_inv := by decide
  inv_val := by decide

/-- The degreewise wedge-kernel sequence of the characteristic-three disk pair splits.

\(S(K_{\mathbf F_3})\text{ has a splitting}\).

Source: derived here. -/
def characteristic_three_sequence_splitting :
    (degreewiseWedgeKernelSequence (ZMod 3) (ComplexShape.down ℕ)
      (ChainComplex.diskPair (ZMod 3) (ModuleCat.of (ZMod 3) (ZMod 3))
        (ModuleCat.of (ZMod 3) (ZMod 3)))).Splitting :=
  degreewiseWedgeKernelSplitting (ZMod 3) (ComplexShape.down ℕ) _
    characteristicThreeTwoUnit rfl

/-- The characteristic-three exterior class is nonzero.

\(g_{\mathbf F_3}\ne0\).

Source: derived here. -/
theorem characteristic_three_nonzero_class : exteriorDiskPairScalarClass (ZMod 3) ≠ 0 :=
  exteriorDiskPairScalarClass_ne_zero (ZMod 3)

/-- Inverting two does not make degreewise exterior square preserve the disk contraction.

\(\neg(\mathrm{id}_{E_{\mathbf F_3}}\simeq0)\).

Source: derived here. -/
theorem characteristic_three_not_contractible :
    ¬Nonempty (Homotopy (𝟙 (exteriorDiskPair (ZMod 3)
      (ModuleCat.of (ZMod 3) (ZMod 3)) (ModuleCat.of (ZMod 3) (ZMod 3)))) 0) :=
  exteriorDiskPairScalar_not_contractible (ZMod 3)

end MathlibExtTest.ExteriorDiskPairScalarControls
