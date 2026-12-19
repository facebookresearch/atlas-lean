/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianFiveResidueModules

#print axioms GaussianInt.gaussian_five_residue_modules_distinct

-- Pins both images of `i` and both zero-map directions.
example :
    ∃ (e : (GaussianInt ⧸ Ideal.span {(⟨1,2⟩ : GaussianInt)}) ≃+* ZMod 5)
      (d : (GaussianInt ⧸ Ideal.span {(⟨1,-2⟩ : GaussianInt)}) ≃+* ZMod 5),
      e (Ideal.Quotient.mk _ ⟨0,1⟩)=2 ∧ d (Ideal.Quotient.mk _ ⟨0,1⟩)=3 ∧
      (∀ f : (GaussianInt ⧸ Ideal.span {(⟨1,2⟩ : GaussianInt)}) →ₗ[GaussianInt]
        (GaussianInt ⧸ Ideal.span {(⟨1,-2⟩ : GaussianInt)}), f=0) ∧
      ∀ f : (GaussianInt ⧸ Ideal.span {(⟨1,-2⟩ : GaussianInt)}) →ₗ[GaussianInt]
        (GaussianInt ⧸ Ideal.span {(⟨1,2⟩ : GaussianInt)}), f=0 :=
  GaussianInt.gaussian_five_residue_modules_distinct
