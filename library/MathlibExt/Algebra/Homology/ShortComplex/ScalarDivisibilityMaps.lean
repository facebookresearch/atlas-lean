/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionMaps

/-!
# Scalar divisibility on torsion and coinvariants

Divisibility of the original integer scalars gives the native torsion inclusion
and the opposite coinvariant reduction. Both maps retain the original inclusion
or projection. Their mono and epi properties come from those characteristics;
there is no strictness, flatness, or comparison-isomorphism premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : C) {n m k : ℤ}

/-- Scalar divisibility makes the smaller torsion inclusion vanish under the larger scalar. -/
theorem scalarDivisibility_kernel_condition (h : n ∣ m) :
    kernel.ι (n • 𝟙 M) ≫ (m • 𝟙 M) = 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [mul_comm n t, mul_smul, Preadditive.comp_zsmul, kernel.condition, smul_zero]

/-- Scalar divisibility makes the larger scalar vanish in the smaller quotient. -/
theorem scalarDivisibility_cokernel_condition (h : n ∣ m) :
    (m • 𝟙 M) ≫ cokernel.π (n • 𝟙 M) = 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [mul_comm n t, mul_smul, Preadditive.zsmul_comp, cokernel.condition, smul_zero]

/-- Original divisibility gives an inclusion of scalar torsion. -/
def scalarTorsionInclusion (h : n ∣ m) : kernel (n • 𝟙 M) ⟶ kernel (m • 𝟙 M) :=
  kernel.lift _ (kernel.ι _) (scalarDivisibility_kernel_condition M h)

/-- Original divisibility gives the opposite reduction of scalar coinvariants. -/
def scalarCoinvariantReduction (h : n ∣ m) : cokernel (m • 𝟙 M) ⟶ cokernel (n • 𝟙 M) :=
  cokernel.desc _ (cokernel.π _) (scalarDivisibility_cokernel_condition M h)

/-- The torsion inclusion retains the original inclusion into the object. -/
@[reassoc (attr := simp)] theorem scalarTorsionInclusion_ι (h : n ∣ m) :
    scalarTorsionInclusion M h ≫ kernel.ι (m • 𝟙 M) = kernel.ι (n • 𝟙 M) := by
  simp [scalarTorsionInclusion]

/-- The coinvariant reduction retains the original quotient projection. -/
@[reassoc (attr := simp)] theorem scalarCoinvariantReduction_π (h : n ∣ m) :
    cokernel.π (m • 𝟙 M) ≫ scalarCoinvariantReduction M h = cokernel.π (n • 𝟙 M) := by
  simp [scalarCoinvariantReduction]

/-- The native torsion inclusion is monic. -/
instance scalarTorsionInclusion_mono (h : n ∣ m) : Mono (scalarTorsionInclusion M h) := by
  unfold scalarTorsionInclusion
  infer_instance

/-- The native coinvariant reduction is epic. -/
instance scalarCoinvariantReduction_epi (h : n ∣ m) : Epi (scalarCoinvariantReduction M h) := by
  unfold scalarCoinvariantReduction
  infer_instance

/-- Reflexive scalar divisibility gives the identity torsion inclusion. -/
@[simp] theorem scalarTorsionInclusion_refl :
    scalarTorsionInclusion M (dvd_refl n) = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (n • 𝟙 M))).1
  simp

/-- Reflexive scalar divisibility gives the identity quotient reduction. -/
@[simp] theorem scalarCoinvariantReduction_refl :
    scalarCoinvariantReduction M (dvd_refl n) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (n • 𝟙 M))).1
  simp

/-- Successive scalar torsion inclusions retain the direct inclusion. -/
@[reassoc] theorem scalarTorsionInclusion_trans (h : n ∣ m) (j : m ∣ k) :
    scalarTorsionInclusion M h ≫ scalarTorsionInclusion M j =
      scalarTorsionInclusion M (dvd_trans h j) := by
  apply (cancel_mono (kernel.ι (k • 𝟙 M))).1
  simp [Category.assoc]

/-- Successive quotient reductions retain the direct reduction, in opposite order. -/
@[reassoc] theorem scalarCoinvariantReduction_trans (h : n ∣ m) (j : m ∣ k) :
    scalarCoinvariantReduction M j ≫ scalarCoinvariantReduction M h =
      scalarCoinvariantReduction M (dvd_trans h j) := by
  apply (cancel_epi (cokernel.π (k • 𝟙 M))).1
  simp [Category.assoc]

/-- Torsion inclusion commutes with an arbitrary original coefficient map. -/
@[reassoc] theorem scalarTorsionInclusion_naturality {N : C} (h : n ∣ m) (u : M ⟶ N) :
    scalarTorsionInclusion M h ≫ scalarTorsionMap m u =
      scalarTorsionMap n u ≫ scalarTorsionInclusion N h := by
  apply (cancel_mono (kernel.ι (m • 𝟙 N))).1
  simp [Category.assoc]

/-- Quotient reduction commutes with an arbitrary original coefficient map. -/
@[reassoc] theorem scalarCoinvariantReduction_naturality {N : C} (h : n ∣ m) (u : M ⟶ N) :
    scalarCoinvariantReduction M h ≫ scalarCoinvariantMap n u =
      scalarCoinvariantMap m u ≫ scalarCoinvariantReduction N h := by
  apply (cancel_epi (cokernel.π (m • 𝟙 M))).1
  simp [Category.assoc]

end CategoryTheory.ShortComplex
