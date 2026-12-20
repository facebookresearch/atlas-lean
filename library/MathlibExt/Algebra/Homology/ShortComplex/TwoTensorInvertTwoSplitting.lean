/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorCoefficientTorsion
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Actual coefficient splittings when two is a unit

If two is a unit in the coefficient ring, scaling the mapped
symmetrization and unshuffle by its inverse gives a native splitting of
the mapped wedge-kernel short complex. Its kernel, cokernel and middle
homology defects vanish. The original ring is not required to invert two,
and the coefficient functor is any additive functor to these modules.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uS vS uA

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]
  (S : Type uS) [CommRing S]
  (F : ModuleCat.{max uR uM} R ⥤ ModuleCat.{vS} S) [F.Additive]

private theorem inverse_two_mul (u : Sˣ) (hu : (u : S) = 2) :
    (↑u⁻¹ : S) * (2 : S) = 1 := by
  rw [← hu]
  simp

private theorem eq_zero_of_unit_two_smul
    {A : Type uA} [AddCommGroup A] [Module S A]
    (u : Sˣ) (hu : (u : S) = 2) (x : A) (hx : (2 : S) • x = 0) : x = 0 := by
  calc
    x = (↑u⁻¹ : S) • ((2 : S) • x) := by
      rw [smul_smul, inverse_two_mul S u hu, one_smul]
    _ = 0 := by rw [hx, smul_zero]

/-- Inverting two in the coefficient ring gives an actual native splitting.

\(r=2^{-1}F(\sigma_M),\quad s=2^{-1}F(\delta_M)\).

Source: derived here. -/
def twoTensorCoefficientSplitting (u : Sˣ) (hu : (u : S) = 2) :
    ((twoTensorKernelComplex R M).map F).Splitting where
  r := (↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₁
  s := (↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₂
  f_r := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id]
    apply LinearMap.ext
    intro x
    change (↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₁
      (((twoTensorKernelComplex R M).map F).f x) = x
    rw [mappedKernelTwo_first R M S F, smul_smul, inverse_two_mul S u hu, one_smul]
  s_g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id]
    apply LinearMap.ext
    intro x
    change ((twoTensorKernelComplex R M).map F).g.hom
      ((↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₂ x) = x
    rw [map_smul, mappedKernelTwo_last R M S F, smul_smul,
      inverse_two_mul S u hu, one_smul]
  id := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_smul, ModuleCat.hom_id]
    apply LinearMap.ext
    intro x
    change ((twoTensorKernelComplex R M).map F).f.hom
        ((↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₁ x) +
      (↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₂
        (((twoTensorKernelComplex R M).map F).g x) = x
    rw [map_smul, ← smul_add]
    have h : ((twoTensorKernelComplex R M).map F).f
          ((twoTensorKernelHomotopy_map R M F).h₁ x) +
        (twoTensorKernelHomotopy_map R M F).h₂
          (((twoTensorKernelComplex R M).map F).g x) = (2 : S) • x :=
      (add_comm _ _).trans (mappedKernelTwo_middle R M S F x)
    rw [h, smul_smul, inverse_two_mul S u hu, one_smul]

/-- The first coefficient map has zero kernel when two is invertible.

\(F(i_M)(x)=0\Longrightarrow x=0\quad(2\in S^\times)\).

Source: derived here. -/
theorem mappedKernel_first_eq_zero_of_unit_two (u : Sˣ) (hu : (u : S) = 2)
    (x : ((twoTensorKernelComplex R M).map F).X₁)
    (hx : ((twoTensorKernelComplex R M).map F).f x = 0) : x = 0 :=
  eq_zero_of_unit_two_smul S u hu x (mappedKernel_first_two_torsion R M S F x hx)

/-- Every final coefficient class is zero in the actual cokernel when two is invertible.

\([x]=0\text{ in }\operatorname{coker}F(\mu_M)\quad(2\in S^\times)\).

Source: derived here. -/
theorem mappedKernel_last_class_eq_zero_of_unit_two (u : Sˣ) (hu : (u : S) = 2)
    (x : ((twoTensorKernelComplex R M).map F).X₃) :
    (LinearMap.range ((twoTensorKernelComplex R M).map F).g.hom).mkQ x = 0 :=
  eq_zero_of_unit_two_smul S u hu _ (mappedKernel_last_cokernel_two_torsion R M S F x)

/-- Every mapped homology class vanishes when two is invertible in the coefficient ring.

\(h=0\quad(h\in H(F(K_M)),\ 2\in S^\times)\).

Source: derived here. -/
theorem mappedKernel_homology_eq_zero_of_unit_two
    [((twoTensorKernelComplex R M).map F).HasHomology]
    (u : Sˣ) (hu : (u : S) = 2) (x : ((twoTensorKernelComplex R M).map F).homology) : x = 0 :=
  eq_zero_of_unit_two_smul S u hu x (mappedKernel_homology_two_torsion R M S F x)

/-- The mapped wedge-kernel complex is exact when the coefficient ring inverts two.

\(F(K_M)\text{ is exact}\quad(2\in S^\times)\).

Source: derived here. -/
theorem mappedKernel_exact_of_unit_two (u : Sˣ) (hu : (u : S) = 2) :
    ((twoTensorKernelComplex R M).map F).Exact :=
  (twoTensorCoefficientSplitting R M S F u hu).exact

end exteriorPower
