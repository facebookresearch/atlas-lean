/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorInvertTwoSplitting

/-!
# Naturality in the additive coefficient functor

An arbitrary natural transformation of additive coefficient functors
commutes with the symmetrization and unshuffle components of the
two-homotopy. When two is invertible in a module coefficient ring, it also
commutes with the two maps of the constructed splitting. No component of
the natural transformation is required to be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uC vC uS vS

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

section Preadditive

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (F G : ModuleCat.{max uR uM} R ⥤ C) [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- The first coefficient homotopy map commutes with every natural transformation.

\(G(\sigma_M)\circ\tau_2=\tau_1\circ F(\sigma_M)\).

Source: derived here. -/
theorem coefficientNatTrans_symmetrization :
    ((twoTensorKernelComplex R M).mapNatTrans τ).τ₂ ≫
        (twoTensorKernelHomotopy_map R M G).h₁ =
      (twoTensorKernelHomotopy_map R M F).h₁ ≫
        ((twoTensorKernelComplex R M).mapNatTrans τ).τ₁ := by
  change τ.app (twoTensorKernelComplex R M).X₂ ≫
      G.map (twoTensorKernelHomotopy R M).h₁ =
    F.map (twoTensorKernelHomotopy R M).h₁ ≫ τ.app (twoTensorKernelComplex R M).X₁
  exact (τ.naturality (twoTensorKernelHomotopy R M).h₁).symm

/-- The second coefficient homotopy map commutes with every natural transformation.

\(G(\delta_M)\circ\tau_3=\tau_2\circ F(\delta_M)\).

Source: derived here. -/
theorem coefficientNatTrans_unshuffle :
    ((twoTensorKernelComplex R M).mapNatTrans τ).τ₃ ≫
        (twoTensorKernelHomotopy_map R M G).h₂ =
      (twoTensorKernelHomotopy_map R M F).h₂ ≫
        ((twoTensorKernelComplex R M).mapNatTrans τ).τ₂ := by
  change τ.app (twoTensorKernelComplex R M).X₃ ≫
      G.map (twoTensorKernelHomotopy R M).h₂ =
    F.map (twoTensorKernelHomotopy R M).h₂ ≫ τ.app (twoTensorKernelComplex R M).X₂
  exact (τ.naturality (twoTensorKernelHomotopy R M).h₂).symm

end Preadditive

section Modules

variable (S : Type uS) [CommRing S]
  (F G : ModuleCat.{max uR uM} R ⥤ ModuleCat.{vS} S) [F.Additive] [G.Additive]
  (τ : F ⟶ G) (u : Sˣ) (hu : (u : S) = 2)

/-- The constructed retraction commutes with arbitrary coefficient natural transformations.

\(r_G\circ\tau_2=\tau_1\circ r_F\quad(2\in S^\times)\).

Source: derived here. -/
theorem coefficientNatTrans_splitting_r :
    ((twoTensorKernelComplex R M).mapNatTrans τ).τ₂ ≫
        (twoTensorCoefficientSplitting R M S G u hu).r =
      (twoTensorCoefficientSplitting R M S F u hu).r ≫
        ((twoTensorKernelComplex R M).mapNatTrans τ).τ₁ := by
  change ((twoTensorKernelComplex R M).mapNatTrans τ).τ₂ ≫
      (↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M G).h₁ =
    ((↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₁) ≫
      ((twoTensorKernelComplex R M).mapNatTrans τ).τ₁
  rw [Linear.comp_smul, Linear.smul_comp, coefficientNatTrans_symmetrization R M F G τ]

/-- The constructed section commutes with arbitrary coefficient natural transformations.

\(s_G\circ\tau_3=\tau_2\circ s_F\quad(2\in S^\times)\).

Source: derived here. -/
theorem coefficientNatTrans_splitting_s :
    ((twoTensorKernelComplex R M).mapNatTrans τ).τ₃ ≫
        (twoTensorCoefficientSplitting R M S G u hu).s =
      (twoTensorCoefficientSplitting R M S F u hu).s ≫
        ((twoTensorKernelComplex R M).mapNatTrans τ).τ₂ := by
  change ((twoTensorKernelComplex R M).mapNatTrans τ).τ₃ ≫
      (↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M G).h₂ =
    ((↑u⁻¹ : S) • (twoTensorKernelHomotopy_map R M F).h₂) ≫
      ((twoTensorKernelComplex R M).mapNatTrans τ).τ₂
  rw [Linear.comp_smul, Linear.smul_comp, coefficientNatTrans_unshuffle R M F G τ]

end Modules

end exteriorPower
