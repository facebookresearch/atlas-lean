/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import MathlibExt.Algebra.Homology.ConnesSBI.HomologyWindows
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum

/-! The canonical SBI subquotients retain nonzero integral classes and their maps. -/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

namespace MathlibExtTest.SBIHomologyWindows

private abbrev IntModule := ModuleCat.of ℤ ℤ

private def ordinaryTerm : ℕ → ModuleCat ℤ
  | 0 => IntModule
  | 1 => IntModule
  | _ + 2 => 0

/-- An exact diagram with zero connecting maps and identity periodicity. -/
private def integerDiagram : NatSBIDiagram (A := ModuleCat ℤ) where
  H := ordinaryTerm
  HC _ := IntModule
  I
    | 0 => 𝟙 IntModule
    | 1 => 𝟙 IntModule
    | _ + 2 => 0
  S _ := 𝟙 IntModule
  B _ := 0
  S_comp_B _ := comp_zero
  B_comp_I _ := zero_comp
  I_comp_S _ := zero_comp

private theorem integerDiagram_exact : integerDiagram.Exact where
  exact_SB n :=
    (ShortComplex.exact_iff_epi (ShortComplex.mk (integerDiagram.S n)
      (integerDiagram.B n) (integerDiagram.S_comp_B n)) rfl).2
      (inferInstance : Epi (𝟙 IntModule))
  exact_BI
    | 0 =>
      (ShortComplex.exact_iff_mono (ShortComplex.mk (integerDiagram.B 0)
        (integerDiagram.I 1) (integerDiagram.B_comp_I 0)) rfl).2
        (inferInstance : Mono (𝟙 IntModule))
    | n + 1 => by
      have hH : IsZero (integerDiagram.H ((n + 1) + 1)) := by
        change IsZero (0 : ModuleCat ℤ)
        exact isZero_zero (ModuleCat ℤ)
      exact ShortComplex.exact_of_isZero_X₂ (ShortComplex.mk (integerDiagram.B (n + 1))
        (integerDiagram.I ((n + 1) + 1)) (integerDiagram.B_comp_I (n + 1))) hH
  exact_IS n :=
    (ShortComplex.exact_iff_mono (ShortComplex.mk (integerDiagram.I (n + 2))
      (integerDiagram.S n) (integerDiagram.I_comp_S n)) rfl).2
      (inferInstance : Mono (𝟙 IntModule))

private theorem integerDiagram_boundary : integerDiagram.ConnectiveBoundary where
  isIso_I_zero := (inferInstance : IsIso (𝟙 IntModule))
  epi_I_one := (inferInstance : Epi (𝟙 IntModule))

/-- Multiplication by two on each term of the integral diagram. -/
private def timesTwo : integerDiagram ⟶ integerDiagram where
  hMap n := (2 : ℕ) • 𝟙 (integerDiagram.H n)
  hcMap n := (2 : ℕ) • 𝟙 (integerDiagram.HC n)
  I_naturality n := by
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
  S_naturality n := by
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
  B_naturality n := by
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

example : (integerDiagram.ordinaryHomologyShortComplex integerDiagram_exact 0).ShortExact :=
  integerDiagram.ordinaryHomologyShortComplex_shortExact integerDiagram_exact 0

example :
    (((integerDiagram.cyclicHomologyShortComplex integerDiagram_exact 0).g ≫
      kernel.ι (integerDiagram.B 0)).hom (1 : ℤ)) = (1 : ℤ) := by
  have h := integerDiagram.cyclicHomologyShortComplex_g_ι integerDiagram_exact 0
  exact congrArg (fun f : IntModule ⟶ IntModule => f.hom (1 : ℤ)) h

example :
    ((cokernel.π (integerDiagram.B 0) ≫
      (integerDiagram.cokernelBZeroIsoHCOne integerDiagram_exact integerDiagram_boundary).hom ≫
      timesTwo.hcMap 1).hom (1 : ℤ)) = (2 : ℤ) := by
  rw [integerDiagram.cokernelBZeroIsoHCOne_π_hom_assoc
      integerDiagram_exact integerDiagram_boundary]
  change ((𝟙 IntModule ≫ ((2 : ℕ) • 𝟙 IntModule)).hom (1 : ℤ)) = (2 : ℤ)
  rw [Category.id_comp]
  change ((2 : ℕ) • (1 : ℤ)) = (2 : ℤ)
  norm_num

section Presentation

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {P Q : ConnesSBIPresentation (A := A)}

example (F : P ⟶ Q) :
    P.cokernelBZeroIsoHCOne.hom ≫ F.hcMap 1 =
      F.toSBIHom.cokernelBZeroMap ≫ Q.cokernelBZeroIsoHCOne.hom :=
  F.cokernelBZeroIsoHCOne_naturality

end Presentation

end MathlibExtTest.SBIHomologyWindows

end
