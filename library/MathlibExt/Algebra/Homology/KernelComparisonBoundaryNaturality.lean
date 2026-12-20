/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonConnectingBoundary

/-!
# Naturality of the quotient-kernel boundary chart

Every morphism of complete six-term sequences induces both the quotient and the kernel map
at the connecting boundary. The canonical chart identifies them. This applies to source-square
and coefficient maps, and to diagrams whose original source categories have different universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vC' uC' vD' uD' vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {C' : Type uC'} [Category.{vC'} C'] [Abelian C']
  {D' : Type uD'} [Category.{vD'} D'] [Abelian D']
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  (F' : C' ⥤ D') [F'.Additive] (G' : D' ⥤ E) [G'.Additive]
  {X Y : C} (f : X ⟶ Y) {X' Y' : C'} (f' : X' ⟶ Y')
  [PreservesColimit (parallelPair (kernelComparison f F) 0) G]
  [PreservesColimit (parallelPair (kernelComparison f' F') 0) G']
  (φ : F.kernelComparisonSixTermSequence G f ⟶ F'.kernelComparisonSixTermSequence G' f')

local notation "V" => F.kernelComparisonRightKernelMap G f
local notation "V'" => F'.kernelComparisonRightKernelMap G' f'
local notation "S" => F.kernelComparisonErrorComposition G f
local notation "S'" => F'.kernelComparisonErrorComposition G' f'
local notation "φ₁" => φ.app ⟨1, by decide⟩
local notation "φ₂" => φ.app ⟨2, by decide⟩
local notation "φ₃" => φ.app ⟨3, by decide⟩
local notation "φ₄" => φ.app ⟨4, by decide⟩
local notation "hV" => φ.naturality (homOfLE (show (1 : Fin 6) ≤ 2 by decide))
local notation "hδ" => φ.naturality (homOfLE (show (2 : Fin 6) ≤ 3 by decide))
local notation "hS" => φ.naturality (homOfLE (show (3 : Fin 6) ≤ 4 by decide))
local notation "q" => cokernel.map V V' φ₁ φ₂ hV
local notation "k" => kernel.map S.f S'.f φ₃ φ₄ hS

/-- The connecting lift commutes with the induced kernel boundary map. -/
theorem kernelComparisonConnectingLift_naturality :
    F.kernelComparisonConnectingLift G f ≫ k =
      φ₂ ≫ F'.kernelComparisonConnectingLift G' f' := by
  apply (cancel_mono (kernel.ι S'.f)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι_assoc,
    F.kernelComparisonConnectingLift_ι_assoc, F'.kernelComparisonConnectingLift_ι]
  exact hδ

/-- The quotient and kernel maps agree through the canonical connecting-boundary charts. -/
theorem kernelComparisonConnectingBoundaryIso_naturality :
    (F.kernelComparisonConnectingBoundaryIso G f).hom ≫ k =
      q ≫ (F'.kernelComparisonConnectingBoundaryIso G' f').hom := by
  apply (cancel_mono (kernel.ι S'.f)).1
  apply (cancel_epi (cokernel.π V)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι_assoc,
    F.kernelComparisonConnectingBoundaryIso_π_ι_assoc, cokernel.map,
    cokernel.π_desc_assoc, F'.kernelComparisonConnectingBoundaryIso_π_ι]
  exact hδ

/-- Universal boundary descents respect every morphism of complete comparison sequences. -/
theorem kernelComparisonConnectingDesc_naturality {T T' : E}
    (l : kernel (kernelComparison (F.map f) G) ⟶ T) (hl : V ≫ l = 0)
    (l' : kernel (kernelComparison (F'.map f') G') ⟶ T') (hl' : V' ≫ l' = 0)
    (t : T ⟶ T') (ht : l ≫ t = φ₂ ≫ l') :
    F.kernelComparisonConnectingDesc G f l hl ≫ t =
      k ≫ F'.kernelComparisonConnectingDesc G' f' l' hl' := by
  apply (cancel_epi (F.kernelComparisonConnectingLift G f)).1
  rw [← Category.assoc, F.kernelComparisonConnectingLift_desc, ht,
    ← Category.assoc, F.kernelComparisonConnectingLift_naturality G F' G' f f' φ,
    Category.assoc, F'.kernelComparisonConnectingLift_desc]

end CategoryTheory.Functor
