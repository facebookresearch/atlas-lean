/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermSequence
public import MathlibExt.Algebra.Category.ModuleCat.TensorKernelErrorComposition

/-!
# Tensor association of the full six-term comparison sequence

The tensor associator identifies the composite coefficient functor with tensoring by `Q ⊗ P`.
It transports both central comparison defects in the six-term sequence. The signed connecting
component, the outer kernel defect and the mapped first-cokernel object remain the same data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uQ uP

namespace ModuleCat

open CategoryTheory Limits
open CategoryTheory.Functor

variable {R : Type uR} [CommRing R]
  (Q : Type uQ) [AddCommGroup Q] [Module R Q]
  (P : Type uP) [AddCommGroup P] [Module R P]
  {M N : ModuleCat.{uM} R} (f : M ⟶ N)

local notation "F" => rightTensorFunctor (R := R) (uM := uM) Q
local notation "G" => rightTensorFunctor (R := R) (uM := max uM uQ) P
local notation "H" => rightTensorFunctor (R := R) (uM := uM) (Q ⊗[R] P)
local notation "e" => rightTensorAssocNatIso (R := R) (uM := uM) Q P
local notation "c" => kernelComparison f (F ⋙ G)
local notation "h" => kernelComparison f H
local notation "S" => F.kernelComparisonErrorComposition G f

/-- The tensor associator induces an isomorphism of the intermediate mapped-arrow kernels. -/
def rightTensorMappedKernelAssocIso :
    kernel ((F ⋙ G).map f) ≅ kernel (H.map f) :=
  kernel.mapIso (f := (F ⋙ G).map f) (H.map f) (e.app M) (e.app N) (e.hom.naturality f)

/-- Tensor association identifies the central kernel-comparison defects by an earned square. -/
def rightTensorCompositeComparisonKernelIso : kernel c ≅ kernel h :=
  kernel.mapIso (f := c) h (e.app (kernel f)) (rightTensorMappedKernelAssocIso Q P f)
    (kernelComparison_target_naturality f (F ⋙ G) H e.hom).symm

/-- The central kernel chart respects its original comparison-kernel inclusion. -/
@[reassoc]
theorem rightTensorCompositeComparisonKernelIso_ι :
    (rightTensorCompositeComparisonKernelIso Q P f).hom ≫ kernel.ι h =
      kernel.ι c ≫ (e.app (kernel f)).hom := by
  simp only [rightTensorCompositeComparisonKernelIso, kernel.mapIso_hom,
    kernel.map, kernel.lift_ι]

/-- Tensor association identifies the central cokernel-comparison defects naturally. -/
def rightTensorCompositeComparisonCokernelIso : cokernel c ≅ cokernel h :=
  (CategoryTheory.Functor.kernelComparisonCokernelCoefficientNatIso
    (F := F ⋙ G) (F' := H) e).app (Arrow.mk f)

local notation "K" => rightTensorCompositeComparisonKernelIso Q P f
local notation "J" => rightTensorCompositeComparisonCokernelIso Q P f

/-- The six-term sequence can be read using the single combined tensor coefficient. -/
def rightTensorAssociatedSixTermSequence :
    ComposableArrows (ModuleCat.{max uM uQ uP} R) 5 :=
  .mk₅ (F.kernelComparisonLeftKernelMap G f ≫ K.hom)
    (K.inv ≫ F.kernelComparisonRightKernelMap G f)
    (F.kernelComparisonConnectingMap G f) (S.f ≫ J.hom) (J.inv ≫ S.g)

/-- The full associated sequence is isomorphic to the original two-functor sequence. -/
def rightTensorAssociatedSixTermIso :
    F.kernelComparisonSixTermSequence G f ≅ rightTensorAssociatedSixTermSequence Q P f :=
  ComposableArrows.isoMk₅ (Iso.refl _) K (Iso.refl _) (Iso.refl _) J (Iso.refl _)
    (by simp only [kernelComparisonSixTermSequence, rightTensorAssociatedSixTermSequence,
      Category.id_comp])
    (by simp only [kernelComparisonSixTermSequence, rightTensorAssociatedSixTermSequence,
      Category.comp_id, Iso.hom_inv_id_assoc])
    (by simp only [kernelComparisonSixTermSequence, rightTensorAssociatedSixTermSequence,
      Category.comp_id, Category.id_comp])
    (by simp only [kernelComparisonSixTermSequence, rightTensorAssociatedSixTermSequence,
      Category.id_comp])
    (by simp only [kernelComparisonSixTermSequence, rightTensorAssociatedSixTermSequence,
      Category.comp_id, Iso.hom_inv_id_assoc])

/-- The associated six-term sequence is exact with no flatness hypothesis. -/
theorem rightTensorAssociatedSixTermSequence_exact :
    (rightTensorAssociatedSixTermSequence Q P f).Exact :=
  ComposableArrows.exact_of_iso (rightTensorAssociatedSixTermIso Q P f)
    (F.kernelComparisonSixTermSequence_exact G f)

/-- The outer kernel map remains monic under tensor association. -/
instance rightTensorAssociatedSixTermSequence_first_mono :
    Mono ((rightTensorAssociatedSixTermSequence Q P f).map' 0 1) := by
  change Mono (F.kernelComparisonLeftKernelMap G f ≫ K.hom)
  infer_instance

/-- The outer cokernel map remains epic under tensor association. -/
instance rightTensorAssociatedSixTermSequence_last_epi :
    Epi ((rightTensorAssociatedSixTermSequence Q P f).map' 4 5) := by
  change Epi (J.inv ≫ S.g)
  letI : Epi S.g := F.kernelComparisonErrorComposition_epi_g G f
  infer_instance

/-- Tensor association preserves the signed connecting component literally. -/
theorem rightTensorAssociatedSixTermSequence_connecting :
    (rightTensorAssociatedSixTermSequence Q P f).map' 2 3 =
      -kernel.ι (kernelComparison (F.map f) G) ≫
        G.map (cokernel.π (kernelComparison f F)) := rfl

end ModuleCat
