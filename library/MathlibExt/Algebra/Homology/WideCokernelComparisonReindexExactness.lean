/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonExactness
public import MathlibExt.Algebra.Homology.WideJointCokernelReindex
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Actual surjective image coverage preserves native quotient-row homology

The native coproduct reindex map is epic under actual surjective coverage.
The original wide-quotient coverage map is an isomorphism. Their native row
map preserves exactness and homology while retaining every original image
and its quotient direction. Repeated images need no coproduct-reindex Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w w' uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {J : Type w'}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  (r : J → I)
  [HasWidePushout X (fun j => (Q (r j)).pt) (fun j => (Q (r j)).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun j => F.obj (Y (r j)))]

/-- Actual surjective image coverage makes the original native coproduct reindex epic. -/
theorem wideComparisonCoproductReindex_epi (hr : Function.Surjective r) :
    Epi (Sigma.map' r (fun j => 𝟙 (F.obj (Y (r j))))) where
  left_cancellation a b hab := by
    apply Sigma.hom_ext
    intro i
    obtain ⟨j, rfl⟩ := hr i
    have h := congrArg (fun m => Sigma.ι (fun j => F.obj (Y (r j))) j ≫ m) hab
    simpa only [← Category.assoc, Sigma.ι_comp_map', Category.id_comp] using h

/-- Original image coverage gives the actual native quotient comparison-row map. -/
def wideCokernelComparisonRowReindex (hQ : ∀ i, IsColimit (Q i)) :
    wideCokernelComparisonRow F (fun j => f (r j)) (fun j => Q (r j)) ⟶
      wideCokernelComparisonRow F f Q where
  τ₁ := Sigma.map' r (fun j => 𝟙 (F.obj (Y (r j))))
  τ₂ := 𝟙 (F.obj X)
  τ₃ := F.map (wideJointCokernelReindex f Q r hQ)
  comm₁₂ := by
    change Sigma.map' r (fun j => 𝟙 _) ≫ Sigma.desc (fun i => F.map (f i)) =
      Sigma.desc (fun j => F.map (f (r j))) ≫ 𝟙 _
    rw [Category.comp_id]
    apply Sigma.hom_ext
    intro j
    calc
      Sigma.ι _ j ≫ (Sigma.map' r (fun j => 𝟙 _) ≫ Sigma.desc _) = F.map (f (r j)) := by
        rw [← Category.assoc, Sigma.ι_comp_map', Category.id_comp,
          Sigma.ι_comp_desc]
      _ = Sigma.ι _ j ≫ Sigma.desc (fun j => F.map (f (r j))) := by
        rw [Sigma.ι_comp_desc]
  comm₂₃ := by
    change 𝟙 _ ≫ F.map (wideJointCokernelπ f Q) =
      F.map (wideJointCokernelπ (fun j => f (r j)) (fun j => Q (r j))) ≫
        F.map (wideJointCokernelReindex f Q r hQ)
    rw [Category.id_comp, ← F.map_comp, wideJointCokernelπ_reindex]

/-- Actual image coverage preserves native exactness of the original quotient comparison row. -/
theorem wideCokernelComparisonRowReindex_exact_iff (hQ : ∀ i, IsColimit (Q i))
    (hr : Function.Surjective r) :
    (wideCokernelComparisonRow F (fun j => f (r j)) (fun j => Q (r j))).Exact ↔
      (wideCokernelComparisonRow F f Q).Exact := by
  letI : IsIso (wideJointCokernelReindex f Q r hQ) :=
    inferInstanceAs (IsIso (wideJointCokernelCoverIso f Q r hQ hr).hom)
  let a := wideCokernelComparisonRowReindex F f Q r hQ
  letI : Epi a.τ₁ := wideComparisonCoproductReindex_epi F r hr
  letI : IsIso a.τ₂ := by dsimp only [a, wideCokernelComparisonRowReindex]; infer_instance
  letI : Mono a.τ₃ := by dsimp only [a, wideCokernelComparisonRowReindex]; infer_instance
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono a

section Homology

variable [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow F (fun j => f (r j)) (fun j => Q (r j))).HasHomology]

/-- Actual image coverage earns an isomorphism of original native quotient-row homology. -/
theorem wideCokernelComparisonRowReindex_homology_isIso (hQ : ∀ i, IsColimit (Q i))
    (hr : Function.Surjective r) :
    IsIso (ShortComplex.homologyMap (wideCokernelComparisonRowReindex F f Q r hQ)) := by
  letI : IsIso (wideJointCokernelReindex f Q r hQ) :=
    inferInstanceAs (IsIso (wideJointCokernelCoverIso f Q r hQ hr).hom)
  let a := wideCokernelComparisonRowReindex F f Q r hQ
  letI : Epi a.τ₁ := wideComparisonCoproductReindex_epi F r hr
  letI : IsIso a.τ₂ := by dsimp only [a, wideCokernelComparisonRowReindex]; infer_instance
  letI : Mono a.τ₃ := by dsimp only [a, wideCokernelComparisonRowReindex]; infer_instance
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono a

end Homology

section MonicComparison

variable [Preadditive D]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun j => F.map (f (r j))))]
  [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow F (fun j => f (r j)) (fun j => Q (r j))).HasHomology]

/-- Actual original image coverage preserves monicity of the native quotient comparison. -/
theorem wideJointCokernelComparison_reindex_mono_iff (hQ : ∀ i, IsColimit (Q i))
    (hr : Function.Surjective r) :
    Mono (wideJointCokernelComparison F (fun j => f (r j)) (fun j => Q (r j))) ↔
      Mono (wideJointCokernelComparison F f Q) :=
  (wideCokernelComparisonRow_exact_iff_mono F (fun j => f (r j)) (fun j => Q (r j))).symm.trans
    ((wideCokernelComparisonRowReindex_exact_iff F f Q r hQ hr).trans
      (wideCokernelComparisonRow_exact_iff_mono F f Q))

end MonicComparison

end CategoryTheory.Limits.JointEquations

