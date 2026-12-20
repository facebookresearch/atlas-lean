/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermSequence

/-!
# Source-square naturality of the full comparison sequence

A morphism of original arrows induces maps on all three comparison kernels and all three
comparison cokernels. These maps commute with the signed connecting component. The fourth
component is the image under `G` of the first comparison-cokernel functor map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  {x y : Arrow C} (s : x ⟶ y)

local notation "κx" => kernelComparison x.hom F
local notation "κy" => kernelComparison y.hom F
local notation "ax" => G.map κx
local notation "ay" => G.map κy
local notation "bx" => kernelComparison (F.map x.hom) G
local notation "byy" => kernelComparison (F.map y.hom) G
local notation "cx" => kernelComparison x.hom (F ⋙ G)
local notation "cy" => kernelComparison y.hom (F ⋙ G)
local notation "k" => kernel.map x.hom y.hom s.left s.right s.w.symm
local notation "kF" => kernel.map (F.map x.hom) (F.map y.hom) (F.map s.left)
  (F.map s.right) (by rw [← F.map_comp, s.w.symm, F.map_comp])
local notation "kFG" => kernel.map ((F ⋙ G).map x.hom) ((F ⋙ G).map y.hom)
  ((F ⋙ G).map s.left) ((F ⋙ G).map s.right)
  (by rw [← (F ⋙ G).map_comp, s.w.symm, (F ⋙ G).map_comp])
local notation "u" => kernel.map ax ay (G.map (F.map k)) (G.map kF) (by
  rw [← G.map_comp,
    kernelComparison_comp_kernel_map x.hom F y.hom s.left s.right s.w.symm, G.map_comp])
local notation "v" => kernel.map cx cy (G.map (F.map k)) kFG
  (kernelComparison_comp_kernel_map x.hom (F ⋙ G) y.hom s.left s.right s.w.symm)
local notation "w" => kernel.map bx byy (G.map kF) kFG
  (kernelComparison_comp_kernel_map (F.map x.hom) G (F.map y.hom)
    (F.map s.left) (F.map s.right) (by rw [← F.map_comp, s.w.symm, F.map_comp]))
local notation "r" => G.map (F.kernelComparisonCokernelFunctor.map s)
local notation "t" => (F ⋙ G).kernelComparisonCokernelFunctor.map s
local notation "z" => G.kernelComparisonCokernelFunctor.map (F.mapArrow.map s)

/-- The mapped first quotient projection commutes with its source-square cokernel map. -/
@[reassoc]
theorem kernelComparisonSixTerm_mappedProjection_square :
    G.map (cokernel.π κx) ≫ r = G.map kF ≫ G.map (cokernel.π κy) := by
  rw [← G.map_comp, F.kernelComparisonCokernelFunctor_map_π, G.map_comp]

/-- The last quotient projection commutes with the mapped original arrow square. -/
@[reassoc]
theorem kernelComparisonSixTerm_lastProjection_square :
    cokernel.π bx ≫ z = kFG ≫ cokernel.π byy :=
  G.kernelComparisonCokernelFunctor_map_π (F.mapArrow.map s)

/-- The signed connecting morphism commutes with the kernel and cokernel source-square maps. -/
theorem kernelComparisonConnectingMap_source_square :
    F.kernelComparisonConnectingMap G x.hom ≫ r =
      w ≫ F.kernelComparisonConnectingMap G y.hom := by
  simp only [kernelComparisonConnectingMap, Preadditive.comp_neg, Preadditive.neg_comp,
    Category.assoc, kernel.map, kernel.lift_ι_assoc]
  rw [← G.map_comp, F.kernelComparisonCokernelFunctor_map_π, G.map_comp]

variable [PreservesColimit (parallelPair κx 0) G]
  [PreservesColimit (parallelPair κy 0) G]

/-- An original arrow square gives a morphism of complete six-term comparison sequences. -/
def kernelComparisonSixTermMap :
    F.kernelComparisonSixTermSequence G x.hom ⟶
      F.kernelComparisonSixTermSequence G y.hom :=
  ComposableArrows.homMk₅ u v w r t z
    (by
      apply (cancel_mono (kernel.ι cy)).1
      simp only [kernelComparisonSixTermSequence, Category.assoc,
        kernelComparisonLeftKernelMap, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
        Category.comp_id, Category.id_comp])
    (by
      apply (cancel_mono (kernel.ι byy)).1
      simp only [kernelComparisonSixTermSequence, Category.assoc,
        kernelComparisonRightKernelMap, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc])
    (F.kernelComparisonConnectingMap_source_square G s)
    (by
      letI : Epi (G.map (cokernel.π κx)) := by
        rw [← π_comp_cokernelComparison κx G]
        infer_instance
      apply (cancel_epi (G.map (cokernel.π κx))).1
      change G.map (cokernel.π κx) ≫
          ((F.kernelComparisonErrorComposition G x.hom).f ≫ t) =
        G.map (cokernel.π κx) ≫ (r ≫ (F.kernelComparisonErrorComposition G y.hom).f)
      rw [← Category.assoc, F.kernelComparisonErrorComposition_f_π, Category.assoc,
        (F ⋙ G).kernelComparisonCokernelFunctor_map_π, ← Category.assoc,
        F.kernelComparisonSixTerm_mappedProjection_square, Category.assoc,
        F.kernelComparisonErrorComposition_f_π, ← Category.assoc]
      exact congrArg (fun q => q ≫ cokernel.π cy)
        (kernelComparison_comp_kernel_map (F.map x.hom) G (F.map y.hom)
          (F.map s.left) (F.map s.right) (by rw [← F.map_comp, s.w.symm, F.map_comp])))
    (by
      apply (cancel_epi (cokernel.π cx)).1
      change cokernel.π cx ≫ ((F.kernelComparisonErrorComposition G x.hom).g ≫ z) =
        cokernel.π cx ≫ (t ≫ (F.kernelComparisonErrorComposition G y.hom).g)
      rw [← Category.assoc, F.kernelComparisonErrorComposition_g_π,
        F.kernelComparisonSixTerm_lastProjection_square, ← Category.assoc,
        (F ⋙ G).kernelComparisonCokernelFunctor_map_π, Category.assoc,
        F.kernelComparisonErrorComposition_g_π])

/-- The first component is the kernel map of the mapped first-comparison square. -/
@[simp]
theorem kernelComparisonSixTermMap_app_zero :
    (F.kernelComparisonSixTermMap G s).app 0 = u := rfl

/-- The connecting-source component is the kernel map of the second-comparison square. -/
@[simp]
theorem kernelComparisonSixTermMap_app_two :
    (F.kernelComparisonSixTermMap G s).app ⟨2, by decide⟩ = w := rfl

/-- The connecting-target component is the mapped first-cokernel functor map. -/
@[simp]
theorem kernelComparisonSixTermMap_app_three :
    (F.kernelComparisonSixTermMap G s).app ⟨3, by decide⟩ = r := rfl

/-- The last component is the second-cokernel functor map on the mapped original square. -/
@[simp]
theorem kernelComparisonSixTermMap_app_five :
    (F.kernelComparisonSixTermMap G s).app ⟨5, by decide⟩ = z := rfl

end CategoryTheory.Functor
