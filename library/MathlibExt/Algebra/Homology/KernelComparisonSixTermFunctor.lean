/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermNaturality

/-!
# The functor of signed six-term comparison sequences

Source squares form a functor from the original arrow category to six-term sequences. The
connecting maps assemble into a natural transformation from the second-comparison kernel
functor to the mapped first-comparison cokernel functor. Arbitrary diagrams may then use ordinary
functor composition and whiskering; no bound on the original indexing category is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {E : Type uE} [Category.{vE} E] [Abelian E]

private theorem sixTermKernelMap_comp {A₀ A₁ A₂ B₀ B₁ B₂ : E}
    (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (p₀ : A₀ ⟶ A₁) (q₀ : B₀ ⟶ B₁) (w₀ : f₀ ≫ q₀ = p₀ ≫ f₁)
    (p₁ : A₁ ⟶ A₂) (q₁ : B₁ ⟶ B₂) (w₁ : f₁ ≫ q₁ = p₁ ≫ f₂) :
    kernel.map f₀ f₁ p₀ q₀ w₀ ≫ kernel.map f₁ f₂ p₁ q₁ w₁ =
      kernel.map f₀ f₂ (p₀ ≫ p₁) (q₀ ≫ q₁) (by cat_disch) := by
  apply (cancel_mono (kernel.ι f₂)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [∀ x : Arrow C, PreservesColimit (parallelPair (kernelComparison x.hom F) 0) G]

/-- The signed six-term construction is functorial in every original commuting arrow square. -/
def kernelComparisonSixTermFunctor : Arrow C ⥤ ComposableArrows E 5 where
  obj x := F.kernelComparisonSixTermSequence G x.hom
  map s := F.kernelComparisonSixTermMap G s
  map_id x := by
    ext i
    fin_cases i <;>
      simp [kernelComparisonSixTermMap, Functor.mapArrow, kernel.map_id]
  map_comp {x y z} s t := by
    have hk := sixTermKernelMap_comp x.hom y.hom z.hom
      s.left s.right s.w.symm t.left t.right t.w.symm
    have hkF := sixTermKernelMap_comp (F.map x.hom) (F.map y.hom) (F.map z.hom)
      (F.map s.left) (F.map s.right) (by rw [← F.map_comp, s.w.symm, F.map_comp])
      (F.map t.left) (F.map t.right) (by rw [← F.map_comp, t.w.symm, F.map_comp])
    have hkFG := sixTermKernelMap_comp ((F ⋙ G).map x.hom) ((F ⋙ G).map y.hom)
      ((F ⋙ G).map z.hom) ((F ⋙ G).map s.left) ((F ⋙ G).map s.right)
      (by rw [← (F ⋙ G).map_comp, s.w.symm, (F ⋙ G).map_comp])
      ((F ⋙ G).map t.left) ((F ⋙ G).map t.right)
      (by rw [← (F ⋙ G).map_comp, t.w.symm, (F ⋙ G).map_comp])
    ext i
    fin_cases i <;>
      simp only [kernelComparisonSixTermMap, Functor.mapArrow, Arrow.comp_left,
        Arrow.comp_right, ← hk, ← hkF, ← hkFG, Functor.map_comp, sixTermKernelMap_comp]

/-- The second-comparison kernels are obtained by evaluating the complete sequence at degree two. -/
def kernelComparisonSecondKernelFunctor : Arrow C ⥤ E :=
  F.kernelComparisonSixTermFunctor G ⋙ (evaluation (Fin 6) E).obj 2

/-- The signed connecting maps form a natural transformation
to the mapped first-cokernel functor. -/
def kernelComparisonConnectingNatTrans :
    F.kernelComparisonSecondKernelFunctor G ⟶ F.kernelComparisonCokernelFunctor ⋙ G where
  app x := F.kernelComparisonConnectingMap G x.hom
  naturality {x y} s := by
    change kernel.map (kernelComparison (F.map x.hom) G) (kernelComparison (F.map y.hom) G)
        (G.map (kernel.map (F.map x.hom) (F.map y.hom) (F.map s.left) (F.map s.right)
          (by rw [← F.map_comp, s.w.symm, F.map_comp])))
        (kernel.map ((F ⋙ G).map x.hom) ((F ⋙ G).map y.hom)
          ((F ⋙ G).map s.left) ((F ⋙ G).map s.right)
          (by rw [← (F ⋙ G).map_comp, s.w.symm, (F ⋙ G).map_comp])) _ ≫
        F.kernelComparisonConnectingMap G y.hom =
      F.kernelComparisonConnectingMap G x.hom ≫ G.map (F.kernelComparisonCokernelFunctor.map s)
    exact (F.kernelComparisonConnectingMap_source_square G s).symm

/-- Every component of the connecting transformation retains the native negative sign. -/
theorem kernelComparisonConnectingNatTrans_app (x : Arrow C) :
    (F.kernelComparisonConnectingNatTrans G).app x =
      -kernel.ι (kernelComparison (F.map x.hom) G) ≫
        G.map (cokernel.π (kernelComparison x.hom F)) := rfl

/-- The fourth term is the original comparison-cokernel object mapped by `G`. -/
theorem kernelComparisonSixTermFunctor_obj_three (x : Arrow C) :
    ((F.kernelComparisonSixTermFunctor G).obj x).obj' 3 =
      G.obj (cokernel (kernelComparison x.hom F)) := rfl

/-- The fourth component of a sequence map is the mapped first-cokernel functor map. -/
theorem kernelComparisonSixTermFunctor_map_three {x y : Arrow C} (s : x ⟶ y) :
    ((F.kernelComparisonSixTermFunctor G).map s).app ⟨3, by decide⟩ =
      G.map (F.kernelComparisonCokernelFunctor.map s) := rfl

end CategoryTheory.Functor
