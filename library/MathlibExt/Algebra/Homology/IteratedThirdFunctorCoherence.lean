/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdExactFunctorComparison
public import MathlibExt.Algebra.Homology.HeterogeneousJointFunctorCoherence

/-!
# Actual four-coefficient and functor coherence for three original equations

The third comparisons preserve all original coefficient squares. Their
identity, functor-composition and natural-transformation equations use
only the actual total inclusion or projection. Independent category
universes remain explicit, with no exactness or expected-Iso premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.Limits.JointEquations

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D] [HasBinaryProducts D] [HasBinaryCoproducts D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  [HasKernels E] [HasCokernels E] [HasBinaryProducts E] [HasBinaryCoproducts E]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z T X' Y' Z' T' : C}

/-- Four original coefficient squares commute with the actual third-kernel comparison. -/
theorem iteratedThirdKernelComparison_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    F.map (iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he) ≫
        iteratedThirdKernelComparison F b' c' e' =
      iteratedThirdKernelComparison F b c e ≫
        iteratedThirdKernelMap (F.map b) (F.map c) (F.map e)
          (F.map b') (F.map c') (F.map e') (F.map u) (F.map v) (F.map w) (F.map t)
          (mapJointSquare F b b' u v hb) (mapJointSquare F c c' u w hc)
          (mapJointSquare F e e' u t he) := by
  apply iteratedThirdKernel_hom_ext (F.map b') (F.map c') (F.map e')
  simp only [Category.assoc, iteratedThirdKernelComparison_ι,
    iteratedThirdKernelComparison_ι_assoc, iteratedThirdKernelMap_ι,
    iteratedThirdKernelMap_ι_assoc, ← F.map_comp]

/-- Four original image squares commute with the actual third-cokernel comparison. -/
theorem iteratedThirdCokernelComparison_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernelMap (F.map b) (F.map c) (F.map e)
        (F.map b') (F.map c') (F.map e') (F.map u) (F.map v) (F.map w) (F.map t)
        (mapJointSquare F b b' v u hb) (mapJointSquare F c c' w u hc)
        (mapJointSquare F e e' t u he) ≫ iteratedThirdCokernelComparison F b' c' e' =
      iteratedThirdCokernelComparison F b c e ≫
        F.map (iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he) := by
  apply iteratedThirdCokernel_hom_ext (F.map b) (F.map c) (F.map e)
  simp only [Category.assoc, iteratedThirdCokernelπ_map_assoc,
    iteratedThirdCokernelπ_comparison_assoc, iteratedThirdCokernelπ_map,
    iteratedThirdCokernelπ_comparison, ← F.map_comp]

/-- The original identity functor gives the actual identity third-kernel comparison. -/
theorem iteratedThirdKernelComparison_id (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelComparison (𝟭 C) b c e = 𝟙 (iteratedThirdKernel b c e) := by
  apply iteratedThirdKernel_hom_ext b c e
  simp only [iteratedThirdKernelComparison_ι, Functor.id_map, Category.id_comp]

/-- The original identity functor gives the actual identity third-cokernel comparison. -/
theorem iteratedThirdCokernelComparison_id (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelComparison (𝟭 C) b c e = 𝟙 (iteratedThirdCokernel b c e) := by
  apply iteratedThirdCokernel_hom_ext b c e
  simp only [iteratedThirdCokernelπ_comparison, Functor.id_map, Category.comp_id]

/-- Two actual zero-preserving functors compose their third-kernel comparisons. -/
theorem iteratedThirdKernelComparison_comp (G : D ⥤ E) [G.PreservesZeroMorphisms]
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelComparison (F ⋙ G) b c e =
      G.map (iteratedThirdKernelComparison F b c e) ≫
        iteratedThirdKernelComparison G (F.map b) (F.map c) (F.map e) := by
  apply iteratedThirdKernel_hom_ext (G.map (F.map b)) (G.map (F.map c)) (G.map (F.map e))
  simp only [Category.assoc, iteratedThirdKernelComparison_ι,
    ← G.map_comp, Functor.comp_map]

/-- Two actual zero-preserving functors compose the dual third-cokernel comparisons. -/
theorem iteratedThirdCokernelComparison_comp (G : D ⥤ E) [G.PreservesZeroMorphisms]
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelComparison (F ⋙ G) b c e =
      iteratedThirdCokernelComparison G (F.map b) (F.map c) (F.map e) ≫
        G.map (iteratedThirdCokernelComparison F b c e) := by
  apply iteratedThirdCokernel_hom_ext (G.map (F.map b)) (G.map (F.map c)) (G.map (F.map e))
  simp only [Category.assoc, iteratedThirdCokernelπ_comparison_assoc,
    iteratedThirdCokernelπ_comparison, ← G.map_comp, Functor.comp_map]

/-- An actual functor transformation earns the mixed original third-kernel coefficient square. -/
theorem iteratedThirdKernelComparison_transformation
    (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G)
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelComparison F b c e ≫
        iteratedThirdKernelMap (F.map b) (F.map c) (F.map e)
          (G.map b) (G.map c) (G.map e) (α.app X) (α.app Y) (α.app Z) (α.app T)
          (α.naturality b) (α.naturality c) (α.naturality e) =
      α.app (iteratedThirdKernel b c e) ≫ iteratedThirdKernelComparison G b c e := by
  apply iteratedThirdKernel_hom_ext (G.map b) (G.map c) (G.map e)
  simpa only [Category.assoc, iteratedThirdKernelMap_ι,
    iteratedThirdKernelComparison_ι, iteratedThirdKernelComparison_ι_assoc] using
      α.naturality (iteratedThirdKernelι b c e)

/-- An actual functor transformation earns the dual mixed third-cokernel coefficient square. -/
theorem iteratedThirdCokernelComparison_transformation
    (G : C ⥤ D) [G.PreservesZeroMorphisms] (α : F ⟶ G)
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelMap (F.map b) (F.map c) (F.map e)
        (G.map b) (G.map c) (G.map e) (α.app X) (α.app Y) (α.app Z) (α.app T)
        (α.naturality b) (α.naturality c) (α.naturality e) ≫
      iteratedThirdCokernelComparison G b c e =
        iteratedThirdCokernelComparison F b c e ≫ α.app (iteratedThirdCokernel b c e) := by
  apply iteratedThirdCokernel_hom_ext (F.map b) (F.map c) (F.map e)
  simpa only [Category.assoc, iteratedThirdCokernelπ_map_assoc,
    iteratedThirdCokernelπ_comparison_assoc, iteratedThirdCokernelπ_map,
    iteratedThirdCokernelπ_comparison] using (α.naturality (iteratedThirdCokernelπ b c e)).symm

end CategoryTheory.Limits.JointEquations
