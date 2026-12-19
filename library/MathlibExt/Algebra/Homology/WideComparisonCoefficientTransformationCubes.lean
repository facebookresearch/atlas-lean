/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowTransformations
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowTransformations
public import MathlibExt.Algebra.Homology.WideKernelComparisonRowMaps
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowMaps

/-!
# Original coefficient and natural-transformation paths form actual comparison-row cubes

Independent original family coefficients and natural transformations of
zero-preserving functors commute on the actual wide points, common objects
and product or coproduct terms. Native naturality and the canonical
Pi/Sigma composition maps prove the cube. No desired commutative cube
or row isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X X' : C} {Y Y' : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]
  [HasProduct (fun i => G.obj (Y i))] [HasProduct (fun i => G.obj (Y' i))]

/-- Actual original coefficient and natural-transformation paths agree on kernel comparison rows. -/
theorem wideKernelComparisonRow_coefficient_cube (a : F ⟶ G)
    (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideKernelComparisonRowMap F f K g L hL p q w ≫
      wideKernelComparisonRowTransformation F G g L a =
        wideKernelComparisonRowTransformation F G f K a ≫
          wideKernelComparisonRowMap G f K g L hL p q w := by
  apply ShortComplex.hom_ext
  · exact a.naturality (wideJointKernelMap f K g L hL p q w)
  · exact a.naturality p
  · change Pi.map (fun i => F.map (q i)) ≫ Pi.map (fun i => a.app (Y' i)) =
      Pi.map (fun i => a.app (Y i)) ≫ Pi.map (fun i => G.map (q i))
    calc
      Pi.map (fun i => F.map (q i)) ≫ Pi.map (fun i => a.app (Y' i)) =
          Pi.map (fun i => F.map (q i) ≫ a.app (Y' i)) := Pi.map_comp_map _ _
      _ = Pi.map (fun i => a.app (Y i) ≫ G.map (q i)) :=
        congrArg Pi.map (funext (fun i => a.naturality (q i)))
      _ = Pi.map (fun i => a.app (Y i)) ≫ Pi.map (fun i => G.map (q i)) :=
        (Pi.map_comp_map _ _).symm

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]
  [HasCoproduct (fun i => G.obj (Y i))] [HasCoproduct (fun i => G.obj (Y' i))]

/-- Actual original image coefficients and natural components agree on quotient comparison rows. -/
theorem wideCokernelComparisonRow_coefficient_cube (a : F ⟶ G)
    (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideCokernelComparisonRowMap F f Q g S hQ p q w ≫
      wideCokernelComparisonRowTransformation F G g S a =
        wideCokernelComparisonRowTransformation F G f Q a ≫
          wideCokernelComparisonRowMap G f Q g S hQ p q w := by
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => F.map (p i)) ≫ Sigma.map (fun i => a.app (Y' i)) =
      Sigma.map (fun i => a.app (Y i)) ≫ Sigma.map (fun i => G.map (p i))
    calc
      Sigma.map (fun i => F.map (p i)) ≫ Sigma.map (fun i => a.app (Y' i)) =
          Sigma.map (fun i => F.map (p i) ≫ a.app (Y' i)) := Sigma.map_comp_map _ _
      _ = Sigma.map (fun i => a.app (Y i) ≫ G.map (p i)) :=
        congrArg Sigma.map (funext (fun i => a.naturality (p i)))
      _ = Sigma.map (fun i => a.app (Y i)) ≫ Sigma.map (fun i => G.map (p i)) :=
        (Sigma.map_comp_map _ _).symm
  · exact a.naturality q
  · exact a.naturality (wideJointCokernelMap f Q g S hQ p q w)

end Cokernel

end CategoryTheory.Limits.JointEquations

