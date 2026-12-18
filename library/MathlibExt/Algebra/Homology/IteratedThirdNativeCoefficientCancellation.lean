/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointCoefficientMaps
public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientCancellation

/-!
# Native third-map cancellation retains all original coefficient maps

The actual first-pair coefficient square gives a native square for the
third kernel or cokernel diagram. Its actual native map agrees with the
earned three-equation map. The native cancellation criterion therefore
uses only an invertible common coefficient and three monic targets or
three epic image coefficients, without a desired iterated-map Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z T X' Y' Z' T' : C}

/-- Four original coefficients earn the actual square of native third-kernel diagrams. -/
theorem iteratedThirdKernelCoefficient_square
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    (jointKernelι b c ≫ e) ≫ t =
      jointKernelMap b c b' c' u v w hb hc ≫ (jointKernelι b' c' ≫ e') := by
  rw [Category.assoc, he, ← Category.assoc, ← jointKernelMap_ι,
    Category.assoc]

/-- Four original image coefficients earn the actual square of third-cokernel diagrams. -/
theorem iteratedThirdCokernelCoefficient_square
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    (e ≫ jointCokernelπ b c) ≫ jointCokernelMap b c b' c' u v w hb hc =
      t ≫ (e' ≫ jointCokernelπ b' c') := by
  rw [Category.assoc, jointCokernelπ_map, ← Category.assoc, he, Category.assoc]

/-- The earned third-kernel map is the actual native map of the two third diagrams. -/
theorem iteratedThirdKernelMap_eq_native
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he =
      kernel.map (jointKernelι b c ≫ e) (jointKernelι b' c' ≫ e')
        (jointKernelMap b c b' c' u v w hb hc) t
        (iteratedThirdKernelCoefficient_square b c e b' c' e' u v w t hb hc he) := by
  apply iteratedThirdKernel_hom_ext b' c' e'
  rw [iteratedThirdKernelMap_ι]
  simp only [iteratedThirdKernelι, Category.assoc, kernel.map, kernel.lift_ι_assoc,
    jointKernelMap_ι, jointKernelMap_ι_assoc]

/-- The earned third-cokernel map is the actual native map of the two third diagrams. -/
theorem iteratedThirdCokernelMap_eq_native
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he =
      cokernel.map (e ≫ jointCokernelπ b c) (e' ≫ jointCokernelπ b' c')
        t (jointCokernelMap b c b' c' u v w hb hc)
        (iteratedThirdCokernelCoefficient_square b c e b' c' e' u v w t hb hc he) := by
  apply iteratedThirdCokernel_hom_ext b c e
  rw [iteratedThirdCokernelπ_map]
  simp only [iteratedThirdCokernelπ, Category.assoc, cokernel.map,
    cokernel.π_desc, cokernel.π_desc_assoc, jointCokernelπ_map,
    jointCokernelπ_map_assoc]

/-- An invertible common source and three original monic targets earn the third-kernel Iso. -/
theorem iteratedThirdKernelMap_isIso
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e')
    [IsIso u] [Mono v] [Mono w] [Mono t] :
    IsIso (iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he) := by
  letI := jointKernelMap_isIso b c b' c' u v w hb hc
  rw [iteratedThirdKernelMap_eq_native]
  infer_instance

/-- Three epic original image coefficients and an invertible common target earn the dual Iso. -/
theorem iteratedThirdCokernelMap_isIso
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e')
    [IsIso u] [Epi v] [Epi w] [Epi t] :
    IsIso (iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he) := by
  letI := jointCokernelMap_isIso b c b' c' u v w hb hc
  rw [iteratedThirdCokernelMap_eq_native]
  infer_instance

end CategoryTheory.Limits.JointEquations
