/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonFamilies

/-!
# Source squares between filtered-range families

Two fixed original source and target maps that preserve every filtration
stage give a natural map between the native cokernel diagrams. The original
square, rather than a prescribed comparison isomorphism, determines this
transformation. It retains the original target-side representative at each
index and commutes with the diagram of range projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uI

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N M' N' : Type uM}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module R M] [Module R N] [Module R M'] [Module R N']
  (f : M →ₗ[R] N) (f' : M' →ₗ[R] N') {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N)
  (F' : I → Submodule R M') (G' : I → Submodule R N')
  (hF : Monotone F) (hG : Monotone G) (hF' : Monotone F') (hG' : Monotone G')
  (h : ∀ i, F i ≤ (G i).comap f) (h' : ∀ i, F' i ≤ (G' i).comap f')
  (u : M →ₗ[R] M') (v : N →ₗ[R] N') (w : f'.comp u = v.comp f)
  (hu : ∀ i, F i ≤ (F' i).comap u) (hv : ∀ i, G i ≤ (G' i).comap v)

/-- The original commuting source and target maps at a specified filtration index. -/
def filteredRangeFamilySquare (i : I) :
    StrictnessSquare f (F i) (G i) f' (F' i) (G' i) where
  source := u
  target := v
  comm := w
  map_source := hu i
  map_target := hv i

/-- The original family square induces a natural native comparison-cokernel map. -/
def filteredRangeCokernelFamilyNatTrans :
    f.filteredRangeCokernelDiagram F G hF hG h ⟶
      f'.filteredRangeCokernelDiagram F' G' hF' hG' h' where
  app i := (f.filteredRangeFamilySquare f' F G F' G' u v w hu hv i).
    filteredRangeCokernelMap (h i) (h' i)
  naturality {i j} a := by
    let S := f.filteredRangeFamilySquare f' F G F' G' u v w hu hv i
    let T := f.filteredRangeFamilySquare f' F G F' G' u v w hu hv j
    let U := f.refinementSquare (hF a.le) (hG a.le)
    let V := f'.refinementSquare (hF' a.le) (hG' a.le)
    have hs : U.comp T = S.comp V := by
      apply StrictnessSquare.ext
      · apply LinearMap.ext
        intro x
        rfl
      · apply LinearMap.ext
        intro x
        rfl
    have he := congrArg
      (fun Q : StrictnessSquare f (F i) (G i) f' (F' j) (G' j) =>
        Q.filteredRangeCokernelMap (h i) (h' j)) hs
    rw [StrictnessSquare.filteredRangeCokernelMap_comp,
      StrictnessSquare.filteredRangeCokernelMap_comp] at he
    exact he

/-- Each component of the family transformation retains the original range representative. -/
theorem filteredRangeCokernelFamilyNatTrans_apply_π (i : I) (y : f.range ⊓ G i) :
    (f.filteredRangeCokernelFamilyNatTrans f' F G F' G' hF hG hF' hG' h h'
        u v w hu hv).app i
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison (F i) (G i) (h i))) y) =
      cokernel.π (ModuleCat.ofHom (f'.filteredRangeComparison (F' i) (G' i) (h' i)))
        ((f.filteredRangeFamilySquare f' F G F' G' u v w hu hv i).filteredRangeMap y) := by
  exact congrArg (fun t => t y)
    ((f.filteredRangeFamilySquare f' F G F' G' u v w hu hv i).
      filteredRangeCokernelMap_π (h i) (h' i))

/-- The original target maps also form a transformation of the filtered-range diagrams. -/
def filteredRangeFamilyNatTrans :
    f.filteredRangeDiagram G hG ⟶ f'.filteredRangeDiagram G' hG' where
  app i := ModuleCat.ofHom
    (f.filteredRangeFamilySquare f' F G F' G' u v w hu hv i).filteredRangeMap
  naturality {i j} a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rfl

/-- The family square and the two original projection transformations commute. -/
theorem filteredRangeFamilyNatTrans_projection :
    f.filteredRangeFamilyNatTrans f' F G F' G' hG hG' u v w hu hv ≫
        f'.filteredRangeProjectionNatTrans F' G' hF' hG' h' =
      f.filteredRangeProjectionNatTrans F G hF hG h ≫
        f.filteredRangeCokernelFamilyNatTrans f' F G F' G' hF hG hF' hG' h h'
          u v w hu hv := by
  apply NatTrans.ext
  funext i
  exact ((f.filteredRangeFamilySquare f' F G F' G' u v w hu hv i).
    filteredRangeCokernelMap_π (h i) (h' i)).symm

end LinearMap
