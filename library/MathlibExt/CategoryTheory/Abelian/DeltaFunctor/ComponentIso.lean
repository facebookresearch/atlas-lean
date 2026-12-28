/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Authors: @toskua

module

public import Mathlib.CategoryTheory.CommSq
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.Category

/-!
# Isomorphisms of cohomological delta-functors from degree components

A family of natural isomorphisms in each degree defines an isomorphism of
cohomological delta-functors when the isomorphisms commute with the connecting maps.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

section
universe uA vA uD vD
namespace CategoryTheory.CohomologicalDeltaFunctor
variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- Let `A,D` be preadditive categories and `S,T` cohomological
delta-functors from `A` to `D`. Natural degree isomorphisms
`e_n : S^n ≅ T^n` satisfying `δ_S,n ≫ e_(n+1),X₁ = e_n,X₃ ≫ δ_T,n`
for every short exact sequence define an isomorphism `S ≅ T`. -/
def isoOfComponents (S T : CohomologicalDeltaFunctor A D)
    (e : ∀ n, S.T n ≅ T.T n)
    (h : ∀ n (Z : ShortComplex.ShortExactSequences A),
      (S.connecting n).app Z ≫ (e (n + 1)).hom.app Z.obj.X₁ =
        (e n).hom.app Z.obj.X₃ ≫ (T.connecting n).app Z) : S ≅ T where
  hom := homMk A D (fun n => (e n).hom) h
  inv := homMk A D (fun n => (e n).inv) (fun n Z =>
    (CommSq.horiz_inv (f := (e n).app Z.obj.X₃) (i := (e (n + 1)).app Z.obj.X₁)
      (show CommSq ((e n).app Z.obj.X₃).hom ((S.connecting n).app Z)
        ((T.connecting n).app Z) ((e (n + 1)).app Z.obj.X₁).hom
          from ⟨(h n Z).symm⟩)).w.symm)
  hom_inv_id := by
    apply hom_ext
    intro n
    change (e n).hom ≫ (e n).inv = 𝟙 _
    exact (e n).hom_inv_id
  inv_hom_id := by
    apply hom_ext
    intro n
    change (e n).inv ≫ (e n).hom = 𝟙 _
    exact (e n).inv_hom_id

/-- In every degree `n`, the forward map of `isoOfComponents S T e h` is the forward map
of the given isomorphism `e n`. -/
@[simp] theorem isoOfComponents_hom_app (S T : CohomologicalDeltaFunctor A D)
    (e : ∀ n, S.T n ≅ T.T n)
    (h : ∀ n (Z : ShortComplex.ShortExactSequences A),
      (S.connecting n).app Z ≫ (e (n + 1)).hom.app Z.obj.X₁ =
        (e n).hom.app Z.obj.X₃ ≫ (T.connecting n).app Z) (n : ℕ) :
    Hom.app (isoOfComponents S T e h).hom n = (e n).hom := rfl

end CategoryTheory.CohomologicalDeltaFunctor
end
