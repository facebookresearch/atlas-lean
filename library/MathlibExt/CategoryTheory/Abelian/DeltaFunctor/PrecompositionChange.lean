/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.Precomposition

/-!
# Changing the exact input of a cohomological δ-functor

A natural transformation between exact additive input functors acts on the
precomposed δ-functors through the original connecting maps.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

section

universe uA vA uB vB uD vD
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

namespace CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- Change the exact input functor by its actual natural transformation. -/
def precomposeChangeHom (R R' : A ⥤ B) [R.Additive] [R'.Additive]
    (hR : ∀ S : ShortComplex A, S.ShortExact → (S.map R).ShortExact)
    (hR' : ∀ S : ShortComplex A, S.ShortExact → (S.map R').ShortExact)
    (τ : R ⟶ R') (T : CohomologicalDeltaFunctor B D) :
    precompose R hR T ⟶ precompose R' hR' T :=
  homMk A D (fun n => Functor.whiskerRight τ (T.T n)) (fun n S => by
    let f : (⟨S.obj.map R, hR S.obj S.property⟩ : ShortComplex.ShortExactSequences B) ⟶
        ⟨S.obj.map R', hR' S.obj S.property⟩ :=
      ObjectProperty.homMk (S.obj.mapNatTrans τ)
    exact ((T.connecting n).naturality f).symm)

/-- In every degree `n`, `precomposeChangeHom` is the transformation `τ` whiskered with the
degree-`n` functor of `T`. -/
@[simp] theorem precomposeChangeHom_app (R R' : A ⥤ B) [R.Additive] [R'.Additive]
    (hR : ∀ S : ShortComplex A, S.ShortExact → (S.map R).ShortExact)
    (hR' : ∀ S : ShortComplex A, S.ShortExact → (S.map R').ShortExact)
    (τ : R ⟶ R') (T : CohomologicalDeltaFunctor B D) (n : ℕ) :
    Hom.app (precomposeChangeHom R R' hR hR' τ T) n = Functor.whiskerRight τ (T.T n) := rfl

end CohomologicalDeltaFunctor
end CategoryTheory

end
