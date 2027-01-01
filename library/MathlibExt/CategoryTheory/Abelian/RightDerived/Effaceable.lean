/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import MathlibExt.CategoryTheory.Functor.Effaceable

/-!
# Effaceability of positive right-derived functors

The degree-zero term of an injective resolution gives a monomorphism that kills the induced map of
every positive right-derived functor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

namespace Functor

/-- Let `C,D` be abelian, with injective resolutions in `C`, and
`F : C → D` additive. For every `n`, the functor `R^(n+1)F` is
effaceable: the mono `X → I(X)⁰` from an injective resolution kills
the induced degree-`n+1` map for each object `X`. -/
theorem isEffaceable_rightDerived_succ (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived (n + 1)).IsEffaceable := by
  intro X
  let I : C := (injectiveResolution X).cocomplex.X 0
  let ι : X ⟶ I := (injectiveResolution X).ι.f 0
  have : Injective I := by
    dsimp [I]
    infer_instance
  have hι : Mono ι := by
    dsimp [ι]
    exact mono_of_isLimit_fork (injectiveResolution X).isLimitKernelFork
  have hI : IsZero ((F.rightDerived (n + 1)).obj I) :=
    F.isZero_rightDerived_obj_injective_succ n I
  exact ⟨I, ι, hι, hI.eq_of_tgt _ _⟩

end Functor
end CategoryTheory

end
