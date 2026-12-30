/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.OriginalZeroFullEndpointFunctor

/-!
# The actual endpoint extension restricts to the same original diagram

The original preorder $I$ embeds into its added zero/full endpoint index by
$i\mapsto\mathrm{some}(\mathrm{some}(i))$. The actual extension has the
same objects and maps there, so its restriction is naturally isomorphic to the
same given diagram with identity object components. This is the index comparison
needed by the original spectral sequence's finite stages.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory

variable {I : Type w} [Preorder I]

/-- **The actual original index embeds among the finite endpoint indices.**
For a preorder $I$, define $e:I\to\mathrm{WithBot}(\mathrm{WithTop}(I))$
by $e(i)=\mathrm{some}(\mathrm{some}(i))$. Its maps are the same order arrows
under this inclusion; thinness of the native preorder categories gives the
identity and composition laws.

Source: derived here. -/
def originalEndpointFiniteIndexFunctor : I ⥤ OriginalEndpointIndex I :=
  Monotone.functor
    (show Monotone (WithBotTop.coe : I → OriginalEndpointIndex I) from WithBotTop.coe_monotone)

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  (F : I ⥤ C) (K : C) (ι : F ⟶ (Functor.const I).obj K)

/-- **Finite restriction of the actual endpoint diagram is the same given diagram.**
Let $C$ have zero object and zero morphisms, $I$ be a preorder, $F:I\to C$ the
given diagram, $K\in C$ the given full object and $\iota:F\to\mathrm{const}(K)$
the actual inclusion data. Let $e$ be the finite-index embedding. The actual
extension satisfies $e\gg F^+\cong F$, with identity components on each
original object and the original maps on every finite arrow.

Source: derived here. -/
def originalEndpointFiniteRestrictionIso :
    originalEndpointFiniteIndexFunctor ⋙ originalZeroFullEndpointFunctor F K ι ≅ F := by
  let R : I ⥤ C := originalEndpointFiniteIndexFunctor ⋙ originalZeroFullEndpointFunctor F K ι
  let app (i : I) : R.obj i ≅ F.obj i := Iso.refl (F.obj i)
  refine NatIso.ofComponents (F := R) (G := F) app ?_
  intro i j f
  have hmap : R.map f = F.map (homOfLE (leOfHom f)) := rfl
  have hf : F.map (homOfLE (leOfHom f)) = F.map f :=
    congrArg (fun g : i ⟶ j => F.map g) (homOfLE_leOfHom f)
  change R.map f ≫ 𝟙 (F.obj j) = 𝟙 (F.obj i) ≫ F.map f
  exact (Category.comp_id (R.map f)).trans
    (hmap.trans (hf.trans (Category.id_comp (F.map f)).symm))

end CategoryTheory
