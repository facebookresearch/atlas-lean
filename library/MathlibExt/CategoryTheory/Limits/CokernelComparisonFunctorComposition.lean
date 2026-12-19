/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonCoefficientNaturality

/-!
# Actual functor composition of native cokernel comparisons

For zero-preserving F:C→D and E:D→K, the original composite comparison
coker(E(Ff))→E(F(coker f)) is the native comparison for E at Ff followed
by E of the original F-comparison. This is an actual universal-property
characteristic, with no preservation or expected comparison Iso premise.
It supplies the normalization used by iterated coefficient retract and quotient
transport, retaining original cokernel objects and source/functor worlds.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uK vK

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {K : Type uK} [Category.{vK} K] [HasZeroMorphisms K]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (E : D ⥤ K) [E.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [HasCokernel (F.map f)] [HasCokernel (E.map (F.map f))]

/-- **The native composite cokernel comparison has its actual two-stage factorization.**
For f,F,E, native π(E(Ff)) precomposition reduces both maps to E(F(πf)).
The intermediate characteristic is π(E(Ff));κ_E=E(π(Ff)), followed by
E(κ_F). Native functor composition and original κ_F characteristic earn
the equality without an expected quotient model or preservation assumption.

Source: derived here.
-/
@[reassoc] theorem cokernelComparison_functor_comp :
    cokernelComparison f (F ⋙ E) =
      cokernelComparison (F.map f) E ≫ E.map (cokernelComparison f F) := by
  apply (cancel_epi (cokernel.π (E.map (F.map f)))).mp
  rw [π_comp_cokernelComparison, ← Category.assoc, π_comp_cokernelComparison,
    ← E.map_comp, π_comp_cokernelComparison]
  rfl

/-- **Actual intermediate cokernel preservation suffices for composite comparison invertibility.**
For original F,E,f, suppose their actual native comparison maps κ_F and
κ_E at Ff are isomorphisms. The composite factorization makes κ_(F⋙E)
a composition of native isomorphisms, with no supplied composite comparison
or desired coefficient preservation outcome premise.

Source: derived here.
-/
theorem cokernelComparison_functor_comp_isIso
    [IsIso (cokernelComparison f F)] [IsIso (cokernelComparison (F.map f) E)] :
    IsIso (cokernelComparison f (F ⋙ E)) := by
  rw [cokernelComparison_functor_comp F E f]
  infer_instance

end CategoryTheory.Limits.WeightedKernel
