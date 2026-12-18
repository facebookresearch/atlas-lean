/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceTransformationCoherence
public import MathlibExt.Algebra.Homology.ShortComplex.NativeSingleDeltaSplitEndpointReflection

/-!
# Native boundary detection under actual source-category equivalences

An original source isomorphism u:X≅Y gives a native quotient row isomorphism
through K.quotientRowFunctor.mapIso. Its actual first and third endpoint maps
remain isomorphisms under native singleFunctor and shift, so boundary zero and
nonzero are detected on original objects. A source-category equivalence then
reflects global boundary vanishing from its reindexed values using its actual
counit isomorphism; no outcome or essential-surjectivity chart is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uD vD uR v t

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {L : C ⥤ ShortComplex (ModuleCat.{v} R)} (K : CompatibleSequenceSubmodules L)
  (hL : ∀ X, (L.obj X).ShortExact)
  (hp : ∀ X, (K.K₂ X).comap (L.obj X).f.hom = K.K₁ X)
  (hi : ∀ X, (K.K₂ X).map (L.obj X).g.hom = K.K₃ X)

/-- **An actual source object isomorphism reflects native quotient boundary vanishing.**
For u:X≅Y, native quotientRowFunctor.mapIso u is an actual row isomorphism.
Its first and third maps are invertible under singleFunctor and shift.
Cancel them in the native singleδ square to obtain δX=0 iff δY=0,
retaining original submodules and requiring no target kernel-preservation hypothesis.

Source: derived here.
-/
theorem quotient_singleDelta_zero_iff_source_iso {X Y : C} (u : X ≅ Y) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ = 0 ↔
      (K.quotientRowFunctor_shortExact hL hp hi Y).singleδ = 0 := by
  let q := K.quotientRowFunctor.mapIso u
  have hn := ((K.quotientRowFunctor_shortExact hL hp hi X).singleTriangle.map
    (K.quotientRowFunctor_shortExact hL hp hi Y) q.hom).comm₃.symm
  constructor
  · intro hz
    apply (comp_eq_zero_iff_of_epi
      ((singleFunctor (ModuleCat.{v} R) 0).map q.hom.τ₃)).mp
    rw [← hn, hz, zero_comp]
  · intro hz
    apply (comp_eq_zero_iff_of_mono
      (((singleFunctor (ModuleCat.{v} R) 0).map q.hom.τ₁)⟦(1 : ℤ)⟧')).mp
    rw [hn, hz, comp_zero]

/-- **An actual source object isomorphism detects original nonzero quotient boundaries.**
For u:X≅Y and genuine quotient SES values, the preceding zero equivalence
reflects nonzero in both directions. No global vanishing hypothesis or chosen
coordinate model is supplied; original source functor maps and native positive
shift give the actual boundary comparison.

Source: derived here.
-/
theorem quotient_singleDelta_ne_zero_iff_source_iso {X Y : C} (u : X ≅ Y) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ ≠ 0 ↔
      (K.quotientRowFunctor_shortExact hL hp hi Y).singleδ ≠ 0 :=
  not_congr (K.quotient_singleDelta_zero_iff_source_iso hL hp hi u)

/-- **A genuine source-category equivalence reflects global quotient-boundary vanishing.**
For e:D≌C, all original quotient δ maps vanish iff they vanish on e.functor(X).
The reverse implication applies the actual counit isomorphism at Y to the
value at e.functor(e.inverse(Y)). Native source-isomorphism reflection proves
this without an expected global boundary outcome or chosen object-representative factory.

Source: derived here.
-/
theorem quotient_all_singleDelta_zero_iff_source_equivalence (e : D ≌ C) :
    (∀ Y : C, (K.quotientRowFunctor_shortExact hL hp hi Y).singleδ = 0) ↔
      ∀ X : D, (K.quotientRowFunctor_shortExact hL hp hi (e.functor.obj X)).singleδ = 0 := by
  constructor
  · intro hz X
    exact hz (e.functor.obj X)
  · intro hz Y
    exact (K.quotient_singleDelta_zero_iff_source_iso hL hp hi
      (e.counitIso.app Y)).mp (hz (e.inverse.obj Y))

/-- **A genuine source equivalence reflects existence of an actual nonzero quotient boundary.**
For e:D≌C, an original Y with δY≠0 gives the actual source value
X=e.inverse(Y); the original counit comparison reflects nonzero to e.functor(X).
Conversely every original e.functor(X) is already an object of C. This
retains witnesses and original modules, rather than assuming a dimension or nonzero outcome.

Source: derived here.
-/
theorem quotient_exists_singleDelta_ne_zero_iff_source_equivalence (e : D ≌ C) :
    (∃ Y : C, (K.quotientRowFunctor_shortExact hL hp hi Y).singleδ ≠ 0) ↔
      ∃ X : D, (K.quotientRowFunctor_shortExact hL hp hi (e.functor.obj X)).singleδ ≠ 0 := by
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨e.inverse.obj Y, (K.quotient_singleDelta_ne_zero_iff_source_iso hL hp hi
      (e.counitIso.app Y)).mpr hY⟩
  · rintro ⟨X, hX⟩
    exact ⟨e.functor.obj X, hX⟩

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
