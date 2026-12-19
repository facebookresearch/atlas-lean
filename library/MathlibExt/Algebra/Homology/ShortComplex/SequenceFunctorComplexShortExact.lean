/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Degreewise short exact sequence functors on arbitrary-shape complexes

For a preadditive source C, abelian target D and additive L:C→ShortComplex D,
apply its three actual component functors to an arbitrary HomologicalComplex.
The native transformed component maps form a short complex of complexes.
If every L(Z) is genuinely short exact, native degreewise exactness earns a
short exact complex sequence. Its homology connecting map is the native snake
map and is natural in the original complex morphisms for every shape relation.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} (c : ComplexShape ι)
  (L : C ⥤ ShortComplex D) [L.Additive]

/-- **The first component of an additive sequence-valued functor is additive.**
For L:C→ShortComplex D over preadditive C and abelian D, the actual first
projection L⋙π₁ preserves sums. Its maps are the first components of L.map,
so the native degreewise differential construction preserves square zero.

Source: derived here.
-/
instance sequenceFirstComponent_additive : (L ⋙ π₁).Additive where
  map_add {X Y f g} := by
    change (L.map (f + g)).τ₁ = (L.map f).τ₁ + (L.map g).τ₁
    rw [L.map_add]
    rfl

/-- **The second component of the same sequence-valued functor is additive.**
For the actual additive L:C→ShortComplex D, L⋙π₂ preserves sums by the
second component of L.map_add. No independent middle-object functor is supplied.

Source: derived here.
-/
instance sequenceSecondComponent_additive : (L ⋙ π₂).Additive where
  map_add {X Y f g} := by
    change (L.map (f + g)).τ₂ = (L.map f).τ₂ + (L.map g).τ₂
    rw [L.map_add]
    rfl

/-- **The third component of the same sequence-valued functor is additive.**
For the original additive L, L⋙π₃ preserves sums using the third component
of L.map_add. Its complex differential is the native image of the original one.

Source: derived here.
-/
instance sequenceThirdComponent_additive : (L ⋙ π₃).Additive where
  map_add {X Y f g} := by
    change (L.map (f + g)).τ₃ = (L.map f).τ₃ + (L.map g).τ₃
    rw [L.map_add]
    rfl

/-- **An additive short-complex functor assembles its original components on a complex.**
For arbitrary shape c and K:HomologicalComplex C c, use the three component
functors L⋙πᵢ and native mapHomologicalComplex on K. The two maps are the
native transformed π₁Toπ₂ and π₂Toπ₃, with zero composite checked degreewise
from the original L(K.X i).zero. No short exactness is assumed here.

Source: derived here.
-/
def sequenceFunctorComplex (K : HomologicalComplex C c) :
    ShortComplex (HomologicalComplex D c) :=
  ShortComplex.mk
    ((Functor.whiskerLeft L π₁Toπ₂).mapHomologicalComplex c).app K
    ((Functor.whiskerLeft L π₂Toπ₃).mapHomologicalComplex c).app K (by
      apply HomologicalComplex.Hom.ext
      intro i
      exact (L.obj (K.X i)).zero)

/-- **An original complex morphism induces the assembled sequence morphism.**
For f:K→K', the three maps are the native complex images of f under L⋙πᵢ.
Native naturality of the transformed component arrows supplies both squares,
so the sequence morphism uses the original f in each degree.

Source: derived here.
-/
def sequenceFunctorComplexMap {K K' : HomologicalComplex C c} (f : K ⟶ K') :
    sequenceFunctorComplex c L K ⟶ sequenceFunctorComplex c L K' where
  τ₁ := ((L ⋙ π₁).mapHomologicalComplex c).map f
  τ₂ := ((L ⋙ π₂).mapHomologicalComplex c).map f
  τ₃ := ((L ⋙ π₃).mapHomologicalComplex c).map f
  comm₁₂ := NatTrans.mapHomologicalComplex_naturality
    (Functor.whiskerLeft L π₁Toπ₂) f
  comm₂₃ := NatTrans.mapHomologicalComplex_naturality
    (Functor.whiskerLeft L π₂Toπ₃) f

/-- **The assembled sequence has the exact original short complex in each degree.**
For additive L and K of arbitrary shape c, evaluating sequenceFunctorComplex
at i gives L.obj(K.X i), literally using the same objects, two maps and zero
composite. This identifies the degreewise exactness target without new models.

Source: derived here.
-/
theorem sequenceFunctorComplex_eval (K : HomologicalComplex C c) (i : ι) :
    (sequenceFunctorComplex c L K).map (HomologicalComplex.eval D c i) =
      L.obj (K.X i) := rfl

/-- **Genuine objectwise short exactness earns a short exact assembled complex sequence.**
For the actual L and hL:∀Z,(L.obj Z).ShortExact, evaluation at each degree
is the original sequence L(K.X i). Native degreewise short exactness gives
(sequenceFunctorComplex c L K).ShortExact, for arbitrary K and shape c.

Source: derived here.
-/
theorem sequenceFunctorComplex_shortExact
    (hL : ∀ Z : C, (L.obj Z).ShortExact) (K : HomologicalComplex C c) :
    (sequenceFunctorComplex c L K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  simpa only [sequenceFunctorComplex_eval] using hL (K.X i)

/-- **The native assembled homology connecting map is natural for every shape relation.**
For genuine hL, actual f:K→K', and hij:c.Rel i j, the connecting map
Hᵢ(sequence.X₃)→Hⱼ(sequence.X₁) obeys the native source square with the
assembled first and third maps of f. The arbitrary-shape relation determines
the target degree; no universal cochain sign or shifted-index formula is inserted.

Source: derived here.
-/
theorem sequenceFunctorComplex_delta_naturality
    (hL : ∀ Z : C, (L.obj Z).ShortExact)
    {K K' : HomologicalComplex C c} (f : K ⟶ K')
    (i j : ι) (hij : c.Rel i j) :
    (sequenceFunctorComplex_shortExact c L hL K).δ i j hij ≫
        HomologicalComplex.homologyMap (sequenceFunctorComplexMap c L f).τ₁ j =
      HomologicalComplex.homologyMap (sequenceFunctorComplexMap c L f).τ₃ i ≫
        (sequenceFunctorComplex_shortExact c L hL K').δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality (sequenceFunctorComplexMap c L f)
    (sequenceFunctorComplex_shortExact c L hL K)
    (sequenceFunctorComplex_shortExact c L hL K') i j hij

end CategoryTheory.ShortComplex
