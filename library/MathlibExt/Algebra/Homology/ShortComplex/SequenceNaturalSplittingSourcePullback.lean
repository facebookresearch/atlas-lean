/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceNaturalTransformations

/-!
# Actual coherent retraction and section maps under source pullback

For L:C→ShortComplex(ModuleCat R), choose original retractions r(X) of f(X)
and sections s(X) of g(X), with native splitting and source naturality equations.
These actual map equations construct each native Splitting and pull back along
any F:D→C. The data store no expected Splitting, quotient isomorphism, native δ
or homology result. This is source coherence for original maps, distinct from
native Splitting.map through an additive target functor.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD uR v

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] (L : C ⥤ ShortComplex (ModuleCat.{v} R))

/-- **Actual coherent original sequence retraction and section maps.**
For L, specify r(X):L(X).X₂→L(X).X₁ and s(X):L(X).X₃→L(X).X₂,
original f;r=id, s;g=id and r;f+g;s=id equations. Original source maps
commute with r and s. These are structural original-map laws, not a stored
Splitting, desired boundary outcome or coefficient-model isomorphism.

Source: derived here.
-/
structure SequenceNaturalSplitting where
  r : ∀ X, (L.obj X).X₂ ⟶ (L.obj X).X₁
  s : ∀ X, (L.obj X).X₃ ⟶ (L.obj X).X₂
  f_r : ∀ X, (L.obj X).f ≫ r X = 𝟙 _
  s_g : ∀ X, s X ≫ (L.obj X).g = 𝟙 _
  id : ∀ X, r X ≫ (L.obj X).f + (L.obj X).g ≫ s X = 𝟙 _
  r_naturality : ∀ {X Y} (u : X ⟶ Y), (L.map u).τ₂ ≫ r Y = r X ≫ (L.map u).τ₁
  s_naturality : ∀ {X Y} (u : X ⟶ Y), (L.map u).τ₃ ≫ s Y = s X ≫ (L.map u).τ₂

namespace SequenceNaturalSplitting

variable {L} (σ : SequenceNaturalSplitting L)

/-- **Actual coherent original maps construct the native splitting at every source object.**
For X∈C, use σ.r(X),σ.s(X) and the three actual original equations as
the native ShortComplex.Splitting fields. No desired Splitting is supplied as
a structure field; original source coherence is retained separately for pullback.

Source: derived here.
-/
def splitting (X : C) : (L.obj X).Splitting where
  r := σ.r X
  s := σ.s X
  f_r := σ.f_r X
  s_g := σ.s_g X
  id := σ.id X

/-- **Actual coherent retraction and section data pull back along any source functor.**
For F:D→C, evaluate r,s and their original splitting equations at F(X).
The source equations use σ.r_naturality(F.map u) and σ.s_naturality(F.map u).
Thus the reindexed original row has coherent actual maps without a target
exactness hypothesis or expected functor splitting outcome.

Source: derived here.
-/
def reindex (F : D ⥤ C) : SequenceNaturalSplitting (F ⋙ L) where
  r X := σ.r (F.obj X)
  s X := σ.s (F.obj X)
  f_r X := σ.f_r (F.obj X)
  s_g X := σ.s_g (F.obj X)
  id X := σ.id (F.obj X)
  r_naturality u := σ.r_naturality (F.map u)
  s_naturality u := σ.s_naturality (F.map u)

/-- **The actual reindexed splitting is the native original splitting at F(X).**
For F and X, both native Splitting values use exactly σ.r(FX),σ.s(FX).
Their fields retain original module maps and source coordinates, so equality
is literal and needs no target coefficient comparison or isomorphism premise.

Source: derived here.
-/
theorem reindex_splitting (F : D ⥤ C) (X : D) :
    (σ.reindex F).splitting X = σ.splitting (F.obj X) := rfl

end SequenceNaturalSplitting

end CategoryTheory.ShortComplex
