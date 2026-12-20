/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarUniqueness

/-!
# Additive coefficient transport of coprime exact splittings

Any additive coefficient functor carries the computed coprime-support splitting
to a splitting of the actual mapped row. A zero object in the target therefore
gives mapped short exactness. In an abelian target the splitting agrees with
the one recomputed from the transported annihilators. No general exactness,
flatness, or preservation of kernels is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D]
variable (S : ShortComplex C) (hS : S.ShortExact) (n m a b : ℤ)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)

section Preadditive

variable [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- Additive coefficient maps retain the original integer annihilator of an object. -/
theorem scalarSupport_map (n : ℤ) (X : C) (h : n • 𝟙 X = 0) :
    n • 𝟙 (F.obj X) = 0 := by
  have h' := congrArg (fun f : X ⟶ X => F.map f) h
  simpa only [Functor.map_zsmul, Functor.map_id, Functor.map_zero] using h'

include hS hn hm in
/-- Native coefficient transport carries the computed exact splitting to the mapped row. -/
def coprimeScalarMappedSplitting (hbez : a * n + b * m = 1) :
    (S.map F).Splitting :=
  (coprimeScalarSplitting S hS n m a b hn hm hbez).map F

/-- The mapped section is the original computed section after the coefficient functor. -/
theorem coprimeScalarMappedSplitting_s (hbez : a * n + b * m = 1) :
    (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).s =
      F.map (coprimeScalarSplitting S hS n m a b hn hm hbez).s := rfl

/-- The mapped retraction is the original computed retraction after the coefficient functor. -/
theorem coprimeScalarMappedSplitting_r (hbez : a * n + b * m = 1) :
    (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).r =
      F.map (coprimeScalarSplitting S hS n m a b hn hm hbez).r := rfl

/-- The mapped first component keeps its original retraction characteristic. -/
@[reassoc] theorem coprimeScalarMappedSplitting_f_r (hbez : a * n + b * m = 1) :
    F.map S.f ≫ (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).r = 𝟙 _ :=
  (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).f_r

/-- The mapped third component keeps its original section characteristic. -/
@[reassoc] theorem coprimeScalarMappedSplitting_s_g (hbez : a * n + b * m = 1) :
    (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).s ≫ F.map S.g = 𝟙 _ :=
  (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).s_g

section ZeroObject

variable [HasZeroObject D]

include hS hn hm in
/-- The actual mapped row is short exact because its transported splitting is constructed. -/
theorem coprimeScalarMappedRow_shortExact (hbez : a * n + b * m = 1) :
    (S.map F).ShortExact :=
  (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).shortExact

end ZeroObject

end Preadditive

section Abelian

variable [Abelian D] (F : C ⥤ D) [F.Additive]

include hS hn hm in
/-- The transported primitive supports also recompute the actual mapped-row splitting. -/
def coprimeScalarRecomputedMappedSplitting (hbez : a * n + b * m = 1) :
    (S.map F).Splitting :=
  coprimeScalarSplitting (S.map F)
    (coprimeScalarMappedRow_shortExact S hS n m a b hn hm F hbez) n m a b
    (scalarSupport_map F n S.X₁ hn) (scalarSupport_map F m S.X₃ hm) hbez

/-- Native transport and primitive-data recomputation give the same actual mapped splitting. -/
theorem coprimeScalarMappedSplitting_eq_recomputed (hbez : a * n + b * m = 1) :
    coprimeScalarMappedSplitting S hS n m a b hn hm F hbez =
      coprimeScalarRecomputedMappedSplitting S hS n m a b hn hm F hbez :=
  coprimeScalarSplitting_eq (S.map F) n m a b
    (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez)
    (coprimeScalarRecomputedMappedSplitting S hS n m a b hn hm F hbez)
    (scalarSupport_map F n S.X₁ hn) (scalarSupport_map F m S.X₃ hm) hbez

/-- Recomputed sections retain the original computed section after coefficient transport. -/
theorem coprimeScalarRecomputedMappedSplitting_s (hbez : a * n + b * m = 1) :
    (coprimeScalarRecomputedMappedSplitting S hS n m a b hn hm F hbez).s =
      F.map (coprimeScalarSplitting S hS n m a b hn hm hbez).s := by
  rw [← coprimeScalarMappedSplitting_eq_recomputed, coprimeScalarMappedSplitting_s]

/-- Recomputed retractions retain the original computed retraction after coefficient transport. -/
theorem coprimeScalarRecomputedMappedSplitting_r (hbez : a * n + b * m = 1) :
    (coprimeScalarRecomputedMappedSplitting S hS n m a b hn hm F hbez).r =
      F.map (coprimeScalarSplitting S hS n m a b hn hm hbez).r := by
  rw [← coprimeScalarMappedSplitting_eq_recomputed, coprimeScalarMappedSplitting_r]

end Abelian

end CategoryTheory.ShortComplex
