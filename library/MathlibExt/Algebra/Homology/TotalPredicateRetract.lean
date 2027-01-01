/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalTermProjectorDifferential
public import MathlibExt.CategoryTheory.Limits.IdempotentImageSplitting
public import MathlibExt.Algebra.Homology.HomologicalComplex.StableTermwiseRetract

/-!
# The actual retained-coordinate image complex of a supplied total

The total-term projector's native image gives a genuine termwise retraction.
Its signed differential stability supplies the stable-retract complex and
its actual inclusion into the supplied full total. The predicate closure
is a relation property of the second complex shape.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K : HomologicalComplex₂ C c₁ c₂)
  (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

/-- The actual image projector supplies the stable termwise retraction of the full total. -/
noncomputable def totalPredicateRetract (keep : I₂ → Prop)
    (hclosed : ∀ i j, c₂.Rel i j → keep i → keep j) :
    HomologicalComplex.StableTermwiseRetract (K.total c₁₂) where
  S n := image (K.totalTermProjector c₁₂ keep n)
  s n := image.ι (K.totalTermProjector c₁₂ keep n)
  r n := factorThruImage (K.totalTermProjector c₁₂ keep n)
  s_r n := image_inclusion_projection (K.totalTermProjector c₁₂ keep n)
    (K.totalTermProjector_idempotent c₁₂ keep n)
  stable n m := image_retraction_stable
    (K.totalTermProjector c₁₂ keep n) (K.totalTermProjector c₁₂ keep m)
    ((K.total c₁₂).d n m)
    (K.totalTermProjector_d_stable c₁₂ keep hclosed n m)

/-- The stable image construction is an actual complex with the same total shape. -/
noncomputable def totalPredicateComplex (keep : I₂ → Prop)
    (hclosed : ∀ i j, c₂.Rel i j → keep i → keep j) :
    HomologicalComplex C c₁₂ :=
  (K.totalPredicateRetract c₁₂ keep hclosed).complex

/-- The retained image has its genuine chain-map inclusion into the supplied full total. -/
noncomputable def totalPredicateInclusion (keep : I₂ → Prop)
    (hclosed : ∀ i j, c₂.Rel i j → keep i → keep j) :
    K.totalPredicateComplex c₁₂ keep hclosed ⟶ K.total c₁₂ :=
  (K.totalPredicateRetract c₁₂ keep hclosed).inclusion

end HomologicalComplex₂
