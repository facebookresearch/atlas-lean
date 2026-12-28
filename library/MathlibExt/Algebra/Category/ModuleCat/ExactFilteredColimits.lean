/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Exact module colimits from additive-group colimits

Let R be a ring with scalar universe independent of the module carrier
universe v. For a category J, if additive groups in universe v have
colimits of shape J and these colimits are exact, the corresponding
R-module colimits are exact.

For filtered J, it suffices that J is small and locally small relative
to v. The module colimit functor then preserves finite limits,
equivalently short exact sequences in the module category. The case
where both the object and morphism universes of J are bounded by v is a
special case; existence of the additive-group colimits of shape J need
not be assumed, since it follows from smallness.

-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uScalar vCarrier uShape vShape

namespace ModuleCat

variable (R : Type uScalar) [Ring R]

/-- For a ring R and a category J, assume additive groups
in carrier universe v have colimits of shape J and that this
colimit functor preserves finite limits.
Then ModuleCat^v(R) has exact colimits of shape J.
The scalar universe of R is independent of v. -/
theorem hasExactColimitsOfShape_of_addCommGrp
    (J : Type uShape) [Category.{vShape} J]
    [HasColimitsOfShape J AddCommGrpCat.{vCarrier}]
    [HasExactColimitsOfShape J AddCommGrpCat.{vCarrier}] :
    HasExactColimitsOfShape J (ModuleCat.{vCarrier} R) :=
  HasExactColimitsOfShape.domain_of_functor J
    (forget₂ (ModuleCat.{vCarrier} R) AddCommGrpCat.{vCarrier})

/-- For a ring R and a filtered category J that is small and
locally small relative to the module carrier universe v,
ModuleCat^v(R) has exact colimits of shape J.
The case where both the object and morphism universes of J are
bounded by v is a special case; additive-group colimits of shape J
in universe v need not be assumed, since they follow from smallness. -/
theorem hasExactFilteredColimitsOfShape
    (J : Type uShape) [Category.{vShape} J] [IsFiltered J]
    [Small.{vCarrier} J] [LocallySmall.{vCarrier} J] :
    HasExactColimitsOfShape J (ModuleCat.{vCarrier} R) := by
  have : EssentiallySmall.{vCarrier} J := essentiallySmall_of_small_of_locallySmall J
  let e : J ≌ SmallModel.{vCarrier} J := equivSmallModel J
  have : IsFiltered (SmallModel.{vCarrier} J) := IsFiltered.of_equivalence e
  let : AB5OfSize.{vCarrier, vCarrier} AddCommGrpCat.{vCarrier} :=
    AB5OfSize_of_univLE.{vCarrier, vCarrier, vCarrier, vCarrier} AddCommGrpCat.{vCarrier}
  have : HasExactColimitsOfShape (SmallModel.{vCarrier} J) (ModuleCat.{vCarrier} R) :=
    hasExactColimitsOfShape_of_addCommGrp R (SmallModel.{vCarrier} J)
  exact HasExactColimitsOfShape.of_domain_equivalence (ModuleCat.{vCarrier} R) e.symm

end ModuleCat
