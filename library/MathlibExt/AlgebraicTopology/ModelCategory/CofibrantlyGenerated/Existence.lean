/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the ATLAS development in PR #6275:
https://github.com/facebookresearch/atlas-lean/blob/cf9dc0e690eabebfa763b01cf3492e08ef822c88/MathlibExt/AlgebraicTopology/ModelCategory/CofibrantlyGenerated/Existence.lean
The linked source has the same Meta copyright and ATLAS license as this file.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CombinatorialData
public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGeneratedFactorization

/-!
# Compatible fixed-cardinal base generation witnesses

This opt-in predicate records existence of actual base generation data at
one regular cardinal. It is independent of local presentability. It does
not replace the conventional theorem converting uniform relative source
smallness to fixed-cardinal eligibility.

Selection chooses only the existing base witness. The source model,
generating maps, ordinal bottom, and actual factors remain visible; no
instance of generation data or of a diagram model is installed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe w u v
open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

/-- There exist `κ : Cardinal.{w}`, `Fact κ.IsRegular`, and `OrderBot κ.ord.ToType` with `Nonempty
(CofibrantGenerationData M κ)`. -/
@[pp_with_univ]
class HasCompatibleCofibrantGeneration (M : Type u) [Category.{v} M] [ModelCategory M] : Prop where
  exists_data : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : OrderBot κ.ord.ToType),
    Nonempty (CofibrantGenerationData M κ)

namespace HasCompatibleCofibrantGeneration
variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- A datum `d : CofibrantGenerationData M κ` witnesses `HasCompatibleCofibrantGeneration M` at
`κ` with the supplied regularity and bottom instances. -/
theorem ofData {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    (d : CofibrantGenerationData M κ) : HasCompatibleCofibrantGeneration.{w} M :=
  ⟨κ, inferInstance, inferInstance, ⟨d⟩⟩

/-- Forget the `IsCardinalLocallyPresentable M κ` field of
`IsCombinatorialModelCategory.exists_cardinal`. -/
theorem ofCombinatorial [IsCombinatorialModelCategory.{w} M] :
    HasCompatibleCofibrantGeneration.{w} M := by
  obtain ⟨κ, hκ, hb, _, hd⟩ := IsCombinatorialModelCategory.exists_cardinal (C := M)
  exact ⟨κ, hκ, hb, hd⟩

variable [h : HasCompatibleCofibrantGeneration.{w} M]

/-- The cardinal `h.exists_data.choose` of the chosen generation witness. -/
def cardinal : Cardinal.{w} := h.exists_data.choose

/-- The witness `Fact (cardinal (M := M)).IsRegular` from `h.exists_data`. -/
theorem cardinal_regular : Fact (cardinal (M := M)).IsRegular :=
  h.exists_data.choose_spec.choose

/-- The instance `OrderBot (cardinal (M := M)).ord.ToType` from the chosen witness. -/
@[instance_reducible]
def orderBot : OrderBot (cardinal (M := M)).ord.ToType :=
  h.exists_data.choose_spec.choose_spec.choose

/-- `Nonempty (CofibrantGenerationData M cardinal)` with the instances `cardinal_regular` and
`orderBot`. -/
theorem data_nonempty :
    letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
    letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
    Nonempty (CofibrantGenerationData M (cardinal (M := M))) :=
  h.exists_data.choose_spec.choose_spec.choose_spec

/-- Choose `CofibrantGenerationData M cardinal` by `Classical.choice data_nonempty`. -/
def data :
    letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
    letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
    CofibrantGenerationData M (cardinal (M := M)) :=
  Classical.choice data_nonempty

/-- The morphism property `(data (M := M)).I`. -/
def generatingCofibrations : MorphismProperty M := by
  letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).I

/-- The morphism property `(data (M := M)).J`. -/
def generatingTrivialCofibrations : MorphismProperty M := by
  letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).J

/-- The selected family `generatingCofibrations` satisfies `IsCardinalForSmallObjectArgument
cardinal` via `data.I_smallObject`. -/
theorem generatingCofibrations_eligible :
    letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
    let _ : OrderBot (cardinal (M := M)).ord.ToType := orderBot
    (generatingCofibrations (M := M)).IsCardinalForSmallObjectArgument (cardinal (M := M)) := by
  let _ : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  let _ : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).I_smallObject

/-- The selected family `generatingTrivialCofibrations` satisfies
`IsCardinalForSmallObjectArgument cardinal` via `data.J_smallObject`. -/
theorem generatingTrivialCofibrations_eligible :
    letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
    let _ : OrderBot (cardinal (M := M)).ord.ToType := orderBot
    (generatingTrivialCofibrations (M := M)).IsCardinalForSmallObjectArgument
      (cardinal (M := M)) := by
  let _ : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  let _ : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).J_smallObject

/-- `generatingCofibrations.rlp = trivialFibrations M`. -/
theorem generatingCofibrations_rlp :
    (generatingCofibrations (M := M)).rlp = trivialFibrations M := by
  let _ : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  let _ : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).I_rlp

/-- `generatingTrivialCofibrations.rlp = fibrations M`. -/
theorem generatingTrivialCofibrations_rlp :
    (generatingTrivialCofibrations (M := M)).rlp = fibrations M := by
  let _ : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  let _ : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).J_rlp

/-- The factorization `(data (M := M)).cofibrantFactorizationData` for `cofibrations M` and
`trivialFibrations M`. -/
def cofibrantFactorizationData :
    FunctorialFactorizationData (cofibrations M) (trivialFibrations M) := by
  letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).cofibrantFactorizationData

/-- The factorization `(data (M := M)).fibrantFactorizationData` for `trivialCofibrations M` and
`fibrations M`. -/
def fibrantFactorizationData :
    FunctorialFactorizationData (trivialCofibrations M) (fibrations M) := by
  letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
  letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
  exact (data (M := M)).fibrantFactorizationData

/-- The middle functor is `(SmallObject.functorialFactorizationData generatingCofibrations
cardinal).Z`. -/
theorem cofibrantFactorizationData_Z :
    letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
    letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
    letI : (generatingCofibrations (M := M)).IsCardinalForSmallObjectArgument (cardinal (M := M)) :=
      generatingCofibrations_eligible
    (cofibrantFactorizationData (M := M)).Z =
      (SmallObject.functorialFactorizationData (generatingCofibrations (M :=
      M)) (cardinal (M := M))).Z := rfl

/-- The middle functor is `(SmallObject.functorialFactorizationData generatingTrivialCofibrations
cardinal).Z`. -/
theorem fibrantFactorizationData_Z :
    letI : Fact (cardinal (M := M)).IsRegular := cardinal_regular
    letI : OrderBot (cardinal (M := M)).ord.ToType := orderBot
    letI : (generatingTrivialCofibrations (M :=
      M)).IsCardinalForSmallObjectArgument (cardinal (M := M)) :=
      generatingTrivialCofibrations_eligible
    (fibrantFactorizationData (M := M)).Z =
      (SmallObject.functorialFactorizationData (generatingTrivialCofibrations (M :=
      M)) (cardinal (M := M))).Z := rfl

end HasCompatibleCofibrantGeneration
end HomotopicalAlgebra
