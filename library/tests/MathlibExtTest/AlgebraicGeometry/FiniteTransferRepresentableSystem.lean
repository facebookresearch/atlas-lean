/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FiniteTransferRepresentableSystem

/-! # Tests for representable presheaves with finite transfers -/

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

namespace MathlibExtTest.AlgebraicGeometry.FiniteTransferRepresentableSystem

variable (k : Type) [Field k] (D : CompositionSystem k) (G : GraphSystem k)
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]

-- Pulling a section back along a correspondence and then changing its target
-- computes both compositions on the original cycle, with no transports.
example (V U X Y : CorrespondenceObject D G) (a : V ⟶ U) (b : Cycles U.scheme X.scheme)
    (c : X ⟶ Y) :
    let R := finite_transfer_representable_system k D G
    ((R.model Y).valueIso V).hom ((R.functor.map c).hom.app (op V)
      ((R.functor.obj X).obj.map a.op (((R.model X).valueIso U).inv (ULift.up b)))) =
      ULift.up (composeCycles D (composeCycles D a b) c) := rfl

-- Addition in the supplied hom group becomes ordinary addition of cycles.
example (U X : CorrespondenceObject D G) (a b : U ⟶ X) :
    let R := finite_transfer_representable_system k D G
    ((R.model X).valueIso U).hom (ULift.up (a + b)) =
      ULift.up ((show Cycles U.scheme X.scheme from a) +
        (show Cycles U.scheme X.scheme from b)) := by
  let R := finite_transfer_representable_system k D G
  exact map_add ((R.model X).valueIso U).hom.hom (ULift.up a) (ULift.up b)

end MathlibExtTest.AlgebraicGeometry.FiniteTransferRepresentableSystem
