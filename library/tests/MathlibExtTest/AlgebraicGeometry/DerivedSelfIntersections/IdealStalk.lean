/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.IdealStalk

/-!
# A closed immersion with injective stalk map

The ideal stalk vanishes at a point with trivial kernel.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

example {X Y : Scheme} (i : X ⟶ Y) [IsClosedImmersion i] (x : X)
    (h : Function.Injective (i.stalkMap x).hom) :
    Subsingleton ((stalk (i x)).obj (idealModule i)) := by
  have : Subsingleton (RingHom.ker (i.stalkMap x).hom) := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    infer_instance
  exact (idealStalkEquiv i x).injective.subsingleton
