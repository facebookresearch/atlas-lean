/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.StalkGenerators

/-!
# A single conormal generator

For a smooth closed subscheme of a smooth scheme over a field of
characteristic zero, take a rank-one free module at a point of the first
neighborhood mapping onto the reduction ideal with kernel in its multiples by
that ideal. Test for a regular lift of the basis image.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

universe u

example {k : Type u} [Field k] [CharZero k] {X S Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (r : X ⟶ S) (j : S ⟶ Y)
    [IsClosedImmersion r] [IsClosedImmersion j] [Smooth p] [Smooth ((r ≫ j) ≫ p)]
    (x : X) (hs : RingHom.ker (j.stalkMap (r x)).hom =
      RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2)
    {L : Type u} [AddCommGroup L] [Module (S.presheaf.stalk (r x)) L]
    (l : L →ₗ[S.presheaf.stalk (r x)] RingHom.ker (r.stalkMap x).hom)
    (b : Module.Basis (ULift.{u} (Fin 1)) (S.presheaf.stalk (r x)) L)
    (hl : Function.Surjective l)
    (hk : LinearMap.ker l ≤ RingHom.ker (r.stalkMap x).hom • (⊤ : Submodule _ L)) :
    ∃ a : Y.presheaf.stalk (j (r x)), j.stalkMap (r x) a = l (b ⟨0⟩) ∧
      RingTheory.Sequence.IsWeaklyRegular (Y.presheaf.stalk (j (r x))) [a] := by
  obtain ⟨v, hv, _, h⟩ := exists_stalk_generators p r j x hs l b hl hk
  refine ⟨v ⟨0⟩, hv _, ?_⟩
  simpa [List.ofFn_succ] using h (fun i : Fin 1 => ULift.up i) ULift.up_injective
