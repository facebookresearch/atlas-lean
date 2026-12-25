/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldEtaleRefinement

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality

variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Module.Finite k L]
  [Algebra k Ω] [IsAlgClosed Ω]

example {U : (Spec (.of k)).Etale}
    (t : GeometricLift (Spec.algebraMap k Ω) U)
    {F G : Coefficients (Spec (.of L))} (g : F ⟶ G) [Epi g]
    (x : G.obj.obj (op ((baseChange (Spec.algebraMap k L)).obj U))) :
    ∃ (V : (Spec (.of k)).Etale) (a : V ⟶ U),
      t.left (default : Spec (.of Ω)) ∈ Set.range a.left ∧ ∃ y, g.hom.app _ y =
        G.obj.map ((baseChange (Spec.algebraMap k L)).map a).op x := by
  obtain ⟨V, a, v, hv, hy⟩ := fieldEpiLift t g x
  exact ⟨V, a, ⟨v default, congrArg (fun w : Spec (.of Ω) ⟶ U.left => w default) hv⟩, hy⟩
