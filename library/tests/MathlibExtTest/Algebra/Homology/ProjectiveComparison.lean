/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.ProjectiveComparison

/-!
# An additive functor on two K-projective complexes

Compare a quasi-isomorphism with the identity on its target and
postcompose with the identity after applying the functor.
-/

open CategoryTheory CochainComplex

example {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {P T : CochainComplex C ℤ} [P.IsKProjective] [T.IsKProjective]
    (a : P ⟶ T) [QuasiIso a] (H : C ⥤ D) [H.Additive] :
    QuasiIso ((H.mapHomologicalComplex _).map a) := by
  simpa using IsKProjective.quasiIso_map_comp a (𝟙 T) H (𝟙 _) (by simp; infer_instance)
