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

import MathlibExt.RepresentationTheory.Homological.ContCohomology.MapCongr

/-!
# Tests for continuous-cohomology map congruence
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory TopRep

namespace ContinuousCohomology

universe u v w

variable {k : Type u} {G H : Type v}
variable [Ring k] [TopologicalSpace k]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {X : TopRep k G} {Y : TopRep k H}

example {f g : H →ₜ* G} (hfg : f = g)
    (phi : TopRep.res f X ⟶ Y) (psi : TopRep.res g X ⟶ Y)
    (hphi : phi.hom.toContinuousLinearMap = psi.hom.toContinuousLinearMap)
    (n : ℕ) :
    map f phi n = map g psi n :=
  map_congr_of_toContinuousLinearMap_eq hfg phi psi hphi n

example {f g : H →ₜ* G} (hfg : f = g)
    {X' : TopRep.{max v w, u, v} k G} {Y' : TopRep.{max v w, u, v} k H}
    (phi : TopRep.res f X' ⟶ Y') (psi : TopRep.res g X' ⟶ Y')
    (hphi : phi.hom.toContinuousLinearMap = psi.hom.toContinuousLinearMap) :
    cochainsMap.{u, v, w} f phi = cochainsMap.{u, v, w} g psi :=
  cochainsMap_congr_of_toContinuousLinearMap_eq hfg phi psi hphi

end ContinuousCohomology
