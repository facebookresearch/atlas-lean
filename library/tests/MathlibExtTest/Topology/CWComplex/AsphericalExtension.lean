/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.AsphericalExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible

open Set Topology RelCWComplex
open Topology.CWComplex.Aspherical

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C B : Set X} [RelCWComplex C B]

-- The target circle is not contractible. Its exponential cover is, so even a nonconstant
-- prescribed map on the relative two-skeleton extends with literal equality of restrictions.
example (f : C(skeleton C 2, Circle)) :
    ∃ F : C(C, Circle), F.comp (ContinuousMap.inclusion (skeleton C 2).subset_complex) = f := by
  obtain ⟨F, hF⟩ := extend_from_twoSkeleton_of_contractible_cover
    Circle.isCoveringMap_exp Circle.exp_surjective f
  exact ⟨F, ContinuousMap.ext hF⟩

-- If the relative base itself has a contractible cover and the relative cells start in
-- dimension three, extending the identity produces an actual retraction onto that base.
example {E : Type*} [TopologicalSpace E] [ContractibleSpace E] {p : E → B}
    (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hd : ∀ n : ℕ, n ≤ 2 → IsEmpty (cell C n)) :
    ∃ r : C(C, B), Function.LeftInverse r (Set.inclusion (base_subset_complex (C := C))) := by
  obtain ⟨r, hr⟩ := extend_of_no_low_cells hp hs hd (ContinuousMap.id B)
  exact ⟨r, hr⟩
