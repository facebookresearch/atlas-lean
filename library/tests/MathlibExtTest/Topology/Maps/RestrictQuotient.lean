/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Maps.RestrictQuotient
import Mathlib.Topology.Instances.Real.Lemmas

open Topology Set

variable {X : Type*} [TopologicalSpace X] {q : X → ℝ} (hq : IsQuotientMap q)

-- Descending a continuous map along the restriction to the nonnegative half-line does not
-- require that the original quotient map be open or closed.
example {Z : Type*} [TopologicalSpace Z] (f : (q '' (q ⁻¹' Ici 0)) → Z) :
    Continuous f ↔ Continuous (f ∘ (q ⁻¹' Ici 0).imageFactorization q) := by
  apply IsQuotientMap.continuous_iff
  apply hq.imageFactorization_of_saturated
  · rw [hq.surjective.image_preimage]
  · exact Or.inr (isClosed_Ici.preimage hq.continuous)

-- On the open positive half-line the restriction also detects relatively open subsets.
example (U : Set (q '' (q ⁻¹' Ioi 0))) :
    IsOpen (((q ⁻¹' Ioi 0).imageFactorization q) ⁻¹' U) ↔ IsOpen U := by
  apply IsCoinducing.isOpen_preimage
  apply IsQuotientMap.isCoinducing
  apply hq.imageFactorization_of_saturated
  · rw [hq.surjective.image_preimage]
  · exact Or.inl (isOpen_Ioi.preimage hq.continuous)
