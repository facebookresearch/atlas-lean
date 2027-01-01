/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.MinimalNormal

/-!
# Detection for groups at the order bound
-/

open DistinguishingSet

example (G : Type) [Group G] [Finite G] (d : ℕ) (h : Nat.card G = d + 1) :
    DetectsDerived (d + 1) (sectionResidual d G) :=
  SmallMaps.detects_residual fun _ hx => hx G h.le (.id G) Function.surjective_id

example (G : Type) [Group G] [Finite G] (K : Subgroup G) [K.Normal] (d : ℕ) :
    Function.Surjective (onResidual d (QuotientGroup.mk' K)) :=
  onResidual_surjective d (QuotientGroup.mk'_surjective K)
