/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Quasicyclic

open MathlibExt.GroupTheory.ChernikovSubgroupLatticeDimensionKourovka11Problem116Wanted

-- A quasicyclic group is infinite, so no finite group is quasicyclic.
example (G : Type*) [Group G] [Finite G] : ¬ IsQuasicyclic G := fun hG ↦
  haveI := hG.2.1
  not_finite G
