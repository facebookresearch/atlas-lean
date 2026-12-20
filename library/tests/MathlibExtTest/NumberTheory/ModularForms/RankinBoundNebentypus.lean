/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinBoundNebentypus

open MetaMathlibExt

-- Rankin's bound in weight one is a theorem.
example : IrreducibilityWeightOne.Rankin511 :=
  RankinBoundNebentypus.rankin511
