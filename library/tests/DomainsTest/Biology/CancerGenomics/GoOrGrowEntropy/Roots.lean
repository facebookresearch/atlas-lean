/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Roots
import DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

/-!
# Degenerate data in the implicit updates

Tissue stays zero, but switching from a positive migrating density makes proliferating cells
positive even with no old proliferating cells. A zero step leaves both values unchanged.
-/

open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
open DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

example : vUpdate P₁ (1 / 2) 1 0 0 = 0 ∧ 0 < pUpdate P₁ (1 / 2) 1 0 0 := by
  constructor
  · simp [vUpdate, reactionRoot]
  · norm_num [pUpdate, reactionRoot, P₁]
    positivity

example : pUpdate P₁ 0 0 1 1 = 1 ∧ vUpdate P₁ 0 0 1 1 = 1 := by
  norm_num [pUpdate, vUpdate, reactionRoot]
