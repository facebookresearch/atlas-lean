/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicQuarticMinusModuleNormAnnihilator

open MetaMathlibExt

example {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] (s : G)
    (hm : ∀ x : M, x + (s ^ 2) • x = 0) (h : ∀ x : M, (2 : ℤ) • x + (3 : ℤ) • (s • x) = 0)
    (x : M) : (13 : ℤ) • x = 0 :=
  cyclic_quartic_minus_module_norm_annihilator s 2 3 hm h x
