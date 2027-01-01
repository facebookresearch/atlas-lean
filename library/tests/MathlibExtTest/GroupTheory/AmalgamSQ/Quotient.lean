/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Quotient

/-! # Subgroups of the extra group also embed in the quotient -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {J D G V : Type} [Group J] [Group D] [Group G] [MulAction G V] [FaithfulSMul G V]

example (E : Enlarged J D G V) (d : Bool → D) (hne : ∀ i, d i ≠ 1)
    (gen : ∀ K : Subgroup D, (∀ i, d i ∈ K) → K = ⊤) (U : Subgroup D) :
    ∃ (Q : Type) (_ : Group Q) (q : J →* Q), Function.Surjective q ∧
      ∃ f : U →* Q, Function.Injective f := by
  obtain ⟨Q, inst, q, hq, f, hf⟩ := E.quotient d hne gen
  exact ⟨Q, inst, q, hq, f.comp U.subtype, hf.comp U.subtype_injective⟩
