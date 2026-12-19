/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.RegularSetSubgroupEquivalence

/-! # A regular set outside all subgroup equivalence classes -/

open MathlibExt.Algebra.RegularSetSubgroupEquivalenceKourovka10Problem48Wanted

example : ∃ (p : ℕ) (_ : p.Prime) (m : ℕ) (R : Set (Matrix (Fin m) (Fin m) (ZMod p))),
    IsRegularSet p m R ∧ ∀ G : Subgroup (GL (Fin m) (ZMod p)),
      ¬ Relation.ReflTransGen RegularStep R
        ((fun g : GL (Fin m) (ZMod p) => (g : Matrix _ _ _)) '' (G : Set _) ∪ {0}) := by
  by_contra! h
  apply regularSetEquivalentToSubgroup_refuted
  intro p hp m R hR
  exact h p hp m R hR
