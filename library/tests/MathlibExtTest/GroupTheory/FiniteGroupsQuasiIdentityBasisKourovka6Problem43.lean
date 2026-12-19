/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteGroupsQuasiIdentityBasisKourovka6Problem43

open MathlibExt.GroupTheory.FiniteGroupsQuasiIdentityBasisKourovka6Problem43Wanted
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

-- Even taking *all* valid implications with at most m variables misses one with more variables.
private theorem exists_countermodel (m : ℕ) :
    ∃ (G : Type) (_ : Group G) (q : QuasiIdentity), m < q.n ∧
      (∀ (F : Type) [Group F] [Finite F], q.HoldsIn F) ∧ ¬q.HoldsIn G ∧
      ∀ r : QuasiIdentity, r.n ≤ m →
        (∀ (F : Type) [Group F] [Finite F], r.HoldsIn F) → r.HoldsIn G := by
  by_contra h
  apply finiteGroupsQuasiIdentitiesBoundedVariableBasis_refuted
  let B : Set QuasiIdentity := {r | r.n ≤ m ∧ ∀ (F : Type) [Group F] [Finite F], r.HoldsIn F}
  refine ⟨m, B, fun _ hr => hr.1, fun _ hr => hr.2, ?_⟩
  intro G _ hG q hq
  by_contra hfail
  exact h ⟨G, inferInstance, q, lt_of_not_ge (fun hn => hfail (hG q ⟨hn, hq⟩)), hq, hfail,
    fun r hn hr => hG r ⟨hn, hr⟩⟩
