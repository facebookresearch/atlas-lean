/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelmerClosureInertiaAtTwentyThree

#print axioms MetaMathlibExt.selmer_closure_inertia_at_twenty_three

open NumberField in
-- The roots of X³ - 3X - 3 generate a field of degree six over ℚ.
example {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (r : Fin 3 → 𝓞 K)
    (su : r 0 + r 1 + r 2 = 0) (pa : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -3)
    (pr : r 0 * r 1 * r 2 = 3) (gen : Algebra.adjoin ℚ (Set.range (fun i ↦ (r i : K))) = ⊤) :
    Module.finrank ℚ K = 6 := by
  obtain ⟨ρ, -⟩ := MetaMathlibExt.exists_mulEquiv_perm_of_cubic_roots (p := -3) (q := -3)
    (by decide) (by decide) (by norm_num) r su (by simpa using pa) (by simpa using pr) gen
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr ρ.toEquiv, Nat.card_eq_fintype_card]
  decide
